import Gln.GaussianModel.FiniteCovers.GenericPrime.Descent.RegisterVectorDecomposition
import Gln.GaussianModel.FiniteCovers.IsolatedValues.Lemmas
import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory.Generic.Descent
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Isolation Entropy Function
open Set hiding pair_comm

section
variable {D n n' : ℕ} (i : Fin D) (s : ZMod (4 ^ n) → Box D n) (d : (Fin (n + 1) → ZMod (4 ^ n)) → Box D n')

theorem shear_injective : Injective (shear i s d) := fun x y h => by
  have e (r) : x.2 r i = y.2 r i := by simpa [shear] using congr(($h).2 r i)
  simpa [shear, e, funext_iff, Prod.ext_iff] using h

theorem shear_eqOn {S : Set (Fin (n + 1) × Fin D)} (h : ∀ (r : Fin n) j, j ≠ i → (r.succ, j) ∈ S → (r.castSucc, i) ∈ S) (x y : OverlappingRegisters D n' n) :
    (∀ p ∈ S, (shear i s d x).2 p.1 p.2 = (shear i s d y).2 p.1 p.2) ↔ ∀ p ∈ S, x.2 p.1 p.2 = y.2 p.1 p.2 := by
  have k (e : ∀ r, (r, i) ∈ S → x.2 r i = y.2 r i) (p) (m : p ∈ S) :
      (shear i s d x).2 p.1 p.2 = (shear i s d y).2 p.1 p.2 ↔ x.2 p.1 p.2 = y.2 p.1 p.2 := by
    obtain ⟨r, j⟩ := p
    by_cases a : j = i
    · simp [shear, a]
    induction r using Fin.cases with
    | zero => simp [shear]
    | succ r => simp [shear, e _ (h r j a m)]
  exact ⟨fun e p m => (k (fun r m => by simpa [shear] using e _ m) p m).1 (e p m), fun e p m => (k (fun r m => e _ m) p m).2 (e p m)⟩

theorem logb_four_pow (n : ℕ) : Real.logb 2 (4 ^ n) = 2 * n := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.logb_pow]; simp

end

variable {D n n' : ℕ} {L : Lin} [World L] {C : Constants L} {G : Gauss C}

theorem exists_stairs (M : Model G (OverlappingRegisters D n' n)) : ∃ g : Option (Fin D) → L.SubspaceFlag,
    (∀ i, (g i).In (C ·) ∧ (g i).In (On G.sites ·) ∧ IsNormal (g i) ∧ ‖g i‖ ^ 2 ≤ (n + 1) * D * ((n + 1) ^ 2 * (2 * n))) ∧
    (∀ A : L.SubspaceFlag, ∑ i, pair A (g (some i)) + pair A (M.flag Prod.snd) ≤ D * pair A (g none)) ∧
    ∀ i s d, g none + M.neg (slide i s d) = g (some i) := by
  classical
  obtain ⟨q, h, add, smul, flag⟩ := (M.restrict .snd).exists_chart (Equiv.curry (Fin (n + 1)) (Fin D) (ZMod (4 ^ n))).symm
  simp only [Model.flag_restrict, Model.neg_restrict] at flag
  have zero : q 0 = 0 := by simpa using smul 0 0 le_rfl
  let c (i : Option (Fin D)) (p : Fin (n + 1) × Fin D) : ℕ := n - p.1 + if i = some p.2 then 0 else 1
  refine ⟨fun i => q (c i ·), fun i => ⟨(h _).1, (h _).2.1, ⟨_, (h _).2.2⟩, ?_⟩, fun A => ?_, fun i s d => ?_⟩
  · rw [← pair_self, (add _ _).2]
    refine (Finset.sum_le_card_nsmul _ _ ((n + 1) ^ 2 * (2 * n) : ℝ) fun p _ => ?_).trans (by simp)
    rw [← sq]
    gcongr
    · exact ent_nonneg _
    · norm_cast; grind
    · exact (ent_le_card _).trans (by simp [logb_four_pow])
  · have k (T : Finset (Fin D)) : ∑ i ∈ T, pair A (q (c (some i) ·)) + pair A (M.flag Prod.snd) ≤ pair A (q (∑ i ∈ T, (fun p => (c (some i) p : ℝ)) + 1)) := by
      induction T using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, zero_add, zero_add, ← indicator_univ 1, (flag _).1]
        exact (congrArg _ (M.flag_congr fun x y => by simp [funext_iff])).le
      | insert i T m l => rw [Finset.sum_insert m, Finset.sum_insert m, add_assoc, add_assoc, (add _ _).1]; grw [← le_pair_add_right, l]
    rw [← pair_smul_right _ _ D.cast_nonneg, ← smul _ _ D.cast_nonneg]
    convert k .univ using 3
    ext p
    have (i : Fin D) : (c (some i) p : ℝ) = c none p - if i = p.2 then 1 else 0 := by split_ifs <;> simp [c, *]
    simp [this]
  · let γ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (shear_injective i s d))
    have fixed (o) (l : ∀ (r : Fin n) j, j ≠ i → c o (r.succ, j) ≤ c o (r.castSucc, i)) : M.gate γ.symm • q (c o ·) = q (c o ·) := by
      rw [show (fun p => (c o p : ℝ)) = ∑ k ∈ Finset.range (n + 1), {p | k < c o p}.indicator 1 by
        ext p
        simp only [Finset.sum_apply, indicator_apply, Pi.one_apply, Finset.sum_boole]
        rw [show Finset.filter _ _ = Finset.range (c o p) by ext; simp; grind, Finset.card_range]]
      refine Finset.sum_induction _ (fun c => M.gate γ.symm • q c = q c) (fun a b x y => by rw [(add a b).1, aut_add, x, y]) (by simp [zero]) fun k _ => ?_
      rw [(flag _).1, M.gate_smul_flag_eq_flag_comp_symm]
      exact M.flag_congr fun x y => by
        simpa [funext_iff, γ] using shear_eqOn i s d (S := {p | k < c o p}) (fun r j a m => lt_of_lt_of_le m (l r j a)) x y
    have e : M.neg (slide i s d) = M.gate γ.symm • q (-{p | p.2 ≠ i}ᶜ.indicator 1) := by
      rw [(flag _).2, M.gate_smul_neg]
      refine M.neg_congr fun x y => ?_
      simp only [slide, Prod.mk.injEq, Lens.rest_snd_eq_iff]
      simp [funext_iff, γ, update_apply]; grind
    dsimp only
    rw [e, ← fixed none fun r j _ => by simp [c]; omega, ← aut_add, ← (add _ _).1, ← fixed (some i) fun r j a => by simp [c, a.symm]; omega]
    congr 2; ext p
    by_cases a : i = p.2 <;> simp [c, a, eq_comm (a := p.2)]

end FiniteCoverTheory.Generic.Descent
