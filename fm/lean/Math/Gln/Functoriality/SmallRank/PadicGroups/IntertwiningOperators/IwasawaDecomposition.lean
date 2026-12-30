import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem exists_sperm (σ : Equiv.Perm (Fin n)) (s : Fin n → Prop) : ∃ w ∈ Kv n v,
    ∃ (π : Equiv.Perm (Fin n ⊕ Fin n)) (ε : Fin n ⊕ Fin n → Fv F v), (∀ a, ε a * ε a = 1) ∧
    (∀ i, (s i → π (.inl i) = .inl (σ i) ∧ π (.inr i) = .inr (σ i)) ∧
      (¬s i → π (.inl i) = .inr (σ i) ∧ π (.inr i) = .inl (σ i))) ∧
    ∀ (g : Sp n (Fv F v)) a b, (w⁻¹ * g * w).val a b = ε a * ε b * g.val (π a) (π b) := by
  classical
  let p : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim (fun i => if s i then .inl (σ i) else .inr (σ i))
    fun i => if s i then .inr (σ i) else .inl (σ i)
  have hp : Function.Injective p := by
    rintro (a | a) (b | b) h <;> simp only [p, Sum.elim_inl, Sum.elim_inr] at h <;>
      split_ifs at h <;> simp_all
  let ε : Fin n ⊕ Fin n → Fv F v := Sum.elim (fun i => if s i then 1 else -1) fun _ => 1
  have hε : ∀ a, ε a * ε a = 1 := by
    rintro (a | a) <;> simp only [ε, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs) <;> simp
  let W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v) := of fun a b => if a = p b then ε b else 0
  have key : ∀ (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (Fv F v)) a b, (Wᵀ * g * W) a b = ε a * ε b * g (p a) (p b) := fun g a b => by
    simp only [W, mul_apply, transpose_apply, of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have mem : W ∈ Matrix.symplecticGroup (Fin n) (Fv F v) := by
    rw [SymplecticGroup.mem_iff']
    refine Matrix.ext fun a b => ?_
    rw [key]
    rcases a with a | a <;> rcases b with b | b <;> by_cases ha : s a <;> by_cases hb : s b <;>
      simp only [p, ε, Sum.elim_inl, Sum.elim_inr, ha, hb, if_true, if_false, Matrix.J,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.neg_apply, one_apply, σ.injective.eq_iff, mul_zero, one_mul, neg_mul, mul_neg, neg_neg, mul_one] <;>
      first | rfl | (rw [if_neg (by rintro rfl; contradiction)] <;> simp only [neg_zero])
  let w : Sp n (Fv F v) := ⟨W, mem⟩
  have inv : (w⁻¹).val = Wᵀ := by
    have h1 : Wᵀ * W = 1 := by
      refine Matrix.ext fun a b => ?_
      rw [← Matrix.mul_one Wᵀ, key]
      by_cases e : a = b
      · subst e; simp [hε]
      · simp [e, hp.ne e]
    have h2 : W * (w⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel w)
    rw [← Matrix.one_mul (w⁻¹).val, ← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
  refine ⟨w, mem_integralSp_iff.2 fun a b => ?_, Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp), ε, hε,
    fun i => ⟨fun h => by simp [p, h], fun h => by simp [p, h]⟩, fun g a b => ?_⟩
  · change ‖if a = p b then ε b else 0‖ ≤ 1
    split_ifs
    · have := congrArg norm (hε b)
      rw [norm_mul, norm_one] at this
      nlinarith [norm_nonneg (ε b)]
    · simp
  · rw [Submonoid.coe_mul, Submonoid.coe_mul, inv]; exact key _ a b
theorem iwasawa_decomposition_of_injective_wtL {lam : Fin n → ℤ} (h : Function.Injective (wtL lam)) (g : Sp n (Fv F v)) :
    ∃ u ∈ localUnipotentRadicalSp v lam, ∃ μ, ∃ k ∈ Kv n v, g = u * mS (tμ n v μ) * k := by
  let σ := Tuple.sort fun i => -|lam i|
  have mo : Monotone fun i => -|lam (σ i)| := Tuple.monotone_sort fun i => -|lam i|
  have ne : ∀ i j, lam i ≠ -lam j := fun i j e => by
    cases h (a₁ := .inl i) (a₂ := .inr j) e
  have st : ∀ i j, |lam (σ i)| ≤ |lam (σ j)| → j ≤ i := fun i j e => by
    by_contra! c
    have := mo c.le
    rcases abs_eq_abs.1 (le_antisymm e (by simpa using this)) with e' | e'
    · exact c.ne (σ.injective (Sum.inl_injective (h (a₁ := .inl _) (a₂ := .inl _) e')))
    · exact ne _ _ e'
  have po : ∀ i, 0 < |lam i| := fun i => abs_pos.2 fun e => ne i i (by simp [e])
  obtain ⟨w, hw, π, ε, hε, hπ, cj⟩ := exists_sperm (v := v) σ fun i => 0 ≤ lam (σ i)
  have wl : ∀ a, wtL lam (π a) = wtL (fun i => |lam (σ i)|) a := by
    rintro (i | i) <;> by_cases c : 0 ≤ lam (σ i)
    · rw [((hπ i).1 c).1]; simp [wtL, abs_of_nonneg c]
    · rw [((hπ i).2 c).1]; simp [wtL, abs_of_neg (not_le.1 c)]
    · rw [((hπ i).1 c).2]; simp [wtL, abs_of_nonneg c]
    · rw [((hπ i).2 c).2]; simp [wtL, abs_of_neg (not_le.1 c)]
  obtain ⟨x, hx, μ, k, hk, e⟩ := iwasawa_decomposition_symplectic_local (w⁻¹ * g)
  let μ' : Fin n → ℤ := fun j => if 0 ≤ lam j then μ (σ.symm j) else -μ (σ.symm j)
  have wm : ∀ a, wtL μ' (π a) = wtL μ a := by
    rintro (i | i) <;> by_cases c : 0 ≤ lam (σ i)
    · rw [((hπ i).1 c).1]; simp [wtL, μ', c]
    · rw [((hπ i).2 c).1]; simp [wtL, μ', c]
    · rw [((hπ i).1 c).2]; simp [wtL, μ', c]
    · rw [((hπ i).2 c).2]; simp [wtL, μ', c]
  have et : w⁻¹ * mS (tμ n v μ') * w = mS (tμ n v μ) := Subtype.ext (Matrix.ext fun a b => by
    rw [cj, torusElement_val_eq_diagonal_unif_zpow, torusElement_val_eq_diagonal_unif_zpow]
    by_cases e : a = b
    · subst e; simp [hε, wm]
    · simp [e, π.injective.ne e])
  refine ⟨w * x * w⁻¹, mem_uSp.2 fun a b hab => ?_, μ', w * k, mul_mem hw hk, ?_⟩
  · obtain ⟨a, rfl⟩ := π.surjective a; obtain ⟨b, rfl⟩ := π.surjective b
    have c := cj (w * x * w⁻¹) a b
    rw [show w⁻¹ * (w * x * w⁻¹) * w = x by group, mem_unipotentRadicalSp.1 hx a b (by
      rw [wl, wl] at hab
      rcases a with i | i <;> rcases b with j | j <;>
        simp only [wtL, wtB, Sum.elim_inl, Sum.elim_inr] at hab ⊢
      · have := st _ _ hab; omega
      · have := po (σ i); have := po (σ j); omega
      · omega
      · have := st _ _ (neg_le_neg_iff.1 hab); omega)] at c
    by_cases e : a = b
    · subst e; simpa [hε] using c.symm
    · have h0 : ∀ a, ε a ≠ 0 := fun a e => by simpa [e] using hε a
      simpa [e, π.injective.ne e, h0] using c.symm
  · rw [← mul_inv_cancel_left w g, e, ← et]; group
end SymplecticTransfer.G4
