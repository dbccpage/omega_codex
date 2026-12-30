import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.NonvanishingStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareSumNonvanishing
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

def tm {m : ℕ} (W : G k (m + 1) → ℂ) (a : G k m → ℂ) (γ : RationalUnipotentCosets k m) (g : G k (m + 1)) : ℂ :=
  W (up m.le_succ (rat γ.out) * g) * a (rat γ.out)

theorem down (hB : St_base) (hA : St_ap) {T : Finset (Pl k)} {m : ℕ} [Countable (RationalUnipotentCosets k m)] {W : G k (m + 1) → ℂ}
    {a : G k m → ℂ} (hW : Fam T 1 W) (hS : ∀ g, Summable fun γ : RationalUnipotentCosets k m => tm W a γ g) (l : ℕ) (hl0 : 0 < l) (hl : l ≤ m)
    (P : ∀ g, ∑' γ : RationalUnipotentCosets k m, (if IsUnipotentFromRow l γ.out then tm W a γ g else 0) = 0) (g : G k (m + 1)) :
    ∑' γ : RationalUnipotentCosets k m, (if IsUnipotentFromRow (l - 1) γ.out then tm W a γ g else 0) = 0 := by
  choose ξ hξ using fun γ : GL (Fin m) k => step hB hW l hl0 hl γ
  have hsum : Summable fun γ : RationalUnipotentCosets k m => if IsUnipotentFromRow l γ.out then tm W a γ g else 0 := by
    refine Summable.of_norm_bounded (hS g).norm fun γ => ?_
    split_ifs
    · exact le_rfl
    · simp
  have := hA (RationalUnipotentCosets k m) (Fin l → EE k) (fun γ => if IsUnipotentFromRow l γ.out then tm W a γ g else 0) (fun γ => L (ξ γ.out)) (L (lastRow₄ 1))
    hsum ?_
  · refine (tsum_congr fun γ => ?_).trans this
    by_cases h : IsUnipotentFromRow l γ.out
    · have e : (L (ξ γ.out) = L (lastRow₄ 1)) ↔ IsUnipotentFromRow (l - 1) γ.out :=
        ⟨fun h' => ((hξ _ h).1).2 (L_inj h'), fun h' => by rw [((hξ _ h).1).1 h']⟩
      simp only [h, if_true, e]
    · have h' : ¬ IsUnipotentFromRow (l - 1) γ.out := fun h' => h (partialUnipotent_mono_index (Nat.sub_le _ _) h')
      simp [h, h']
  · intro x
    refine (tsum_congr fun γ => ?_).trans (P (col l (infiniteInclusion ∘ x) * g))
    by_cases h : IsUnipotentFromRow l γ.out
    · simp only [h, if_true, tm]
      rw [(hξ _ h).2 x g]; ring
    · simp [h]

theorem uni_cl {m : ℕ} (hB : St_base) {y : GL (Fin m) k} (h : y ∈ Subgroup.closure {y : GL (Fin m) k | Uni y}) : Uni y := by
  have M := hB.mat k m
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact (M.z0 1).1.2 (M.qs 0).1
  | mul x y _ _ hx hy => exact (M.z0 _).1.2 ((M.qs 0).2.1 _ _ ((M.z0 _).1.1 hx) ((M.z0 _).1.1 hy))
  | inv x _ hx => exact (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 hx))

theorem last (hB : St_base) (hF : St_fam) {T : Finset (Pl k)} {m : ℕ} {W : G k (m + 1) → ℂ}
    {a : G k m → ℂ} (hW : Fam T 1 W) (ha : IsWhittakerTypeWeight T 1 a) (g : G k (m + 1)) :
    ∑' γ : RationalUnipotentCosets k m, (if IsUnipotentFromRow 0 γ.out then tm W a γ g else 0) = W g * a 1 := by
  have M := hB.mat k m
  have hW' : Fam T 1 fun x => W (x * g) := by
    refine ⟨fun x x' h h' => hW.1 _ _ (by rw [map_mul, map_mul, h]) fun v hv => by rw [map_mul, map_mul, h' v hv], ?_⟩
    intro y x hy hy'
    show W (y * x * g) = _ * W (x * g)
    rw [mul_assoc, hW.2 _ _ hy hy']
  have hN := (hF k T 1).2 m _ a hW' ha
  rw [tsum_eq_single (Quotient.mk _ 1 : RationalUnipotentCosets k m)]
  · have h1 : Uni (Quotient.mk _ 1 : RationalUnipotentCosets k m).out := by
      have := Quotient.mk_out (s := QuotientGroup.rightRel (Subgroup.closure {y : GL (Fin m) k | Uni y})) 1
      have h2 := QuotientGroup.rightRel_apply.1 this
      have h3 := uni_cl hB h2
      rw [one_mul] at h3
      have := (M.z0 _).1.2 ((M.qs 0).2.2 _ ((M.z0 _).1.1 h3))
      rwa [inv_inv] at this
    rw [if_pos ((M.z0 _).1.1 h1)]
    obtain ⟨y, hy⟩ : ∃ y, y = (Quotient.mk _ 1 : RationalUnipotentCosets k m).out := ⟨_, rfl⟩
    rw [← hy] at h1
    have hu : Uni (rat y : G k m) := ((hB.mat (Ad k) m).z0 _).1.2 (((M.map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.2.1 0 ((M.z0 _).1.1 h1))
    have e := hN (rat y) 1 hu
    have e2 : SymmetricFunctions.sup 0 (rat y : G k m) = algebraMap k (Ad k) (SymmetricFunctions.sup 0 y) := ((M.map (Ad k) (algebraMap k (Ad k))).2.2.2 y).2.1 0
    rw [e2, ← map_mul, (hB.psi k).2.2.2.1, one_mul] at e
    simp only [rs, mul_one, map_one, one_mul] at e
    simp only [tm, ← hy]
    exact e
  · intro γ hγ
    rw [if_neg]
    intro h
    apply hγ
    rw [← Quotient.out_eq γ]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.2
    rw [one_mul]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ((M.z0 _).1.2 h))

theorem main : St_base → St_fam → UnfoldingNonnegative → St_ap → WhittakerSumNonvanishing := by
  intro hB hF hU hA k _ _ T m W a hW ha hS h0 g
  have := hB.adl k
  have : Countable (RationalUnipotentCosets k m) := (hU k m).1
  have P : ∀ j, j ≤ m → ∀ g, ∑' γ : RationalUnipotentCosets k m, (if IsUnipotentFromRow (m - j) γ.out then tm W a γ g else 0) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ g
      have := congrFun h0 g
      simp only [uw, sumOverUnipotentCosets, rs, mul_one, Pi.zero_apply] at this
      refine (tsum_congr fun γ => ?_).trans this
      rw [Nat.sub_zero, if_pos ((hB.mat k m).z0 _).2.2.2.2.1]; rfl
    | succ j ih =>
      intro hj g
      have := down hB hA hW hS (m - j) (by omega) (by omega) (ih (by omega)) g
      rwa [show m - j - 1 = m - (j + 1) by omega] at this
  have := P m le_rfl g
  rwa [Nat.sub_self, last hB hF hW ha] at this

end GeneralLinearForms.Proofs₂.PoincareSumNonvanishing
