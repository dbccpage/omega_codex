import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section

section Val
variable {K K' : Type} [Field K] [Field K']

theorem valuation_le_iff_valuation_map_le (φ : K →+* K') (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : ∀ z, z ∈ O ↔ φ z ∈ O') (x y : K) :
    O.valuation x ≤ O.valuation y ↔ O'.valuation (φ x) ≤ O'.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, (h a).1 a.2⟩, by rw [← ha, map_mul]⟩
  · rintro ⟨a, ha⟩
    by_cases hy : y = 0
    · subst hy
      rw [map_zero, mul_zero, eq_comm, map_eq_zero] at ha
      exact ⟨0, by rw [ha, mul_zero]⟩
    · have hm : x / y ∈ O := by
        rw [h, map_div₀, ← ha, mul_div_assoc, div_self ((map_ne_zero φ).2 hy), mul_one]
        exact a.2
      exact ⟨⟨x / y, hm⟩, div_mul_cancel₀ x hy⟩

theorem valuation_lt_one_iff_valuation_map_lt_one (φ : K →+* K') (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : ∀ z, z ∈ O ↔ φ z ∈ O') (x : K) :
    O.valuation x < 1 ↔ O'.valuation (φ x) < 1 := by
  have := valuation_le_iff_valuation_map_le φ O O' h 1 x
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem valuation_eq_iff_valuation_map_eq (φ : K →+* K') (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : ∀ z, z ∈ O ↔ φ z ∈ O') (x y : K) :
    O.valuation x = O.valuation y ↔ O'.valuation (φ x) = O'.valuation (φ y) := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_iff_valuation_map_le φ O O' h, valuation_le_iff_valuation_map_le φ O O' h]

end Val

section Grp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mem_cyc_map_iff_symm_mem_cyc (φ : F ≃* F) (hφ : Continuous φ) (hψ : Continuous φ.symm) (x g : F) :
    g ∈ Cyc (φ x) ↔ φ.symm g ∈ Cyc x := by
  have key : ∀ (ψ : F ≃* F), Continuous ψ → ∀ y h, h ∈ Cyc y → ψ h ∈ Cyc (ψ y) := by
    intro ψ hc y h hh
    have h1 : ψ h ∈ ψ '' closure ((Subgroup.zpowers y : Subgroup F) : Set F) :=
      ⟨h, by rw [← Subgroup.topologicalClosure_coe]; exact hh, rfl⟩
    have h2 := image_closure_subset_closure_image (f := ψ) hc h1
    rw [show ψ '' ((Subgroup.zpowers y : Subgroup F) : Set F) = (Subgroup.zpowers (ψ y) : Set F) from ?_] at h2
    · show ψ h ∈ ((Subgroup.zpowers (ψ y)).topologicalClosure : Set F)
      rw [Subgroup.topologicalClosure_coe]; exact h2
    · ext z; simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by rw [map_zpow]⟩
      · rintro ⟨k, rfl⟩; exact ⟨y ^ k, ⟨k, rfl⟩, by rw [map_zpow]⟩
  constructor
  · intro hg
    have := key φ.symm hψ _ _ hg
    rwa [MulEquiv.symm_apply_apply] at this
  · intro hg
    have := key φ hφ _ _ hg
    rwa [MulEquiv.apply_symm_apply] at this

def conjugationMulEquiv (d : F) : F ≃* F := MulAut.conj d

theorem conjugationMulEquiv_cont (d : F) : Continuous (conjugationMulEquiv d) := by
  show Continuous fun y => d * y * d⁻¹
  fun_prop

theorem conjugationMulEquiv_symm_cont (d : F) : Continuous (conjugationMulEquiv d).symm := by
  show Continuous fun y => d⁻¹ * y * d
  fun_prop

theorem mem_cyc_conj_iff₃ (d x g : F) : g ∈ Cyc (d * x * d⁻¹) ↔ d⁻¹ * g * d ∈ Cyc x := by
  have := mem_cyc_map_iff_symm_mem_cyc (conjugationMulEquiv d) (conjugationMulEquiv_cont d) (conjugationMulEquiv_symm_cont d) x g
  simpa [conjugationMulEquiv, MulAut.conj_apply, MulAut.conj_symm_apply] using this

theorem cyc_le_cyc_of_mem₃ {x y : F} (h : x ∈ Cyc y) : Cyc x ≤ Cyc y := by
  apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_topologicalClosure _)
  rw [Subgroup.zpowers_le]; exact h

theorem self_mem_cyc₅ (x : F) : x ∈ Cyc x :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

end Grp

section Lin
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_additive_apply_eq_mul_apply_one {G : Type} [Ring G] [TopologicalSpace G] [T2Space G] [IsTopologicalRing G]
    (ι : ℤ_[p] →+* G) (hι : Continuous ι) (f : ℤ_[p] → G) (hf : Continuous f)
    (hadd : ∀ a b, f (a + b) = f a + f b) (u : ℤ_[p]) : f u = ι u * f 1 := by
  have h0 : f 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := f 0) (by rw [← h, add_zero])
  have hn : ∀ n : ℕ, f n = ι n * f 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, hadd, ih, map_add, map_one, add_mul, one_mul]
  have h := PadicInt.denseRange_natCast.equalizer hf (hι.mul continuous_const) (funext fun n => hn n)
  exact congrFun h u

theorem continuous_zc_lineCoordinate : Continuous (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm (GaussFieldAbelConverse.zc p) GaussFieldAbelConverse.GaloisRestriction.norm_zc₂).continuous

end Lin
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
