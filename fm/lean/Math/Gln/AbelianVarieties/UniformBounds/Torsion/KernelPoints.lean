import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates
import Gln.AbelianVarieties.UniformBounds.Torsion.FreeModuleCardinality

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.TorsionKernelPoints₂
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative

variable {F α κ : Type} [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {i : F →+* Algebraic} {G H : GroupSchemeOver F} {t : TorsionCoordinateSystem α (Pts i G)} {t' : TorsionCoordinateSystem κ (Pts i H)}

theorem hom_matrix_unique (ht' : Tors t') {f : G ⟶ H} {a b : Matrix κ α ℤ} (ha : Mx t t' f a)
    (hb : Mx t t' f b) : a = b := by
  ext k l
  apply eq_of_cast
  intro n
  have h := (ht' n).1 ((ha n (Pi.single l 1)).symm.trans (hb n (Pi.single l 1)))
  have h2 := congrFun (congrArg Multiplicative.toAdd h) k
  first
  | simpa [mulVec_single_one] using h2
  | simpa using h2
  | (simp [mulVec, dotProduct, Pi.single_apply] at h2; exact h2)

theorem not_finite (ht : Tors t) {f : G ⟶ H} {a : Matrix κ α ℤ} (ha : Mx t t' f a)
    {v : α → ℤ} (hv : v ≠ 0) (hav : a *ᵥ v = 0) : ¬ (kernel i f).Finite := by
  intro hfin
  haveI := hfin.to_subtype
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (Nat.card (kernel i f) + (v j).natAbs + 1)
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hn : (n : ℕ) = p := rfl
  haveI : Fact (Nat.Prime (n : ℕ)) := ⟨hp⟩
  let w : α → ZMod n := fun k => (v k : ZMod n)
  have hw : zc (ZMod n) a *ᵥ w = 0 := by
    funext k
    have h0 := congrArg (Int.cast : ℤ → ZMod n) (congrFun hav k)
    simp only [mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h0
    simp only [zc, mulVec, dotProduct, Matrix.map_apply, w, Pi.zero_apply]
    first | exact h0 | simpa using h0
  let φ : ZMod n → kernel i f := fun c => ⟨t n (Multiplicative.ofAdd (c • w)), by
    show t n (Multiplicative.ofAdd (c • w)) ≫ f.hom.hom = 1
    rw [ha n, Matrix.mulVec_smul, hw, smul_zero, ofAdd_zero, map_one]⟩
  have hφ : Function.Injective φ := by
    intro c c' hcc
    have h1 : Multiplicative.ofAdd (c • w) = Multiplicative.ofAdd (c' • w) :=
      (ht n).1 (congrArg Subtype.val hcc)
    have h2 := congrFun (congrArg Multiplicative.toAdd h1) j
    simp only [toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, w] at h2
    exact mul_right_cancel₀ (cast_ne (v j) n hj (by omega)) h2
  have hc := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_zmod] at hc
  omega

theorem encard_le (ht : Tors t) {f : G ⟶ H} {δ : ℕ} (hδ : 0 < δ)
    (hk : ∀ P ∈ kernel i f, P ^ δ = 1) :
    (kernel i f).encard ≤ ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
  let n : ℕ+ := ⟨δ, hδ⟩
  have hsub : kernel i f ⊆ Set.range (t n) := fun P hP =>
    MonoidHom.mem_range.mp (((ht n).2 P).2 (hk P hP))
  calc (kernel i f).encard ≤ (Set.range (t n)).encard := by
        first | exact Set.encard_le_encard hsub | exact Set.encard_mono hsub
    _ ≤ (Set.univ : Set (Multiplicative (α → ZMod n))).encard := by
        rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
        rw [Set.encard_univ]
        exact card_mult α n

end AbelianUniformBounds.P.TorsionKernelPoints₂

open AbelianUniformBounds.P.TorsionKernelPoints₂ in
theorem AbelianUniformBounds.P.torsionPointsInKernel_holds₂ : AbelianUniformBounds.TorsionPointsInKernel := by
  intro F α κ _ _ _ _ _ i G H t t' U X Y ht ht' hD hXY hU hfin
  obtain ⟨f, hf⟩ := hfin
  obtain ⟨a, haU, hma, -⟩ := hD.mat f
  have hinj : ∃ a ∈ U, ∃ δ, AbelianUniformBounds.Inj a δ := by
    rcases inj_or_null a with h | ⟨v, hv, hav⟩
    · exact ⟨a, haU, h⟩
    · exact absurd hf (not_finite ht hma hv hav)
  obtain ⟨b, hbU, δ, hδX, hδ⟩ := hU hinj
  obtain ⟨f', hf'⟩ := hD.mor b hbU
  obtain ⟨b', -, hmb', hk⟩ := hD.mat f'
  have hbb : b' = b := hom_matrix_unique ht' hmb' hf'
  subst hbb
  refine ⟨f', (encard_le ht hδ.1 (hk δ hδ)).trans ?_⟩
  exact_mod_cast (Nat.pow_le_pow_left hδX _).trans hXY
