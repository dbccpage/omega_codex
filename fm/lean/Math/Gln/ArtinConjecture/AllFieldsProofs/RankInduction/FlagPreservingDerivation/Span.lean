import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FlaggedDualDerivations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal

theorem span_tri {U : Type} [CommRing U] {𝔭 : Ideal U} [𝔭.IsPrime] {n : ℕ} {up : Bool} (t : Fin n → U) (ht : ∀ j, t j ∉ 𝔭)
    {G : Type} [Group G] (c : G → Gal.Mat n U) (ρ : G →* Gal.Mat n (FractionRing (U ⧸ 𝔭)))
    (hρ : ∀ g, ρ g = (toMat (Ideal.Quotient.mk 𝔭 ∘ t) ((c g).map (Ideal.Quotient.mk 𝔭))).map (algebraMap _ _))
    (hout : ∀ g i k, Out up i k → c g i k ∈ 𝔭) (hs : SpansAt c (Gal.tri n U up) 𝔭) :
    Submodule.span (FractionRing (U ⧸ 𝔭)) (Set.range ρ) = Gal.tri n _ up := by
  classical
  set q : U →+* U ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
  set ι : U ⧸ 𝔭 →+* FractionRing (U ⧸ 𝔭) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hq : ∀ r, q r = 0 ↔ r ∈ 𝔭 := fun r => Ideal.Quotient.eq_zero_iff_mem
  have hwt : ∀ i k, ι (wt (q ∘ t) i k) ≠ 0 := fun i k => by
    rw [Ne, map_eq_zero_iff ι hι]
    simp only [wt]
    refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
    split_ifs
    · exact fun h => ht j ((hq _).1 h)
    · exact one_ne_zero
  let Φ : Gal.Mat n U → Gal.Mat n (FractionRing (U ⧸ 𝔭)) := fun Y => (toMat (q ∘ t) (Y.map q)).map ι
  have Φadd : ∀ Y Z, Φ (Y + Z) = Φ Y + Φ Z := fun Y Z => by
    ext i k; simp [Φ, toMat_apply, mul_add]
  have Φsmul : ∀ (r : U) Y, Φ (r • Y) = ι (q r) • Φ Y := fun r Y => by
    ext i k; simp [Φ, toMat_apply]; ring
  have Φ0 : ∀ Y : Gal.Mat n U, (∀ i k, Y i k ∈ 𝔭) → Φ Y = 0 := fun Y hY => by
    ext i k; simp [Φ, toMat_apply, (hq _).2 (hY i k)]
  have key : ∀ Y ∈ Submodule.span U (Set.range c) ⊔ 𝔭 • (⊤ : Submodule U (Gal.Mat n U)),
      Φ Y ∈ Submodule.span (FractionRing (U ⧸ 𝔭)) (Set.range ρ) := by
    intro Y hY
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hY
    have hb' : ∀ i k, b i k ∈ 𝔭 := by
      refine Submodule.smul_induction_on hb (fun r hr m _ i k => ?_) (fun x y hx hy i k => ?_)
      · simpa using Ideal.mul_mem_right (m i k) _ hr
      · simpa using add_mem (hx i k) (hy i k)
    rw [Φadd, Φ0 b hb', add_zero]
    clear hY hb hb'
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      have : Φ (c g) = ρ g := (hρ g).symm
      rw [this]; exact Submodule.subset_span ⟨g, rfl⟩
    | zero =>
      have : Φ 0 = 0 := Φ0 0 fun _ _ => zero_mem _
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Φadd]; exact add_mem hx hy
    | smul r x _ hx => rw [Φsmul]; exact Submodule.smul_mem _ _ hx
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩ i k hik
    rw [hρ]
    simp [toMat_apply, (hq _).2 (hout g i k hik)]
  · intro Y hY
    obtain ⟨u, hu, hsp⟩ := hs
    have hE : ∀ i k, ¬ Out up i k → Matrix.single i k (1 : FractionRing (U ⧸ 𝔭)) ∈ Submodule.span (FractionRing (U ⧸ 𝔭)) (Set.range ρ) := by
      intro i k hik
      have hmem : Matrix.single i k (1 : U) ∈ Gal.tri n U up := fun a b hab => by
        simp only [Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; exact absurd hab hik
        · rfl
      have h1 := key _ (hsp _ hmem)
      rw [Φsmul] at h1
      have hΦE : Φ (Matrix.single i k 1) = ι (wt (q ∘ t) i k) • Matrix.single i k 1 := by
        ext a b
        simp only [Φ, Matrix.map_apply, toMat_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; simp
        · simp
      rw [hΦE, smul_smul] at h1
      have hne : ι (q u) * ι (wt (q ∘ t) i k) ≠ 0 :=
        mul_ne_zero (by rw [Ne, map_eq_zero_iff ι hι]; exact fun h => hu ((hq _).1 h)) (hwt i k)
      have := Submodule.smul_mem _ (ι (q u) * ι (wt (q ∘ t) i k))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    rw [Matrix.matrix_eq_sum_single Y]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ => ?_
    by_cases hik : Out up i k
    · rw [hY i k hik, Matrix.single_zero]; exact Submodule.zero_mem _
    · have : Matrix.single i k (Y i k) = Y i k • Matrix.single i k (1 : FractionRing (U ⧸ 𝔭)) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (hE i k hik)

end ArtinAllFieldsProofs.FlaggedDualDerivations
