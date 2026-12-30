import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.MonicFactor
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.PrimitiveElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.RootDivisibility
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Generation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial HE

theorem modelConstantExtension_proof : ModelConstantExtension := by
  classical
  intro p hp K' _ K2 k _ _ hk hchar hK2 hfd y hy hsep
  have : Finite k := hk
  have hfinL := finiteDimensional_adjoin_of_isSeparable₂ hK2 y hsep
  obtain ⟨th, Fb, hmon, hFb0, htop2, N, hN, w, hw, hwβ⟩ := exists_mul_eval_derivative_eq_aeval y hy hsep hfinL
  refine ⟨N, hN, th, ?_⟩
  intro r n hr hrn hn k3 _ _ hk3 hK3 Fs h0Fs hroots
  have : Finite k3 := hk3
  set ι := IntermediateField.inclusion (le_constantExtension K2 p n) with hι
  have hιinj : Function.Injective ι := ι.toRingHom.injective
  obtain ⟨φ, hφ0⟩ := exists_ringHom_constants_lift (k := k) (k3 := k3) hK3 (ι.toRingHom.comp (algebraMap k K2))
  have hφ : ∀ c, algebraMap k3 (constantExtensionInClosure K2 p n) (φ c) = ι (algebraMap k K2 c) := hφ0
  have hφ' : (algebraMap k3 (constantExtensionInClosure K2 p n)).comp φ = ι.toRingHom.comp (algebraMap k K2) :=
    RingHom.ext hφ0
  have hcomm : ∀ q : Polynomial k, Polynomial.aeval (ι y) (q.map φ) = ι (Polynomial.aeval y q) := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ', Polynomial.aeval_def]
    exact (Polynomial.hom_eval₂ q (algebraMap k K2) ι.toRingHom y).symm
  have hP : ∀ (P : Polynomial (Polynomial k)) (z : K2),
      ((P.map (Polynomial.mapRingHom φ)).map (Polynomial.aeval (ι y)).toRingHom).eval (ι z) =
        ι ((P.map (Polynomial.aeval y).toRingHom).eval z) := by
    intro P z
    rw [Polynomial.map_map]
    have h1 : (Polynomial.aeval (ι y)).toRingHom.comp (Polynomial.mapRingHom φ) =
        ι.toRingHom.comp (Polynomial.aeval y).toRingHom := RingHom.ext (fun q => hcomm q)
    rw [h1, Polynomial.eval_map, Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ P _ ι.toRingHom z).symm
  have hy3 : Transcendental k3 (ι y) := by
    obtain ⟨h0, hm⟩ := ne_zero_and_pow_ne_one_of_transcendental y hy
    refine transcendental_of_pow_ne_one (ι y) (fun h => h0 (hιinj (h.trans (map_zero ι).symm))) ?_
    intro m hm1 h
    exact hm m hm1 (hιinj (by rw [map_pow, h, map_one]))
  have htop3 := adjoin_pair_constantExtension_eq_top K2 p n hp hn k k3 hK3 y th htop2 (fun c => ⟨φ c, hφ c⟩)
  have hmon' : (Fb.map (Polynomial.mapRingHom φ)).Monic := hmon.map _
  have hev' : ((Fb.map (Polynomial.mapRingHom φ)).map (Polynomial.aeval (ι y)).toRingHom).eval (ι th)
      = 0 := by rw [hP, hFb0, map_zero]
  obtain ⟨Fb3, G, hmon3, hdeg3, hev3, hfac⟩ :=
    exists_factor_natDegree_eq_finrank (ι y) (ι th) hy3 htop3 _ hmon' hev'
  refine ⟨hy3, h0Fs, htop3, Fb3, hmon3, hdeg3, hev3, ?_⟩
  let ev : Polynomial (Polynomial k3) →+* constantExtensionInClosure K2 p n :=
    (Polynomial.evalRingHom (ι th)).comp (Polynomial.mapRingHom (Polynomial.aeval (ι y)).toRingHom)
  have hevd : ∀ P, ev P = (P.map (Polynomial.aeval (ι y)).toRingHom).eval (ι th) := fun P => rfl
  have hF3 : ev Fb3 = 0 := hev3
  have hder : ((Fb.map (Polynomial.mapRingHom φ)).derivative.map
      (Polynomial.aeval (ι y)).toRingHom).eval (ι th) = ev Fb3.derivative * ev G := by
    rw [← hevd, hfac, Polynomial.derivative_mul, map_add, map_mul, map_mul, hF3, zero_mul, add_zero]
  have hβ3 : ι w * ((Fb.map (Polynomial.mapRingHom φ)).derivative.map
      (Polynomial.aeval (ι y)).toRingHom).eval (ι th) = Polynomial.aeval (ι y) (N.map φ) := by
    rw [Polynomial.derivative_map, hP, ← map_mul, hwβ, hcomm]
  have hN3 : N.map φ ≠ 0 := Polynomial.map_ne_zero hN
  let ρ : k3 →+* Cl K' := (constantExtensionInClosure K2 p n).val.toRingHom.comp (algebraMap k3 (constantExtensionInClosure K2 p n))
  have hρφ : ρ.comp φ = constantsEmbedding₂ K2 k := by
    ext c
    change (((algebraMap k3 (constantExtensionInClosure K2 p n) (φ c)) : constantExtensionInClosure K2 p n) : Cl K') = _
    rw [hφ c]; rfl
  obtain ⟨R, hR⟩ := dvd_X_mul_prod_pow_natDegree ρ (N.map φ) hN3 Fs (fun a ha h => by
    rw [Polynomial.map_map, hρφ, Polynomial.eval_map] at h
    obtain ⟨b, hb, hba⟩ := hroots a ha h
    exact ⟨b, hb, hba⟩)
  set E := LinearFactorProduct₃ (ι y) Fs with hEdef
  have hE : Polynomial.aeval (ι y) (X * ∏ b ∈ Fs, (X - C b)) = E := by
    simp [hEdef, LinearFactorProduct₃, map_prod]
  have hyp141 : (X * ∏ b ∈ Fs, (X - C b) : Polynomial k3) ≠ 0 :=
    mul_ne_zero X_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ => X_sub_C_ne_zero b)
  have hE0 : E ≠ 0 := fun h => hy3 ⟨_, hyp141, hE.trans h⟩
  have hNR : E ^ (N.map φ).natDegree = Polynomial.aeval (ι y) (N.map φ) * Polynomial.aeval (ι y) R := by
    rw [← hE, ← map_pow, hR, map_mul]
  set S3 := Algebra.adjoin k3 ({ι y, E⁻¹, ι th} : Set (constantExtensionInClosure K2 p n)) with hS3
  have hyS : ι y ∈ S3 := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hES : E⁻¹ ∈ S3 := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hthS : ι th ∈ S3 :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hιS : ∀ x ∈ Algebra.adjoin k ({y, th} : Set K2), ι x ∈ S3 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | rfl
      · exact hyS
      · exact hthS
    | algebraMap c => rw [← hφ c]; exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  have hGS : ev G ∈ S3 := eval_map_aeval_mem_subalgebra (ι y) (ι th) S3 hyS hthS G
  have hRS : Polynomial.aeval (ι y) R ∈ S3 :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hyS) (Polynomial.aeval_mem_adjoin_singleton k3 (ι y))
  refine ⟨ι w * ev G * Polynomial.aeval (ι y) R * E⁻¹ ^ (N.map φ).natDegree,
    mul_mem (mul_mem (mul_mem (hιS w hw) hGS) hRS) (pow_mem hES _), ?_⟩
  have key : ι w * (ev Fb3.derivative * ev G) = Polynomial.aeval (ι y) (N.map φ) := hder ▸ hβ3
  have h2 : ι w * ev G * Polynomial.aeval (ι y) R * E⁻¹ ^ (N.map φ).natDegree * ev Fb3.derivative =
      (ι w * (ev Fb3.derivative * ev G)) * Polynomial.aeval (ι y) R * E⁻¹ ^ (N.map φ).natDegree := by
    ring
  change ι w * ev G * Polynomial.aeval (ι y) R * E⁻¹ ^ (N.map φ).natDegree * ev Fb3.derivative = 1
  rw [h2, key, ← hNR, ← mul_pow, mul_inv_cancel₀ hE0, one_pow]

end KummerReductionSourceData
end G
end PadicSections
