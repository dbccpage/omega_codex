import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.HeckePrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx
variable {X : Ctx W A}
open ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA

section
variable [(X.PlainLocus n b S).IsPrime]
  (huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
    (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S))
  (θ : X.polys n S →+* FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S)) (hθ : ∀ T, θ T = (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) T.1)
include huniq hθ

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.unit_eq {G : X.Poly n S} {u v : PlainUniversalRingEmpty (OO W) D n}
    (h : ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev G - γ.x v ∈ maximalIdeal γ.R) (γ : X.Gen n b 1 S) :
    algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) u) * CompressionThetaInFunctionField X n b S θ G =
      algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) v) := by
  have e := (residue_eq_zero_iff _).2 (h γ)
  rw [map_sub, map_mul, res_ev huniq θ hθ, ← psi_mk, ← psi_mk, ← map_mul, ← map_sub] at e
  exact sub_eq_zero.1 ((psi γ).injective (e.trans (map_zero _).symm))

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.mk_ne {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (hle : X.PlainLocus n b S ≤ overK 𝔭) {v : PlainUniversalRingEmpty (OO W) D n}
    (hv : v ∉ overK 𝔭) : algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) v) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => hv (hle h)

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.thin_mul_thin {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (hle : X.PlainLocus n b S ≤ overK 𝔭)
    (γ₁ : X.Gen n b 1 S) {g F : X.Poly n S}
    (hu : ∃ u ∉ overK 𝔭, ∃ v ∉ overK 𝔭, ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev g - γ.x v ∈ maximalIdeal γ.R)
    (thin : ∀ (γ : X.Gen n b m S) (F F'), γ.ev (F * g * F') * γ.ev g = γ.ev (F * g) * γ.ev (g * F')) :
    ∀ (γ : X.Gen n b m S) (G G'), γ.ev (G * (F * g * F) * G') * γ.ev (F * g * F) = γ.ev (G * (F * g * F)) * γ.ev ((F * g * F) * G') := by
  obtain ⟨u, -, v, hv, h⟩ := hu
  have ne : CompressionThetaInFunctionField X n b S θ g ≠ 0 := by
    intro h0
    have e := unit_eq huniq θ hθ h γ₁
    rw [h0, mul_zero] at e
    exact mk_ne huniq θ hθ hle hv e.symm
  intro γ G G'
  have hunit : IsUnit (γ.ev g) := by
    by_contra hn
    apply ne
    apply (psi γ).injective
    rw [map_zero, ← res_ev huniq θ hθ, residue_eq_zero_iff]
    exact hn
  have t1 := thin γ (G * F) (F * G')
  have t2 := thin γ F F
  have t3 := thin γ (G * F) F
  have t4 := thin γ F (F * G')
  simp only [mul_assoc] at t1 t2 t3 t4 ⊢
  apply (hunit.mul hunit).mul_left_cancel
  linear_combination (γ.ev (F * (g * F)) * γ.ev g) * t1 + (γ.ev (G * (F * g)) * γ.ev (g * (F * G'))) * t2
    - (γ.ev (F * (g * (F * G'))) * γ.ev g) * t3 - (γ.ev (G * (F * g)) * γ.ev (g * F)) * t4

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.thin_mul_unit {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (hp : 𝔭.IsPrime) {g F : X.Poly n S}
    (hg : ∃ u ∉ overK 𝔭, ∃ v ∉ overK 𝔭, ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev g - γ.x v ∈ maximalIdeal γ.R)
    (hF : ∃ u ∉ overK 𝔭, ∃ v ∉ overK 𝔭, ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev F - γ.x v ∈ maximalIdeal γ.R) :
    ∃ u ∉ overK 𝔭, ∃ v ∉ overK 𝔭, ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev (F * g * F) - γ.x v ∈ maximalIdeal γ.R := by
  obtain ⟨u, hu, v, hv, h⟩ := hg
  obtain ⟨u', hu', v', hv', h'⟩ := hF
  have hq : (overK 𝔭).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨u' * u' * u, fun m => ?_, v' * v' * v, fun m => ?_, fun γ => ?_⟩
  · rcases hq.mem_or_mem m with m | m
    · rcases hq.mem_or_mem m with m | m <;> exact hu' m
    · exact hu m
  · rcases hq.mem_or_mem m with m | m
    · rcases hq.mem_or_mem m with m | m <;> exact hv' m
    · exact hv m
  rw [← residue_eq_zero_iff, map_sub, map_mul, res_ev huniq θ hθ, ← psi_mk, ← psi_mk, ← map_mul, ← map_sub]
  have e := unit_eq huniq θ hθ h γ
  have e' := unit_eq huniq θ hθ h' γ
  simp only [map_mul] at e e' ⊢
  rw [← map_zero (psi γ)]
  congr 1
  linear_combination (algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) u') * CompressionThetaInFunctionField X n b S θ F *
      (algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) u') * CompressionThetaInFunctionField X n b S θ F)) * e
    + (algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) v) *
      (algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) u') * CompressionThetaInFunctionField X n b S θ F
        + algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) v'))) * e'
end

end Ctx
end ArtinAllFields.EF.Rat
