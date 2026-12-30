import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

theorem cont_one {E : Scal O} {R : ArtinLocalAlgebra E.κ} {G : Type} [CommGroup G] [TopologicalSpace G] :
    IsCont E.Λ ⇑(1 : G →* R) := by
  refine ⟨Submodule.span E.Λ {1}, Submodule.fg_span_singleton _, fun t => Submodule.subset_span (by simp),
    fun n t => Filter.Eventually.of_forall fun t' => by simp⟩

theorem minorRho_L'_single {E : Scal O} {R : ArtinLocalAlgebra E.κ} (φ : B →+* R) {Q : Type} (Fq : Q → R) (k : ℤ) (q : Q) (r : MC.𝕆 B) :
    L' φ Fq k (MonoidAlgebra.single q r) = Fq q * φ (MC.𝕆.coeff k r) := by
  unfold L'
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [coeff_zero', map_zero, mul_zero])]

theorem riemann_const {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] (x : MC.𝕆 B) (U : OpenSubgroup G) (k : ℤ) :
    ∑ᶠ g : G ⧸ U.toSubgroup, (1 : G →* R) g.out * (y.f ∘ meas (algebraMap (MC.𝕆 B) (MC.𝔸 B G) x)) (U, g.out, k) =
      y.f (MC.𝕆.coeff k x) := by
  refine (finsum_eq_L' (p := p) (y.f : B →+* R) _ _ U k).trans ?_
  rw [AlgHom.commutes]
  have e : algebraMap (MC.𝕆 B) (Iwasawa.Level (MC.𝕆 B) U) x = MonoidAlgebra.single 1 x := by
    first
    | rfl
    | simp [MonoidAlgebra.coe_algebraMap]
  rw [e, minorRho_L'_single]
  simp

theorem hasCoeff_const {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt] {G : Type} [CommGroup G]
    [TopologicalSpace G] [IsFiniteZpModule p G] (φ : MC.𝔸 B G →+* R ⊗[E.κ] E.W)
    (hφ : ∀ θ, integ (y.f ∘ meas θ) ⇑(1 : G →* R) = φ θ) (x : MC.𝕆 B) :
    HasCoeff (φ (algebraMap (MC.𝕆 B) (MC.𝔸 B G) x)) fun k => y.f (MC.𝕆.coeff k x) := by
  have hm : IsMeas (y.f ∘ meas (algebraMap (MC.𝕆 B) (MC.𝔸 B G) x)) := (IntegralPushforward.good y).isMeas _
  obtain ⟨v, hv⟩ := exists_isConvergentIntegral hm (cont_one (E := E) (R := R) (G := G))
  have hint := hv.integ_eq
  rw [hφ] at hint
  obtain ⟨c, hvc, M, hM, hconv⟩ := hv
  have hc : c = fun k => y.f (MC.𝕆.coeff k x) := by
    funext k
    have h : ∀ e : ℕ, y.f (MC.𝕆.coeff k x) - c k ∈ maximalIdeal E.Λ ^ e • M := fun e => by
      obtain ⟨U, hU⟩ := (hconv e k).exists
      rwa [riemann_const] at hU
    exact (sub_eq_zero.1 (mem_iInf_smul hM h)).symm
  rw [hint, ← hc]
  exact hvc

theorem minor_rho {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt] {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] (φ : MC.𝔸 B G →+* R ⊗[E.κ] E.W) (hφ : ∀ θ, integ (y.f ∘ meas θ) ⇑(1 : G →* R) = φ θ) :
    ∃ ρ : MC.𝕆 B →+* R ⊗[E.κ] E.W, (∀ x, HasCoeff (ρ x) fun k => y.f (MC.𝕆.coeff k x)) ∧ ∀ (c : B) x, ρ (c • x) = y.f c • ρ x := by
  classical
  refine ⟨φ.comp (algebraMap (MC.𝕆 B) (MC.𝔸 B G)), fun x => hasCoeff_const y φ hφ x, fun c x => ?_⟩
  apply hasCoeff_unique (hasCoeff_const y φ hφ (c • x))
  have h := hasCoeff_smul (y.f c) (hasCoeff_const y φ hφ x)
  convert h using 1
  all_goals first
    | rfl
    | (funext k; simp only [coeff_smul', map_mul, Pi.smul_apply, smul_eq_mul])


end ArtinAllFieldsProofs.KuranishiAtP
