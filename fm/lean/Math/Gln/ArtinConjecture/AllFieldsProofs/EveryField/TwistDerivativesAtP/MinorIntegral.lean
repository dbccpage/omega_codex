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

theorem maxIdeal_le_jac_integ (Λ : Type) [CommRing Λ] [IsLocalRing Λ] : maximalIdeal Λ ≤ Ring.jacobson Λ := by
  rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge

theorem riemann_fun {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] (θ : MC.𝔸 B G) (h : G → B) (U : OpenSubgroup G) (k : ℤ) :
    ∑ᶠ g : G ⧸ U.toSubgroup, (y.f ∘ h) g.out * (y.f ∘ meas θ) (U, g.out, k) = y.f (MC.𝕆.coeff k (rs h θ U)) := by
  haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have e1 : MC.𝕆.coeff k (rs h θ U) =
      ∑ q : G ⧸ U.toSubgroup, h q.out * MC.𝕆.coeff k ((Iwasawa.proj U θ).coeff q) := by
    rw [rs, Finsupp.sum, coeff_sum']
    simp only [coeff_smul']
    exact Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by
      rw [Finsupp.notMem_support_iff.1 hq, coeff_zero', mul_zero]
  rw [finsum_eq_sum_of_fintype, e1, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Function.comp_apply, meas, MC.co, QuotientGroup.out_eq', map_mul]

theorem minor_integ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (θ : MC.𝔸 B G) (h : G → B)
    (hh : ∀ (e : ℕ) (t : G), ∀ᶠ t' in nhds t, h t' - h t ∈ maximalIdeal B ^ e) :
    ∃ J : MC.𝕆 B, ∀ {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : Tay E B R) [IsLocalHom y.pt],
      HasCoeff (integ (y.f ∘ meas θ) (y.f ∘ h)) fun k => y.f (MC.𝕆.coeff k J) := by
  classical
  obtain ⟨w, hw⟩ := exists_riemannSum_limit (p := p) θ h hh
  refine ⟨w, fun {E R} y _ => ?_⟩
  obtain ⟨M, hM, hmem, hc⟩ := IntegralPushforward.good y
  have hm : IsMeas (y.f ∘ meas θ) := (IntegralPushforward.good y).isMeas θ
  have hcont : IsCont E.Λ (y.f ∘ h) := by
    refine ⟨M, hM, fun t => hmem _, fun n t => ?_⟩
    obtain ⟨N, hN⟩ := hc n
    filter_upwards [hh N t] with t' ht'
    have := hN _ ht'
    rw [map_sub] at this
    exact Submodule.smul_mono (Ideal.pow_right_mono (maxIdeal_le_jac_integ E.Λ) n) le_rfl this
  obtain ⟨v, hv⟩ := exists_isConvergentIntegral hm hcont
  have hint := hv.integ_eq
  obtain ⟨c, hvc, M', hM', hconv⟩ := hv
  have hc' : c = fun k => y.f (MC.𝕆.coeff k w) := by
    funext k
    have hk : ∀ e : ℕ, c k - y.f (MC.𝕆.coeff k w) ∈ maximalIdeal E.Λ ^ e • (M ⊔ M') := fun e => by
      obtain ⟨N, hN⟩ := hc e
      obtain ⟨U₁, hU₁⟩ := hw N
      have ev : ∀ᶠ U : OpenSubgroup G in Filter.atBot, U ≤ U₁ := Filter.eventually_le_atBot U₁
      obtain ⟨U, hU, hUc⟩ := (ev.and (hconv e k)).exists
      rw [riemann_fun] at hUc
      have h1 : y.f (MC.𝕆.coeff k (rs h θ U)) - y.f (MC.𝕆.coeff k w) ∈ maximalIdeal E.Λ ^ e • M := by
        rw [← map_sub, ← coeff_sub']
        exact hN _ (MC.𝕆.mem_map_iff.1 (hU₁ U hU) k)
      have := Submodule.sub_mem _ (smul_sup_left' (M' := M') h1) (smul_sup_right' (M := M) hUc)
      rwa [sub_sub_sub_cancel_left] at this
    exact sub_eq_zero.1 (mem_iInf_smul (hM.sup hM') hk)
  rw [hint, ← hc']
  exact hvc


end ArtinAllFieldsProofs.KuranishiAtP
