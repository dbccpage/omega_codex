import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.CupProductOnCone
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.CupFundamentalIntegral
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem eqv_of {dual : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (h : X.Closed0 dual η) : X.Eqv dual η :=
  ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic⟩

theorem eqv_of' {dual : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (h : X.Closed dual η) : X.Eqv dual η :=
  ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic⟩

theorem detProduct_act (g : GL (Fin N) K) (x : X.H) :
    X.detProduct₂ (X.act g x) = ((|Algebra.norm ℚ g.val.det| : ℚ) : ℝ) * X.detProduct₂ x := by
  rw [Setup.detProduct₂, Setup.detProduct₂, ← z6quo.prod_Phi X g.val.det, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have e : (g.val.map σ.1).det = σ.1 g.val.det := (RingHom.map_det σ.1 g.val).symm
  rw [z6quo.hermitianMatrix_act₄, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, e, mul_right_comm,
    Complex.star_def, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

def fN (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (z : X.Z) : ℂ :=
  if z.1 ∈ X.cone then z6quo.G X β η z * (X.detProduct₂ z.1 : ℂ) ^ N else 0

theorem fN_cont {β : X.ValuedDifferentialForm X.q'} {η : X.ValuedDifferentialForm X.q} (hb : X.Eqv true β) (he : X.Eqv false η) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ContinuousOn (fun y => fN X β η (y, q)) X.cone := by
  have h : ContinuousOn (fun y => z6quo.G X β η (y, q) * (X.detProduct₂ y : ℂ) ^ N) X.cone :=
    (z6quo.G_cont X hb he q).mul ((Complex.continuous_ofReal.comp (z6quo.continuous_dete₂ X)).pow N).continuousOn
  exact h.congr fun y hy => if_pos hy

theorem fN_inv {β : X.ValuedDifferentialForm X.q'} {η : X.ValuedDifferentialForm X.q} (hb : X.Eqv true β) (he : X.Eqv false η) (g : GL (Fin N) K) (z : X.Z) :
    fN X β η (X.vertexAction₂ g z) = fN X β η z := by
  by_cases hz : z.1 ∈ X.cone
  · have h' : (X.vertexAction₂ g z).1 ∈ X.cone := z6quo.act_cone X g hz
    rw [fN, fN, if_pos h', if_pos hz, ← z6quo.G_T X hb he g hz]
    show z6quo.G X β η (X.vertexAction₂ g z) * (X.detProduct₂ (X.act g z.1) : ℂ) ^ N =
      (z6quo.cc g : ℂ) * z6quo.G X β η (X.vertexAction₂ g z) * _
    rw [detProduct_act, z6quo.cc]
    push_cast
    ring
  · have h' : (X.vertexAction₂ g z).1 ∉ X.cone := fun h => hz ((z6quo.act_cone_iff X g).1 h)
    rw [fN, fN, if_neg h', if_neg hz]

theorem fN_short {β : X.ValuedDifferentialForm X.q'} {η : X.ValuedDifferentialForm X.q} {c : ℝ}
    (hv : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) (z : X.Z) (hz : X.Short c z) :
    fN X β η z = 0 := by
  by_cases h : z.1 ∈ X.cone
  · have e : η z.1 z.2.out = 0 := hv z.1 h z.2.out (by rw [QuotientGroup.out_eq']; exact hz)
    rw [fN, if_pos h, z6quo.G, Setup.top, e]
    simp
  · exact if_neg h

theorem fN_div (β : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (z : X.Z) (hz : z.1 ∈ X.cone) :
    fN X β η z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) = z6quo.G X β η z := by
  rw [fN, if_pos hz, Complex.cpow_neg, Complex.cpow_natCast, mul_assoc, mul_inv_cancel₀, mul_one]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.2 (z6quo.coneDeterminant_pos_of_mem X hz).ne')

include X in
theorem card_pos : 0 < Fintype.card X.ι := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  have : Nonempty X.Φ := by
    by_cases h : σ ∈ X.Φ
    · exact ⟨⟨σ, h⟩⟩
    · exact ⟨⟨_, not_not.1 (mt (X.typ σ).2 h)⟩⟩
  exact Fintype.card_pos

theorem openSimplexCone_sub {d : ℕ} (hd : 0 < d) (σ : Fin d → X.Z) (hσ : ∀ i, (σ i).1 ∈ X.cone) : X.openSimplexCone σ ⊆ X.cone := by
  rintro y ⟨t, ht, rfl⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine Finset.sum_induction_nonempty _ (fun v => v ∈ X.cone) (fun a b ha hb σ => ?_) Finset.univ_nonempty
    fun i _ => z6quo.smul_cone X (ht i) (hσ i)
  rw [Pi.add_apply, z6quo.hermitianMatrix_add₆]
  exact (ha σ).add (hb σ)

end ArtinGaloisProofs.CupFundamentalIntegral

open ArtinGaloisProofs in
theorem ArtinGalois.CupProductOnCone.cupFund_holds : ArtinGalois.CupProductOnCone.CupFund := by
  unfold ArtinGalois.CupProductOnCone.CupFund
  intro K _ _ N X o D η c ch hD hη hS hv hF β hβ
  have hb := CupFundamentalIntegral.eqv_of X hβ
  have he := CupFundamentalIntegral.eqv_of' X hη
  have h := hF.2.2 D hD (CupFundamentalIntegral.fN X β η) (CupFundamentalIntegral.fN_cont X hb he) (CupFundamentalIntegral.fN_inv X hb he)
    (CupFundamentalIntegral.fN_short X hv)
  have r : ∫ z in X.slab D, CupFundamentalIntegral.fN X β η z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ = X.pair D β η := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun z hz => hz.1)
      (ae_restrict_mem (μ := X.μ) hD.1)] with z hz
    exact CupFundamentalIntegral.fN_div X β η z (hD.2.1 z hz)
  rw [← r, ← h]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  congr 1
  refine integral_congr_ae ?_
  have sub : X.openSimplexCone σ ∩ ArtinGalois.CupProductOnCone.determinantSlab X (X.tag σ).out ⊆ X.cone := fun y hy =>
    CupFundamentalIntegral.openSimplexCone_sub X (CupFundamentalIntegral.card_pos X) σ (hF.1 σ hσ).1 hy.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (ae_restrict_mem (μ := volume) (z6quo.cone_meas X))] with y hy
  exact CupFundamentalIntegral.fN_div X β η (y, X.tag σ) hy
