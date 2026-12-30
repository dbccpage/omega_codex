import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.TopPairingScaling
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeAction
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

theorem hermitianCoords_smul₄ {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : un ((r : ℂ) • M) = r • un M := by
  funext a b
  simp only [un, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def sc (r : ℝ) (z : X.Z) : X.Z := (r • z.1, z.2)

theorem act_smul (g : GL (Fin N) K) (r : ℝ) (x : X.H) : X.act g (r • x) = r • X.act g x := by
  funext σ
  simp only [Setup.act, Pi.smul_apply, hermitianMatrix_smul₄, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_smul₄]

theorem cone_smul {r : ℝ} (hr : 0 < r) {x : X.H} (hx : x ∈ X.cone) : r • x ∈ X.cone := fun σ => by
  rw [Pi.smul_apply, hermitianMatrix_smul₄]
  exact (hx σ).smul (Complex.zero_lt_real.mpr hr)

theorem cone_smul_iff {r : ℝ} (hr : 0 < r) {x : X.H} : r • x ∈ X.cone ↔ x ∈ X.cone := by
  refine ⟨fun h => ?_, cone_smul X hr⟩
  have e : x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [e]
  exact cone_smul X (inv_pos.2 hr) h

theorem coneDet_smul (r : ℝ) (x : X.H) : X.detProduct₂ (r • x) = r ^ (N * Fintype.card X.Φ) * X.detProduct₂ x := by
  unfold Setup.detProduct₂
  simp only [Pi.smul_apply, hermitianMatrix_smul₄, Matrix.det_smul, Fintype.card_fin]
  rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem coneDet_pos {x : X.H} (hx : x ∈ X.cone) : 0 < X.detProduct₂ x :=
  Finset.prod_pos fun σ _ => (Complex.pos_iff.1 (hx σ).det_pos).1

theorem adelicDet_pos₂ (a : FiniteAdelicGeneralLinear₂ K N) : 0 < Setup.adet a := by
  unfold Setup.adet
  by_cases h : (Function.mulSupport fun w : RamanujanSelberg.Pl K => ‖(ArtinGalois.Z.cpt w a).val.det‖).Finite
  · rw [finprod_eq_prod _ h]
    exact Finset.prod_pos fun w _ => norm_pos_iff.2 ((Matrix.isUnit_iff_isUnit_det _).mp (ArtinGalois.Z.cpt w a).isUnit).ne_zero
  · rw [finprod_of_infinite_mulSupport h]
    exact one_pos

theorem m_pos {z : X.Z} (hz : z.1 ∈ X.cone) : 0 < X.m z := mul_pos (coneDet_pos X hz) (adelicDet_pos₂ _)

theorem m_sc (r : ℝ) (z : X.Z) : X.m (sc X r z) = r ^ (N * Fintype.card X.Φ) * X.m z := by
  simp only [Setup.m, sc, coneDet_smul]
  ring

theorem continuous_coneDet : Continuous X.detProduct₂ := by
  unfold Setup.detProduct₂
  exact continuous_finsetProd _ fun σ _ => Complex.continuous_re.comp
    ((ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)).matrix_det)

theorem m_meas : Measurable X.m := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  exact measurable_from_prod_countable_left fun c =>
    show Measurable fun x => X.detProduct₂ x * Setup.adet c.out from (continuous_coneDet X).measurable.mul_const _

theorem sc_meas (r : ℝ) : Measurable (sc X r) := (measurable_fst.const_smul r).prodMk measurable_snd

theorem fd_sc {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) {r : ℝ} (hr : 0 < r) : X.IsStrictFundamentalDomain (sc X r ⁻¹' D) := by
  refine ⟨(sc_meas X r) hD.1, fun z hz => (cone_smul_iff X hr).1 (hD.2.1 _ hz), fun z hz => ?_⟩
  obtain ⟨g, hg, hu⟩ := hD.2.2 (sc X r z) (cone_smul X hr hz)
  refine ⟨g, ?_, fun g' hg' => hu g' ?_⟩
  · simpa [sc, act_smul] using hg
  · simpa [sc, act_smul] using hg'

theorem finrank_H : Module.finrank ℝ X.H = 1 + X.q' + X.q := by
  have h := Fintype.card_congr X.b₀
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod] at h
  have e : Module.finrank ℝ X.H = Fintype.card X.Φ * (N * N) := by
    simp [Setup.H, Module.finrank_pi_fintype]
  rw [e, ← h]
  ring

theorem card_pos : 0 < N * Fintype.card X.Φ := by
  have h := Fintype.card_congr X.b₀
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod] at h
  have hN := X.pos
  rcases Nat.eq_zero_or_pos (Fintype.card X.Φ) with h0 | h0
  · rw [h0] at h; omega
  · exact Nat.mul_pos hN h0

end
end ArtinGaloisProofs.SlabStokes
