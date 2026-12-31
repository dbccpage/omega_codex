import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.DeltaVectors
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem uni_det {u : x.G n} (h : UniT u) : u.val.det = 1 := by
  rw [det_of_upperTriangular (fun i j (l : j < i) => by rw [h i j l.le, one_apply_ne l.ne'])]
  exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, one_apply_eq]

section d1
variable {K : Type} [Field K]
@[simp] theorem d1_cc (h : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h i.castSucc j.castSucc = h i j := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1]
@[simp] theorem d1_cl (h : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h i.castSucc (Fin.last m) = 0 := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1]
@[simp] theorem d1_lc (h : Matrix (Fin m) (Fin m) K) (j : Fin m) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h (Fin.last m) j.castSucc = 0 := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1, (Fin.castSucc_lt_last j).ne']
@[simp] theorem blockDiagOne_last_last (h : Matrix (Fin m) (Fin m) K) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h (Fin.last m) (Fin.last m) = 1 := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1]
def d1H : Matrix (Fin m) (Fin m) K →* Matrix (Fin (m + 1)) (Fin (m + 1)) K where
  toFun := ArtinGalois.EllipticWhittakerLocal.QL.d1
  map_one' := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [one_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  map_mul' a b := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [mul_apply, Fin.sum_univ_castSucc]
end d1

def dG : x.G m →* x.G (m + 1) := Units.map d1H
theorem blockEmbedding_val₃ (h : x.G m) : (dG h).val = ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val := rfl
theorem eA_vecMul_dG_eq_self (h : x.G m) : eA (m + 1) _ ᵥ* (dG h).val = eA (m + 1) _ := by
  funext j
  induction j using Fin.lastCases <;>
    simp [eA, vecMul, dotProduct, blockEmbedding_val₃, Fin.sum_univ_castSucc, Fin.ext_iff, (Fin.is_lt _).ne]
theorem det_dG_eq_det (h : x.G m) : (dG h).val.det = h.val.det := by
  rw [blockEmbedding_val₃, det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  simp only [d1_lc, blockDiagOne_last_last, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, mul_one]
  rw [Even.neg_one_pow ⟨_, rfl⟩, one_mul]
  congr 1
  ext i j
  simp [submatrix_apply]
theorem d1_cont : Continuous (ArtinGalois.EllipticWhittakerLocal.QL.d1 : Matrix (Fin m) (Fin m) x.K → Matrix _ _ x.K) := by
  refine continuous_matrix fun i j => ?_
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp <;>
    first | exact continuous_const | exact continuous_id.matrix_elem _ _
theorem continuous_blockEmbedding₃ : Continuous (dG : x.G m → x.G (m + 1)) :=
  Units.continuous_iff.2 ⟨d1_cont.comp Units.continuous_val, by
    have : (fun h : x.G m => ((dG h)⁻¹).val) = fun h => ArtinGalois.EllipticWhittakerLocal.QL.d1 (h⁻¹).val := rfl
    rw [this]
    exact d1_cont.comp Units.continuous_coe_inv⟩

theorem norm_det_eq_one_of_isDeltaVector_ne_zero {ψ : AddChar x.K Circle} {J : Subgroup (x.G (m + 1))} {W : x.G (m + 1) → ℂ}
    (hK : J ≤ IntegralGLSubgroup x.v (Fin (m + 1))) (hW : Dl ψ J W) {h : x.G m} (h0 : W (dG h) ≠ 0) : ‖h.val.det‖ = 1 := by
  obtain ⟨u, hu, hj⟩ := (hW _ (eA_vecMul_dG_eq_self h)).2 h0
  have e := norm_det_integralGLSubgroup (hK hj)
  rw [Units.val_mul, det_mul, uni_det hu.inv, one_mul, det_dG_eq_det] at e
  exact e

theorem sc_cs (hS : ArtinGalois.EllipticWhittakerLocal.SupercuspidalWhittakerMirabolicSupport) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {σ : LocalCorrespondence.Irr x (m + 1)} (hσ : σ.SC) {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) :
    LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun h : x.G m => W (dG h) := by
  refine ⟨(isLocallyConstant_of_mem_whittakerModel hW).continuous.comp continuous_blockEmbedding₃, ?_⟩
  obtain ⟨C, hC, h⟩ := hS x ψ hc hψ m σ hσ W hW
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun μ : Fin m → ℤ => {g : x.G m | ∃ u, UniT u ∧ ∃ k ∈ IntegralGLSubgroup x.v (Fin m), g = u * tμ m x.v μ * k})
    (fun μ => isOpen_iff_mem_nhds.2 fun g ⟨u, hu, k, hk, e⟩ => by
      have t : Tendsto (fun y : x.G m => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
        simpa using (continuous_const_mul g⁻¹).tendsto g
      filter_upwards [t (integralGLSubgroup_open.mem_nhds (one_mem _))] with y hy
      exact ⟨u, hu, k * (g⁻¹ * y), mul_mem hk hy, by rw [← mul_assoc, ← e, mul_inv_cancel_left]⟩)
    (fun g _ => by
      obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL g
      exact Set.mem_iUnion.2 ⟨μ, u, hu, k, hk, e⟩)
  refine t.finite_toSet.subset fun μ => ?_
  rintro ⟨k, hk, hne⟩
  obtain ⟨u, c, ⟨hu, hu1⟩, hc', e⟩ := h (tμ m x.v μ * k) (by
    rw [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val]
    exact hne)
  obtain ⟨ν, hν, u', hu', k', hk', e'⟩ := by simpa only [Set.mem_iUnion, exists_prop] using ht hc'
  have hU : UniT u := fun i j l => by
    rcases l.lt_or_eq with l | rfl
    · rw [one_apply_ne l.ne']; exact hu l
    · rw [one_apply_eq]; exact hu1 _
  rw [e', ← mul_assoc, ← mul_assoc] at e
  have := iwasawa_unique UniT.one (hU.mul hu') hk hk' (by rwa [one_mul])
  exact this ▸ hν

theorem cs_mul {H G : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) H) (hG : Continuous G) :
    LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun g => H g * G g :=
  ⟨h.1.mul hG, h.2.subset fun _ ⟨k, a, b⟩ => ⟨k, a, left_ne_zero_of_mul b⟩⟩

theorem unipotentQuotientIntegral_sum {H : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) H) {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (G : ι → x.G m → ℂ) (hG : ∀ i, Continuous (G i)) :
    AutomorphicRepresentationsGL.intN (v := x.v) (fun g => H g * ∑ i ∈ s, c i * G i g) = ∑ i ∈ s, c i * AutomorphicRepresentationsGL.intN (v := x.v) fun g => H g * G i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.intN]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    have e : ∀ G' : x.G m → ℂ, AutomorphicRepresentationsGL.intN (v := x.v) (fun g => H g * G' g) = ∑ μ ∈ h.2.toFinset,
        ((δnh x.v μ ^ 2)⁻¹ : ℝ) * ∫ k : IntegralGLSubgroup x.v (Fin m), H (tμ m x.v μ * k.1) * G' (tμ m x.v μ * k.1)
          ∂normalizedHaar _ Set.univ := fun G' =>
      LocalHarmonicAnalysis.Ja.integralModUnipotent_eq_finite_sum fun μ k p q => h.2.mem_toFinset.2 ⟨k, p, left_ne_zero_of_mul q⟩
    rw [e (fun g => ∑ i ∈ insert a s, c i * G i g), e (G a), e (fun g => ∑ i ∈ s, c i * G i g), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_left_comm (c a), ← mul_add]
    refine congrArg _ ?_
    rw [← integral_const_mul, ← integral_add]
    · refine integral_congr_ae (.of_forall fun k => ?_)
      simp only [Finset.sum_insert ha, mul_add, mul_left_comm (c a)]
    · exact (LocalHarmonicAnalysis.Ja.int_K (H := fun g => H g * G a g) (h.1.mul (hG a)) μ).const_mul _
    · exact LocalHarmonicAnalysis.Ja.int_K (H := fun g => H g * ∑ i ∈ s, c i * G i g)
        (h.1.mul (continuous_finsetSum _ fun i _ => continuous_const.mul (hG i))) μ

theorem conj_unipotentQuotientIntegral (f : x.G m → ℂ) : conj (AutomorphicRepresentationsGL.intN (v := x.v) f) = AutomorphicRepresentationsGL.intN (v := x.v) fun g => conj (f g) := by
  unfold AutomorphicRepresentationsGL.intN
  rw [Complex.conj_tsum]
  exact tsum_congr fun μ => by rw [map_mul, Complex.conj_ofReal, ← integral_conj]
theorem intN_mul (a : ℂ) (f : x.G m → ℂ) : AutomorphicRepresentationsGL.intN (v := x.v) (fun g => a * f g) = a * AutomorphicRepresentationsGL.intN (v := x.v) f := by
  unfold AutomorphicRepresentationsGL.intN
  rw [← tsum_mul_left]
  exact tsum_congr fun μ => by rw [integral_const_mul, mul_left_comm]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
open ArtinGalois.EllipticWhittakerLocal in
theorem f_bij {G : Glob F k} (Q : QS G) : Function.Bijective Q.e.f := by
  refine ⟨Q.e.f.injective, fun a => ?_⟩
  letI := Q.e.f.toAlgebra
  have h : Module.finrank Q.y.K Q.x.K = 1 := Q.deg1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Q.x.K) one_ne_zero).1 h a
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]; rfl⟩

open ArtinGalois.EllipticWhittakerLocal in
theorem per_eq {G : Glob F k} (Q : QS G) (m : ℕ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ W W' : Q.x.G (m + 1) → ℂ,
    Q.per W W' = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (dG h) * W' (dG h) := by
  obtain ⟨c, c0, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property Q.y Q.Dy m
  refine ⟨c, c0, fun W W' => ?_⟩
  have T := LocalCorrespondence.model_aux_statement_holds Q.y Q.x (RingEquiv.ofBijective Q.e.f (f_bij Q)) Q.e.cont
  rw [QS.per, hc, ← T.intN]
  refine congrArg _ (congrArg _ (funext fun h => ?_))
  rw [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val, LocalCorrespondence.LocalFunctionalEquation.ev_val]
  rfl

theorem kirillovForm_eq_mul_unipotentQuotientIntegral (D : LocalCorrespondence.Ms x) (m : ℕ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ W W' : x.G (m + 1) → ℂ,
    ArtinGalois.EllipticWhittakerLocal.kirD D W W' = κ * AutomorphicRepresentationsGL.intN (v := x.v) fun h : x.G m => W (dG h) * conj (W' (dG h)) := by
  obtain ⟨c, c0, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property x D m
  refine ⟨c, c0, fun W W' => ?_⟩
  rw [ArtinGalois.EllipticWhittakerLocal.kirD, hc]
  refine congrArg _ (congrArg _ (funext fun h => ?_))
  rw [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val, LocalCorrespondence.LocalFunctionalEquation.ev_val]

end ArtinGaloisProofs.SupercuspidalFixedPlace
