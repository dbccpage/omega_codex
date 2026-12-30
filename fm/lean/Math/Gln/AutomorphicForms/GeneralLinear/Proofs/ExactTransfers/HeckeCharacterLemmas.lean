import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.CapelliTestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.CharacterShiftLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.ComplexConjugateQuotient

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hkA
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.DeterminantOperators GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec GeneralLinearForms.Proofs₂.CayleyCharacterShift GeneralLinearForms.Proofs₂.ComplexConjugateQuotient

variable {k : Type} [Field k] [NumberField k]

def nM (M : (k →+* ℂ) → ℤ) (w : InfinitePlace k) : ℤ := 2 * (M w.embedding - M (ComplexEmbedding.conjugate w.embedding))
def sM (M : (k →+* ℂ) → ℤ) (t : InfinitePlace k → ℝ) (τ : k →+* ℂ) : ℂ := I * t (InfinitePlace.mk τ) + (M τ - M (ComplexEmbedding.conjugate τ) : ℤ)

theorem fib (w : InfinitePlace k) : (Finset.univ.filter fun ι : k →+* ℂ => InfinitePlace.mk ι = w) = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
  ext ι
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact (InfinitePlace.mk_eq_iff.mp ((InfinitePlace.mk_embedding w).trans h.symm)).imp Eq.symm Eq.symm
  · rintro (h | h)
    · rw [h, InfinitePlace.mk_embedding]
    · rw [h, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]

theorem coord_mixedEmbedding_eq_embedding (w : InfinitePlace k) (x : k) : cz w (mixedEmbedding k x) = w.embedding x := by
  by_cases hc : w.IsReal
  · simp [cz, hc, mixedEmbedding]
  · simp [cz, hc, mixedEmbedding]

theorem conjugate_embedding_of_isReal {w : InfinitePlace k} (h : w.IsReal) : ComplexEmbedding.conjugate w.embedding = w.embedding := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 h)

theorem acW (M : (k →+* ℂ) → ℤ) (t : InfinitePlace k → ℝ) (x : k) (hx : x ≠ 0) : Hk.ac M (fun ι => t (InfinitePlace.mk ι)) x = archimedeanTypeCharacter (nM M) t (mixedEmbedding k x) := by
  unfold Hk.ac archimedeanTypeCharacter
  beta_reduce
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hz : w.embedding x ≠ 0 := by simpa using hx
  rw [fib, coord_mixedEmbedding_eq_embedding, nM]
  by_cases hc : w.IsReal
  · have e : conj (w.embedding x) = w.embedding x := RingHom.congr_fun (conjugate_embedding_of_isReal hc) x
    rw [conjugate_embedding_of_isReal hc, Finset.pair_eq_singleton, Finset.prod_singleton, e, div_self hz, InfinitePlace.mk_embedding, InfinitePlace.mult, if_pos hc]
    simp [mul_comm I]
  · have hm : (w.mult : ℝ) = 2 := by simp [InfinitePlace.mult, hc]
    rw [Finset.prod_pair fun e => hc (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e.symm)), InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, hm]
    simp only [ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj, Complex.norm_conj]
    set z := w.embedding x
    have he : exp (I * ((t w * 2 * Real.log ‖z‖ : ℝ) : ℂ)) = exp (((t w * Real.log ‖z‖ : ℝ) : ℂ) * I) * exp (((t w * Real.log ‖z‖ : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h0 : (z / ‖z‖) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hz (by simpa using hz))
    rw [he, q1 z hz, q2 z hz, _root_.zpow_mul, zpow_ofNat, zpow_sub₀ h0, _root_.inv_zpow]
    ring

theorem czU (σ : k →+* ℂ) (c : ℂ) (w : InfinitePlace k) : cz w (1 + uS σ c) =
    if w = InfinitePlace.mk σ then if w.IsReal then 1 + (c.re : ℂ) else if w.embedding = σ then 1 + c else conj (1 + c) else 1 := by
  unfold cz uS
  by_cases e : w = InfinitePlace.mk σ
  · subst e
    by_cases h : (InfinitePlace.mk σ).IsReal
    · simp [h]
    · by_cases h2 : (InfinitePlace.mk σ).embedding = σ <;> simp [h, h2]
  · by_cases h : (InfinitePlace.mk σ).IsReal <;> by_cases h' : w.IsReal <;> simp [h, h', e]

theorem aWU (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (σ : k →+* ℂ) (c z : ℂ) (hz : cz (InfinitePlace.mk σ) (1 + uS σ c) = z) :
    archimedeanTypeCharacter n t (1 + uS σ c) = (z / ‖z‖) ^ n (InfinitePlace.mk σ) * exp (I * (t (InfinitePlace.mk σ) * (InfinitePlace.mk σ).mult * Real.log ‖z‖ : ℝ)) := by
  unfold archimedeanTypeCharacter
  rw [Finset.prod_eq_single (InfinitePlace.mk σ) (fun w _ h => by rw [czU, if_neg h]; simp) (by simp),
    Finset.sum_eq_single (InfinitePlace.mk σ) (fun w _ h => by rw [czU, if_neg h]; simp) (by simp), hz]

theorem infinitesimalCharacter_gl_one (chd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin 1) 𝕜 →* H) (φ : H → ℂ) (x : CharacterEntry) (h : ∀ g y, φ (g * j y) = ch x (dt y) * φ g) :
    InfAt j φ {rA 𝕜 x} := by
  have c0 : ∀ c : ℂ, SmoothAt (MonoidHom.id (GL (Fin 1) 𝕜)) fun _ => c := fun c _ => ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩
  refine ⟨rfl, fun g => ?_, fun u g => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := (chd 𝕜 1 x).1 1
    exact ⟨fun y => Φ y * φ g, h1.mul contDiffOn_const, fun y => (h g y).trans (congrArg (· * φ g) (by simpa using h2 y))⟩
  · have e := (chd 𝕜 1 x).2 _ (c0 (φ g)) 0 0 1
    have e1 : ch x (dt (1 : GL (Fin 1) 𝕜)) = 1 := by simp [ArchimedeanWhittaker.ch, dt, cc, md]
    have e2 : elementaryLieDerivative (MonoidHom.id (GL (Fin 1) 𝕜)) 0 0 (fun _ => φ g) 1 = 0 := by simp [elementaryLieDerivative, lie]
    rw [capelli_eq_capelli_id_at_one]
    simp only [h]
    rw [e1, e2] at e
    simp [capelli, List.finRange_succ, e, e1]
    ring

theorem form (chf : ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm) (chd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (ue : DeterminantOperators.ArchimedeanPlaceCoordinates) {M : (k →+* ℂ) → ℤ} {t : InfinitePlace k → ℝ} {χ : (Ad k)ˣ →* ℂ} (h1 : IsChar χ) (h2 : HasInfinityType₃ (nM M) t χ)
    {κ : Pl k → ℂ} (h3 : ∀ v, IsUnramifiedWithValueAt χ v (κ v)) : ExactTransfers.IsUnramifiedCharacterData κ (sM M t) := by
  obtain ⟨c1, c2⟩ := chf k χ h1
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] (τ : k →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* 𝕜) (x : CharacterEntry), rA 𝕜 x = sM M t τ →
      (∀ y : 𝕜ˣ, archimedeanTypeCharacter (nM M) t (1 + pinf (pt _ (e.symm (y.val - 1)))) = ch x y) → InfAt (infinitePlaceEmbedding _ e) (fun g : G k 1 => χ (GeneralLinearGroup.det g)) {sM M t τ} := by
    intro 𝕜 _ τ e x hx hy
    refine hx ▸ infinitesimalCharacter_gl_one chd _ _ x fun g y => ?_
    rw [map_mul, map_mul, mul_comm, h2 _ fun v => by rw [det_j, map_add, map_one]; exact add_zero _, det_j, map_add, map_one]
    exact congrArg (· * _) (hy (dt y))
  refine ⟨⟨1, one_pos, _, c1⟩, rfl, fun v => c2 v _ (h3 v), fun τ => ⟨fun e => ?_, fun e e1 e2 => ?_⟩⟩
  · have hr := isR _ e
    have d1 : dd ℝ = 1 := Module.finrank_self ℝ
    refine key τ e (0, I * t (InfinitePlace.mk τ)) ?_ fun y => ?_
    · simp [rA, sM, ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 hr)]
    · rw [show pinf (pt _ _) = _ from (ue k τ).1 e _, aWU _ _ _ _ (y.val : ℝ) (by rw [czU, if_pos rfl, if_pos hr]; simp), nM, conjugate_embedding_of_isReal hr, InfinitePlace.mult, if_pos hr]
      simp [ArchimedeanWhittaker.ch, md, d1, mul_assoc]
  · have hr := not_isReal_of_completion_equiv_complex _ e
    have d2 : dd ℂ = 2 := Complex.finrank_real_complex
    have hm : ((InfinitePlace.mk τ).mult : ℝ) = 2 := by simp [InfinitePlace.mult, hr]
    refine key τ e (2 * (M τ - M (ComplexEmbedding.conjugate τ)), I * t (InfinitePlace.mk τ)) ?_ fun y => ?_
    · simp only [rA, sM, d2]; push_cast; ring
    · have hc : cc y.val = y.val := by simp [cc]
      rw [show pinf (pt _ _) = _ from (ue k τ).2 e e1 e2 _, aWU _ _ _ _ _ (by rw [czU, if_pos rfl, if_neg hr]), nM, hm, add_sub_cancel]
      simp only [ArchimedeanWhittaker.ch, md, d2, hc, Real.log_pow]
      split_ifs with h
      · rw [h]; push_cast; ring_nf
      · have h0 : y.val / ‖y.val‖ ≠ 0 := div_ne_zero y.ne_zero (by simp)
        have h4 : conj y.val / ‖y.val‖ = (y.val / ‖y.val‖)⁻¹ := by
          have : (‖y.val‖ : ℂ) ≠ 0 := by simp
          rw [inv_div, div_eq_div_iff this y.ne_zero, ← sq, conj_mul']
        rw [(InfinitePlace.embedding_mk_eq τ).resolve_left h, conjugate_conjugate_embedding₂, Complex.norm_conj, h4, _root_.inv_zpow', ← mul_neg, neg_sub]
        push_cast; ring_nf

end GeneralLinearForms.Proofs₂.ExactTransfers_hkA
