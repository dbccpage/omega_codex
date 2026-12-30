import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Summability.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}
open GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge (idempotentCutGL gv_kG_of_pv_eq_one gv_kG_of_pv_eq_zero ginf_kG_of_pinf_eq_zero unipotent_idempotentCut)

theorem norm_additiveCharacter_real (x : ℝ) : ‖ek x‖ = 1 := by unfold ek; rw [Complex.norm_exp]; simp

theorem uni_gr [IsTotallyReal k] (τ : k →+* ℂ) {y : G k n} (hy : Uni y) : Uni (gr τ y) := by
  intro a b hab
  show ((Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp ((RingHom.fst _ _).comp pinf)) (y.val a b) = _
  rw [hy a b hab]
  split_ifs <;> simp

theorem exE (hb : AdeleComponentProperties k) (S : Finset (Pl k)) : ∃ e : Ad k, e * e = e ∧ pinf e = 0 ∧ (∀ v ∈ S, pv v e = 0) ∧ ∀ v ∉ S, pv v e = 1 := by
  obtain ⟨e, h0, h1⟩ := hb.ex 0 (fun v => if v ∈ S then 0 else 1) (Filter.Eventually.of_forall fun v => by split_ifs <;> simp)
  refine ⟨e, hb.ext _ _ (by rw [map_mul, h0, mul_zero]) (fun v => by rw [map_mul, h1]; split_ifs <;> simp), h0,
    fun v hv => by rw [h1, if_pos hv], fun v hv => by rw [h1, if_neg hv]⟩

theorem norm_whittakerProduct_unipotent_mul [IsTotallyReal k] (hb : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (hs : IsSphericalWhittakerOff 1 S a sh) {w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ}
    (hw : ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) (y : G k n) (hy : Uni y) (X : G k n) : ‖ArchimedeanConverse.WhittakerProduct₂ w sh (y * X)‖ = ‖ArchimedeanConverse.WhittakerProduct₂ w sh X‖ := by
  obtain ⟨e, he, e0, e1, e2⟩ := exE (hb.bas k) S
  have h1 : sh (y * X) = sh (idempotentCutGL e he y * X) := hs.dep _ _ fun v hv => by rw [map_mul, map_mul, gv_kG_of_pv_eq_one e he v (e2 v hv)]
  have h2 := hs.typ (idempotentCutGL e he y) X (unipotent_idempotentCut e he y hy) (ginf_kG_of_pinf_eq_zero e he e0 y) fun v hv => gv_kG_of_pv_eq_zero e he v (e1 v hv) y
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [h1, h2, norm_mul, norm_mul, norm_mul, (hb.psi k).2.1, one_mul, norm_prod, norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_mul, (hw τ).1.2.1 _ _ (uni_gr τ hy), norm_mul, norm_additiveCharacter_real, one_mul]

theorem norm_whittakerProduct_scalar_mul_le [IsTotallyReal k] (hshK : SphericalWhittakerInvariance) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (hun : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (hs : IsSphericalWhittakerOff 1 S a sh)
    {w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ} (hw : ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ)) (z : (Ad k)ˣ) : ∃ C : ℝ, ∀ X, ‖ArchimedeanConverse.WhittakerProduct₂ w sh (blockScalarDiagonal n z * X)‖ ≤ C * ‖ArchimedeanConverse.WhittakerProduct₂ w sh X‖ := by
  obtain ⟨e, he⟩ := (hshK k n 1 S a sh hun hs).2 z
  have hc : ∀ τ, ∃ c : ℝ, ∀ g, ‖w τ (gr τ (blockScalarDiagonal n z : G k n) * g)‖ ≤ c * ‖w τ g‖ := by
    intro τ
    obtain ⟨E, hE⟩ := (hw τ).2
    have : gr τ (blockScalarDiagonal n z : G k n) = blockScalarDiagonal n _ := GeneralLinearForms.Proofs₂.ScalarLocalEmbedding.map_partialDiagonal _ n n z
    rw [this]
    exact ⟨_, fun g => hE _ g⟩
  choose c hc using hc
  refine ⟨(∏ τ, c τ) * ‖e‖, fun X => ?_⟩
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [he, norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
  have : ∏ τ, ‖w τ (gr τ (blockScalarDiagonal n z * X))‖ ≤ (∏ τ, c τ) * ∏ τ, ‖w τ (gr τ X)‖ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
    rw [map_mul]
    exact hc τ _
  calc _ ≤ ((∏ τ, c τ) * ∏ τ, ‖w τ (gr τ X)‖) * (‖e‖ * ‖sh X‖) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

theorem rightK [IsTotallyReal k] (hshK : SphericalWhittakerInvariance) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (hun : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (hs : IsSphericalWhittakerOff 1 S a sh)
    (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) (κ : G k n) (hκ : ∀ v, gv v κ ∈ KO v n) (x : G k n) :
    ArchimedeanConverse.WhittakerProduct₂ w sh (x * κ) = ArchimedeanConverse.WhittakerProduct₂ (fun τ g => w τ (g * gr τ κ)) sh x := by
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [(hshK k n 1 S a sh hun hs).1 κ x fun v _ => hκ v]
  simp only [map_mul]

theorem wt_zero (S : Finset (Pl k)) (c : k) : IsWhittakerTypeWeight S c (fun _ : G k m => (0 : ℂ)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp, ⟨1, GeneralLinearForms.Proofs₂.WhittakerSeriesGluing.modulus_one₃ _, fun _ _ _ => rfl⟩, ⟨∅, isCompact_empty, fun _ h => absurd rfl h⟩⟩

end GeneralLinearForms.Proofs₂.SecondSeriesSummability
