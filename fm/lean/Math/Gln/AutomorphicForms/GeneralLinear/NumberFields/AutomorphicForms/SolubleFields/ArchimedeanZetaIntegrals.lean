import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ZetaIntegrandSupports

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Zeta
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.ArchimedeanRankinSelberg (characterSignPow)

theorem far_and {P Q : ℂ → Prop} (h : FarRight P) (h' : FarRight Q) : FarRight fun s => P s ∧ Q s := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  exact ⟨max a b, fun s hs => ⟨h s (lt_of_le_of_lt (le_max_left _ _) hs), h' s (lt_of_le_of_lt (le_max_right _ _) hs)⟩⟩

theorem far_all {ι : Type} [Fintype ι] {P : ι → ℂ → Prop} (h : ∀ i, FarRight (P i)) : FarRight fun s => ∀ i, P i s := by
  choose σ hσ using h
  obtain ⟨a, ha⟩ := (Finset.univ.image σ).exists_le
  exact ⟨a, fun s hs i => hσ i s (lt_of_le_of_lt (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hs)⟩

theorem tensorMultiset_inv_eq_conj {a b : Multiset ℂ} (ha : ∀ z ∈ a, ‖z‖ = 1) (hb : ∀ z ∈ b, ‖z‖ = 1) : ten (a.map (·⁻¹)) (b.map (·⁻¹)) = (ten a b).map conj := by
  unfold ten
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun z hz => ?_
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun w hw => ?_
  simp [Complex.inv_eq_conj (ha z hz), Complex.inv_eq_conj (hb w hw)]

theorem continuous_archDual {n : ℕ} {w : GL (Fin n) ℂ → ℂ} (h : Continuous w) : Continuous (ArchimedeanConverse.dl w) := by
  refine h.comp (continuous_const.mul (Units.continuous_iff.2 ⟨?_, ?_⟩))
  · exact Units.continuous_coe_inv.matrix_transpose
  · exact Units.continuous_val.matrix_transpose

variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k}

theorem len {f : Form k} {τ} (ht : E.Test f τ) {w} {L : List CharacterEntry} (hL : (L : Multiset CharacterEntry) = E.Φ f w) : L.length = f.n := by
  rw [← Multiset.coe_card, hL]
  refine E.lists.card f w ?_
  filter_upwards [({E.u} : Finset (Pl k)).eventually_cofinite_notMem] with v hv using ⟨_, ht.2.2 v hv⟩

theorem loc (D : Data E r) {ν} (hν : NuK ν) {w} {f} (hf : f ∈ NormalisedPrincipalSeries (D.β w)) {L : List CharacterEntry} (hL : L.length = r) {F} (hF : F ∈ NormalisedPrincipalSeries L) :
    ∃ Z, IsEntireBoundedInStrips Z ∧ FarRight fun s => (INi E.μ ν (archZetaIntegrand r.le_succ (Wf E.μ 1 (D.β w) f) (Wf E.μ (-1) L F) s) ∧
      INi E.μ ν (archDualZetaIntegrand E.μ (Wf (n := r + 1) E.μ 1 (D.β w) f) (Wf (n := r) E.μ (-1) L F) (1 - s))) ∧
      ze E.μ ν r.le_succ (Wf E.μ 1 (D.β w) f) (Wf E.μ (-1) L F) s * GaussianGammaProductLeft ℂ (entrySums (D.β w) L) s = Z s ∧
      zd E.μ ν (Wf E.μ 1 (D.β w) f) (Wf E.μ (-1) L F) (1 - s) * characterSignPow ℂ (r + 1) L * GaussianGammaProductRight ℂ (entrySums (D.β w) L) (1 - s) = Z (1 - s) := by
  obtain ⟨Z, σ, hZ, h⟩ := s_ArchimedeanRankinSelberg_St_P5 ℂ E.μ E.dual (r + 1) r r.lt_succ_self ν hν (D.β w) L _ (D.len w) hL
    ((s_ArchimedeanWhittaker_St_wf ℂ E.μ (r + 1) 1 E.dual one_ne_zero _).1 f hf)
    ((s_ArchimedeanRankinSelberg_St_ggI ℂ E.μ E.dual (r + 1) _ (D.len w) f hf).2 1 one_ne_zero) F hF
  refine ⟨Z, hZ, σ + 1, fun s hs => ?_⟩
  have h1 := h s (by linarith)
  have h2 := h (s - 1) (by simp; linarith)
  rw [neg_sub] at h2
  exact ⟨⟨h1.1, h2.2.2.2.1⟩, h1.2.1, h2.2.2.2.2⟩

end GeneralLinearForms.OneLevel.Zeta
