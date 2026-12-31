import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ConjugateClass
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanBounds.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TransposeOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.PoincareParseval GeneralLinearForms.Proofs₂.RealCapelliEigenvalues

section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (ν : Measure (GL (Fin n) 𝕜))

def IsCapelliTestPair (u : ℂ) (β β' : GL (Fin n) 𝕜 → ℂ) : Prop := IsTestFunction₂ β ∧ IsTestFunction₂ β' ∧
  (∀ f, SmoothAt (MonoidHom.id _) f → cj ν (MonoidHom.id _) β' f = cj ν (MonoidHom.id _) β (capelli (MonoidHom.id _) u f)) ∧
  ∀ w, Continuous w → capelli (MonoidHom.id _) u (cj ν (MonoidHom.id _) β w) = cj ν (MonoidHom.id _) β' w

variable {ν} (j : GL (Fin n) 𝕜 →* H)

theorem exists_capelliTestPair (kp : ArchimedeanBounds.TestFunctionConvolutionTransfer) (hν : IsBiInvariantHaarMeasure ν) (u : ℂ) {β : GL (Fin n) 𝕜 → ℂ} (hβ : IsTestFunction₂ β) : ∃ β', IsCapelliTestPair ν u β β' := by
  obtain ⟨β', h1, -, h2, h3⟩ := kp 𝕜 n ν β [u] hν hβ
  exact ⟨β', hβ, h1, h2, h3⟩

theorem smoothAt_iff_forall_translate₂ (Φ : H → ℂ) : SmoothAt j Φ ↔ ∀ g, SmoothAt (MonoidHom.id (GL (Fin n) 𝕜)) fun x => Φ (g * j x) := by
  constructor
  · intro hs g h0
    obtain ⟨Ψ, h1, h2⟩ := hs (g * j h0)
    exact ⟨Ψ, h1, fun h => by simpa [mul_assoc] using h2 h⟩
  · intro hs g
    obtain ⟨Ψ, h1, h2⟩ := hs g 1
    exact ⟨Ψ, h1, fun h => by simpa using h2 h⟩

theorem convolution_restrict_local (β : GL (Fin n) 𝕜 → ℂ) (Φ : H → ℂ) (g : H) : (fun y => cj ν j β Φ (g * j y)) = cj ν (MonoidHom.id _) β fun x => Φ (g * j x) := by
  funext y; simp only [AdaptedFunctions.cj, MonoidHom.id_apply, map_mul, mul_assoc]

theorem capelli_eq_capelli_id_at_one (u : ℂ) (Φ : H → ℂ) (g : H) : capelli j u Φ g = capelli (MonoidHom.id _) u (fun x => Φ (g * j x)) 1 := by
  rw [← cap_loc, map_one, mul_one]

variable {u : ℂ} {β β' γ γ' : GL (Fin n) 𝕜 → ℂ}

theorem p1 (h : IsCapelliTestPair ν u β β') {Φ : H → ℂ} (hs : SmoothAt j Φ) : cj ν j β' Φ = cj ν j β (capelli j u Φ) := by
  funext g
  have := congrFun (h.2.2.1 _ ((smoothAt_iff_forall_translate₂ j Φ).1 hs g)) 1
  simpa only [AdaptedFunctions.cj, MonoidHom.id_apply, one_mul, ← cap_loc] using this

theorem p2 (h : IsCapelliTestPair ν u β β') {Φ : H → ℂ} (hc : ∀ g, Continuous fun x => Φ (g * j x)) : capelli j u (cj ν j β Φ) = cj ν j β' Φ := by
  funext g
  rw [capelli_eq_capelli_id_at_one, convolution_restrict_local, h.2.2.2 _ (hc g), ← convolution_restrict_local]
  beta_reduce
  rw [map_one, mul_one]

theorem sm1 (der : ArchimedeanBounds.St_der) (hν : IsBiInvariantHaarMeasure ν) (h : IsTestFunction₂ β) {Φ : H → ℂ} (hc : ∀ g, Continuous fun x => Φ (g * j x)) : SmoothAt j (cj ν j β Φ) :=
  (smoothAt_iff_forall_translate₂ j _).2 fun g => by rw [convolution_restrict_local]; exact (der 𝕜 n ν β hν h).1 _ (hc g)

theorem rt (hK : ArchimedeanModels.CapelliCommutesWithRightTranslation) {Φ : H → ℂ} (hs : SmoothAt j Φ) (y o : H) (x : GL (Fin n) 𝕜) (e : o * j x = y) (ho : ∀ z, o * j z = j z * o) :
    SmoothAt j (fun g => Φ (g * y)) ∧ capelli j u (fun g => Φ (g * y)) = fun g => capelli j u Φ (g * y) := by
  have e1 : ∀ g, (fun z => Φ (g * j z * y)) = fun z => (fun z => Φ (g * o * j z)) (z * x) := fun g => funext fun z => by
    beta_reduce
    rw [← e, map_mul, mul_assoc g, ← mul_assoc (j z), ← ho]; simp only [mul_assoc]
  refine ⟨(smoothAt_iff_forall_translate₂ j _).2 fun g => ?_, funext fun g => ?_⟩
  · rw [e1]; exact smoothGL_mul_right ((smoothAt_iff_forall_translate₂ j Φ).1 hs _) x
  · rw [capelli_eq_capelli_id_at_one, e1, hK 𝕜 n _ u 1 x ((smoothAt_iff_forall_translate₂ j Φ).1 hs _), one_mul, ← cap_loc, mul_assoc, e]

theorem convolution_translate_swap (der : ArchimedeanBounds.St_der) (hK : ArchimedeanModels.CapelliCommutesWithRightTranslation) (hν : IsBiInvariantHaarMeasure ν) (h : IsCapelliTestPair ν u β β') (h' : IsCapelliTestPair ν u γ γ') {Φ : H → ℂ} (hc : ∀ g, Continuous fun x => Φ (g * j x))
    (y o : H) (x : GL (Fin n) 𝕜) (e : o * j x = y) (ho : ∀ z, o * j z = j z * o) :
    cj ν j β' (fun g => cj ν j γ Φ (g * y)) = cj ν j β fun g => cj ν j γ' Φ (g * y) := by
  obtain ⟨s1, s2⟩ := rt (u := u) j hK (sm1 j der hν h'.1 hc) y o x e ho
  rw [p1 j h s1, s2, p2 j h' hc]

theorem infAt (hP : ArchimedeanModels.CapelliOperatorPolynomial) {Φ : H → ℂ} (h0 : Φ ≠ 0) (hs : SmoothAt j Φ) (c : ℂ → ℂ) (hc : ∀ u g, capelli j u Φ g = c u * Φ g) : ∃ l, InfAt j Φ l := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have hg' : Φ g ≠ 0 := hg
  obtain ⟨a, ha, hu⟩ := (hP 𝕜 n _ ((smoothAt_iff_forall_translate₂ j Φ).1 hs g)).2 1
  rw [map_one, mul_one] at ha
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (a i / Φ g)
  have hco : ∀ i, p.coeff i = if i ∈ Finset.range (n + 1) then a i / Φ g else 0 := fun i => by
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  have hd : p.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by rw [hco, if_neg (by simp; omega)]
  have h1 : p.coeff n = 1 := by rw [hco, if_pos (by simp), ha, div_self hg']
  have hm : p.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hd h1
  have hn : p.natDegree = n := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [h1]; exact one_ne_zero)
  have hsp := IsAlgClosed.splits p
  refine ⟨p.roots.map (-·), by rw [Multiset.card_map, ← hsp.natDegree_eq_card_roots, hn], hs, fun u x => ?_⟩
  rw [hc]
  congr 1
  have e1 : c u = p.eval u := by
    refine mul_right_cancel₀ hg' ?_
    rw [← hc, capelli_eq_capelli_id_at_one, hu]
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_monomial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e1, hsp.eval_eq_prod_roots_of_monic hm, Multiset.map_map]
  rfl

end

theorem ne0 {X : Type} [MeasurableSpace X] {m : Measure X} {w : X → ℝ} (hw : Integrable w m) (h0 : ∀ x, 0 ≤ w x) (hp : 0 < ∫ x, w x ∂m) {Φ : X → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hi : Integrable (fun x => (w x : ℂ) * Φ x) m) (h : ∀ x, w x ≠ 0 → ‖Φ x - z‖ ≤ ‖z‖ / 2) : ∫ x, (w x : ℂ) * Φ x ∂m ≠ 0 := by
  intro e
  have h1 := GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC.bd (β := fun x => (w x : ℂ)) hw.ofReal (fun x => Φ x - z) _ fun x hx => h x fun e => hx (by rw [e]; rfl)
  simp only [mul_sub, Complex.norm_real, Real.norm_of_nonneg (h0 _)] at h1
  rw [integral_sub hi (show Integrable (fun y => (w y : ℂ) * z) _ from hw.ofReal.mul_const z), e, integral_mul_const, integral_complex_ofReal, zero_sub, norm_neg, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hp.le] at h1
  nlinarith [norm_pos_iff.2 hz]

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
