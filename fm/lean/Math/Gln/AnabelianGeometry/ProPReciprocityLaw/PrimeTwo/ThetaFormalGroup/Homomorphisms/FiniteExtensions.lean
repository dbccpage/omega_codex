import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Homomorphisms.Quotients
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Finite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
open MvPowerSeries ProP.Family ProP.Comparison ProP.Comparison.Analytic ProP.Comparison.Endomorphisms
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} {M : Model ι Ω} {κ : Type}
  {K : IntermediateField ℚ_[2] ℂ_[2]}

theorem hasCoeffsIn_expand {Q : Type} [CommRing Q] {R : Subring Q} {x : Fin g → MvPowerSeries (Fin g) Q}
    (h : IsTangent x) (hx : ∀ a, HasCoeffsIn R (x a)) {f} (hf : HasCoeffsIn R f) : HasCoeffsIn R (h.expand f) := by
  have lift {f : MvPowerSeries (Fin g) Q} (hf : HasCoeffsIn R f) : ∃ F, map R.subtype F = f :=
    ⟨fun d => ⟨_, hf d⟩, rfl⟩
  choose y hy using fun a => lift (hx a)
  obtain rfl := funext hy
  obtain ⟨F, rfl⟩ := lift hf
  have tangent : IsTangent y := ⟨fun a => Subtype.ext (h.constantCoeff_eq a),
    fun a b => Subtype.ext ((h.coeff_eq a b).trans (by split_ifs <;> rfl))⟩
  rw [← tangent.subst_expand F, map_subst tangent.hasSubst, h.expand_subst]
  exact fun d => (coeff d (tangent.expand F)).2

theorem isOverFinite_series (jets : JetsAreRational ι) [FiniteDimensional ℚ_[2] K] (hK : M.IsOver K) {s}
    (hs : ∀ β β', ι (s β * null Ω β') ∈ K) : IsOverFinite (M.series (thetaForm Ω s)) := by
  have form (j) : HasCoeffsIn K.toSubring (M.system.form j) := M.system_form j ▸ jets g Ω M K hK _ (hK.2 j)
  refine ⟨K, ‹_›, hasCoeffsIn_expand (R := K.toSubring) _ (fun a => ?_) (jets g Ω M K hK s hs)⟩
  refine ProP.Comparison.Model.hasCoeffsIn_of_mul ?_ (form none) M.isNormalised.constantCoeff_form
  rw [ThetaSystem.parameter, M.isNormalised.mul_inv_mul]
  exact form _

theorem exists_generates (algebraic : GeneratorsAreAlgebraic ι) (jets : JetsAreRational ι)
    [FiniteDimensional ℚ_[2] K] (hK : M.IsOver K) :
    ∃ (n : ℕ) (w : Fin n → _), Generates ι Ω w ∧ ∀ i, IsOverFinite (M.quotient (w i) (M.form none)) := by
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show M.r none ⬝ᵥ null Ω ≠ 0 by simp [← thetaForm_origin, M.parameters.value])
  obtain ⟨hr, hβ⟩ := mul_ne_zero_iff.1 hβ
  obtain ⟨n, s, hs, generates⟩ := algebraic g Ω M.isPeriodMatrix M.good β hβ
  refine ⟨n, _, generates, fun i => .mul ?_ (isOverFinite_series jets hK (hK.2 none)).inv⟩
  let L := IntermediateField.adjoin ℚ_[2] (Set.range fun γ => ι (s i γ * null Ω β))
  have : FiniteDimensional ℚ_[2] L := IntermediateField.finiteDimensional_adjoin <| Set.forall_mem_range.2 fun γ =>
    ((hs i γ).isIntegral.map (ι : ℂ →+* ℂ_[2]).toRatAlgHom).tower_top
  have hL : M.IsOver (K ⊔ L) :=
    ⟨fun ζ h => le_sup_left (a := K) (hK.1 ζ h), fun j γ δ => le_sup_left (a := K) (hK.2 j γ δ)⟩
  refine isOverFinite_series jets hL fun γ δ => ?_
  rw [show s i γ * null Ω δ = s i γ * null Ω β * (M.r none β * null Ω δ / (M.r none β * null Ω β)) by field_simp,
    map_mul, map_div₀]
  exact mul_mem (le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨γ, rfl⟩))
    (div_mem (hL.2 none β δ) (hL.2 none β β))

variable {w : κ → (Fin (g + g) → ℂ) → ℂ}

theorem mem_of_generates (hw : Generates ι Ω w) (i) : w i ∈ ofDegree Ω 1 ∧ SupLE ι 1 (w i) :=
  (hw _).1 (Submodule.subset_span ⟨i, rfl⟩)

theorem boundedBy_of_generates (S : HasSeries M) (hw : Generates ι Ω w) (i) :
    BoundedBy 1 (M.quotient (w i) (M.form none)) := by
  simpa using S.boundedBy 1 1 _ (mem_of_generates hw i).1 (mem_of_generates hw i).2

theorem exists_series_aeval (S : HasSeries M) (hw : Generates ι Ω w) {P : MvPolynomial κ (Charts.integers ι)} {n}
    (hP : P.IsHomogeneous n) : letI U i := M.quotient (w i) (M.form none)
    ∃ F : MvPolynomial κ ℂ_[2], AnalyticAt ℂ (MvPolynomial.aeval w P) 0 ∧ BoundedBy 1 (MvPolynomial.aeval U F) ∧
      M.series (MvPolynomial.aeval w P) = MvPolynomial.aeval U F * M.series (M.form none) ^ n := by
  let e := (ι : ℂ →+* ℂ_[2]).comp (algebraMap (Charts.integers ι) ℂ)
  obtain ⟨analytic, bound, eq⟩ : AnalyticAt ℂ (MvPolynomial.aeval w P) 0 ∧
      BoundedBy 1 (MvPolynomial.aeval (fun i => M.quotient (w i) (M.form none)) (P.map e)) ∧
      M.series (MvPolynomial.aeval w P) = MvPolynomial.aeval (fun i => M.series (w i)) (P.map e) := by
    clear hP
    induction P using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.map_C, MvPolynomial.aeval_C]
      exact ⟨analyticAt_const (v := (c : ℂ)), boundedBy_C (c := ι c) c.2, M.series_const c⟩
    | add P Q hP hQ =>
      simp only [map_add]
      exact ⟨hP.1.add hQ.1, hP.2.1.add hQ.2.1, by rw [M.series_add hP.1 hQ.1, hP.2.2, hQ.2.2]⟩
    | mul_X P i hP =>
      have := (mem_of_generates hw i).1.1 0
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
      exact ⟨hP.1.mul this, by simpa using hP.2.1.mul (boundedBy_of_generates S hw i),
        by rw [M.series_mul hP.1 this, hP.2.2]⟩
  refine ⟨_, analytic, bound, eq.trans ?_⟩
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [(hP.map e).degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [← mul_pow, quotient_mul_series M (u := M.form none) (by simp [form_origin])]

theorem isRegularSeries_quotient (H : HasCoordinates ι Ω) (S : HasSeries M) (hw : Generates ι Ω w) {k f}
    (hf : f ∈ ofDegree Ω k) (bf : SupLE ι 1 f) :
    IsRegularSeries (fun i => M.quotient (w i) (M.form none)) (M.quotient f (M.form none ^ k)) := by
  obtain ⟨n, P, Q, hP, hQ, one, eq⟩ := H.generation κ w hw k f hf bf
  obtain ⟨F, -, -, hF⟩ := exists_series_aeval S hw hP
  obtain ⟨G, analytic, bound, hG⟩ := exists_series_aeval S hw hQ
  have ne : M.series (M.form none) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [constantCoeff_series, form_origin])
  refine ⟨F, G, bound, ?_, mul_right_cancel₀ (pow_ne_zero (n + k) ne) ?_⟩
  · simpa [constantCoeff_series, form_origin, one] using congrArg constantCoeff hG.symm
  rw [← hF, ← eq, M.series_mul analytic (hf.1 0), hG,
    ← quotient_mul_series M (f := f) (u := M.form none ^ k) (by simp [form_origin]), M.series_pow ((M.form_mem _).1 0)]
  ring

theorem exists_field_congruent {J : Type} [Finite J] {U : κ → MvPowerSeries (Fin g) ℂ_[2]}
    (hU : ∀ i, IsOverFinite (U i)) (bU : ∀ i, BoundedBy 1 (U i)) {ψ : J → MvPowerSeries (Fin g) ℂ_[2]}
    (hψ : ∀ a, IsRegularSeries U (ψ a)) (bψ : ∀ a, BoundedBy 1 (ψ a)) (h₀ : ∀ a, constantCoeff (ψ a) = 0) :
    ∃ L : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] L ∧
      ∀ a, ∃ h, constantCoeff h = 0 ∧ HasCoeffsIn (integers L) h ∧ BoundedBy 2⁻¹ (ψ a - h) := by
  choose h hh bh using fun a => exists_isOverFinite_near hU bU (by norm_num) two_inv_lt_one (hψ a) (bψ a)
  choose L finite hL using hh
  refine ⟨⨆ a, L a, inferInstance, fun a => ?_⟩
  have near : BoundedBy 2⁻¹ (ψ a - (h a - C (constantCoeff (h a)))) := by
    rw [← sub_add]
    exact (bh a).add (boundedBy_C (by simpa [h₀] using bh a 0))
  refine ⟨_, by simp, fun d => ⟨le_iSup L a ?_, ?_⟩, near⟩
  · exact (L a).sub_mem (hL a d) (ProP.Comparison.Model.hasCoeffsIn_C (R := (L a).toSubring) (hL a 0) d)
  · simpa only [sub_sub_cancel] using (bψ a).sub (boundedBy_mono near two_inv_lt_one.le) d

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
