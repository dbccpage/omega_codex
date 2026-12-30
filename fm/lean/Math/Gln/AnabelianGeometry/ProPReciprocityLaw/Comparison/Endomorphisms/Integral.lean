import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Gauss
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Theta
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.RiemannProductFormula
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.Support
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.DimensionAndSpan
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalPropertiesProofs
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
open MvPowerSeries Topology MumfordTateTateForms.LG Analytic
open LevelRing.Q (IsEntireWithFactor mem_thetaSpace_iff_hasType)

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ →+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g} {F : ThetaLaw ℂ_[p] g}
  {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} {f f' w : Fn g} {B B' : ℝ} {α : (Fin g → ℂ) → Fin g → ℂ}

variable (ι) in
def integersAt : Subring ℂ := (integers (p := p) ⊤).comap ι

variable (Φ ι r y) in
def HasBound (B : ℝ) (f : Fn g) : Prop := ∃ h, HasExpansion Φ ι r y f h ∧ BoundedBy B h

namespace HasBound

theorem congr (h : HasBound Φ ι r y B f) (e : ∀ᶠ u in 𝓝 0, f u = f' u) : HasBound Φ ι r y B f' :=
  h.imp fun _ h => ⟨h.1.congr e, h.2⟩

theorem boundedBy (h : HasBound Φ ι r y B f) {s} (e : HasExpansion Φ ι r y f s) : BoundedBy B s :=
  have ⟨_, e', b⟩ := h
  e'.unique e (.of_forall fun _ => rfl) ▸ b

theorem const (G : IsGoodFibre Φ ι r y Z) {c : ℂ} (hc : ‖ι c‖ ≤ B) : HasBound Φ ι r y B fun _ => c :=
  ⟨_, G.hasExpansion_const c, boundedBy_C hc⟩

theorem mul (h : HasBound Φ ι r y 1 f) (h' : HasBound Φ ι r y B f') :
    HasBound Φ ι r y B fun u => f u * f' u :=
  have ⟨⟨_, e, b⟩, _, e', b'⟩ := And.intro h h'
  ⟨_, e.mul e', one_mul B ▸ b.mul b'⟩

theorem sum (G : IsGoodFibre Φ ι r y Z) (hB : 0 ≤ B) {J : Type} [Fintype J] {c : J → ℂ} {f : J → Fn g}
    (hc : ∀ j, ‖ι (c j)‖ ≤ 1) (h : ∀ j, HasBound Φ ι r y B (f j)) :
    HasBound Φ ι r y B fun u => ∑ j, c j * f j u := by
  choose s e b using fun j => (const G (hc j)).mul (h j)
  exact ⟨_, G.hasExpansion_sum _ e, boundedBy_sum hB fun j _ => b j⟩

theorem of_mem_span (G : IsGoodFibre Φ ι r y Z) (hB : 0 ≤ B) {s : Set (Fn g)}
    (hf : f ∈ Submodule.span (integersAt ι) s) (h : ∀ f ∈ s, HasBound Φ ι r y B fun u => f u / w u) :
    HasBound Φ ι r y B fun u => f u / w u := by
  obtain ⟨k, c, f, rfl⟩ := Submodule.mem_span_set'.1 hf
  simpa [Finset.sum_div, Subring.smul_def, mul_div_assoc] using
    sum G hB (c := fun j => c j) (fun j => (c j).2.2) fun j => h _ (f j).2

end HasBound

variable (G : IsGoodFibre Φ ι r y Z)
include G

theorem isIntegralTheta_of_mem_span (hf : f ∈ Submodule.span (integersAt ι) (Set.range (Φ.θ · y))) :
    IsIntegralTheta (integersAt ι) (Φ.P y) (Φ.η y) f := by
  obtain ⟨l, hl, hΦ⟩ := G.fam
  have := Fact.mk hl
  refine ⟨_, Set.finite_range _, hf, Set.forall_mem_range.2 fun i => ⟨?_, ?_⟩⟩
  · simpa using mem_thetaSpace_iff_hasType.1 ((LevelRing.heatRow_of LevelRing.stk _ _ _ Φ Z 0 l G.std hΦ).1 y G.integral.mem i)
  obtain ⟨c, hc⟩ := hΦ.null i
  rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun j => ⟨(c j).1 y, trivial, G.norm_le_one (c j).2⟩,
    funext fun u => (Finset.sum_apply ..).trans (hc y G.integral.mem u).symm⟩

theorem isIntegralTheta_form (j) : IsIntegralTheta (integersAt ι) (Φ.P y) (Φ.η y) (form Φ r y j) :=
  isIntegralTheta_of_mem_span G <| (Submodule.mem_span_range_iff_exists_fun _).2
    ⟨fun i => ⟨r j i, trivial, G.norm_const_le_one _⟩, funext fun _ => Finset.sum_apply ..⟩

theorem exists_polynomial {e : ℕ} (hf : IsEntireWithFactor (Φ.P y) (e • Φ.η y) f) : ∃ H : MvPolynomial Φ.ι ℂ,
    ∀ u, form Φ r y none u ≠ 0 →
      MvPolynomial.eval (fun j => ratio Φ r y j u) H = f u / form Φ r y none u ^ e := by
  obtain ⟨l, hl, hΦ⟩ := G.fam
  have := Fact.mk hl
  have pad (k : ℕ) : IsEntireWithFactor (Φ.P y) ((e + k) • Φ.η y) (f * form Φ r y none ^ k) := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [← add_assoc, succ_nsmul, pow_succ, ← mul_assoc]
      exact ih.mul (isIntegralTheta_form G none).ty
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.lt_two_pow_self.le
  specialize pad k
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← mem_thetaSpace_iff_hasType, ← hk, LevelRing.spanRow_of LevelRing.stk LevelRing.rieRow_of
    (LevelRing.supRow_of LevelRing.stk LevelRing.rieRow_of) LevelRing.preRow (LevelRing.shapeRow_of LevelRing.stk) _ _ _ Φ Z 0 l G.std hΦ y
    G.integral.mem] at pad
  obtain ⟨H, hH, eq⟩ := pad
  refine ⟨H, fun u hu => ?_⟩
  calc _ = LevelRing.frm Φ y H u / form Φ r y none u ^ 2 ^ e := by
        simp only [LevelRing.frm, MvPolynomial.eval_eq, Finset.sum_div, ratio, div_pow, Finset.prod_div_distrib,
          Finset.prod_pow_eq_pow_sum, mul_div_assoc]
        exact Finset.sum_congr rfl fun d hd => by rw [MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support hH hd]
    _ = _ := by rw [eq, hk, pow_add]; exact mul_div_mul_right _ _ (pow_ne_zero _ hu)

theorem hasBound_form (h : ∀ i, HasBound Φ ι r y 1 fun u => w u * Φ.θ i y (α u)) (j) :
    HasBound Φ ι r y 1 fun u => w u * form Φ r y j (α u) := by
  simpa only [form, Finset.mul_sum, mul_left_comm] using
    HasBound.sum G zero_le_one (fun i => G.norm_const_le_one (r j i)) h

theorem exists_series (hα : α 0 = 0) (hw : w 0 = 1)
    (h : ∀ i, HasBound Φ ι r y 1 fun u => w u * Φ.θ i y (α u)) (a : Fin g) :
    ∃ ψ, HasExpansion Φ ι r y (fun u => parameter Φ r y a (α u)) ψ ∧ constantCoeff ψ = 0 ∧ BoundedBy 1 ψ := by
  choose s e b using hasBound_form G h
  have one : w 0 * form Φ r y none (α 0) = 1 := by simp [hα, hw, G.form_zero]
  have ne := one.trans_ne one_ne_zero
  refine ⟨_, ((e a).div (e none) ne).congr <| ((e none).analyticAt.continuousAt.eventually_ne ne).mono
    fun u hu => mul_div_mul_left _ _ (left_ne_zero_of_mul hu), ?_, ?_⟩
  · simp [(e a).constantCoeff_eq, hα, G.form_zero]
  · simpa using (b a).mul (boundedBy_inv (b none) (by rw [(e none).constantCoeff_eq, one, map_one, norm_one]))

theorem eventually_form_comp_ne_zero (hα : AnalyticAt ℂ α 0) (h₀ : α 0 = 0) :
    ∀ᶠ u in 𝓝 0, form Φ r y none (α u) ≠ 0 :=
  hα.continuousAt.eventually (h₀.symm ▸ G.eventually_form_ne_zero)

variable (M : IsModel Φ ι r y F U)
include M

theorem hasExpansion_aeval {H : MvPolynomial Φ.ι ℂ}
    (h : ∀ u, form Φ r y none u ≠ 0 → MvPolynomial.eval (fun j => ratio Φ r y j u) H = f u) :
    HasExpansion Φ ι r y f (MvPolynomial.aeval U (H.map ι)) :=
  (G.hasExpansion_eval (M.hasExpansion_ratio G) H).congr (G.eventually_form_ne_zero.mono h)

theorem exists_isRegularSeries {e : ℕ} (hf : IsEntireWithFactor (Φ.P y) (e • Φ.η y) f) :
    ∃ h, HasExpansion Φ ι r y (fun u => f u / form Φ r y none u ^ e) h ∧ IsRegularSeries U h :=
  have ⟨_, h⟩ := exists_polynomial G hf
  ⟨_, hasExpansion_aeval G M h, isRegularSeries_aeval _⟩

theorem hasBound_theta_double (i) :
    HasBound Φ ι r y 1 fun u => (form Φ r y none u ^ 4)⁻¹ * Φ.θ i y (u + u) := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  have b (j) : HasBound Φ ι r y 1 (ratio Φ r y j) := ⟨_, M.hasExpansion_ratio G j, M.boundedBy j⟩
  suffices ∀ j, HasBound Φ ι r y 1 fun u => (form Φ r y none u ^ 4)⁻¹ * Φ.θ i y (u + u) * Φ.θ j y (u - u) by
    simpa [G.form_zero] using hasBound_form G this none
  intro j
  obtain ⟨c, hc⟩ := hΦ.add i j
  refine (HasBound.sum G zero_le_one (fun s => G.norm_le_one (c s).2)
    fun s => ((b s.1).mul (b s.2.1)).mul ((b s.2.2.1).mul (b s.2.2.2))).congr (.of_forall fun u => ?_)
  rw [mul_assoc, hc y G.integral.mem, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by simp only [ratio]; ring

theorem hasBound_double {e : ℕ} (h : HasBound Φ ι r y B fun u => f u / form Φ r y none u ^ e) :
    HasBound Φ ι r y B fun u => f (u + u) / (form Φ r y none u ^ e) ^ 4 := by
  have hα : AnalyticAt ℂ (fun u : Fin g → ℂ => u + u) 0 := by fun_prop
  choose ψ eψ h₀ bψ using exists_series G (α := fun u => u + u) (add_zero 0) (by simp [G.form_zero])
    (hasBound_theta_double G M)
  obtain ⟨s, es, bs⟩ := h
  obtain ⟨q, eq, bq⟩ := hasBound_form G (hasBound_theta_double G M) none
  refine (HasBound.mul ⟨_, eq.pow e, Series.isBound_boundedBy.pow_of_one bq e⟩
    ⟨_, es.comp hα (add_zero 0) eψ, bs.subst h₀ bψ⟩).congr ?_
  filter_upwards [eventually_form_comp_ne_zero G hα (add_zero 0)] with u hu
  rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero e hu), inv_pow, pow_right_comm, inv_mul_eq_div]

theorem hasBound_of_isIntegralTheta {e : ℕ} (hf : IsIntegralTheta (integersAt ι) (Φ.P y) (e • Φ.η y) f) :
    HasBound Φ ι r y 1 fun u => f u / form Φ r y none u ^ e := by
  obtain ⟨s, finite, hf, hs⟩ := hf
  have := finite.to_subtype
  choose q eq regular using fun h : s => exists_isRegularSeries G M (hs h h.2).1
  have bounded (h) := (regular h).isBounded fun i => ⟨1, M.boundedBy i⟩
  have root {B : ℝ} (hB : 0 ≤ B) (H : ∀ h, BoundedBy (B ^ 4) (q h)) (h) : BoundedBy B (q h) := by
    have := HasBound.of_mem_span G (w := fun u => (form Φ r y none u ^ e) ^ 4) (pow_nonneg hB 4) (hs h h.2).2 <|
      Set.forall_mem_image.2 fun h hh => hasBound_double G M ⟨_, eq ⟨h, hh⟩, H _⟩
    refine boundedBy_of_sq (bounded h) hB <|
      boundedBy_of_sq ((boundedSeries _ _).pow_mem (bounded h) 2) (sq_nonneg B) ?_
    rw [← pow_mul, ← pow_mul]
    exact this.boundedBy (((eq h).pow 4).congr (.of_forall fun _ => div_pow ..))
  refine .of_mem_span G zero_le_one hf fun h hh => ⟨_, eq ⟨h, hh⟩, fun d => le_of_forall_gt_imp_ge_of_dense fun B hB => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ h, BoundedBy (B ^ 4 ^ k) (q h) := by
    choose N hN using bounded
    obtain ⟨N', hN'⟩ := Finite.exists_le N
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt N' hB
    exact ⟨k, fun h => boundedBy_mono (hN h) <|
      ((hN' h).trans hk.le).trans (pow_le_pow_right₀ hB.le (Nat.lt_pow_self (by norm_num)).le)⟩
  induction k with
  | zero => simpa using hk _ d
  | succ k ih => exact ih (root (by positivity) (by rwa [← pow_mul]))

end MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
