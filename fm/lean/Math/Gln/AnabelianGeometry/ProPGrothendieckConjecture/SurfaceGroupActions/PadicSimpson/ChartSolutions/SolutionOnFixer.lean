import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.MatrixNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.FixedRing

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
def solvesRepEquation {c : AnnulusChart X} (M : CompletedChartRing c) {n : ℕ} (ρ : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]) (S : Set X.Ω) (d η : Matrix (Fin n) (Fin n) M.A) : Prop :=
  ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) → η.map (s • ·) = η ∧ (∀ i j, ‖(c.κ s : ℚ_[p]) • η i j‖ ≤ (p : ℝ)⁻¹) ∧ (ρ s).map M.k * d.map (s • ·) = d * exp ((c.κ s : ℚ_[p]) • η)
theorem fixerSolution_k {c : AnnulusChart X} (M : CompletedChartRing c) {s : c.G} (hs : s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (z : ℂ_[p]) : s • M.k z = M.k z := by
  rw [M.k_act (fun _ hs _ m => smul_mem_Y_of_mem_G hs m), res_eq_one_iff_fixes_Cs.2 hs]
  exact congrArg M.k (one_smul (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) _)
theorem hu_sub {S T : Set X.Ω} (h : S ⊆ T) {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃)) : s ∈ X.PointwiseFixingSubgroup (S ∪ X.ConstantField₃) := Fx_antitone (Set.union_subset_union_left _ h) hs
theorem exists_small_circle_chart_through_place (ck : CircleChartsWithDerivation) (mo : CompletedChartRingExists) (hp : p ≠ 2) {t : X.Ω} {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (hB : B.Finite) {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : AnnulusChart X) (_ : CompletedChartRing c) (W : c.Y) (z r : Qb p), c.g = Polynomial.X ∧ t = X.c z + X.c r * c.τ 0 ∧ W.1 = V ∧ ‖r‖ ≤ ε ∧ c.Y0 ⊆ X.PP t Bᶜ ∧ X.ev W t - z ≠ 0 := by
  obtain ⟨δ, d0, hδ⟩ := Metric.isOpen_iff.1 hB.isClosed.isOpen_compl _ hV.2.2
  obtain ⟨r, r0, hr⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d0 hε)
  obtain ⟨-, h1, h2⟩ := ck p X hp t ht
  obtain ⟨c, g, e⟩ := h1 (X.ev V t - r) r (norm_pos_iff.1 r0)
  obtain ⟨-, y0, y, -⟩ := h2 c _ r g e
  obtain ⟨M⟩ := mo p X hp c
  refine ⟨c, M, ⟨V, y ▸ ⟨hV.1, hV.2.1, by simp⟩⟩, _, r, g, e, rfl, (hr.trans_le (min_le_right _ _)).le, ?_, by simpa using norm_pos_iff.1 r0⟩
  rw [y0, y]
  refine PP_mono fun w hw => hδ ?_
  rw [Metric.mem_ball, dist_eq_norm, show w - X.ev V t = (w - (X.ev V t - r)) + -r by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_
  rw [show ‖w - (X.ev V t - r)‖ = ‖r‖ from hw, norm_neg, max_self]
  exact hr.trans_le (min_le_left _ _)
theorem exists_unit_solvesRepEquation_near_one (re : RestrictionSmallCharts) (he : FieldOnChart₂) (hp : p ≠ 2) {t : X.Ω} {B J n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J ρ) {c : AnnulusChart X} (M : CompletedChartRing c) {z r : Qb p}
    (e : t = X.c z + X.c r * c.τ 0) (y : c.Y0 ⊆ X.PP t Bᶜ) : ∃ (d : (Matrix (Fin n) (Fin n) M.A)ˣ) (η : _) (S : _), S.Finite ∧ (∀ i j, ‖(d.1 - 1) i j‖ < 1) ∧ solvesRepEquation M ρ S d.1 η := by
  have h' : IsUnramifiedContinuousRep X t B (J ⊓ X.PointwiseFixingSubgroup {t}) ρ := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
    refine ⟨a1, a2, inf_le_left.trans a3, a4, fun s hs s' hs' => a5 s hs.1 s' hs'.1, fun ε hε => ?_, fun V hV s hs k =>
      ⟨⟨(a7 V hV s hs k).1, Fx_antitone (by simp) hs⟩, (a7 V hV s hs k).2⟩⟩
    obtain ⟨S, f, hS⟩ := a6 ε hε
    exact ⟨insert t S, f.insert t, fun s hs => have := hS s (hu_sub (Set.subset_insert _ _) hs); ⟨⟨this.1, Fx_antitone (by simp) hs⟩, this.2⟩⟩
  obtain ⟨o, k⟩ := ((re p X hp).2.1 t B _ n ρ h' inf_le_right).2 c M y ⟨z, r, .inl e⟩
  obtain ⟨d, η, S, -, f, a, b⟩ := he p X hp c M _ n _ o k
  exact ⟨d, η, S, f.1, a, fun s hs => (b s hs).2⟩
theorem comparison_matrix_fixed_on_fixer (uk : OperatorCanonicalOnCircle) (hp : p ≠ 2) {c : AnnulusChart X} {M : CompletedChartRing c} (g : c.g = Polynomial.X) {n m} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} {ρ' : _ → Matrix (Fin m) (Fin m) ℂ_[p]}
    {P : Matrix (Fin m) (Fin n) ℂ_[p]} (hP : AutomorphismCondition X fun s => P * ρ s = ρ' s * P) {S S' d η η'} {d' : (Matrix (Fin m) (Fin m) M.A)ˣ} (f : S.Finite) (f' : S'.Finite)
    (h : solvesRepEquation M ρ S d η) (h' : solvesRepEquation M ρ' S' d'.1 η') : η' * (d'⁻¹.1 * P.map M.k * d) = d'⁻¹.1 * P.map M.k * d * η ∧
      ∃ T : Set X.Ω, T.Finite ∧ ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup (T ∪ X.ConstantField₃) → (d'⁻¹.1 * P.map M.k * d).map (s • ·) = d'⁻¹.1 * P.map M.k * d := by
  obtain ⟨U, fU, hP⟩ := hP
  refine (uk p X hp c M m n η' η _ (S ∪ S' ∪ U) g ((f.union f').union fU) fun s hs => ?_).imp_right fun ⟨T, _, a⟩ => ⟨T, a⟩
  obtain ⟨a1, -, a2⟩ := h s (hu_sub (by grind) hs)
  obtain ⟨b1, -, b2⟩ := h' s (hu_sub (by grind) hs)
  refine ⟨b1, a1, ?_⟩
  let σ := MulSemiringAction.toRingHom c.G M.A s
  have q : P.map M.k * (ρ s).map M.k = (ρ' s).map M.k * P.map M.k := by rw [← Matrix.map_mul, ← Matrix.map_mul, hP s (hu_sub (by grind) hs)]
  have q1 : (P.map M.k).map σ = P.map M.k := Matrix.ext fun i j => fixerSolution_k M (Fx_antitone Set.subset_union_right hs) _
  have q2 : d'.1.map σ * d'⁻¹.1.map σ = 1 := by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ σ.map_zero σ.map_one]
  change _ * d.map σ = _ at a2
  change _ * d'.1.map σ = _ at b2
  change _ * Matrix.map _ σ = _
  rw [← Units.inv_mul_eq_iff_eq_mul] at b2
  rw [Matrix.map_mul, Matrix.map_mul, q1, ← b2, Matrix.mul_assoc _ d, ← a2]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (d'.1.map σ), q2, Matrix.mul_one, Matrix.mul_assoc _ _ (P.map M.k), ← q, ← Matrix.mul_assoc]
variable {t : X.Ω} {c : AnnulusChart X} {M : CompletedChartRing c} {z : Qb p} {W : c.Y} (a0 : X.ev W t - z ≠ 0)
include a0
theorem hd_of_solvesRepEquation {n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} {S η} {d : (Matrix (Fin n) (Fin n) M.A)ˣ} (f : S.Finite) (h : solvesRepEquation M ρ S d.1 η) :
    IsChartSolution t c M z ρ W (((X.ev W t - z : Qb p) : ℂ_[p])⁻¹ • (d.1 * η * d⁻¹.1).map (M.e W)) := by
  have a1 : ((X.ev W t - z : Qb p) : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 a0
  refine ⟨S, d, η, f, ((Matrix.isUnit_iff_isUnit_det _).1 (d.isUnit.map (M.e W).mapMatrix)).ne_zero, ?_, h⟩
  rw [smul_inv_smul₀ a1, ← Matrix.map_mul, Units.inv_mul_cancel_right]
theorem fixerSolution_pt (uk : OperatorCanonicalOnCircle) (hp : p ≠ 2) (g : c.g = Polynomial.X) {n m} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]} {ρ' : _ → Matrix (Fin m) (Fin m) ℂ_[p]}
    {P : Matrix (Fin m) (Fin n) ℂ_[p]} (hP : AutomorphismCondition X fun s => P * ρ s = ρ' s * P) {θ S' η'} {d' : (Matrix (Fin m) (Fin m) M.A)ˣ} (f' : S'.Finite)
    (h : IsChartSolution t c M z ρ W θ) (h' : solvesRepEquation M ρ' S' d'.1 η') : P * θ = (((X.ev W t - z : Qb p) : ℂ_[p])⁻¹ • (d'.1 * η' * d'⁻¹.1).map (M.e W)) * P := by
  have a1 : ((X.ev W t - z : Qb p) : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 a0
  obtain ⟨S, d, η, f, d0, e, h⟩ := h
  have k := congrArg (fun x => (d'.1 * x).map (M.e W)) (comparison_matrix_fixed_on_fixer uk hp g hP f f' h h').1
  have q : (P.map M.k).map (M.e W) = P := Matrix.ext fun i j => M.ek W _
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at k
  rw [Matrix.mul_assoc _ d, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul (L := P.map M.k), q, ← e, ← Matrix.mul_assoc] at k
  have u := Matrix.mul_nonsing_inv _ (Ne.isUnit d0)
  have k2 := congrArg (· * (d.map (M.e W))⁻¹) k
  simp only [Matrix.mul_assoc _ (d.map (M.e W)), u, Matrix.mul_one] at k2
  rw [Matrix.smul_mul, k2, Matrix.mul_smul, inv_smul_smul₀ a1]
end
section
variable (w : W0) (re : RestrictionSmallCharts) (he : FieldOnChart₂) (ck : CircleChartsWithDerivation) (rs : RestrictionToSmallCircles) (uk : OperatorCanonicalOnCircle) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t : X.Ω} {B J n} {ρ : _ → Matrix (Fin n) (Fin n) ℂ_[p]}
  (h : IsUnramifiedContinuousRep X t B J ρ) {V : X.ValuationRings} (hV : V ∈ X.PP t Bᶜ)
include w re he ck hp h hV
theorem isHiggsFieldAt_higgsField : IsHiggsFieldAt X t ρ V (th X t ρ V) := by
  obtain ⟨c, M, W, z, r, g, e, rfl, -, y, a0⟩ := exists_small_circle_chart_through_place ck w.2.2.2.2.2.2.2.2.2.2.2.2.1 hp h.1 h.2.1 hV one_pos
  obtain ⟨d, η, S, f, -, k⟩ := exists_unit_solvesRepEquation_near_one re he hp h M e y
  exact Classical.epsilon_spec ⟨_, ((ck p X hp t h.1).2.2 c z r g e).2.2.2.2 M n ρ W _ (hd_of_solvesRepEquation a0 f k)⟩
include rs uk
theorem fixerSolution_key {m} {ρ' : _ → Matrix (Fin m) (Fin m) ℂ_[p]} {P : Matrix (Fin n) (Fin m) ℂ_[p]} (hP : AutomorphismCondition X fun s => P * ρ' s = ρ s * P) {θ θ'} (a : IsHiggsFieldAt X t ρ V θ) (a' : IsHiggsFieldAt X t ρ' V θ') :
    P * θ' = θ * P := by
  obtain ⟨ε, e0, b⟩ := rs p X hp t n ρ V θ a
  obtain ⟨ε', e1, b'⟩ := rs p X hp t m ρ' V θ' a'
  obtain ⟨c, M, W, z, r, g, e, v, l, y, a0⟩ := exists_small_circle_chart_through_place ck w.2.2.2.2.2.2.2.2.2.2.2.2.1 hp h.1 h.2.1 hV (lt_min e0 e1)
  obtain ⟨d, η, S, f, -, k⟩ := exists_unit_solvesRepEquation_near_one re he hp h M e y
  have := fixerSolution_pt a0 uk hp g (P := 1) ⟨∅, Set.finite_empty, fun s _ => by simp⟩ f (b c M W z r g e v (l.trans (min_le_left _ _))) k
  rw [Matrix.one_mul, Matrix.mul_one] at this
  rw [this]
  exact fixerSolution_pt a0 uk hp g hP f (b' c M W z r g e v (l.trans (min_le_right _ _))) k
theorem hu_eq {θ} (a : IsHiggsFieldAt X t ρ V θ) : θ = th X t ρ V := by
  simpa using fixerSolution_key w re he ck rs uk hp h hV (P := 1) ⟨∅, Set.finite_empty, fun s _ => by simp⟩ (isHiggsFieldAt_higgsField w re he ck hp h hV) a
end
theorem firstAuxiliaryReduction_of_operatorCanonicalOnCircle : W0 → RestrictionSmallCharts → FieldOnChart₂ → CircleChartsWithDerivation → RestrictionToSmallCircles → OperatorCanonicalOnCircle → FirstAuxiliaryReduction := fun w re he ck rs uk _ _ _ hp _ _ _ _ _ h _ hV =>
  ⟨_, isHiggsFieldAt_higgsField w re he ck hp h hV, fun _ a => hu_eq w re he ck rs uk hp h hV a⟩
theorem hf1_of : W0 → RestrictionSmallCharts → FieldOnChart₂ → CircleChartsWithDerivation → RestrictionToSmallCircles → OperatorCanonicalOnCircle → ChartValueComparison := fun w re he ck rs uk _ _ _ hp _ _ _ _ _ h _ hV _ _ _ _ h' hP =>
  fixerSolution_key w re he ck rs uk hp h' hV hP (isHiggsFieldAt_higgsField w re he ck hp h' hV) (isHiggsFieldAt_higgsField w re he ck hp h hV)
end ProPGrothendieck.PadicSimpsonCocycles
