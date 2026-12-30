import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.One

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Specialise
open Filter Topology Family MumfordTateTateForms.LG

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {x : Quarter g → ℂ} {α : Type*} {F : Filter α}

variable (g) in
def nullCone : Set (Quarter g → ℂ) := {x | ∃ Ω, IsPeriodMatrix Ω ∧ ∃ c : ℂ, x = c • null Ω}

theorem exists_coord_ne_zero (h : IsPeriodMatrix Ω) (y) (β : Quarter g) :
    ∃ δ, coord Ω y (β + δ + δ) ≠ 0 := thetaCoordinate_eq_coord Ω ▸ (PeriodBoundSiegelFamilies.sup g Ω h y).1 β

theorem continuousAt_coord (h : IsPeriodMatrix Ω) (y) (β : Quarter g) :
    ContinuousAt (fun u : Matrix (Fin g) (Fin g) ℂ × (Fin (g + g) → ℝ) => coord u.1 u.2 β) (Ω, y) := by
  simpa only [x0_eq_coord] using LevelRing.B.cont2 h β y

theorem tendsto_coord (h : IsPeriodMatrix Ω) {u : α → Matrix (Fin g) (Fin g) ℂ}
    (hu : Tendsto u F (𝓝 Ω)) (y) (β : Quarter g) :
    Tendsto (fun k => coord (u k) y β) F (𝓝 (coord Ω y β)) := by
  have := (continuousAt_coord h y β).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  exact this

theorem eq_zero_of_deriv_null (h : IsPeriodMatrix Ω) {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsSymm) {c : ℂ}
    (H : ∀ β, deriv (fun t : ℂ => null (Ω + t • W) β) 0 = c * null Ω β) : W = 0 :=
  PeriodBoundSiegelFamilies.imm g Ω W c h hW (by simpa only [thetaNull_eq_null] using H)

theorem aeval_eq_zero_of_mem_nullCone {P} (hP : P ∈ LevelRing.IX g) (hx : x ∈ nullCone g) :
    MvPolynomial.aeval x P = 0 := by
  obtain ⟨⟨⟨e, he⟩, hP⟩, Ω, h, c, rfl⟩ := And.intro hP hx
  rw [← mul_zero (c ^ e), ← hP Ω h, thetaNull_eq_null]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← he.degree_eq_sum_deg_support hd]
  ring

theorem mem_nullCone_of_relations
    (h : ∀ P : MvPolynomial (Quarter g) (algebraicClosure ℚ ℂ),
      (∀ y ∈ nullCone g, MvPolynomial.aeval y P = 0) → MvPolynomial.aeval x P = 0)
    (hx : ∀ β, ∃ δ, x (β + δ + δ) ≠ 0) : x ∈ nullCone g := by
  obtain ⟨Ω, c, hΩ, e⟩ := PeriodBoundSiegelFamilies.mod g x
    (fun e P he hP => h P fun _ => aeval_eq_zero_of_mem_nullCone ⟨⟨e, he⟩, hP⟩) hx
  exact ⟨Ω, hΩ, c, thetaNull_eq_null Ω ▸ e⟩

theorem mem_nullCone_of_closure (h : x ∈ closure (nullCone g)) (hx : ∀ β, ∃ δ, x (β + δ + δ) ≠ 0) :
    x ∈ nullCone g := by
  refine mem_nullCone_of_relations (fun P hP => (isClosed_eq ?_ continuous_const).closure_subset_iff.2
    (show _ ⊆ {y : Quarter g → ℂ | MvPolynomial.aeval y P = 0} from hP) h) hx
  simpa only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map] using MvPolynomial.continuous_eval _

theorem eventually_exists_period (h : IsPeriodMatrix Ω) {c : ℂ} (hc : c ≠ 0) {U} (hU : U ∈ 𝓝 Ω) :
    ∀ᶠ x in 𝓝 (c • null Ω), x ∈ nullCone g → ∃ Ω' ∈ U, IsPeriodMatrix Ω' ∧ ∃ a : ℂ, x = a • null Ω' := by
  have H := LevelRing.opnRow_of LevelRing.stk PeriodBoundSiegelFamilies.sup (LevelRing.fixRow_of LevelRing.stk) PeriodBoundSiegelFamilies.ends PeriodBoundSiegelFamilies.tor PeriodBoundSiegelFamilies.mod g Ω h U hU
  simp only [thetaNull_eq_null] at H
  have h0 : null Ω ≠ 0 := (exists_coord_ne_zero h 0 0).elim fun _ k => Function.ne_iff.2 ⟨_, k⟩
  filter_upwards [((continuous_const_smul c⁻¹).tendsto' _ _ (inv_smul_smul₀ hc _)).eventually
    (H.and (eventually_ne_nhds h0))] with x ⟨H, h0⟩ ⟨Ω₁, h₁, b, e⟩
  obtain ⟨Ω', hU, h', a, e⟩ := H ⟨h0, by
    rintro _ ⟨P, hP, rfl⟩
    rw [MvPolynomial.eval_map]
    exact aeval_eq_zero_of_mem_nullCone hP ⟨Ω₁, h₁, c⁻¹ * b, by rw [e, mul_smul]⟩⟩
  exact ⟨Ω', hU, h', c * a, by rw [mul_smul, ← e, smul_inv_smul₀ hc]⟩

theorem exists_tendsto_period (h : IsPeriodMatrix Ω) {c : ℂ} (hc : c ≠ 0) {y : α → Quarter g → ℂ}
    (hy : Tendsto y F (𝓝 (c • null Ω))) :
    ∃ u : α → Matrix (Fin g) (Fin g) ℂ, Tendsto u F (𝓝 Ω) ∧
      ∀ k, IsPeriodMatrix (u k) ∧ (y k ∈ nullCone g → ∃ a : ℂ, y k = a • null (u k)) := by
  let _ : MetricSpace (Matrix (Fin g) (Fin g) ℂ) := inferInstanceAs (MetricSpace (Fin g → Fin g → ℂ))
  let S (k) := {Ω' | IsPeriodMatrix Ω' ∧ (y k ∈ nullCone g → ∃ a : ℂ, y k = a • null Ω')}
  have (k : α) : ∃ u ∈ S k, dist Ω u ≤ Metric.infDist Ω (S k) + dist (y k) (c • null Ω) := by
    by_cases e : Ω ∈ S k
    · exact ⟨Ω, e, (dist_self Ω).trans_le (add_nonneg Metric.infDist_nonneg dist_nonneg)⟩
    obtain ⟨⟨Ω', h', H⟩, e⟩ := Classical.not_imp.1 (not_and.1 e h)
    exact ((Metric.infDist_lt_iff (s := S k) ⟨Ω', h', fun _ => H⟩).1
      (lt_add_of_pos_right _ (dist_pos.2 (not_exists.1 e c)))).imp fun _ => And.imp_right le_of_lt
  choose u hu hd using this
  refine ⟨u, Metric.tendsto_nhds.2 fun ε hε => ?_, hu⟩
  filter_upwards [hy.eventually (eventually_exists_period h hc (Metric.ball_mem_nhds Ω (half_pos hε))),
    Metric.tendsto_nhds.1 hy _ (half_pos hε)] with k H hk
  obtain ⟨Ω', hS, hΩ'⟩ : ∃ Ω' ∈ S k, dist Ω' Ω < ε / 2 := by
    by_cases e : y k ∈ nullCone g
    · exact (H e).imp fun _ H => ⟨⟨H.2.1, fun _ => H.2.2⟩, H.1⟩
    · exact ⟨Ω, ⟨h, fun H => (e H).elim⟩, by simpa⟩
  linarith [hd k, Metric.infDist_le_dist_of_mem (x := Ω) hS, dist_comm Ω Ω', dist_comm Ω (u k)]

end MainClauses.AnabelianReciprocity.ProP.Index.Specialise
