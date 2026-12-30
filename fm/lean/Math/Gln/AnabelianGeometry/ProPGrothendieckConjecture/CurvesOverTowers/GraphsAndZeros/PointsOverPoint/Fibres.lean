import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Topology Metric NormedSpace
open scoped Pointwise Classical
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A A₁ : CurveWithCusps X}
theorem lm_loc (p2 : p ≠ 2) {d : SheetWithZero 2 X} (h : IsPointOnSheet A d) (k : A.IsCoveringWithSameCusps A₁) {ι : Type} [Fintype ι] {s : ι → X.Au} (R : IsCosetRepresentativeSystem₂ A.J A₁.J s) :
    ∃ d₁ : ι → SheetWithZero 2 X, ∀ i, IsPointOnSheet A₁ (d₁ i) ∧ LiesOverPoint₃ A d (d₁ i) ∧ (d₁ i).P ⊆ d.P ∧ ∀ i', ∀ g ∈ A₁.J, ∀ W ∈ (d₁ i).P, g • W ∈ (d₁ i').P → i = i' := by
  obtain ⟨-, -, -, -, c, al0, nz, -⟩ := h
  have sh := al0.1
  have ⟨ht, hJ, v0, sh', _⟩ := sh
  have le := l1_le hJ
  have le1 := k.1.1.trans le
  obtain ⟨a₀, r, U, r0, r1, r2, u, eu, H⟩ := exists_disc_covering_splits p2 sh c k nz (fun i => (s i)⁻¹) fun i => inv_mem (R.1 i)
  choose β hβ using H
  have p1 := one_lt_prime_real₃ (p := p)
  have σ0 : (p : Qb p) ^ 2 * r ≠ 0 := mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) r0
  have s0 := norm_pos_iff.2 σ0
  have s2 : p * ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := by
    rw [norm_mul, norm_pow, norm_prime_padicAlgClosure, sq, mul_assoc, mul_inv_cancel_left₀ (by positivity)]; exact mul_le_of_le_one_left (norm_nonneg _) inv_prime_lt_one_real.le
  have s1 : ‖(p : Qb p) ^ 2 * r‖ ≤ ‖r‖ := le_trans (by nlinarith) s2
  obtain ⟨a, ha⟩ := denseRange_algebraMap_padicComplex.exists_dist_lt (d.z - ((p ^ 2 * r : Qb p) : ℂ_[p])) s0
  rw [dist_eq_norm, sub_right_comm, ← coe_Qb_eq_algebraMap] at ha
  have ns : ‖((p ^ 2 * r : Qb p) : ℂ_[p])‖ = ‖(p : Qb p) ^ 2 * r‖ := UniformSpace.Completion.norm_coe _
  have z0 : d.z - a ≠ 0 := fun o => by rw [o, zero_sub, norm_neg, ns] at ha; exact ha.false
  have z1 : ‖d.z - a‖ ≤ ‖(p : Qb p) ^ 2 * r‖ := sub_add_cancel (d.z - a) _ ▸ norm_add_le_of_norm_le_ultrametric₂ ha.le ns.le
  have aa : ‖a - a₀‖ ≤ ‖r‖ := by
    rw [← norm_algebraMap' ℂ_[p], map_sub, ← coe_Qb_eq_algebraMap, ← coe_Qb_eq_algebraMap]; simpa using ultrametric_norm_sub_le₂ r2 (z1.trans s1)
  have u1 i := smul_mem_sheetPlaces sh' le (inv_mem (R.1 i)) u
  have u2 i : X.ev ((s i)⁻¹ • U) (d.τ 1) = a₀ := (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {a₀}) (le (inv_mem (R.1 i))) ⟨u.1.1, u.1.2.1, eu⟩).2.2
  have Q i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1) ((s i)⁻¹ • U) r (β i)) : W ∈ d.P := (((Sh_recenter sh' (u1 i) r0 r1).2 W).1 (l2_sub p2 ht (Sh_recenter sh' (u1 i) r0 r1).1 (hβ i) k.1.1 w)).1
  choose V v1 v2 using fun i => ((hβ i).2.2.2.1 a (by rwa [u2, mem_closedBall_iff_norm])).2.1
  have S i := Sh_recenter (hβ i) (v1 i) r0 le_rfl
  have Q1 i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) (V i) r (β i)) := (((S i).2 W).1 (sheetPlaces_sub_const (v1 i).1.1 (v1 i).1.2.1 ▸ w)).1
  have al i : A₁.AllClassesExpandOnSheet (d.τ 1 - X.c a) (V i) (p ^ 2 * r) (β i) := allClassesExpand_of_sheet p2 ⟨transcendental_sub_const ht, fun g m => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (fixing_insert_sub_const.ge (le1 m))).1, by rw [ev_sub_const (v1 i).1.1 (v1 i).1.2.1, v2, sub_self], Sh_sub_c (S i).1 a,
    fun W w o => (not_mem_C_of_mem_Sp sh c (Q i W (Q1 i W w)) (k.2 ▸ o)).elim⟩
  have Q2 i W (w : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X (d.τ 1 - X.c a) (V i) (p ^ 2 * r) (β i)) := Q1 i W ((Sh_and_Sp_subset_of_norm_le (Sh_sub_c (S i).1 a) σ0 s1).2 w)
  obtain ⟨τ, t1, t0, t2⟩ := exists_compatible_roots_all_orders (d.τ 1 - X.c a)
  refine ⟨fun i => ⟨τ, β i, V i, p ^ 2 * r, 0, 0, 0, d.z - a⟩, fun i => ?_⟩
  simp only [IsPointOnSheet, LiesOverPoint₃, SheetWithZero.P, t1]
  refine ⟨⟨t2, t0, trivial, trivial, k.2 ▸ not_mem_C_of_mem_Sp sh c (Q i _ (v1 i)), al i, z1, z0⟩,
    ⟨1, one_mem _, a, rfl, by rw [one_smul]; exact fun W w => Q i W (Q2 i W w), sub_add_cancel _ _⟩, fun W w => Q i W (Q2 i W w), fun i' g m W w w' => ?_⟩
  have x := smul_mem_sheetPlaces (hβ i) le1 m (Q2 i W w)
  have x' := Q2 i' _ w'
  have y := Sh_recenter (hβ i) x r0 le_rfl
  have y' := Sh_recenter (hβ i') x' r0 le_rfl
  obtain ⟨g', m', e'⟩ := exists_smul_eq_of_ev_eq ht (hβ i') ((y'.2 _).1 (l2_sub p2 ht y'.1 y.1 le_rfl ((y.2 _).2 ⟨(hβ i).2.1, by
    rw [norm_div, norm_sub_rev, ← norm_div]; exact norm_ev_sub_div_le_one (hβ i) x.1⟩))).1 (hβ i').2.1 ((u2 i).trans (u2 i').symm)
  have := mem_J_of_smul_eq_of_mem_Sp sh c k (u1 i) ((s i)⁻¹ * s i' * g') (mul_mem (le (mul_mem (inv_mem (R.1 i)) (R.1 i'))) (le1 m')) (by rw [mul_smul, e', mul_smul, smul_inv_smul])
  exact (R.2 _ (R.1 i')).unique ((Subgroup.mul_mem_cancel_right _ m').1 this) (by simp)
end ProPGrothendieck.CurvesOverTowers
