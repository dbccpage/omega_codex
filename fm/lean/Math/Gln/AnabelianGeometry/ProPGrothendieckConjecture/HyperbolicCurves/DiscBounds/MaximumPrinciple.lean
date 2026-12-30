import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.DiscConnected
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Metric Filter
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t b b' f : X.Ω} {B : Set (Qb p)} {J J' : Set X.Au} {V : X.ValuationRings} {ρ r : Qb p}
theorem s0_val (h : IsSheetOverDisc X t B J V ρ b) : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), b ∈ W ∧ (‖X.ev W b‖ < 1 ∨ ‖X.ev W b - 1‖ < 1) :=
  fun W m => (h.2.2.2.1 _ m.2.2).2.2 W ⟨m.1, m.2.1, rfl⟩
theorem s0_two {x y : Qb p} (h : ‖x‖ < 1 ∨ ‖x - 1‖ < 1) (k : ‖y‖ < 1 ∨ ‖y - 1‖ < 1) : ‖x * y‖ < 1 ∨ ‖x - 1‖ < 1 ∧ ‖y - 1‖ < 1 := by
  rw [norm_mul]
  rcases h with h | h
  · exact .inl (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (k.elim le_of_lt fun k => (s0_one k).le))
  · exact k.imp (fun k => by rwa [s0_one h, one_mul]) fun k => ⟨h, k⟩
theorem mem_sheet_mul_iff (h : IsSheetOverDisc X t B J V ρ b) (k : IsSheetOverDisc X t B J' V ρ b') {W} : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (b * b') ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' := by
  refine ⟨fun ⟨m, l⟩ => ?_, fun ⟨⟨m, l⟩, _, l'⟩ => ⟨m, ?_⟩⟩ <;> rw [place_ev_mul m.1 (s0_val h W m).1 (s0_val k W m).1] at *
  · exact ((s0_two (s0_val h W m).2 (s0_val k W m).2).resolve_left (s0_one l).not_lt).imp (⟨m, ·⟩) (⟨m, ·⟩)
  · exact s0_m1 l l'
theorem sh_map_of_normalises (h : IsSheetOverDisc X t B J V ρ b) {s : X.Au} (st : s t = t) (sV : s • V = V) (j1 : ∀ g ∈ J, s * g * s⁻¹ ∈ J) (j2 : ∀ g ∈ J, s⁻¹ * g * s ∈ J) : IsSheetOverDisc X t B J V ρ (s b) := by
  have e0 : ∀ s : X.Au, s t = t → ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → t ∈ W → t ∈ s • W ∧ X.ev (s • W) t = X.res s (X.ev W t) := fun s st W v m =>
    ⟨st ▸ apply_mem_smul_valuationSubring_iff.2 m, by rw [← ev_smul_apply_eq_res_ev v s m, st]⟩
  have bl : ∀ s : X.Au, s t = t → s • V = V → ∀ z ∈ closedBall (X.ev V t) ‖ρ‖, X.res s z ∈ closedBall (X.ev V t) ‖ρ‖ := fun s st sV z m => by
    have := (e0 s st V h.2.1.1.1 h.2.1.1.2.1).2
    rw [sV] at this
    rwa [mem_closedBall_iff_norm, this, ← map_sub, norm_padicAbsGaloisGroup_apply, ← mem_closedBall_iff_norm]
  have dd : ∀ s : X.Au, s t = t → s • V = V → ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), s • W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖) := fun s st sV W m =>
    ⟨Pl_smul_valuationSubring m.1 s, (e0 s st W m.1 m.2.1).1, (e0 s st W m.1 m.2.1).2 ▸ bl s st sV _ m.2.2⟩
  have st' : s⁻¹ t = t := (congrArg s.symm st).symm.trans (s.symm_apply_apply t)
  have sV' : s⁻¹ • V = V := inv_smul_eq_iff.2 sV.symm
  have nv : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), s b ∈ s • W ∧ ‖X.ev (s • W) (s b)‖ = ‖X.ev W b‖ ∧ ‖X.ev (s • W) (s b) - 1‖ = ‖X.ev W b - 1‖ := fun W m => by
    rw [ev_smul_apply_eq_res_ev m.1 s (s0_val h W m).1, norm_padicAbsGaloisGroup_apply, ← norm_padicAbsGaloisGroup_apply (X.res s) (X.ev W b - 1), map_sub, map_one]
    exact ⟨apply_mem_smul_valuationSubring_iff.2 (s0_val h W m).1, rfl, rfl⟩
  have up : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, s • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (s b) := fun W m => ⟨dd s st sV W m.1, (nv W m.1).2.2 ▸ m.2⟩
  have dn : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ (s b), s⁻¹ • W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := fun W m => ⟨dd _ st' sV' W m.1, by
    rw [← (nv _ (dd _ st' sV' W m.1)).2.2, smul_inv_smul]; exact m.2⟩
  refine ⟨h.1, by simpa only [sV] using up V h.2.1, fun g m => ?_, fun z m => ⟨(h.2.2.2.1 z m).1, ?_, fun W u => ?_⟩, fun g m W u u' => ?_⟩
  · simpa using congrArg s (h.2.2.1 _ (j2 g m))
  · obtain ⟨W, u, e⟩ := (h.2.2.2.1 _ (bl _ st' sV' z m)).2.1
    exact ⟨_, up W u, by rw [(e0 s st W u.1.1 u.1.2.1).2, e, map_inv]; exact (X.res s).apply_symm_apply z⟩
  · have k := dd _ st' sV' W ⟨u.1, u.2.1, u.2.2 ▸ m⟩
    have := nv _ k
    rw [smul_inv_smul] at this
    exact ⟨this.1, this.2.1 ▸ this.2.2 ▸ (s0_val h _ k).2⟩
  · obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 m
    have := j1 _ (h.2.2.2.2 (s⁻¹ * g * s) (mem_Fx_insert_Cs_iff.2 ⟨by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, st, a1, st'], fun a => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← c_res_eq_apply_c, a2, c_res_eq_apply_c]; exact s.symm_apply_apply _⟩) _ (dn W u) (by
      rw [mul_smul, smul_inv_smul, mul_smul]; exact dn _ u'))
    simpa [mul_assoc] using this
variable (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (h : IsSheetOverDisc X t B J V ρ b)
include hp ht h
theorem s0_int (k : IsSheetOverDisc X t B J' V ρ b') : IsSheetOverDisc X t B (J ∩ J') V ρ (b * b') := by
  have y : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖ρ‖), b * b' ∈ W ∧ (‖X.ev W (b * b')‖ < 1 ∨ ‖X.ev W (b * b') - 1‖ < 1) := fun W m => by
    rw [place_ev_mul m.1 (s0_val h W m).1 (s0_val k W m).1]
    exact ⟨mul_mem (s0_val h W m).1 (s0_val k W m).1, (s0_two (s0_val h W m).2 (s0_val k W m).2).imp_right fun a => s0_m1 a.1 a.2⟩
  have v := (mem_sheet_mul_iff h k).2 ⟨h.2.1, k.2.1⟩
  refine ⟨h.1, v, fun s m => by rw [map_mul, h.2.2.1 s m.1, k.2.2.1 s m.2], fun z m => ⟨(h.2.2.2.1 z m).1, ?_, fun W u => y W ⟨u.1, u.2.1, u.2.2 ▸ m⟩⟩, fun s m W u u' => ?_⟩
  · obtain ⟨W, a, e, l⟩ := exists_place_over_disc_norm_ev_sub_one_lt hp ht h.1 y v.1 v.2 m
    exact ⟨W, ⟨a, l⟩, e⟩
  · rw [mem_sheet_mul_iff h k] at u u'
    exact ⟨h.2.2.2.2 s m W u.1 u'.1, k.2.2.2.2 s m W u.2 u'.2⟩
theorem s0_sub (k : IsSheetOverDisc X t B J V ρ b') : PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ⊆ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' := fun W m => by
  obtain ⟨U, u, e⟩ := ((s0_int hp ht h k).2.2.2.1 _ m.1.2.2).2.1
  obtain ⟨s, hs, rfl⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 _).2 U ⟨u.1.1, u.1.2.1, e⟩ W ⟨m.1.1, m.1.2.1, rfl⟩
  rw [mem_sheet_mul_iff h k] at u
  have := ev_smul_apply_of_fixes_c u.1.1.1 (mem_Fx_insert_Cs_iff.1 hs).2 (s0_val k U u.1.1).1
  rw [k.2.2.1 s (h.2.2.2.2 s hs U u.1 m)] at this
  exact ⟨m.1, this ▸ u.2.2⟩
theorem s0_max {M : ℝ} (r0 : r ≠ 0) (le : ‖r‖ ≤ ‖ρ‖) (y : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b, f ∈ W ∧ (‖X.ev W t - X.ev V t‖ = ‖r‖ → ‖X.ev W f‖ ≤ M)) :
    ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b, ‖X.ev W f‖ ≤ M := by
  have vl := fun W m => s0_val h W (PP_mono (closedBall_subset_closedBall le) m)
  have M0 : 0 ≤ M := by
    obtain ⟨W, u, e⟩ := (h.2.2.2.1 (X.ev V t + r) (by simpa using le)).2.1
    exact (norm_nonneg _).trans ((y W ⟨⟨u.1.1, u.1.2.1, by simp [e]⟩, u.2⟩).2 (by simp [e]))
  obtain ⟨β, hβ⟩ : ∃ β, ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → b ∈ W → β ∈ W ∧ (‖X.ev W b‖ = 1 → ‖X.ev W β‖ = 1) ∧ (‖X.ev W b‖ < 1 → β * f ∈ W) := by
    by_cases hb : IsAlgebraic (Qb p) b
    · obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 hb
      have := s0_one h.2.1.2
      rw [placeValue_const h.2.1.1.1] at this
      exact ⟨1, fun W v _ => ⟨one_mem _, fun _ => by rw [placeValue_one v, norm_one], fun l => absurd this (placeValue_const v a ▸ l).ne⟩⟩
    · exact s0_den hb f
  have g : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖r‖), β * f ∈ W := fun W m =>
    (vl W m).2.elim (hβ W m.1 (vl W m).1).2.2 fun l => mul_mem (hβ W m.1 (vl W m).1).1 (y W ⟨m, l⟩).1
  obtain ⟨U, -, -, hU⟩ := exists_norm_eval_max_on_circle hp ht r0 g
  obtain ⟨T, mT, -, hT⟩ := exists_norm_eval_max_on_circle hp ht r0 fun W m => mul_mem (vl W m).1 (sub_mem (one_mem _) (vl W m).1)
  have e1 : ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖r‖), ‖X.ev W (b * (1 - b))‖ = ‖X.ev W b‖ * ‖1 - X.ev W b‖ := fun W m => by
    rw [place_ev_mul m.1 (vl W m).1 (sub_mem (one_mem _) (vl W m).1), place_ev_sub m.1 (one_mem _) (vl W m).1, placeValue_one m.1, norm_mul]
  have e2 : ∀ x : Qb p, ‖x‖ < 1 → ‖1 - x‖ = 1 := fun x l => s0_one (by simpa using l)
  have θ1 : ‖X.ev T (b * (1 - b))‖ < 1 := by
    rw [e1 T mT]
    exact (vl T mT).2.elim (fun l => by rwa [e2 _ l, mul_one]) fun l => by rwa [s0_one l, one_mul, norm_sub_rev]
  have e3 : ∀ n, ∀ W ∈ X.PP t (closedBall (X.ev V t) ‖r‖), ‖X.ev W (b ^ n * (β * f))‖ = ‖X.ev W b‖ ^ n * ‖X.ev W (β * f)‖ := fun n W m => by
    rw [place_ev_mul m.1 (pow_mem (vl W m).1 n) (g W m), place_ev_pow m.1 (vl W m).1, norm_mul, norm_pow]
  have e4 : ∀ n, ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V r b, ‖X.ev W (b ^ n * (β * f))‖ = ‖X.ev W f‖ := fun n W m => by
    have := hβ W m.1.1 (vl W m.1).1
    rw [e3 n W m.1, place_ev_mul m.1.1 this.1 (y W m).1, norm_mul, this.2.1 (s0_one m.2), s0_one m.2, one_pow, one_mul, one_mul]
  intro W m
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) θ1).mul_const ‖X.ev U (β * f)‖).max (tendsto_const_nhds (x := M))
  rw [zero_mul, max_eq_right M0] at lim
  refine ge_of_tendsto' lim fun n => ?_
  obtain ⟨Z, mZ, eZ, hZ⟩ := exists_norm_eval_max_on_circle hp ht r0 fun W m => mul_mem (pow_mem (vl W m).1 n) (g W m)
  refine (e4 n W m ▸ hZ W m.1).trans ((vl Z mZ).2.elim (fun l => le_max_of_le_left ?_) fun l => le_max_of_le_right (e4 n Z ⟨mZ, l⟩ ▸ (y Z ⟨mZ, l⟩).2 eZ))
  have := hT Z mZ
  rw [e1 Z mZ, e2 _ l, mul_one] at this
  rw [e3 n Z mZ]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) this n) (hU Z mZ) (norm_nonneg _) (by positivity)
end
theorem s0_of (_hR : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.GeneratorsAndCharacterOnLine) : ProPGrothendieck.HyperbolicCurves.S0 := by
  intro p _ X hp Q _ _ _ _ _ _ A N Δ V ρ b h hΔ
  have ht := A.mp.rc.1
  refine ⟨?_, fun b' k => (s0_sub hp ht k h).antisymm (s0_sub hp ht h k), fun N' b' k => ?_, fun f _ r M r0 le y W m => s0_max hp ht h r0 le (fun U u => ?_) W m⟩
  · have fin : {g | ∃ s ∈ Δ, s b = g}.Finite := (finite_orbit_Fx_singleton ev_holds₂ hp ht b).subset fun g ⟨s, m, e⟩ => ⟨s, mem_Fx_iff_forall_apply_eq.2 fun x u => u ▸ (hΔ s m).1, e⟩
    refine ⟨∏ g ∈ fin.toFinset, g, Finset.prod_induction_nonempty _ (A.LayerPlaceCondition N.toSubgroup V ρ) (fun x y a c => ?_) ⟨b, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩ fun g u => ?_, fun s m => ?_⟩
    · have := s0_int hp ht a c
      rwa [Set.inter_self] at this
    · obtain ⟨s, m, rfl⟩ := fin.mem_toFinset.1 u
      exact sh_map_of_normalises h (hΔ s m).1 (hΔ s m).2.1 (hΔ s m).2.2.2 (hΔ _ (inv_mem m)).2.2.2
    · rw [map_prod]
      refine Finset.prod_equiv s.toEquiv (fun g => ?_) fun _ _ => rfl
      simp only [Set.Finite.mem_toFinset]
      exact ⟨fun ⟨u, a, e⟩ => ⟨s * u, mul_mem m a, congrArg s e⟩, fun ⟨u, a, e⟩ => ⟨s⁻¹ * u, mul_mem (inv_mem m) a, (congrArg s.symm e).trans (s.symm_apply_apply g)⟩⟩
  · have := s0_int hp ht h k
    rwa [show A.LayerAutomorphismSet N.toSubgroup ∩ A.LayerAutomorphismSet N'.toSubgroup = A.LayerAutomorphismSet (N.toSubgroup ⊓ N'.toSubgroup) from Set.ext fun s => and_and_left.symm] at this
  · exact y ⟨U, u.1.1, u.1.2.1, (h.2.2.2.1 _ (closedBall_subset_closedBall le u.1.2.2)).1⟩ u
end ProPGrothendieck.HyperbolicCurves
