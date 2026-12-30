import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.NormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.SeparatingElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.OpenCocycle

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au} {n : ℕ} {r : X.Au → Matrix (Fin n) (Fin n) ℂ_[p]} {V W : X.ValuationRings}
theorem sub_const_ne_zero_of_transcendental₂ (ht : Transcendental (Qb p) t) (a : Qb p) : t - X.c a ≠ 0 := fun e => ht (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, (sub_eq_zero.1 e).symm⟩)
theorem valuation_le_parameter_of_unramified (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J r) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (m : W ∈ X.PP t Bᶜ) {w : X.Ω} (f : ∀ s ∈ J, s w = w) (l : W.valuation w < 1) :
    W.valuation w ≤ W.valuation (t - X.c (X.ev W t)) := by
  have le := re_le h hJ
  have g : AutomorphismCondition X (· ∈ J) := (h.2.2.2.2.2.1 1 one_pos).imp fun S a => ⟨a.1, fun s b => (a.2 s b).1⟩
  obtain ⟨-, L, -, e1, e2, -⟩ := (km p X hp).2.2 t J h.1 le g
  have mem : ∀ x, (∀ s ∈ J, s x = x) → x ∈ L := fun x a => by rw [← SetLike.mem_coe, e2]; exact a
  have tL : t ∈ L := mem t fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1
  obtain ⟨⟨u, hu⟩, -, q⟩ := cg p X hp L t tL h.1 (e1 ▸ g) W m.1
  obtain ⟨-, q1, q2⟩ := q u hu
  have pL : t - X.c (X.ev W t) ∈ L := sub_mem tL (L.algebraMap_mem _)
  obtain ⟨k, hk⟩ := q1 _ pL (sub_const_ne_zero_of_transcendental₂ h.1 _)
  have lt := valuation_sub_placeValue_lt_one m.1 m.2.1
  have k0 : 0 < k := not_le.1 fun o => by
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat o
    rw [hk, zpow_neg, zpow_natCast] at lt
    have u0 : W.valuation u ≠ 0 := by simpa using (q u hu).1
    exact lt.not_ge ((one_le_inv₀ (pow_pos (zero_lt_iff.2 u0) j)).2 (pow_le_one' hu.2.1.le j))
  lift k to ℕ using k0.le
  rw [zpow_natCast] at hk
  have := ((q2 _ pL k hk).2 (by omega)).1
  rw [Subgroup.relIndex_eq_one.2] at this
  · rw [hk, ← this, pow_one]; exact hu.2.2 w (mem w f) l
  · intro s ⟨a, b⟩
    obtain ⟨a1, a2⟩ := mem_Fx_insert_Cs_iff.1 a
    rw [map_sub, a2, sub_left_inj] at a1
    exact ⟨e1 ▸ (h.2.2.2.2.2.2 W m s (mem_Fx_insert_Cs_iff.2 ⟨a1, a2⟩) b).1, b⟩
theorem div_mem_iff_valuation_le {f g : X.Ω} (g0 : g ≠ 0) : f / g ∈ W ↔ W.valuation f ≤ W.valuation g := by
  rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa))]
theorem mem_smul_and_ev_smul_eq_of_fixed {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (v : IsPlaceTrivialOnConstants ℚ_[p] W) {f : X.Ω} (e : s f = f) (m : f ∈ W) : f ∈ s • W ∧ X.ev (s • W) f = X.ev W f := by
  have a := (apply_mem_smul_valuationSubring_iff (s := s)).2 m
  have b := ev_smul_apply_of_fixes_c v (mem_Fx_insert_Cs_iff.1 hs).2 m
  rw [e] at a b
  exact ⟨a, b⟩
theorem smul_mem_sp_of_sh_of_le_fx_insert {ρ : Qb p} {b : X.Ω} (h : IsSheetOverDisc X t B J V ρ b) (le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) {s : X.Au} (hs : s ∈ J) (m : W ∈ SheetPlacesOverDisc X t V ρ b) : s • W ∈ SheetPlacesOverDisc X t V ρ b :=
  ⟨smul_mem_PP_of_mem_Fx_insert_Cs (le hs) m.1, by
    rw [(mem_smul_and_ev_smul_eq_of_fixed (le hs) m.1.1 (h.2.2.1 s hs) ((h.2.2.2.1 _ m.1.2.2).2.2 W ⟨m.1.1, m.1.2.1, rfl⟩).1).2]; exact m.2⟩
theorem mem_pp_compl_of_mem_sp {ρ : Qb p} {b : X.Ω} (h : IsSheetOverDisc X t B J V ρ b) (m : W ∈ SheetPlacesOverDisc X t V ρ b) : W ∈ X.PP t Bᶜ := ⟨m.1.1, m.1.2.1, (h.2.2.2.1 _ m.1.2.2).1⟩
theorem simple_zero_of_norm_lower_bound (ev : PlaceValuesAndConjugacy) (km : KummerCocyclesFixedFields) (cg : InertiaGeneration) (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J r) (hJ : J ≤ X.PointwiseFixingSubgroup {t}) {ρ : Qb p} {b G : X.Ω} {η : ℝ} (sh : IsSheetOverDisc X t B J V ρ b) (e0 : 0 < η)
    (g1 : ∀ s ∈ J, s G = G) (g2 : ∀ W ∈ X.PP t Bᶜ, G ∈ W) (lo : ∀ W ∈ SheetPlacesOverDisc X t V ρ b, η * ‖X.ev W t - X.ev V t‖ ≤ ‖ρ‖ ^ 2 * ‖X.ev W G‖) : (t - X.c (X.ev V t)) / G ∈ V := by
  by_contra o
  have le := re_le h hJ
  have v := sh.2.1.1.1
  have tv := sh.2.1.1.2.1
  have z := inv_mem_and_ev_inv_eq_zero_of_notMem v o
  rw [inv_div] at z
  have r0 := norm_pos_iff.2 sh.1
  have bm : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), b ∈ W ∧ _ := fun W m => (sh.2.2.2.1 _ m.2.2).2.2 W ⟨m.1, m.2.1, rfl⟩
  obtain ⟨A, hA⟩ := (((finite_orbit_Fx_singleton ev hp h.1 b).image (X.ev V)).inter_of_left {a | ‖a‖ < 1}).exists_finset_coe
  obtain ⟨β, hβ⟩ : ∃ β, β = ∏ a ∈ A, (b - X.c a) := ⟨_, rfl⟩
  have b1 : ∀ s ∈ J, s β = β := fun s a => by
    rw [hβ, map_prod]; exact Finset.prod_congr rfl fun _ _ => by rw [map_sub, sh.2.2.1 s a, (mem_Fx_insert_Cs_iff.1 (le a)).2]
  have b2 : ∀ W ∈ X.PP t (Metric.closedBall (X.ev V t) ‖ρ‖), β ∈ W ∧ X.ev W β = ∏ a ∈ A, (X.ev W b - a) := fun W m => by
    have k : ∀ a ∈ A, b - X.c a ∈ W := fun a _ => sub_mem (bm W m).1 (c_mem_valuationSubring m.1 a)
    rw [hβ, place_ev_prod m.1 _ _ k]
    exact ⟨prod_mem k, Finset.prod_congr rfl fun a _ => by rw [place_ev_sub m.1 (bm W m).1 (c_mem_valuationSubring m.1 a), placeValue_const m.1]⟩
  obtain ⟨K, hK⟩ := NormedField.exists_lt_norm (Qb p) (‖ρ‖ ^ 2 / η)
  have E := eventually_norm_lt_one_of_vanishing_on_fibre h.1 v tv (f := X.c K * (β * β * (G / (t - X.c (X.ev V t))))) fun s hs => by
    have m := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem hs) sh.2.1.1
    have mz : X.ev (s⁻¹ • V) t = X.ev V t := (smul_mem_PP_of_mem_Fx_insert_Cs (Z := {X.ev V t}) (inv_mem hs) ⟨v, tv, rfl⟩).2.2
    have tr : ∀ f ∈ s⁻¹ • V, s f ∈ V ∧ X.ev V (s f) = X.ev (s⁻¹ • V) f := fun f k => by
      have := ev_smul_apply_of_fixes_c m.1 (mem_Fx_insert_Cs_iff.1 hs).2 k
      rw [smul_inv_smul] at this
      exact ⟨by simpa using mem_smul_valuationSubring_iff_inv_apply_mem.1 k, this⟩
    suffices k : β * β * (G / (t - X.c (X.ev V t))) ∈ s⁻¹ • V ∧ X.ev (s⁻¹ • V) (β * β * (G / (t - X.c (X.ev V t)))) = 0 by
      have := tr _ (mul_mem (c_mem_valuationSubring m.1 K) k.1)
      exact ⟨this.1, by rw [this.2, place_ev_c_mul m.1 K k.1, k.2, mul_zero]⟩
    have bb := (b2 _ m).1
    rcases (bm _ m).2 with q | q
    · have mB : s⁻¹ • V ∈ X.PP t Bᶜ := ⟨m.1, m.2.1, (sh.2.2.2.1 _ m.2.2).1⟩
      have z' : X.ev (s⁻¹ • V) β = 0 := by
        rw [(b2 _ m).2]
        refine Finset.prod_eq_zero (i := X.ev (s⁻¹ • V) b) ?_ (sub_self _)
        rw [← Finset.mem_coe, hA]
        exact ⟨⟨_, ⟨s, mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 hs).1, rfl⟩, (tr b (bm _ m).1).2⟩, q⟩
      have d := mul_mem ((div_mem_iff_valuation_le (sub_const_ne_zero_of_transcendental₂ h.1 _)).2 (valuation_le_parameter_of_unramified km cg hp h hJ mB b1 ((ev_eq_zero_iff_valuation_lt_one m.1 bb).1 z'))) (g2 _ mB)
      rw [mz] at d
      rw [show ∀ x : X.Ω, β * β * (G / x) = β * (β / x * G) from fun x => by ring, place_ev_mul m.1 bb d, z', zero_mul]
      exact ⟨mul_mem bb d, rfl⟩
    · have j : s⁻¹ ∈ J := sh.2.2.2.2 _ (inv_mem hs) V sh.2.1 ⟨m, q⟩
      have d := mem_smul_and_ev_smul_eq_of_fixed (inv_mem hs) v (by rw [map_div₀, map_sub, g1 _ j, (mem_Fx_insert_Cs_iff.1 (le j)).1, (mem_Fx_insert_Cs_iff.1 (le j)).2]) z.1
      rw [place_ev_mul m.1 (mul_mem bb bb) d.1, d.2, z.2, mul_zero]
      exact ⟨mul_mem (mul_mem bb bb) d.1, rfl⟩
  obtain ⟨y, ⟨y1, y2⟩, y3⟩ := (((E.and (Metric.closedBall_mem_nhds _ r0)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {X.ev V t}ᶜ))).exists
  obtain ⟨W, w, rfl⟩ := (sh.2.2.2.1 y y2).2.1
  have m := w.1
  have bb := (b2 _ m).1
  have e : X.ev W (t - X.c (X.ev V t)) = X.ev W t - X.ev V t := by rw [place_ev_sub m.1 m.2.1 (c_mem_valuationSubring m.1 _), placeValue_const m.1]
  have y4 : X.ev W t - X.ev V t ≠ 0 := sub_ne_zero.2 y3
  have d := div_mem_and_ev_div m.1 (g2 _ (mem_pp_compl_of_mem_sp sh w)) (sub_mem m.2.1 (c_mem_valuationSubring m.1 _)) (e ▸ y4)
  have l := (y1 W ⟨m.1, m.2.1, rfl⟩).2
  rw [place_ev_c_mul m.1 K (mul_mem (mul_mem bb bb) d.1), place_ev_mul m.1 (mul_mem bb bb) d.1, place_ev_mul m.1 bb bb, d.2, e, norm_mul, norm_mul, norm_mul, norm_div] at l
  have u : 1 ≤ ‖X.ev W β‖ := by
    rw [(b2 _ m).2, norm_prod]
    refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun a k => one_le_norm_of_norm_sub_one_lt_one ?_
    rw [← Finset.mem_coe, hA] at k
    rw [sub_right_comm, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt w.2 (by rw [norm_neg]; exact k.2))
  have y5 := norm_pos_iff.2 y4
  have i : η / ‖ρ‖ ^ 2 ≤ ‖X.ev W G‖ / ‖X.ev W t - X.ev V t‖ := by rw [div_le_div_iff₀ (by positivity) y5, mul_comm ‖X.ev W G‖]; exact lo W w
  refine l.not_ge (le_trans (le_of_eq ?_) (mul_le_mul hK.le (mul_le_mul (one_le_mul_of_one_le_of_one_le u u) i (by positivity) (by positivity)) (by positivity) (by positivity)))
  field_simp
end
end ProPGrothendieck.PadicSimpsonCocycles
