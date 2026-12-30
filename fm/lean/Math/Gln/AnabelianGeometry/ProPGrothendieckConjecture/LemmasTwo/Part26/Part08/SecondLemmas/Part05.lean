import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)

theorem norm_prime_pos_and_lt_one (p : ℕ) [hp : Fact p.Prime] : 0 < ‖(p : Qb p)‖ ∧ ‖(p : Qb p)‖ < 1 := by
  have e : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact (PadicAlgCl.norm_extends p _).trans Padic.norm_p
  rw [e]
  exact ⟨inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)⟩

theorem h5_of (h1 : H1) (_h4 : H4) : H5 := by
  intro p _ X O O' u hu le hq _ hl w w' hw hw'
  by_cases tr : Transcendental (Qb p) u
  swap
  · exfalso
    have al : IsAlgebraic (Qb p) u := not_not.1 tr
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) u (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible al.isIntegral))
    obtain ⟨-, r, hr⟩ := hw
    have := hr.2.2.2 c
    rw [sub_self, map_zero] at this
    exact absurd hr.2.2.1 (not_lt.2 this)
  have nN := hq.2.1
  obtain ⟨e, ix⟩ := hq.2.2
  let ρ : O.toSubgroup →* RingAut X.T.KK := X.T.af.comp O.toSubgroup.subtype
  have k : ∀ (g : O.toSubgroup) c, ρ g (algebraMap (Qb p) X.T.KK c) = algebraMap _ _ c := fun g c => X.T.lin.1 g.1 c
  have fu : ∀ g : O.toSubgroup, ρ g u = u := fun g => (tower_mem_fixedField_iff X.T _ u).1 hu g.1 g.2
  have hu' : u ∈ fx (Qb p) X.T.af O' := (tower_mem_fixedField_iff X.T _ u).2 fun d hd => (tower_mem_fixedField_iff X.T _ u).1 hu d (le hd)
  have nv : ∀ w, DiscValueCondition p w u → NormalizedValueCondition p w := fun w h => let ⟨_, _, h⟩ := h; h.1
  have D : boundedFunctionActionData ρ (O'.toSubgroup.subgroupOf O.toSubgroup) {w | DiscValueCondition p w u} (Bd u (fx (Qb p) X.T.af O')) (algebraMap (Qb p) X.T.KK (p : Qb p)) ‖(p : Qb p)‖ :=
    { na := fun w h => (nv w h).1
      wc := fun w h => (nv w h).2 _
      p0 := (norm_prime_pos_and_lt_one p).1
      p1 := (norm_prime_pos_and_lt_one p).2
      st := fun w h g => by
        obtain ⟨h0, r, h⟩ := h
        refine ⟨by rw [comapRingAut_apply, fu]; exact h0, r, normalizedValueCondition_comapRingAut (k g) h.1, by rw [comapRingAut_apply, fu]; exact h.2.1, h.2.2.1, fun c => ?_⟩
        rw [comapRingAut_apply, map_sub, fu, k]
        exact h.2.2.2 c
      le := fun w h a ha => (fixedField_property_of_transcendental X h1 O' hu' tr).1 w (nv w h) h.1.le a ha
      a0 := ⟨zero_mem _, fun V _ _ _ _ => zero_mem V, fun w _ => by rw [map_zero]; exact zero_le_one⟩
      on := ⟨one_mem _, fun V _ _ _ _ => one_mem V, fun w _ => by rw [map_one]⟩
      mu := fun b b' hb hb' => ⟨mul_mem hb.1 hb'.1, fun V c pl c1 l => mul_mem (hb.2.1 V c pl c1 l) (hb'.2.1 V c pl c1 l),
        fun w g => by rw [map_mul]; exact mul_le_one₀ (hb.2.2 w g) (w.nonneg _) (hb'.2.2 w g)⟩
      ad := fun b hb b' hb' j => ⟨add_mem hb.1 (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) j) hb'.1),
        fun V c pl c1 l => add_mem (hb.2.1 V c pl c1 l) (mul_mem (pow_mem (pl.2 _ (isAlgebraic_algebraMap _)) j) (hb'.2.1 V c pl c1 l)),
        fun w g => (g.1.1 _ _).trans (max_le (hb.2.2 w g) (by
          rw [map_mul, map_pow, g.1.2]
          exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (norm_prime_pos_and_lt_one p).2.le) (w.nonneg _) (hb'.2.2 w g)))⟩
      ag := fun a ha g => ⟨(tower_mem_fixedField_iff X.T _ _).2 fun d hd => by
          have h2 : (g⁻¹ * ⟨d, le hd⟩ * g⁻¹⁻¹ : O.toSubgroup) ∈ O'.toSubgroup.subgroupOf O.toSubgroup := nN.conj_mem _ (Subgroup.mem_subgroupOf.2 hd) g⁻¹
          have h3 := (tower_mem_fixedField_iff X.T _ a).1 ha.1 _ (Subgroup.mem_subgroupOf.1 h2)
          have e1 : d * g.1 = g.1 * (g⁻¹ * ⟨d, le hd⟩ * g⁻¹⁻¹ : O.toSubgroup).1 := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
            group
          show X.T.af d (X.T.af g.1 a) = X.T.af g.1 a
          rw [← RingAut.mul_apply, ← map_mul, e1, map_mul, RingAut.mul_apply, h3],
        hasNoPoleOverDisc_map_ringAut (k g) (fu g) ha.2.1, fun w gs => ha.2.2 (comapRingAut w (ρ g)) (liesOverDiscBoundary_comapRingAut (k g) (by rw [fu]; exact gs))⟩
      an := fun a ha n hn => (tower_mem_fixedField_iff X.T _ a).1 ha.1 n.1 (Subgroup.mem_subgroupOf.1 hn) }
  refine smallImpliesSmallOn_of_forall_hom_zmod ix D (fun l lN w hw w' hw' ε e0 => ?_) w hw w' hw'
  have cl : Continuous l := continuous_def.2 fun U _ => isOpen_iff_mem_nhds.2 fun x hx =>
    Filter.mem_of_superset ((hq.1.preimage (continuous_const_mul x⁻¹)).mem_nhds (by
      show x⁻¹ * x ∈ O'.toSubgroup.subgroupOf O.toSubgroup
      rw [inv_mul_cancel]
      exact one_mem _)) fun y hy => by
      have h2 : l (x⁻¹ * y) = 1 := lN hy
      rw [map_mul, map_inv, inv_mul_eq_one] at h2
      show l y ∈ U
      rw [← h2]
      exact hx
  obtain ⟨δ, d0, h⟩ := hl l cl w w' hw hw' ε e0
  exact ⟨δ, d0, fun a ha => h a ⟨(tower_mem_fixedField_iff X.T _ a).2 (by
    rintro _ ⟨g, hg, rfl⟩
    exact ha.2 g hg), ha.1.2⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
