import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {u a : F}

theorem abs_le_one_of_liesOverDiscBoundary_le_one (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (h : NormalizedValueCondition p v) (l : v u ≤ 1) (r : HasNoPoleOverDisc p u a) (b : ∀ w, LiesOverDiscBoundary p w u → w a ≤ 1) : v a ≤ 1 :=
  (t1h_h1 p F u (adjoin (Qb p) {u, a}) t al (subset_adjoin _ _ (by simp)) (fg_adjoin_of_finite (Set.toFinite _))).1 v h l a ⟨subset_adjoin _ _ (by simp), r, b⟩

theorem discValueCondition_comap_ringAut {σ : RingAut F} (k : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ c) (h : DiscValueCondition p v (σ u)) : DiscValueCondition p (comapRingAut v σ) u := by
  obtain ⟨h0, r, h⟩ := h
  exact ⟨h0, r, normalizedValueCondition_comapRingAut k h.1, h.2.1, h.2.2.1, fun c => by rw [comapRingAut_apply, map_sub, k]; exact h.2.2.2 c⟩

theorem boundedOverDisc_closed_mul_add (u : F) (L : IntermediateField (Qb p) F) : (0 : F) ∈ Bd u L ∧ (1 : F) ∈ Bd u L ∧ (∀ b b', b ∈ Bd u L → b' ∈ Bd u L → b * b' ∈ Bd u L) ∧
    ∀ b ∈ Bd u L, ∀ b' ∈ Bd u L, ∀ j : ℕ, b + algebraMap (Qb p) F (p : Qb p) ^ j * b' ∈ Bd u L :=
  ⟨⟨zero_mem _, fun V _ _ _ _ => zero_mem V, fun w _ => by rw [map_zero]; exact zero_le_one⟩,
    ⟨one_mem _, fun V _ _ _ _ => one_mem V, fun w _ => by rw [map_one]⟩,
    fun b b' hb hb' => ⟨mul_mem hb.1 hb'.1, fun V c pl c1 l => mul_mem (hb.2.1 V c pl c1 l) (hb'.2.1 V c pl c1 l),
      fun w g => by rw [map_mul]; exact mul_le_one₀ (hb.2.2 w g) (w.nonneg _) (hb'.2.2 w g)⟩,
    fun b hb b' hb' j => ⟨add_mem hb.1 (mul_mem (pow_mem (IntermediateField.algebraMap_mem _ _) j) hb'.1),
      fun V c pl c1 l => add_mem (hb.2.1 V c pl c1 l) (mul_mem (pow_mem (pl.2 _ (isAlgebraic_algebraMap _)) j) (hb'.2.1 V c pl c1 l)),
      fun w g => (g.1.1 _ _).trans (max_le (hb.2.2 w g) (by
        rw [map_mul, map_pow, g.1.2]
        exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (norm_prime_pos_and_lt_one p).2.le) (w.nonneg _) (hb'.2.2 w g)))⟩⟩
end

theorem t1h_g5 : G5 := by
  intro p _ X O O₁ O' w u le hq tc hw hl g hg
  have hw1 : DiscValueCondition p w u := by
    have := hw 1 (one_mem _)
    rwa [map_one, RingAut.one_apply] at this
  by_cases tr : Transcendental (Qb p) u
  swap
  · exfalso
    have al : IsAlgebraic (Qb p) u := not_not.1 tr
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) u (IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible al.isIntegral))
    obtain ⟨-, r, hr⟩ := hw1
    have := hr.2.2.2 c
    rw [sub_self, map_zero] at this
    exact absurd hr.2.2.1 (not_lt.2 this)
  have al := T.B.isAlgebraic_adjoin_branchedGaloisCover X.T tr
  have nN := hq.2.1
  obtain ⟨e, ix⟩ := hq.2.2
  let ρ : O.toSubgroup →* RingAut X.T.KK := X.T.af.comp O.toSubgroup.subtype
  have k : ∀ (g : O.toSubgroup) c, ρ g (algebraMap (Qb p) X.T.KK c) = algebraMap _ _ c := fun g c => X.T.lin.1 g.1 c
  have rm : ∀ (g h : O.toSubgroup) a, ρ g (ρ h a) = ρ (g * h) a := fun g h a => by rw [map_mul, RingAut.mul_apply]
  have r1 : ∀ a, ρ 1 a = a := fun a => by rw [map_one, RingAut.one_apply]
  have i1 : ∀ v, (∀ d, DiscValueCondition p v (ρ d u)) → DiscValueCondition p v u := fun v h => by
    have := h 1
    rwa [r1] at this
  have b1 : ∀ a, (∀ d, ρ d a ∈ Bd u (fx (Qb p) X.T.af O')) → a ∈ Bd u (fx (Qb p) X.T.af O') := fun a h => by
    have := h 1
    rwa [r1] at this
  have nv : ∀ v, (∀ d, DiscValueCondition p v (ρ d u)) → NormalizedValueCondition p v := fun v h => let ⟨_, _, h⟩ := i1 v h; h.1
  obtain ⟨z0, z1, zm, za⟩ := boundedOverDisc_closed_mul_add u (fx (Qb p) X.T.af O')
  have D : boundedFunctionActionData ρ (O'.toSubgroup.subgroupOf O.toSubgroup) {v | ∀ d, DiscValueCondition p v (ρ d u)} {a | ∀ d, ρ d a ∈ Bd u (fx (Qb p) X.T.af O')} (algebraMap (Qb p) X.T.KK (p : Qb p)) ‖(p : Qb p)‖ :=
    { na := fun v h => (nv v h).1
      wc := fun v h => (nv v h).2 _
      p0 := (norm_prime_pos_and_lt_one p).1
      p1 := (norm_prime_pos_and_lt_one p).2
      st := fun v h g d => discValueCondition_comap_ringAut (k g) (by rw [rm]; exact h (g * d))
      le := fun v h a ha => abs_le_one_of_liesOverDiscBoundary_le_one tr al (nv v h) (i1 v h).1.le (b1 a ha).2.1 (b1 a ha).2.2
      a0 := fun d => by rw [map_zero]; exact z0
      on := fun d => by rw [map_one]; exact z1
      mu := fun b b' hb hb' d => by rw [map_mul]; exact zm _ _ (hb d) (hb' d)
      ad := fun b hb b' hb' j d => by rw [map_add, map_mul, map_pow, k]; exact za _ (hb d) _ (hb' d) j
      ag := fun a ha g d => by rw [rm]; exact ha _
      an := fun a ha n hn => (tower_mem_fixedField_iff X.T _ a).1 (b1 a ha).1 n.1 (Subgroup.mem_subgroupOf.1 hn) }
  have hS : w ∈ {v | ∀ d, DiscValueCondition p v (ρ d u)} := fun d => hw d.1 d.2
  have M := smallImpliesSmallOn_of_forall_hom_zmod ix D (fun l lN v hv v' hv' ε e0 => by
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
    obtain ⟨δ, d0, h⟩ := tc v v' (i1 v hv) (i1 v' hv') ε e0
    exact ⟨δ, d0, fun a ha => h a ⟨(tower_mem_fixedField_iff X.T _ a).2 fun d hd => by
      obtain ⟨g, hg, rfl⟩ := hl l cl hd
      exact ha.2 g hg, (b1 a ha.1).2⟩⟩) (comapRingAut w (ρ ⟨g, hg⟩)) (D.st w hS ⟨g, hg⟩) w hS
  intro ε e0
  obtain ⟨δ, d0, h⟩ := M ε e0
  exact ⟨δ, d0, fun a ha => h a fun d => ha d.1 d.2⟩

theorem g5_of : G5 := t1h_g5
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
