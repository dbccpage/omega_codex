import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.ChartSolutionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open ProPGrothendieck.SeriesGrowthTranscendence IsUltrametricDist

def hmD (p : ℕ) [Fact p.Prime] : Type := ℂ_[p] × ℂ_[p]
instance normedCommRing_inst (p : ℕ) [Fact p.Prime] : NormedCommRing (hmD p) :=
  { (inferInstance : NormedAddCommGroup (ℂ_[p] × ℂ_[p])), (inferInstance : CommRing (TrivSqZeroExt ℂ_[p] ℂ_[p])) with
    norm_mul_le := fun (a b : ℂ_[p] × ℂ_[p]) => by
      change max ‖a.1 * b.1‖ ‖a.1 * b.2 + a.2 * b.1‖ ≤ ‖a‖ * ‖b‖
      exact max_le (norm_mul_le_mul_of_le_of_le (norm_fst_le a) (norm_fst_le b))
        (ultrametric_norm_add_le_of_le_of_le (norm_mul_le_mul_of_le_of_le (norm_fst_le a) (norm_snd_le b)) (norm_mul_le_mul_of_le_of_le (norm_snd_le a) (norm_fst_le b))) }
instance isUltrametricDist_inst (p : ℕ) [Fact p.Prime] : IsUltrametricDist (hmD p) := ⟨fun (a b c : ℂ_[p] × ℂ_[p]) =>
  max_le ((_root_.dist_triangle_max _ b.1 _).trans (max_le_max (le_max_left _ _) (le_max_left _ _))) ((_root_.dist_triangle_max _ b.2 _).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))⟩
instance completeSpace_inst (p : ℕ) [Fact p.Prime] : CompleteSpace (hmD p) := inferInstanceAs (CompleteSpace (ℂ_[p] × ℂ_[p]))

theorem hm_p {p : ℕ} [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  have : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    rw [← norm_algebraMap' ℂ_[p] (p : ℚ_[p]), map_natCast]
  rw [this]; exact Padic.norm_p_lt_one

section
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (O : OpenNormalSubgroup Q)
instance subgroup_isTopologicalGroup : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
instance subgroup_compactSpace [CompactSpace Q] : CompactSpace O := isCompact_iff_compactSpace.1 O.toOpenSubgroup.isClosed.isCompact
omit [IsTopologicalGroup Q] in
theorem exists_index_eq_p_pow_openSubgroup (hp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (U : OpenSubgroup O) : ∃ e, U.toSubgroup.index = p ^ e := by
  let U' : Subgroup O.toSubgroup := U.toSubgroup
  obtain ⟨e, he⟩ := hp ⟨U'.map O.toSubgroup.subtype, O.isOpen'.isOpenMap_subtype_val _ U.isOpen⟩
  have : U'.index ∣ p ^ e := by
    rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype U').symm
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 this
  exact ⟨k, hk⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q] (x : Ix h → O) (hp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
include hp hs
theorem dense_closure_range_generators : Dense (Subgroup.closure (Set.range x) : Set O) := dense_closure_of_isProPSurfaceGroup x (exists_index_eq_p_pow_openSubgroup O hp) hs
theorem closed_induction_on_generators (P : Q → Prop) (hc : IsClosed {a : O | P a}) (h1 : P 1) (hx : ∀ i, P (x i)) (hm : ∀ a ∈ O, ∀ b ∈ O, P a → P b → P (a * b))
    (hi : ∀ a ∈ O, P a → P a⁻¹) : ∀ a ∈ O, P a := by
  intro a ha
  refine closure_minimal (t := {a : O | P a}) (fun b hb => ?_) hc (dense_closure_range_generators O x hp hs ⟨a, ha⟩)
  induction hb using Subgroup.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
  | one => exact h1
  | mul y z _ _ a b => exact hm _ y.2 _ z.2 a b
  | inv y _ a => exact hi _ y.2 a
theorem exists_character_cocycle_with_generator_values (R : Type) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] (d w : Ix h → R) (h1 : ‖(1 : R)‖ ≤ 1) (h2 : ‖(p : R)‖ < 1)
    (hd : ‖d‖ < 1) (hw : sy d w = 0) : ∃ ψ c : Q → R, ContinuousOn ψ O.toSubgroup ∧ ContinuousOn c O.toSubgroup ∧ ψ 1 = 1 ∧ (∀ i, ψ (x i) = d i + 1 ∧ c (x i) = w i) ∧
      ∀ a ∈ O, ‖ψ a - 1‖ ≤ ‖d‖ ∧ ‖c a‖ ≤ ‖w‖ ∧ ∀ b ∈ O, ψ (a * b) = ψ a * ψ b ∧ c (a * b) = c a + ψ a * c b := by
  classical
  obtain ⟨-, ψ, c, a1, a2, a3, a4, a5⟩ := cocyclesWithGivenValues_holds p h O R x d w (exists_index_eq_p_pow_openSubgroup O hp) hs h1 h2 hd hw
  have k : ∀ f : O → R, ∃ F : Q → R, ∀ a : O, F a = f a := fun f => ⟨fun a => if h : a ∈ O then f ⟨a, h⟩ else 0, fun a => dif_pos a.2⟩
  obtain ⟨Ψ, e1⟩ := k ψ
  obtain ⟨C, e2⟩ := k c
  refine ⟨Ψ, C, continuousOn_iff_continuous_domRestrict.2 (a1.congr fun a => (e1 a).symm), continuousOn_iff_continuous_domRestrict.2 (a2.congr fun a => (e2 a).symm), ?_,
    fun i => ⟨(e1 _).trans (congrFun a3 i), (e2 _).trans (congrFun a4 i)⟩, fun a ha => ?_⟩
  · refine (e1 1).trans ?_
    have b1 := (a5 1).1.trans_lt hd
    have b2 := ((a5 1).2.2 1).1
    rw [mul_one] at b2
    have b3 : ψ 1 - 1 = -((ψ 1 - 1) * (ψ 1 - 1)) := by linear_combination -b2
    have b4 := norm_mul_le (ψ 1 - 1) (ψ 1 - 1)
    rw [← norm_neg, ← b3] at b4
    have := norm_nonneg (ψ 1 - 1)
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith))
  · have := a5 ⟨a, ha⟩
    simp only [← e1, ← e2] at this
    exact ⟨this.1, this.2.1, fun b hb => this.2.2 ⟨b, hb⟩⟩
theorem cocycle_ext_of_eq_on_generators (ψ c ψ' c' : Q → ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ' c') (e : ∀ i, ψ (x i) = ψ' (x i) ∧ c (x i) = c' (x i)) :
    ∀ a ∈ O, ψ a = ψ' a ∧ c a = c' a := by
  have k : ∀ {ψ c : Q → ℂ_[p]}, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → c 1 = 0 := fun z => by
    have := (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
    rw [z.2.2.1, mul_one] at this
    linear_combination -this
  refine closed_induction_on_generators O x hp hs (fun a => ψ a = ψ' a ∧ c a = c' a) ((isClosed_eq z.1.domRestrict z'.1.domRestrict).inter (isClosed_eq z.2.1.domRestrict z'.2.1.domRestrict))
    ⟨z.2.2.1.trans z'.2.2.1.symm, (k z).trans (k z').symm⟩ e (fun a ha b hb u v => ?_) fun a ha u => ?_
  · rw [(z.2.2.2 a ha b hb).1, (z.2.2.2 a ha b hb).2, (z'.2.2.2 a ha b hb).1, (z'.2.2.2 a ha b hb).2, u.1, u.2, v.1, v.2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨b1, b2⟩ := z.2.2.2 _ (inv_mem ha) a ha
    obtain ⟨b3, b4⟩ := z'.2.2.2 _ (inv_mem ha) a ha
    rw [inv_mul_cancel] at b1 b2 b3 b4
    rw [z.2.2.1, u.1] at b1
    rw [z'.2.2.1] at b3
    rw [k z, u.2] at b2
    rw [k z'] at b4
    have : ψ a⁻¹ = ψ' a⁻¹ := by linear_combination ψ a⁻¹ * b3 - ψ' a⁻¹ * b1
    exact ⟨this, by linear_combination b4 - b2 - c' a * this⟩
theorem homWithValues_apply_generators_and_norm_le (α : Ix h → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α) ∧ NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α ∘ (fun i => x i) = α ∧
    ∀ a ∈ O, ‖NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α a‖ ≤ ‖α‖ := by
  obtain ⟨ψ, c, a1, a2, a3, a4, a5⟩ := exists_character_cocycle_with_generator_values O x hp hs ℂ_[p] 0 α (by simp) hm_p (by simp) (by simp [sy])
  have z : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c := ⟨continuousOn_const, a2, rfl, fun a ha b hb => ⟨by simp, by
    have : ψ a = 1 := by simpa [sub_eq_zero] using (a5 a ha).1
    rw [((a5 a ha).2.2 b hb).2, this]; rfl⟩⟩
  have k := Classical.epsilon_spec (p := fun l => NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ l ∘ (fun i => (x i : Q)) = α) ⟨c, z, funext fun i => (a4 i).2⟩
  refine ⟨k.1, k.2, fun a ha => ?_⟩
  rw [NodalCurveWithGroup.hm, (cocycle_ext_of_eq_on_generators O x hp hs _ _ _ _ k.1 z (fun i => ⟨rfl, (congrFun k.2 i).trans (a4 i).2.symm⟩) a ha).2]
  exact (a5 a ha).2.1
theorem homWithValues_smul_add (u : ℂ_[p]) (α β : Ix h → ℂ_[p]) : ∀ a ∈ O, NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) (u • α + β) a =
    u * NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α a + NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) β a := by
  intro a ha
  obtain ⟨a1, a2, -⟩ := homWithValues_apply_generators_and_norm_le O x hp hs α
  obtain ⟨b1, b2, -⟩ := homWithValues_apply_generators_and_norm_le O x hp hs β
  obtain ⟨c1, c2, -⟩ := homWithValues_apply_generators_and_norm_le O x hp hs (u • α + β)
  refine (cocycle_ext_of_eq_on_generators O x hp hs _ _ 1 (fun a => u * NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α a + NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) β a) c1
    ⟨a1.1, (continuousOn_const.mul a1.2.1).add b1.2.1, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩ (fun i => ⟨rfl, ?_⟩) a ha).2
  · beta_reduce
    rw [(a1.2.2.2 a ha b hb).2, (b1.2.2.2 a ha b hb).2]; simp only [Pi.one_apply]; ring
  · have e1 := congrFun a2 i
    have e2 := congrFun b2 i
    have e3 := congrFun c2 i
    simp only [Function.comp] at e1 e2 e3
    rw [e1, e2, e3]; rfl
theorem exists_dualNumber_cocycle_with_values (α v w : Ix h → ℂ_[p]) (hv : sy α v = 0) : ∃ c₀ c₁, Z2 O.toSubgroup (NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α) c₀ c₁ ∧ ∀ i, c₀ (x i) = v i ∧ c₁ (x i) = w i := by
  obtain ⟨u, u0, u1⟩ : ∃ u : ℂ_[p], u ≠ 0 ∧ ‖u • α‖ < 1 := by
    obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (‖α‖ + 1)⁻¹) (by positivity)
    refine ⟨u, norm_pos_iff.1 u0, ?_⟩
    rw [← one_div, lt_div_iff₀ (by positivity)] at u1
    rw [norm_smul]; nlinarith
  obtain ⟨ψ, c, a1, a2, a3, a4, a5⟩ := exists_character_cocycle_with_generator_values O x hp hs (hmD p) (fun i => (0, u * α i)) (fun i => (v i, u * w i))
    (by change max ‖(1 : ℂ_[p])‖ ‖(0 : ℂ_[p])‖ ≤ 1; simp) (by change max ‖(p : ℂ_[p])‖ ‖(0 : ℂ_[p])‖ < 1; simp [hm_p])
    (((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => max_le (by simp) (norm_le_pi_norm (u • α) i)).trans_lt u1) (by
      change sy (R := TrivSqZeroExt ℂ_[p] ℂ_[p]) (fun i => (0, u * α i)) (fun i => (v i, u * w i)) = 0
      unfold sy at hv ⊢
      ext
      · rw [TrivSqZeroExt.fst_sum]
        exact Finset.sum_eq_zero fun i _ => by change 0 * v _ - 0 * v _ = 0; simp
      · have := congrArg (u * ·) hv
        simp only [mul_zero, Finset.mul_sum] at this
        rw [TrivSqZeroExt.snd_sum]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
        change 0 * (u * w _) + u * α _ * v _ - (0 * (u * w _) + u * α _ * v _) = _
        ring)
  have f1 : Continuous fun a : hmD p => a.1 := continuous_fst (X := ℂ_[p])
  have f2 : Continuous fun a : hmD p => a.2 := continuous_snd (X := ℂ_[p])
  have m1 : ∀ a ∈ O, ∀ b ∈ O, (ψ (a * b)).1 = (ψ a).1 * (ψ b).1 ∧ (ψ (a * b)).2 = (ψ a).1 * (ψ b).2 + (ψ a).2 * (ψ b).1 ∧ (c (a * b)).1 = (c a).1 + (ψ a).1 * (c b).1 ∧
      (c (a * b)).2 = (c a).2 + ((ψ a).1 * (c b).2 + (ψ a).2 * (c b).1) := fun a ha b hb => by
    rw [((a5 a ha).2.2 b hb).1, ((a5 a ha).2.2 b hb).2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have e1 : ∀ a ∈ O, (ψ a).1 = 1 := fun a ha => (cocycle_ext_of_eq_on_generators O x hp hs (fun a => (ψ a).1) 0 1 0
    ⟨f1.comp_continuousOn a1, continuousOn_const, congrArg Prod.fst a3, fun a ha b hb => ⟨(m1 a ha b hb).1, by simp⟩⟩
    ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (fun i => ⟨by rw [(a4 i).1]; exact zero_add _, rfl⟩) a ha).1
  obtain ⟨b1, b2, -⟩ := homWithValues_apply_generators_and_norm_le O x hp hs α
  have e2 : ∀ a ∈ O, (ψ a).2 / u = NodalCurveWithGroup.hm O.toSubgroup (fun i => x i) α a := fun a ha => (cocycle_ext_of_eq_on_generators O x hp hs 1 (fun a => (ψ a).2 / u) 1 _
    ⟨continuousOn_const, (f2.comp_continuousOn a1).div_const u, rfl, fun a ha b hb => ⟨by simp, by
      beta_reduce
      rw [(m1 a ha b hb).2.1, e1 a ha, e1 b hb, Pi.one_apply]; ring⟩⟩ b1 (fun i => ⟨rfl, by
        refine Eq.trans ?_ (congrFun b2 i).symm
        rw [(a4 i).1]; change (u * α i + 0) / u = _; field_simp; ring⟩) a ha).2
  refine ⟨fun a => (c a).1, fun a => (c a).2 / u, ⟨b1, ⟨continuousOn_const, f1.comp_continuousOn a2, rfl, fun a ha b hb => ⟨by simp, ?_⟩⟩,
    (f2.comp_continuousOn a2).div_const u, fun a ha b hb => ?_⟩, fun i => ?_⟩
  · beta_reduce
    rw [(m1 a ha b hb).2.2.1, e1 a ha]; rfl
  · beta_reduce
    rw [(m1 a ha b hb).2.2.2, e1 a ha, ← e2 a ha]; ring
  · beta_reduce
    rw [(a4 i).2]; exact ⟨rfl, mul_div_cancel_left₀ _ u0⟩
end

theorem sy_coeff_zero_eq_zero {p h : ℕ} [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (α : Ix h → ℂ_[p]) (v : Ix h → PowerSeries ℂ_[p]) (hv : sy (dd α 1) v = 0) : sy α (fun i => (v i).coeff 0) = 0 := by
  have k : ∀ i j, (dd α 1 i * v j).coeff 1 = α i * (v j).coeff 0 := fun i j => by
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, dd, ex, PowerSeries.coeff_rescale, PowerSeries.coeff_one, -PowerSeries.coeff_zero_eq_constantCoeff]
  have := congrArg (PowerSeries.coeff 1) hv
  simpa only [sy, map_sum, map_sub, k, map_zero] using this

theorem lp_HM' : HomomorphismsWithGivenValues := by
  intro p _ _ _
  refine ⟨0, fun Q _ _ _ _ _ g h S O x hp hs _ => ⟨fun α => ?_, fun ψ c ψ' c' z z' e e' => cocycle_ext_of_eq_on_generators O x hp hs _ _ _ _ z z' fun i => ⟨congrFun e i, congrFun e' i⟩,
    fun d w hd hw => ?_, fun α v hv => exists_dualNumber_cocycle_with_values O x hp hs α _ _ (sy_coeff_zero_eq_zero α v hv)⟩⟩
  · obtain ⟨a, b, c⟩ := homWithValues_apply_generators_and_norm_le O x hp hs α
    exact ⟨a, b, fun a ha => ⟨c a ha, fun u β => homWithValues_smul_add O x hp hs u α β a ha⟩⟩
  · obtain ⟨ψ, c, a1, a2, a3, a4, a5⟩ := exists_character_cocycle_with_generator_values O x hp hs ℂ_[p] d w (by simp) hm_p hd hw
    exact ⟨ψ, c, ⟨a1, a2, a3, fun a ha => (a5 a ha).2.2⟩, funext fun i => (a4 i).1, funext fun i => (a4 i).2, fun a ha => ⟨(a5 a ha).1, (a5 a ha).2.1⟩⟩

theorem homomorphismsWithGivenValues_of_cocycles : W0 → CocyclesWithGivenValues → HomomorphismsWithGivenValues := fun _ _ => lp_HM'
end ProPGrothendieck.PadicSimpsonCocycles
