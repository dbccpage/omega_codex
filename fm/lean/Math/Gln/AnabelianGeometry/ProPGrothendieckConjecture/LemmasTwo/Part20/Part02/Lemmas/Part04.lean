import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.NormalCore

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise

section
variable {p : ℕ} [Fact p.Prime]
theorem exists_pow_dvd_mem_of_mem_nhds_zero {N : Set ℤ_[p]} (hN : N ∈ 𝓝 (0 : ℤ_[p])) : ∃ n : ℕ, ∀ x : ℤ_[p], (p : ℤ_[p]) ^ n ∣ x → x ∈ N := by
  obtain ⟨ε, e0, hε⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p e0
  refine ⟨n, fun x d => hε ?_⟩
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow x n).2 (Ideal.mem_span_singleton.2 d)) hn
theorem setOf_prime_pow_dvd_mem_nhds_zero (n : ℕ) : {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} ∈ 𝓝 (0 : ℤ_[p]) := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (ε := (p : ℝ) ^ (-(n : ℤ) + 1)) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) fun x m => ?_
  rw [mem_ball_zero_iff, PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one, add_sub_cancel_right] at m
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow x n).1 m)
variable {F : ClosedCurveField p} {W U : CurveWithCusps F} {Q : Type} [Group Q] [TopologicalSpace Q] {h : F.Au → Q} {A : Subgroup Q}
def curveGroupHomOfMul (m : ∀ s ∈ W.J, ∀ t ∈ W.J, h (s * t) = h s * h t) : W.J →* Q := .mk' (fun s => h s) fun s t => m _ s.2 _ t.2
theorem cl_m (cv : groupPartOfCurveDatum W h A) : ∀ s ∈ W.J, ∀ t ∈ W.J, h (s * t) = h s * h t := fun s a => (cv.2.1 s a).2
theorem mem_pvF_of_open_preimage (ix : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (m : ∀ s ∈ W.J, ∀ t ∈ W.J, h (s * t) = h s * h t) (O : OpenNormalSubgroup Q) {H : Subgroup F.Au} (a : W.IsCoveringGroup H)
    (b : ∀ s, s ∈ H ↔ s ∈ W.J ∧ h s ∈ O.toOpenSubgroup) : H ∈ K.normalPPowerIndexFamily W := by
  have e : H.subgroupOf W.J = O.toSubgroup.comap (curveGroupHomOfMul m) := SetLike.ext fun s : W.J => (b s).trans (and_iff_right s.2)
  obtain ⟨j, i⟩ := ix O.toOpenSubgroup
  exact ⟨a, e ▸ inferInstance, ((Nat.dvd_prime_pow Fact.out).1 (by rw [Subgroup.relIndex, e, Subgroup.index_comap, ← i]; exact Subgroup.relIndex_dvd_index_of_normal ..)).imp fun _ c => c.2⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem cl_c (cv : groupPartOfCurveDatum W h A) {H : Subgroup F.Au} (o : W.IsCoveringGroup H) (k : K.ProPQuotientKernel₂ W ≤ H) : ∃ O : OpenSubgroup Q, ∀ s ∈ W.J, h s ∈ O → s ∈ H := by
  obtain ⟨B, ⟨O, -, b⟩, le⟩ := K.exists_inf_le_of_inf_sInf_le W (F := {B | ∃ O : OpenSubgroup Q, W.IsCoveringGroup B ∧ ∀ s, s ∈ B ↔ s ∈ W.J ∧ h s ∈ O}) ((cv.2.2.2 ⊤).imp fun B b => ⟨⊤, b⟩)
    (by
      rintro _ ⟨O1, -, b1⟩ _ ⟨O2, -, b2⟩
      obtain ⟨L, a, b⟩ := cv.2.2.2 (O1 ⊓ O2)
      exact ⟨L, ⟨_, a, b⟩, fun s m => (b1 s).2 ⟨((b s).1 m).1, ((b s).1 m).2.1⟩, fun s m => (b2 s).2 ⟨((b s).1 m).1, ((b s).1 m).2.2⟩⟩)
    (by rintro _ ⟨_, a, -⟩; exact a.2.1) o.2.1 (fun s m => k (((cv.2.1 s m.1).1).1 (by_contra fun n => by
      obtain ⟨O, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton (Ne.symm n)
      obtain ⟨B, a, b⟩ := cv.2.2.2 O.toOpenSubgroup
      exact u ((b s).1 (Subgroup.mem_sInf.1 m.2 B ⟨_, a, b⟩)).2 rfl)))
  exact ⟨O, fun s m x => le ⟨m, (b s).2 ⟨m, x⟩⟩⟩
variable (hp : p ≠ 2)
include hp
theorem cl_lev {e : F.Au → ℤ_[p]} (he : W.IsPadicClass p e) (n : ℕ) : ∃ H, W.IsCoveringGroup H ∧ K.ProPQuotientKernel₂ W ≤ H ∧ ∀ s ∈ H, (p : ℤ_[p]) ^ n ∣ e s := by
  obtain ⟨ad, -, ct⟩ := he
  let φ : W.J →* Multiplicative ℤ_[p] := .mk' (fun s => ofAdd (e s)) fun s t => congrArg ofAdd (ad _ s.2 _ t.2)
  let I : Subgroup (Multiplicative ℤ_[p]) := AddSubgroup.toSubgroup (Ideal.span {(p : ℤ_[p]) ^ n}).toAddSubgroup
  have mI : ∀ x : W.J, φ x ∈ I ↔ (p : ℤ_[p]) ^ n ∣ e x := fun x =>
    show e x ∈ Ideal.span {(p : ℤ_[p]) ^ n} ↔ _ from Ideal.mem_span_singleton
  have mH : ∀ s, s ∈ (I.comap φ).map W.J.subtype ↔ ∃ _ : s ∈ W.J, (p : ℤ_[p]) ^ n ∣ e s := fun s =>
    ⟨by rintro ⟨x, a, rfl⟩; exact ⟨x.2, (mI x).1 a⟩, fun ⟨m, d⟩ => ⟨⟨s, m⟩, (mI _).2 d, rfl⟩⟩
  obtain ⟨H0, o, k⟩ := ct _ (setOf_prime_pow_dvd_mem_nhds_zero n)
  have oH : W.IsCoveringGroup ((I.comap φ).map W.J.subtype) := K.k_up o (fun s m => (mH s).2 ⟨o.1 m, k s m⟩) (Subgroup.map_subtype_le _)
  have c : ((I.comap φ).map W.J.subtype).subgroupOf W.J = I.comap φ := Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _
  have nm : (((I.comap φ).map W.J.subtype).subgroupOf W.J).Normal := by rw [c]; infer_instance
  refine ⟨_, oH, sInf_le ⟨oH, nm, K.exists_relIndex_eq_pow_of_pow_mem (relIndex_ne_zero_of_Op hp oH) fun x m => ⟨n, (mH _).2 ⟨pow_mem m _, ?_⟩⟩⟩, fun s m => ((mH s).1 m).2⟩
  have h1 : φ (⟨x, m⟩ ^ p ^ n) = (φ ⟨x, m⟩) ^ p ^ n := map_pow _ _ _
  have h2 : e (x ^ p ^ n) = (p ^ n : ℕ) • e x := congrArg toAdd h1
  rw [h2, nsmul_eq_mul]
  push_cast
  exact dvd_mul_right _ _
theorem cl_d (cv : groupPartOfCurveDatum W h A) (e : F.Au → ℤ_[p]) : W.IsPadicClass p e ↔ (∀ s ∉ W.J, e s = 0) ∧ ∃ f : A →* Multiplicative ℤ_[p], Continuous f ∧ ∀ s ∈ W.J, ∀ y : A, y = h s → e s = (f y).toAdd := by
  constructor
  · intro he
    refine ⟨he.2.1, ?_⟩
    have e0 : ∀ s ∈ K.ProPQuotientKernel₂ W, e s = 0 := fun s m => by_contra fun n => by
      obtain ⟨k, hk⟩ := exists_pow_dvd_mem_of_mem_nhds_zero (isOpen_compl_singleton.mem_nhds (Ne.symm n) : ({e s}ᶜ : Set ℤ_[p]) ∈ 𝓝 0)
      obtain ⟨H, -, kp, d⟩ := cl_lev hp he k
      exact hk _ (d s (kp m)) rfl
    have cvc := cv
    obtain ⟨-, h2, h3, -⟩ := cv
    let φ : W.J →* Q := curveGroupHomOfMul fun s a => (h2 s a).2
    have rg : φ.range = A := SetLike.coe_injective ((Set.ext fun y =>
      ⟨by rintro ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩, by rintro ⟨s, m, rfl⟩; exact ⟨⟨s, m⟩, rfl⟩⟩).trans h3)
    subst rg
    let ψ : W.J →* Multiplicative ℤ_[p] := .mk' (fun s => ofAdd (e s)) fun s t => congrArg ofAdd (he.1 _ s.2 _ t.2)
    have kk : φ.rangeRestrict.ker ≤ ψ.ker := fun x hx => by
      have h1 : h x = 1 := congrArg Subtype.val (hx : φ.rangeRestrict x = 1)
      exact congrArg ofAdd (e0 _ ((h2 x x.2).1.1 h1))
    have hf : ∀ x, φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨ψ, kk⟩ (φ.rangeRestrict x) = ψ x :=
      fun x => φ.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ x
    refine ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨ψ, kk⟩, ?_, fun s m y hy => ?_⟩
    · apply continuous_of_continuousAt_one
      rw [ContinuousAt, map_one]
      intro N hN
      obtain ⟨n, hn⟩ := exists_pow_dvd_mem_of_mem_nhds_zero (Filter.mem_map.1 (continuous_ofAdd.tendsto (0 : ℤ_[p]) hN))
      obtain ⟨H, o, kp, d⟩ := cl_lev hp he n
      obtain ⟨O, hO⟩ := cl_c cvc o kp
      refine Filter.mem_map.2 (Filter.mem_of_superset ((O.isOpen.preimage continuous_subtype_val).mem_nhds O.one_mem) ?_)
      rintro ⟨_, x, rfl⟩ hx
      have h5 : φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨ψ, kk⟩ (φ.rangeRestrict x) ∈ N := by
        rw [hf]
        exact hn _ (d _ (hO x x.2 hx))
      exact h5
    · have h6 : y = φ.rangeRestrict ⟨s, m⟩ := Subtype.ext hy
      rw [h6, hf]
      rfl
  · rintro ⟨z, f, cf, hf⟩
    have mA : ∀ s ∈ W.J, h s ∈ A := fun s m => cv.2.2.1.le ⟨s, m, rfl⟩
    refine ⟨fun s m s' m' => ?_, z, fun N hN => ?_⟩
    · rw [hf _ (mul_mem m m') ⟨h (s * s'), mA _ (mul_mem m m')⟩ rfl, hf s m ⟨h s, mA s m⟩ rfl, hf s' m' ⟨_, mA s' m'⟩ rfl, ← toAdd_mul, ← map_mul]
      congr 2
      exact Subtype.ext (cl_m cv s m s' m')
    · have t : Tendsto (fun y : A => (f y).toAdd) (𝓝 1) (𝓝 0) := by
        have h7 : Tendsto (fun y : A => (f y).toAdd) (𝓝 1) (𝓝 (f 1).toAdd) := (continuous_toAdd.comp cf).tendsto 1
        rwa [map_one, toAdd_one] at h7
      obtain ⟨V, hV, sub⟩ := (mem_nhds_induced Subtype.val (1 : A) _).1 (Filter.mem_map.1 (t hN))
      obtain ⟨V', v1, v2, v3⟩ := mem_nhds_iff.1 hV
      obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v2 v3
      obtain ⟨H, a, b⟩ := cv.2.2.2 O.toOpenSubgroup
      exact ⟨H, a, fun s m => by
        have m1 := (b s).1 m
        rw [hf s m1.1 ⟨h s, mA s m1.1⟩ rfl]
        exact sub (v1 (hO m1.2))⟩
variable (ix : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
include ix
theorem proP_kernel_eq_of_groupPartOfCurveDatum (cv : groupPartOfCurveDatum W h A) (O : OpenSubgroup Q) (l : W.IsCoveringWithSameCusps U) (u : ∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) : K.ProPQuotientKernel₂ U = K.ProPQuotientKernel₂ W := by
  obtain ⟨O', o'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
  obtain ⟨H, a, b⟩ := cv.2.2.2 O'.toOpenSubgroup
  obtain ⟨-, a2, c, a3⟩ := mem_pvF_of_open_preimage ix (cl_m cv) O' a b
  obtain ⟨U', l', rfl⟩ := exists_level_group_eq_of_op hp a
  have le : U'.J ≤ U.J := fun s m => (u s).2 ⟨((b s).1 m).1, o' ((b s).1 m).2⟩
  have n2 : (U'.J.subgroupOf U.J).Normal := ⟨fun s m g => a2.conj_mem ⟨s.1, l.1.1 s.2⟩ m ⟨g.1, l.1.1 g.2⟩⟩
  obtain ⟨c2, -, i2⟩ := (Nat.dvd_prime_pow Fact.out).1 (a3 ▸ Dvd.intro _ (Subgroup.relIndex_mul_relIndex U'.J U.J W.J le l.1.1))
  exact (K.Kp_eq_of_relIndex_eq_pow hp (K.k_le l l' le) n2 i2).symm.trans (K.Kp_eq_of_relIndex_eq_pow hp l' a2 a3)
theorem cl_a (cv : groupPartOfCurveDatum W h A) (O : OpenSubgroup Q) (l : W.IsCoveringWithSameCusps U) (u : ∀ s, s ∈ U.J ↔ s ∈ W.J ∧ h s ∈ O) : groupPartOfCurveDatum U h (O.toSubgroup ⊓ A) := by
  refine ⟨Hy_of_Le l cv.1, fun s m => ⟨by rw [proP_kernel_eq_of_groupPartOfCurveDatum hp ix cv O l u]; exact (cv.2.1 s (l.1.1 m)).1, fun t n => (cv.2.1 s (l.1.1 m)).2 t (l.1.1 n)⟩, Set.ext fun y => ⟨?_, ?_⟩, fun O' => ?_⟩
  · rintro ⟨s, m, rfl⟩
    exact ⟨((u s).1 m).2, cv.2.2.1.le ⟨s, ((u s).1 m).1, rfl⟩⟩
  · rintro ⟨yo, ya⟩
    obtain ⟨s, m, rfl⟩ := cv.2.2.1.ge ya
    exact ⟨s, (u s).2 ⟨m, yo⟩, rfl⟩
  · obtain ⟨H, a, b⟩ := cv.2.2.2 (O ⊓ O')
    exact ⟨H, (Op_iff_of_Le l H).2 ⟨a, fun s m => (u s).2 ⟨((b s).1 m).1, ((b s).1 m).2.1⟩⟩, fun s => (b s).trans
      ⟨fun x => ⟨(u s).2 ⟨x.1, x.2.1⟩, x.2.2⟩, fun x => ⟨((u s).1 x.1).1, ((u s).1 x.1).2, x.2⟩⟩⟩
end
theorem cl_w_holds : cl_w := fun _ _ _ hp _ _ _ _ _ _ _ _ _ ix cv => ⟨fun O _ l u => cl_a hp ix cv O l u, fun _ o k => cl_c cv o k, fun e => cl_d hp cv e⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
