import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.PoleLimits
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.RankOneKatzPole₂
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C ArtinSoluble.C.Zeta ArtinSoluble.C.Zeta.Dist Filter Topology Iwasawa ArtinAllFieldsProofs.C

variable {p : ℕ} [Fact p.Prime] {B : Base p}

theorem val₀_katz (z : RankOneKatzMeasure B) (star : Bool) {π : Form} (n1 : π.N = 1) (le : π.G ≤ B.E) (a : π.IsPadicAvatar B.ι 1)
    {S : Set QPlace} (hS : IsLev p π.G S) {χ : GQ → ℂ_[p]} (hχ : Z.IsChar π.G S χ) (fin : (χ '' π.G).Finite) :
    (Typ.katz B star).val₀ π.G S χ = B.katz star π S χ := by
  have h := Typ.good_katz B star
  have o : IsOpen (π.G : Set GQ) := π.K.fixingSubgroup_isOpen
  have sub : ∀ s, B.P s ⊆ S := fun s v m => hS.above v (char_of_conn (t := .katz B s) m)
  have K : B.IsKatz _ _ _ _ (B.katz star π S) := z.isKatz star π S _ n1 le ⟨hS.1, conn_fin h le, le_rfl, sub _, fun v m => ⟨sub _ m, fun n =>
    (Typ.mixed_katz B star).le ⟨n, m.imp fun g e => ⟨by cases star <;> simpa [Typ.katz, Base.type] using e.1, e.2⟩⟩⟩⟩
  obtain ⟨d, pos, pow⟩ := Dist.exists_pow hχ fin
  have e := h.isEta.char
  have ch : ∀ n : ℕ, Z.IsChar π.G S (χ * (Typ.katz B star).eta ^ n) := fun n => hχ.mul' ⟨(e.cont.mono le).pow n, by simp [e.one],
    fun a x b y => by simp [e.mul a (le x) b (le y), mul_pow], fun v m i x y => by simp [e.unr v (m ∘ hS.above v) i (le x) y]⟩
  have val : ∀ j, (Typ.katz B star).valSeq π.G S χ j = B.katz star π S (χ * (Typ.katz B star).eta ^ j.factorial) := fun j => by
    obtain ⟨π', eq, av, wt⟩ := (IsAlg.of_finite o { hχ with unr := by simp } pos pow).mul ((h.isEta.alg.res le o).zpow j.factorial)
    rw [zpow_natCast] at av
    rw [(K.val _ π' (ch _) ⟨eq, ⟨π', eq, av⟩, ?_⟩ fun g => ?_).2, Typ.valSeq, ← eq, Typ.val_eq av]
    · rfl
    · filter_upwards [a.frob, av.frob] with v x y φ fr
      simp [x φ fr, y φ (eq ▸ fr)]
    · by_cases m : g ∈ B.type star <;> simp [wt, Typ.katz, m, Nat.one_le_iff_ne_zero, j.factorial_ne_zero]
  refine Tendsto.limUnder_eq (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_)
  filter_upwards [Dist.eventually_pow B.E.isOpen e hε] with j hj
  rw [mem_closedBall_iff_norm, val, ← map_sub]
  refine K.bound _ ((ch _).isFn.comp₂ hχ.isFn (· - ·) continuous_sub) _ fun g hg => ?_
  rw [Pi.mul_apply, ← mul_sub_one, norm_mul, (isOfFinOrder_iff_pow_eq_one.2 ⟨d, pos, pow g hg⟩).norm_eq_one, one_mul]
  exact (hj g (le hg)).le

variable {K : LimitField p} {T : Set (Place p)} {star : Bool}

theorem zero_katz (H : Zeta.HasCochains (.katz B star)) {π : ℕ → Form} (z01 : RankOneKatzMeasure B) (s : Seq1 B K π T)
    (a : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1) {f} (hf : IsLimFn T f) : (Typ.katz B star).zero K T f = B.lim star π T f := by
  have h := Typ.good_katz B star
  have mx := Typ.mixed_katz B star
  have z := H.isZero h s.le_E s.level fun sub => by
    obtain ⟨g, n⟩ : ∃ g, g ∉ (Typ.katz B star).Φ := not_forall.1 fun a => (h.conj_mem 1).1 (a _) (a _)
    have m := (LimitFieldCharacters.setSeq_conn h fun _ => B.inducedPlace g).1 (sub (s.level.pPlaces_subset (B.place_mem g)))
    exact Set.eq_empty_iff_forall_notMem.1 mx (B.inducedPlace g) ⟨eventually_const.1 m, (B.placesOf_eq _).symm.subset ⟨g, n, rfl⟩⟩
  obtain ⟨C, hC⟩ := z.bound 1 one_pos
  obtain ⟨S, hS⟩ := exists_set s
  refine sub_eq_zero.1 (LimitFieldCharacters.vanish (t := .katz B star) (N := 1) (C := C + 1) (fun f => (Typ.katz B star).zero K T f - B.lim star π T f)
    (fun f k a b => by rw [map_add, sub_add_sub_comm, ← lim_add z01 s a b]; rfl) (fun y f a => by rw [map_smul, mul_sub, ← lim_smul z01 s a]; rfl)
    (fun f a c r b => add_one_mul C r ▸ norm_sub_le_of_le (hC f a c r b) (lim_norm_le z01 s a b)) (fun χ fi _ => sub_eq_zero.2 ?_) hf fun _ ⟨_, m, _⟩ => (mx.subset m).elim)
  obtain ⟨k, ch, e⟩ := exists_charSeq χ fi.lc fi.unr s.field hS
  obtain ⟨-, n, -, st, -⟩ := LimitFieldCharacters.char_steps s.field hS h fi e
  refine ((z.val χ _ _ k fi s.field hS e).congr ?_).unique (hasLim z01 s star (fi.lc.comp _).continuous hS st.lim (ch.mono fun _ h => h.isFn))
  filter_upwards [ae_le s, a, LimitFieldCharacters.ae_lev s.field hS s.level, ch, st.step, s.rank] with m le a lv ch st n1 using
    val₀_katz z01 star n1 le a lv ch st.finite

section Moment
open PowerSeries
variable {W G : Type} [CommRing W] [CA.IsCNL W] [PComplete p W] {x : W →+* Ultra ℂ_[p]}
  [Algebra ℤ_[p] W] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsFiniteZpModule p G]
  {π : ℕ → Form}

theorem coeff_ser (lt : ∀ a, ¬ IsUnit a → ‖x a‖ < 1) {γ : K.toSubgroup →ₜ* G} (hγ : UnrOut T γ) (l : Dir p G) (n : ℕ)
    (z : RankOneKatzMeasure B) (s : Seq1 B K π T) {θ : Iwasawa W G} (m : B.IsMeas star π T x 1 γ θ) :
    x (coeff n (ser (aug W G) l θ)) = B.lim star π T fun g => ofZp p (Ring.choose (l (γ g)).toAdd n) := by
  classical
  refine eq_of_forall_dist_le fun ε e0 => ?_
  have cb (j) (a : Multiplicative ℤ_[p]) : x (coeff j (bin W W a)) = ofZp p (Ring.choose a.toAdd j) := by
    rw [coeff_bin]; exact MeasureMoments.map_algebraMap_padicInt lt _
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ F, ‖x (coeff n (F * (bin W W (l u) - 1)))‖ ≤ ε := by
    have (j : ℕ) : ∀ᶠ a : Multiplicative ℤ_[p] in 𝓝 1, ‖x (coeff j (bin W W a - 1))‖ ≤ ε := by
      filter_upwards [Metric.tendsto_nhds.1 ((continuous_ofPadicInt.comp ((PadicInt.continuous_choose (p := p) j).comp continuous_toAdd)).tendsto 1) ε e0] with a h
      rw [← bin_one (W := W) (p := p), map_sub, map_sub, cb, cb, ← dist_eq_norm]; exact h.le
    obtain ⟨V, a, b, c⟩ := eventually_nhds_iff.1 ((eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).2 fun j _ => this j.2)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
    refine ⟨N.toOpenSubgroup.comap l.toMonoidHom l.continuous, fun u hu F => ?_⟩
    rw [coeff_mul, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e0.le fun j hj => ?_
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (MeasureMoments.norm_le lt _)).trans (a _ (hN hu) j hj)
  obtain ⟨F, hF⟩ : ∃ F : G ⧸ U.toSubgroup → Ultra ℂ_[p], ∀ g : G, ‖F g - ofZp p (Ring.choose (l g).toAdd n)‖ ≤ ε := by
    refine ⟨fun c => x (coeff n (bin W W (l c.out))), fun g => ?_⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    simpa only [e, map_mul, bin_mul, mul_sub, mul_one, map_sub, ← cb] using hU u u.2 (bin W W (l g))
  have fn := hγ.isLimFn.comp ((isLocallyConstant_mk U).comp F).continuous
  refine (IsUltrametricDist.dist_triangle_max _ (B.lim star π T fun g => F (γ g)) _).trans (max_le ?_ ?_) <;> rw [dist_eq_norm]
  swap
  · exact (congrArg norm (lim_sub z s fn (MeasureMoments.isLimFn hγ l n))).symm.trans_le
      (lim_norm_le z s (fn.comp₂ (MeasureMoments.isLimFn hγ l n) (· - ·) continuous_sub) fun g => hF _)
  have := lim_eq_sum z s (star := star) (η := 1) (.const 1) hγ U F
  simp only [← (isMeas_iff_coeff z s (η := 1) (.const 1) hγ).1 m] at this
  simp only [Pi.one_apply, one_mul] at this
  rw [this]; clear this m
  generalize θ = θ'
  revert θ'
  refine measure_induction (p := p) U ?_ ?_ ?_
  · intro a b h k
    refine le_trans (le_of_eq ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k))
    simp [mul_add, Finset.sum_add_distrib, add_sub_add_comm]
  · intro a g
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (MeasureMoments.norm_le lt a)).trans (hF g))
    rw [← norm_mul, norm_sub_rev, Finset.sum_eq_single (g : G ⧸ U.toSubgroup) (fun c _ h => by simp [h]) (by simp)]
    congr 1; simp [cb]; ring
  · intro a u hu
    have : proj U (of W u) = 1 := by rw [proj_of, (QuotientGroup.eq_one_iff u).2 hu]; rfl
    simpa [this, -proj_of] using hU u hu (ser (aug W G) l a)

end Moment

end ArtinAllFieldsLemmas.RankOneKatzPole₂
