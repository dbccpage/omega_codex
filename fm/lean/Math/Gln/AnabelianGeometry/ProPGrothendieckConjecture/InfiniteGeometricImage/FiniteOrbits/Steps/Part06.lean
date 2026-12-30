import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.DoubleCells

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology Multiplicative ProPGrothendieck.SO.M ProPGrothendieck.SO.SurfaceGraphMultiplier AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {u : MulAut Y.Q} {v : ℤ_[p]ˣ} {x y : Y.Q} {μ : Set Y.Q → ℚ_[p]} {S : Set Y.Q}
theorem intersectionMeasure_eq_zero_of_commute (hI : U.IsIntersectionPairingFamily I) (me : IsIntersectionMeasure I x y μ) (c : Commute x y) {V : Subgroup Y.Q} (cr : IsOpenCharacteristicSubgroup V) : μ (DoubleCosetsMeeting x y V) = 0 := by
  have n := C.normal_of_Cr cr
  have k : ∀ a ∈ Cyc x, ∀ b ∈ Cyc y, a * b = b * a := fun a m b o => Subgroup.topologicalClosure_minimal _ (t := Subgroup.centralizer (Cyc x : Set Y.Q)) (Subgroup.zpowers_le.2 fun a m =>
    (Subgroup.topologicalClosure_minimal _ (t := Subgroup.centralizer {y}) (Subgroup.zpowers_le.2 (by rintro _ rfl; exact c.symm)) (Set.isClosed_centralizer _) m y rfl).symm) (Set.isClosed_centralizer _) o a m
  let W : Subgroup Y.Q := ⟨⟨⟨DoubleCosetsMeeting x y V, fun a b => by
    obtain ⟨c, c1, s, s1, d, d1, rfl⟩ := sk_m.1 a
    obtain ⟨c', c2, s', s2, d', d2, rfl⟩ := sk_m.1 b
    exact sk_m.2 ⟨_, mul_mem c1 c2, _, mul_mem (n.conj_mem' s s1 c') (n.conj_mem s' s2 d), _, mul_mem d1 d2, by rw [show c * s * d * (c' * s' * d') = c * s * (d * c') * s' * d' by group, ← k c' c2 d d1]; group⟩⟩, sk_le V.one_mem⟩, fun a => by
    obtain ⟨c, c1, s, s1, d, d1, rfl⟩ := sk_m.1 a
    exact sk_m.2 ⟨_, inv_mem c1, _, n.conj_mem _ (inv_mem s1) (c * d⁻¹), _, inv_mem d1, by rw [show c⁻¹ * (c * d⁻¹ * s⁻¹ * (c * d⁻¹)⁻¹) * d⁻¹ = d⁻¹ * s⁻¹ * (d * c⁻¹) * d⁻¹ by group, ← k _ (inv_mem c1) d d1]; group⟩⟩
  have o : IsOpen (W : Set Y.Q) := cr.1.mul_left.mul_right
  show μ W = 0
  simpa [U.u_cm hI o c] using me.2.1 W 1 1 o (sk_m.2 ⟨x, self_mem_cyc₆ x, 1, V.one_mem, 1, one_mem _, by simp⟩) (sk_m.2 ⟨1, one_mem _, 1, V.one_mem, y, self_mem_cyc₆ y, by simp⟩)
theorem norm_intersectionMeasure_le_near_finite_set (fi : FewFixedPointsSmallMass) (ms : CellsAreClassesStatement) (hI : U.IsIntersectionPairingFamily I) (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ u) (nv : ¬ IsOfFinOrder v) (sq : IsPowerScaling u v x y) (me : IsIntersectionMeasure I x y μ) {F : Subgroup Y.Q} (cF : IsClosed (F : Set Y.Q)) (a : Cyc x ≤ F) (b : Cyc y ≤ F) (n : ℕ)
    (h : ∀ g ∈ F, (u ^ p ^ n) g ∈ DoubleCosetsMeeting x y {g} → g ∈ DoubleCosetsMeeting x y {1}) : ∀ᶠ V : Set Y.Q in (𝓝 1).smallSets, ∀ S, IsClopen S → DoubleCosetsMeeting x y S = S → u '' S = S → (∀ s ∈ S, ∃ f ∈ F, s * f ∈ V) → 1 ∉ S → ‖μ S‖ ≤ (p : ℝ)⁻¹ ^ n := by
  obtain ⟨T, hT⟩ := fi p Y I u v x y μ hI sm nv sq me _ (pow_ne_zero n hp.out.ne_zero)
  filter_upwards [(eventually_all_finset T).2 fun t _ => eventually_smallSets_forall.2 (show ∀ᶠ z in 𝓝 (1 : Y.Q), z⁻¹ * t ∈ F → t ∈ F from (em (t ∈ F)).elim (fun o => .of_forall fun _ _ => o) fun o =>
    mem_of_superset ((cF.isOpen_compl.preimage (show Continuous fun z : Y.Q => z⁻¹ * t by fun_prop)).mem_nhds (by simpa using o)) fun _ a b => (a b).elim)] with V hV S c d e f o
  refine ms p Y I u v x y μ hI sm nv sq me S n c d e fun g m w => o ?_
  obtain ⟨r, r1, t, t1, s, s1, rfl⟩ := sk_m.1 ((hT _).1 w)
  obtain ⟨z, z1, z2⟩ := f t (by simpa [mul_assoc, d] using mul_mul_mem_doubleCosetsMeeting (inv_mem r1) (inv_mem s1) (sk_le m))
  obtain ⟨r', r2, _, rfl, s', s2, e⟩ := sk_m.1 (h _ (mul_mem (mul_mem (a r1) (hV t t1 _ z2 (by simpa using z1))) (b s1)) w)
  simpa [← e, d] using mul_mul_mem_doubleCosetsMeeting (inv_mem r2) (inv_mem s2) (sk_le m)
set_option maxHeartbeats 800000 in
theorem noAtomAtOne_of (mx : IntersectionMeasureStatement) (f0 : F0) (fi : FewFixedPointsSmallMass) (ms : CellsAreClassesStatement) (fh : FreePairHeisenbergQuotient) : NoAtomAtOne := by
  intro p hp Y I u v a b μ hI sm nv sq me e e0
  by_cases c : Commute a b
  · exact ⟨⊤, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, fun V _ cr => by simpa [intersectionMeasure_eq_zero_of_commute hI me c cr]⟩
  obtain ⟨α, β, γ, cα, cβ, cγ, mu, a1, a2, b1, b2, g1, g2⟩ := fh p Y a b c _ rfl
  have cF := (Subgroup.closure {a, b}).isClosed_topologicalClosure
  have gn : ∀ H : Subgroup Y.Q, IsClosed (H : Set Y.Q) → a ∈ H → b ∈ H → (Subgroup.closure {a, b}).topologicalClosure ≤ H := fun H c r s => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by rintro _ (rfl | rfl) <;> assumption)) c
  have aF : a ∈ (Subgroup.closure {a, b}).topologicalClosure := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have bF : b ∈ (Subgroup.closure {a, b}).topologicalClosure := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  generalize (Subgroup.closure {a, b}).topologicalClosure = F at *
  have cy : ∀ z ∈ F, Cyc z ≤ F := fun z m => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) cF
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one e0 (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = p ^ (r + 2) := ⟨_, rfl⟩
  have N0 : N ≠ 0 := hN ▸ pow_ne_zero _ hp.out.ne_zero
  have nd : ∀ k : ℤ, (N : ℤ_[p]) ∣ k ↔ (N : ℤ) ∣ k := fun k => by simpa [hN] using PadicInt.pow_p_dvd_int_iff (p := p) (r + 2) k
  have N4 : 4 ≤ N := hN ▸ (Nat.pow_le_pow_left hp.out.two_le 2).trans (Nat.pow_le_pow_right hp.out.pos (by omega))
  have cl : IsClopen {z : ℤ_[p] | (N : ℤ_[p]) ∣ z} := by
    simp only [hN, Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← mem_closedBall_zero_iff]
    exact IsUltrametricDist.isClopen_closedBall (0 : ℤ_[p]) (zpow_pos (Nat.cast_pos.2 hp.out.pos) _).ne'
  obtain ⟨m, ⟨t, ht⟩, m0⟩ : ∃ m : ℕ, (N : ℤ_[p]) ∣ (v ^ m : ℤ_[p]ˣ) - 1 ∧ m ≠ 0 := ⟨_, Ideal.mem_span_singleton.1 (by
    rw [hN, Nat.cast_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, Units.val_pow_eq_pow_val, map_pow]
    exact congrArg Units.val (ZMod.pow_totient (Units.map (PadicInt.toZModPow (r + 2)).toMonoidHom v))), (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne'⟩
  replace sq := sk_sq sq m
  replace sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (u ^ m) := (SO.F.fdM Y).pow_mem sm m
  replace nv : ¬ IsOfFinOrder (v ^ m) := fun o => nv (o.of_pow m0)
  generalize u ^ m = u at *
  generalize v ^ m = v at *
  have t0 : t ≠ 0 := fun o => nv (by rw [show v = 1 from Units.ext (by simpa [o, sub_eq_zero] using ht)]; exact .one)
  obtain ⟨ε, cε, e1, er, ek⟩ := sk_e a
  obtain ⟨δ, cδ, d1, dr, dk⟩ := sk_e b
  have εF : ∀ z, ε z ∈ F := fun z => cy a aF (er.le ⟨z, rfl⟩)
  have δF : ∀ z, δ z ∈ F := fun z => cy b bF (dr.le ⟨z, rfl⟩)
  have o1 : α 1 = 0 ∧ β 1 = 0 ∧ γ 1 = 0 := by have := mu 1 F.one_mem 1 F.one_mem; simp at this; simpa [this.1] using this
  have iv : ∀ g ∈ F, α g⁻¹ = -α g ∧ β g⁻¹ = -β g ∧ γ g⁻¹ = α g * β g - γ g := fun g m => by
    obtain ⟨x, y, z⟩ := mu g m _ (inv_mem m)
    rw [mul_inv_cancel] at x y z
    exact ⟨by linear_combination o1.1 - x, by linear_combination o1.2.1 - y, by linear_combination o1.2.2 - z - α g * (o1.2.1 - y)⟩
  have ln : ∀ ζ : Multiplicative ℤ_[p] →* Y.Q, Continuous ζ → (∀ z, ζ z ∈ F) → γ (ζ (ofAdd 1)) = 0 → α (ζ (ofAdd 1)) * β (ζ (ofAdd 1)) = 0 → ∀ z, α (ζ (ofAdd z)) = z * α (ζ (ofAdd 1)) ∧ β (ζ (ofAdd z)) = z * β (ζ (ofAdd 1)) ∧ γ (ζ (ofAdd z)) = 0 :=
    fun ζ c m h k => as_all ((isClosed_eq (cα.comp_continuous c m) (by fun_prop)).inter ((isClosed_eq (cβ.comp_continuous c m) (by fun_prop)).inter (isClosed_eq (cγ.comp_continuous c m) continuous_const))) (by simpa using o1)
      fun z o => by simp [ofAdd_add, mu _ (m _) _ (m _), o, h, k, add_mul, mul_assoc]
  have εv := ln ε cε εF (e1 ▸ g1) (by simp [e1, b1])
  have δv := ln δ cδ δF (d1 ▸ g2) (by simp [d1, a2])
  simp only [e1, d1, a1, a2, b1, b2, mul_one, mul_zero] at εv δv
  have pf : ∀ {u v}, IsPowerScaling u v a b → ¬ IsOfFinOrder v → ∀ g ∈ F, (u g ∈ DoubleCosetsMeeting a b {g} → g ∈ DoubleCosetsMeeting a b {1}) ∧ (u g ∈ DoubleCosetsMeeting a a {g} → g ∈ DoubleCosetsMeeting a a {1}) := fun {u v} sq nv g m => by
    have ua : ∀ z, u (ε (ofAdd z)) = _ := ek u.toMonoidHom _ sq.1.1 sq.2.1
    have ub : ∀ z, u (δ (ofAdd z)) = _ := dk u.toMonoidHom _ sq.1.1 sq.2.2
    have uF : ∀ g ∈ F, u g ∈ F := gn (F.comap u.toMonoidHom) (cF.preimage sq.1.1) (show u a ∈ F from e1 ▸ ua 1 ▸ εF _) (show u b ∈ F from d1 ▸ ub 1 ▸ δF _)
    obtain ⟨-, x, y⟩ := gn ⟨⟨⟨{g | g ∈ F ∧ α (u g) = v * α g ∧ β (u g) = v * β g}, fun {g h} r s => ⟨mul_mem r.1 s.1, by simp [mu _ (uF _ r.1) _ (uF _ s.1), mu _ r.1 _ s.1, r.2, s.2, mul_add]⟩⟩, ⟨F.one_mem, by simp [o1]⟩⟩, fun {g} r => ⟨inv_mem r.1, by
        simp [iv _ (uF _ r.1), iv _ r.1, r.2]⟩⟩ (((cα.comp sq.1.1.continuousOn uF).prodMk (cβ.comp sq.1.1.continuousOn uF) |> fun l => cF.isClosed_eq l ((continuousOn_const.mul cα).prodMk (continuousOn_const.mul cβ))) |> fun l => by simpa using l)
      ⟨aF, by rw [← e1, ua]; simp [εv]⟩ ⟨bF, by rw [← d1, ub]; simp [δv]⟩ m
    have q : ¬ IsOfFinOrder (v ^ 2) := fun o => nv (o.of_pow two_ne_zero)
    constructor <;> intro h <;> obtain ⟨c, c1, s, s1, d, d2, w⟩ := sk_m.1 h <;> obtain rfl := s1.symm <;> obtain ⟨i, rfl⟩ : ∃ i, ε (ofAdd i) = c := er.ge c1
    · obtain ⟨k, rfl⟩ : ∃ k, δ (ofAdd k) = d := dr.ge d2
      simp only [← w, mu, mul_mem, εF, δF, m, εv, δv] at x y
      have := f0 p Y u _ (ε (ofAdd (-α g)) * g * δ (ofAdd (-β g))) sq.1 q (by
        rw [map_mul, map_mul, ua, ub, ← w, show v * -α g = -α g + -i by linear_combination x, show v * -β g = -k + -β g by linear_combination y]; simp [ofAdd_add, mul_assoc])
      exact sk_m.2 ⟨_, inv_mem (er.le ⟨ofAdd (-α g), rfl⟩), 1, rfl, _, inv_mem (dr.le ⟨ofAdd (-β g), rfl⟩), by rw [← this]; group⟩
    obtain ⟨k, rfl⟩ : ∃ k, ε (ofAdd k) = d := er.ge d2
    simp only [← w, mu, mul_mem, εF, m, εv] at x
    have := f0 p Y _ _ (g * ε (ofAdd (-α g))) (C.multiplier_Hm_mul (C.hasMultiplier_conj_one (ε (ofAdd i))⁻¹) sq.1) (by rwa [one_mul]) (by
      rw [MulAut.mul_apply, MulAut.conj_apply, map_mul, ua, ← w, show v * -α g = -k + -α g + -i by linear_combination x]; simp [ofAdd_add, mul_assoc])
    exact sk_m.2 ⟨1, one_mem _, 1, rfl, _, inv_mem (er.le ⟨ofAdd (-α g), rfl⟩), by rw [one_mul, ← this]; group⟩
  obtain ⟨ν, ne⟩ := mx p Y I a a hI
  have sa : IsPowerScaling u v a a := ⟨sq.1, sq.2.1, sq.2.1⟩
  replace pf := pf (sk_sq sq (p ^ r)) fun o => nv (o.of_pow (pow_ne_zero _ hp.out.ne_zero))
  let K : Subgroup Y.Q := ⟨⟨⟨{g | g ∈ F ∧ (N : ℤ_[p]) ∣ α g ∧ (N : ℤ_[p]) ∣ β g ∧ (N : ℤ_[p]) ∣ γ g}, fun {g h} r s => ⟨mul_mem r.1 s.1, by
    simp only [mu _ r.1 _ s.1]; exact ⟨r.2.1.add s.2.1, r.2.2.1.add s.2.2.1, (r.2.2.2.add s.2.2.2).add (r.2.1.mul_right _)⟩⟩⟩, ⟨F.one_mem, by simp [o1]⟩⟩, fun {g} r => ⟨inv_mem r.1, by
    simp only [iv _ r.1]; exact ⟨r.2.1.neg_right, r.2.2.1.neg_right, (r.2.1.mul_right _).sub r.2.2.2⟩⟩⟩
  have nK : ∀ f ∈ F, ∀ k ∈ K, f * k * f⁻¹ ∈ K := fun f m k ⟨r, ⟨x, k1⟩, ⟨y, k2⟩, z, k3⟩ => ⟨mul_mem (mul_mem m r) (inv_mem m), by
    simp only [mu _ (mul_mem m r) _ (inv_mem m), mu _ m _ r, iv _ m, k1, k2, k3]; exact ⟨⟨x, by ring⟩, ⟨y, by ring⟩, z + α f * y - x * β f, by ring⟩⟩
  have ev : ∀ f : Y.Q → ℤ_[p], ContinuousOn f F → f 1 = 0 → ∀ᶠ z in 𝓝[F] 1, (N : ℤ_[p]) ∣ f z := fun f c o => (c 1 F.one_mem).eventually (cl.2.mem_nhds (by simp [o]))
  obtain ⟨V₀, v1, v2⟩ := eventually_smallSets.1 (((norm_intersectionMeasure_le_near_finite_set fi ms hI sm nv sq me cF (cy a aF) (cy b bF) r fun g m => (pf g m).1).and (norm_intersectionMeasure_le_near_finite_set fi ms hI sm nv sa ne cF (cy a aF) (cy a aF) r fun g m => (pf g m).2)).and
    (eventually_smallSets_forall.2 (eventually_nhdsWithin_iff.1 ((ev α cα o1.1).and ((ev β cβ o1.2.1).and (ev γ cγ o1.2.2))))))
  obtain ⟨N₀, n1, n2⟩ := C.exists_Cr_subset_of_isOpen Y isOpen_interior (mem_interior_iff_mem_nhds.2 v1)
  refine ⟨N₀, n1, fun V le cr => lt_of_le_of_lt ?_ hr⟩
  obtain ⟨⟨sb, sa'⟩, vK⟩ := v2 V fun z m => interior_subset (n2 (le m))
  have nV := C.normal_of_Cr cr
  obtain ⟨W, mW⟩ : ∃ W : Subgroup Y.Q, ∀ g, g ∈ W ↔ ∃ y ∈ V, ∃ k ∈ K, y * k = g := ⟨V ⊔ K, fun g => Subgroup.mem_sup_of_normal_left⟩
  have VW : V ≤ W := fun y m => (mW _).2 ⟨y, m, 1, one_mem _, mul_one _⟩
  have KW : K ≤ W := fun y m => (mW _).2 ⟨1, one_mem _, y, m, one_mul _⟩
  have oW := Subgroup.isOpen_mono VW cr.1
  have WK : ∀ g ∈ W, g ∈ F → g ∈ K := fun g m o => by
    obtain ⟨y, y1, k, k1, rfl⟩ := (mW g).1 m
    replace o := (F.mul_mem_cancel_right k1.1).1 o
    exact mul_mem ⟨o, vK y y1 o⟩ k1
  have nW : ∀ f ∈ F, ∀ g ∈ W, f * g * f⁻¹ ∈ W := fun f m g o => by
    obtain ⟨y, y1, k, k1, rfl⟩ := (mW g).1 o
    exact (mW _).2 ⟨_, nV.conj_mem y y1 f, _, nK f m k k1, by group⟩
  have kc : ∀ f ∈ F, C.IsOpenInvariant (MulAut.conj f) W := fun f m => stabilizes_of_isOpen_of_mapsTo oW (nW f m)
  have ua : u a = a * ε (ofAdd (N * t)) := by rw [← ht, ← e1, ← map_mul]; exact (ek u.toMonoidHom _ sq.1.1 sq.2.1 1).trans (congrArg ε (show _ = (1 : ℤ_[p]) + (v - 1) by simp; rfl))
  have ub : u b = b * δ (ofAdd (N * t)) := by rw [← ht, ← d1, ← map_mul]; exact (dk u.toMonoidHom _ sq.1.1 sq.2.2 1).trans (congrArg δ (show _ = (1 : ℤ_[p]) + (v - 1) by simp; rfl))
  have εK : ∀ z, ε (ofAdd (N * z)) ∈ W := fun z => KW ⟨εF _, by simp [εv]⟩
  have δK : ∀ z, δ (ofAdd (N * z)) ∈ W := fun z => KW ⟨δF _, by simp [δv]⟩
  have uK : ∀ g ∈ F, u g * g⁻¹ ∈ W := fun g m => (gn ⟨⟨⟨{g | g ∈ F ∧ u g * g⁻¹ ∈ W}, fun {g h} r s => ⟨mul_mem r.1 s.1, by simpa [mul_assoc] using mul_mem r.2 (nW g r.1 _ s.2)⟩⟩, ⟨F.one_mem, by simp⟩⟩,
    fun {g} r => ⟨inv_mem r.1, by simpa [mul_assoc] using inv_mem (nW _ (inv_mem r.1) _ r.2)⟩⟩ (cF.inter ((W.isClosed_of_isOpen oW).preimage (sq.1.1.mul continuous_inv))) ⟨aF, ua ▸ nW a aF _ (εK t)⟩ ⟨bF, ub ▸ nW b bF _ (δK t)⟩ m).2
  have ku : C.IsOpenInvariant u W := stabilizes_of_isOpen_of_mapsTo oW fun g m => by
    obtain ⟨y, y1, k, k1, rfl⟩ := (mW g).1 m
    simpa using mul_mem (VW (cr.2 u sq.1.1 y y1)) (mul_mem (uK k k1.1) (KW k1))
  have pa : ∀ n : ℕ, a ^ n = ε (ofAdd n) := fun n => by rw [← e1, ← map_pow, ← ofAdd_nsmul]; simp
  have pb : ∀ n : ℕ, b ^ n = δ (ofAdd n) := fun n => by rw [← d1, ← map_pow, ← ofAdd_nsmul]; simp
  have aN : a ^ N ∈ W := by simpa [pa] using εK 1
  have bN : b ^ N ∈ W := by simpa [pb] using δK 1
  have fe : ∀ {i j : Fin N}, (N : ℤ_[p]) ∣ (i.1 : ℤ_[p]) - j.1 → i = j := fun {i j} h => Fin.ext (by
    have := Int.eq_zero_of_abs_lt_dvd ((nd (i.1 - j.1)).1 (by simpa using h)) (by rw [abs_lt]; omega); omega)
  have ce : ∀ y ∈ F, IsPowerScaling u v a y → ∀ g ∈ F, IsClopen (DoubleCosetsMeeting a y (W * {g})) ∧ u '' DoubleCosetsMeeting a y (W * {g}) = DoubleCosetsMeeting a y (W * {g}) ∧ (∀ s ∈ DoubleCosetsMeeting a y (W * {g}), ∃ f ∈ F, s * f ∈ (V : Set Y.Q)) ∧ (1 ∈ DoubleCosetsMeeting a y (W * {g}) → ∃ z, ∃ d ∈ Cyc y, ε (ofAdd z) * d * g⁻¹ ∈ K) :=
    fun y o s g m => ⟨sk_cl (sk_co oW g), by rw [sk_im s, image_rightCoset_eq ku]; exact congrArg _ (Set.ext fun z => by rw [sk_mc, sk_mc, ← W.mul_mem_cancel_right (uK g m)]; simp), fun z h => by
      obtain ⟨c, c1, s, s1, d, d2, rfl⟩ := sk_m.1 h
      obtain ⟨x, x1, k, k1, w⟩ := (mW _).1 (sk_mc.1 s1)
      exact ⟨_, inv_mem (mul_mem (mul_mem (mul_mem (cy a aF c1) k1.1) m) (cy y o d2)), Set.mem_of_eq_of_mem (by rw [← inv_mul_cancel_right s g, ← w]; group) (nV.conj_mem x x1 c)⟩, fun h => by
      obtain ⟨c, c1, s, s1, d, d2, w⟩ := sk_m.1 h
      obtain ⟨z, w'⟩ := er.ge (inv_mem c1)
      exact ⟨z, _, inv_mem d2, WK _ (Set.mem_of_eq_of_mem (by rw [show ε (ofAdd z) = _ from w', ← mul_one c⁻¹, ← w]; group) (sk_mc.1 s1)) (mul_mem (mul_mem (εF _) (cy y o (inv_mem d2))) (inv_mem m))⟩⟩
  have ib : ∀ g ∈ F, μ (DoubleCosetsMeeting a b (W * {g})) = I W (a ^ N) (g * b ^ N * g⁻¹) := fun g m => sk_n me oW N0 aN (nW g m _ bN) (fun z => ((kc a aF).2 z).symm) fun i j i' j' h => by
    simp only [pa, pb] at h
    obtain ⟨-, x, y, -⟩ := WK _ h (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem))
    simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, εv, δv] at x y
    exact Prod.ext (fe (x.trans (Eq.dvd (by ring)))) (fe (y.trans (Eq.dvd (by ring))))
  have nm : ∀ z : ℤ_[p], ‖(z : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ r ↔ (p : ℤ_[p]) ^ r ∣ z := fun z => by rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, inv_pow]; rfl
  have s1 : ∀ g ∈ F, ∀ k : ℤ, 0 < k → k < 4 → γ g - α g * β g = k → (p : ℤ_[p]) ^ r ∣ I W (a ^ N) (g * b ^ N * g⁻¹) := fun g m k k0 k4 w => (nm _).1 (ib g m ▸ let ⟨x, y, z, o⟩ := ce b bF sq g m; sb _ x doubleCosetsMeeting_idem y z fun h => by
    obtain ⟨i, d, d2, -, ⟨x, o1⟩, ⟨y, o2⟩, z, o3⟩ := o h
    obtain ⟨j, rfl⟩ := (ofAdd.surjective.exists (p := fun z => δ z = d)).1 (dr.ge d2)
    simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, εv, δv] at o1 o2 o3
    have := Int.le_of_dvd k0 ((nd k).1 ⟨i * y - z, by linear_combination i * o2 - o3 - w⟩)
    omega)
  have s2 : ∀ g ∈ F, IsUnit (β g) → (p : ℤ_[p]) ^ r ∣ I W (a ^ N) (g * a ^ N * g⁻¹) := fun g m w => (nm _).1 (sk_n ne oW N0 aN (nW g m _ aN) (fun z => ((kc a aF).2 z).symm) (fun i j i' j' h => by
      simp only [pa] at h
      obtain ⟨-, x, -, y⟩ := WK _ h (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem))
      simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, εv] at x y
      obtain rfl : j' = j := fe (w.dvd_mul_right.1 (y.trans (Eq.dvd (by ring))))
      exact Prod.ext (fe (x.trans (Eq.dvd (by ring)))) rfl) ▸ let ⟨x, y, z, o⟩ := ce a aF sa g m; sa' _ x doubleCosetsMeeting_idem y z fun h => by
    obtain ⟨i, d, d2, -, -, o2, -⟩ := o h
    obtain ⟨j, rfl⟩ := (ofAdd.surjective.exists (p := fun z => ε z = d)).1 (er.ge d2)
    simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, εv, zero_add, dvd_neg] at o2
    have := Int.le_of_dvd one_pos ((nd 1).1 (by simpa using o2.trans w.dvd))
    omega)
  have P := hI W oW
  have ho := U.u_ho hI oW aN
  have sc : ∀ ζ : Multiplicative ℤ_[p] →* Y.Q, Continuous ζ → ζ (ofAdd N) ∈ W → ∀ g ∈ F, ∀ z, g * ζ (ofAdd (N * z)) * g⁻¹ ∈ W ∧ I W (a ^ N) (g * ζ (ofAdd (N * z)) * g⁻¹) = z * I W (a ^ N) (g * ζ (ofAdd N) * g⁻¹) :=
    fun ζ c o g m => form_on_line_mul ho oW (e := (MulAut.conj g).toMonoidHom.comp ζ) ((continuous_const.mul c).mul continuous_const) (nW g m _ o)
  have A := sc ε cε (pa N ▸ aN)
  have B := sc δ cδ (pb N ▸ bN)
  simp only [← pa, ← pb] at A B
  obtain ⟨w, hw⟩ : ∃ w, w = b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b * a⁻¹ * b := ⟨_, rfl⟩
  have wW : w ∈ W := KW ⟨by rw [hw]; (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem), by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [hw, mu, iv, a1, a2, b1, b2, g1, g2]; norm_num⟩
  have key := P.2.2.1 u _ sq.1 ku (a ^ N) w
  rw [map_pow, P.2.1, pairing_padicPow_right hI oW sq.2.1, P.2.1 _ (a ^ N), show u w = 1 * δ (ofAdd (N * -t)) * 1⁻¹ * (b⁻¹ * δ (ofAdd (N * -t)) * b⁻¹⁻¹) *
      (b⁻¹ * b⁻¹ * a * ε (ofAdd (N * t)) * (b⁻¹ * b⁻¹ * a)⁻¹) *
      (b⁻¹ * b⁻¹ * a * b * δ (ofAdd (N * t)) * (b⁻¹ * b⁻¹ * a * b)⁻¹) *
      (b⁻¹ * b⁻¹ * a * b * a * ε (ofAdd (N * t)) * (b⁻¹ * b⁻¹ * a * b * a)⁻¹) *
      (b⁻¹ * b⁻¹ * a * b * a * δ (ofAdd (N * -t)) * (b⁻¹ * b⁻¹ * a * b * a)⁻¹) *
      (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * ε (ofAdd (N * -t)) * (b⁻¹ * b⁻¹ * a * b * a * b⁻¹)⁻¹) *
      (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b * δ (ofAdd (N * t)) * (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b)⁻¹) *
      (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b * ε (ofAdd (N * -t)) * (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b)⁻¹) * w * (1 * δ (ofAdd (N * t)) * 1⁻¹) by
    simp only [hw, map_mul, map_inv, ua, ub, mul_neg, ofAdd_neg]; group] at key
  simp (disch := repeat' first | exact wW | exact (A _ (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) _).1 | exact (B _ (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) _).1 | apply W.mul_mem) only [fun y z (r : y ∈ W) (s : z ∈ W) => ho.2.2 y r z s] at key
  simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [A, B] at key
  have u2 : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 Y.odd))
  obtain ⟨x1, y1⟩ := s2 (b⁻¹ * b⁻¹ * a) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, b1, b2]; norm_num [u2])
  obtain ⟨x2, y2⟩ := s1 (b⁻¹ * b⁻¹ * a * b) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) 2 (by omega) (by omega) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, a1, a2, b1, b2, g1, g2]; norm_num)
  obtain ⟨x3, y3⟩ := s2 (b⁻¹ * b⁻¹ * a * b * a) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, b1, b2]; norm_num [u2])
  obtain ⟨x4, y4⟩ := s1 (b⁻¹ * b⁻¹ * a * b * a) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) 3 (by omega) (by omega) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, a1, a2, b1, b2, g1, g2]; norm_num)
  obtain ⟨x5, y5⟩ := s2 (b⁻¹ * b⁻¹ * a * b * a * b⁻¹) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, b1, b2]; norm_num [u2])
  obtain ⟨x6, y6⟩ := s1 (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) 1 (by omega) (by omega) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, a1, a2, b1, b2, g1, g2]; norm_num)
  obtain ⟨x7, y7⟩ := s2 (b⁻¹ * b⁻¹ * a * b * a * b⁻¹ * a⁻¹ * b) (by (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) (by simp (disch := (repeat' first | with_reducible assumption | exact εF _ | exact δF _ | exact F.one_mem | apply F.mul_mem | apply F.inv_mem)) only [mu, iv, b1, b2]; norm_num [u2])
  have fin : (p : ℤ_[p]) ^ r ∣ I W (a ^ N) (1 * b ^ N * 1⁻¹) := ⟨x1 + x2 + x3 - x4 - x5 + x6 - x7 - p ^ 2 * I W (a ^ N) w, mul_left_cancel₀ (mul_ne_zero v.ne_zero t0) (by
    rw [y1, y2, y3, y4, y5, y6, y7, Units.val_pow_eq_pow_val, show b⁻¹ * b ^ N * b⁻¹⁻¹ = 1 * b ^ N * 1⁻¹ by group] at key
    rw [hN, Nat.cast_pow] at ht
    linear_combination -key - v * I W (a ^ N) w * ht)⟩
  obtain ⟨x, y, z, -⟩ := ce b bF sq 1 F.one_mem
  have le' : DoubleCosetsMeeting a b V ⊆ DoubleCosetsMeeting a b (W * {1}) := Set.mul_subset_mul_right (Set.mul_subset_mul_left fun g m => by simpa using VW m)
  have cV : IsClopen (DoubleCosetsMeeting a b V) := sk_cl ⟨V.isClosed_of_isOpen cr.1, cr.1⟩
  have := me.1 _ _ cV (x.diff cV) Set.disjoint_sdiff_right
  rw [Set.union_diff_cancel le', ib 1 F.one_mem] at this
  rw [← add_sub_cancel_right (μ _) (μ (DoubleCosetsMeeting a b (W * {1}) \ DoubleCosetsMeeting a b V)), ← this, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((nm _).2 fin) <| (norm_neg _).trans_le (sb _ (x.diff cV) (sk_df doubleCosetsMeeting_idem) (by
    rw [Set.image_diff u.injective, y, sk_im sq]; simpa using congrArg (fun S => DoubleCosetsMeeting a b W \ DoubleCosetsMeeting a b S) (by simpa using image_rightCoset_eq (stabilizes_of_isOpen_of_mapsTo cr.1 (cr.2 u sq.1.1)) 1)) (fun s m => z s m.1) fun o => o.2 (sk_le V.one_mem)))
end ProPGrothendieck.SO.FiniteOrbits₃
