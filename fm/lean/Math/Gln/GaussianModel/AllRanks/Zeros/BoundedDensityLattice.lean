import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Slope
import Gln.GaussianModel.AllRanks.HodgeSign.BallTransform
import Gln.GaussianModel.AllRanks.Chain.ClosedSubgroupLines

noncomputable section
namespace Grand.Zero
open Matrix Set Limit Tube Label 𝔸
variable {n : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} {c : Chain n} {t t' : ℝ}

theorem inv_smul_mem_of_local {p d m : ℕ} [NeZero m] {y : Fin n → 𝔸f} (l : Chain.IsLocal p y) (h : p.Prime) (b : ¬p ∣ d) (e : y ∈ lattice _ m) : (d : ℚ)⁻¹ • y ∈ lattice _ m := by
  have z : d ≠ 0 := fun e => b (e ▸ dvd_zero _)
  have k := fun e => (l.map (DistribSMul.toAddMonoidHom _ (m : ℚ)⁻¹) (continuous_const_smul _)).mem_lattice h e b
  simp only [mem_lattice, DistribSMul.toAddMonoidHom_apply, Pi.smul_apply] at k e ⊢
  simpa [smul_mem_multiples_iff, NeZero.ne m, z, e, mul_comm] using k

theorem mem_atoms_of_smul (s : c.z = 0) (m : t' ∈ c.times N.mod) (l : t ≤ t') {d : ℕ} (k : ¬c.leg ∣ d) {x} (a : x ∈ c.atoms N t') (b : d • x ∈ c.atoms N t) :
    x ∈ c.atoms N t := by
  obtain ⟨y, i, a⟩ := a
  obtain ⟨w, j, b⟩ := b
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun e => k (e ▸ dvd_zero _)
  have loc := c.isLocal_of_mem_group N.mod s m (sub_mem (c.group_mono _ l b) (nsmul_mem a d)) (by rw [map_sub, map_nsmul]; exact sub_self _)
  rw [map_sub, map_nsmul, finite_vec, finite_vec] at loc
  have e := Window.inCell_zero.1 (by simpa using j.sub (i.zsmul d) : N.InCell (w - d • y) 0)
  have := i.add (Window.inCell_zero.2 (inv_smul_mem_of_local loc c.leg_prime k e))
  rw [add_zero, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ z, add_sub_cancel] at this
  refine ⟨_, this, ?_⟩
  convert c.inv_smul_mem_group N.mod s k b using 1
  exact funext fun i => Prod.ext ((eq_inv_smul_iff₀ z).2 (Nat.cast_smul_eq_nsmul ℚ d (x.1 i))) rfl

theorem ball_eq_of_leg (s : c.z = 0) (m : t' ∈ c.times N.mod) (l : t ≤ t') (r : (c.ball N t).rank = n) (big : N.size < c.leg)
    (k : N.size ^ n * (c.ball N t').density < c.leg * (c.ball N t).density) : c.ball N t = c.ball N t' := by
  obtain ⟨f, f', e, e', -⟩ := (precedes m l).embeds.exists_full r
  have p := e ▸ c.points_ball N s (c.isLowerSet_times _ l m)
  have p' := e' ▸ c.points_ball N s m
  have den : (N.den : ℝ)⁻¹ ≠ 0 := by simp [NeZero.ne N.den]
  have (j : Fin n) : ∃ a, f.g *ᵥ pt (Pi.single j 1) = f'.g *ᵥ pt a :=
    (HodgeSignConclusion.mem_points.1 (p'.ge (c.atoms_mono N l (p.le ((HodgeSignConclusion.mem_points (x := (.toLp 2 ((N.den : ℝ)⁻¹ • f.g *ᵥ pt (Pi.single j 1)), f.cell *ᵥ fun i => (Pi.single j 1 : Fin n → ℤ) i))).2
      ⟨Pi.single j 1, rfl, by simp⟩))))).imp
      fun _ h => smul_right_injective _ den h.1
  obtain ⟨A, a⟩ : ∃ A : Matrix (Fin n) (Fin n) ℤ, f.g = f'.g * ofInt A := by
    choose a h using this
    exact ⟨(of a)ᵀ, Matrix.ext fun i j => .trans (by simp) (congrFun (h j) i)⟩
  have d {f : FramedBall n N n} {t} (e : f.ball = c.ball N t) : f.coords.density = |f.g.det|⁻¹ :=
    have := (AtomicBall.isSharp_ball f).1 (e ▸ isSharp_of_z s N t)
    Coord.density_sharp this.1 this.2
  have pos := Coord.density_pos f.proper.posDef
  have q : f.coords.density = f'.coords.density / A.det.natAbs := by simp [d e, d e', a, det_ofInt, div_eq_inv_mul]
  have ne : A.det.natAbs ≠ 0 := fun z => by simp [q, z] at pos
  have lt : A.det.natAbs < c.leg := by
    grw [← e, ← e', AtomicBall.density_ball_le f le_rfl, ← AtomicBall.le_density_ball f', ← (eq_div_iff (Nat.cast_ne_zero.2 ne)).1 q, ← mul_assoc, mul_comm] at k
    exact_mod_cast lt_of_mul_lt_mul_right k (by positivity)
  rw [c.ball_of_sharp N s, c.ball_of_sharp N s]
  refine congrArg _ ((c.atoms_mono N l).antisymm fun x h => mem_atoms_of_smul s m l
    (c.leg_prime.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (NeZero.pos _) big) (Nat.not_dvd_of_pos_of_lt ne.bot_lt lt)) h ?_)
  obtain ⟨v, h, -⟩ := HodgeSignConclusion.mem_points.1 (p'.ge h)
  obtain ⟨w, u⟩ : ∃ w, A *ᵥ w = A.det.natAbs • v := ⟨A.det.sign • A.adjugate *ᵥ v, by
    rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, Int.sign_mul_self_eq_natAbs, natCast_zsmul]⟩
  have sm (k : ℕ) (v : Fin n → ℤ) : pt (k • v) = k • pt v := by ext; simp
  refine p.le (HodgeSignConclusion.mem_points.2 ⟨N.size • w, ?_, ?_⟩)
  · rw [a, ← mulVec_mulVec, ofInt_mulVec, mulVec_smul, u, smul_smul, sm, mulVec_smul, smul_comm, ← h]; rfl
  · convert zero_mem f.tors; ext; simp [mulVec, dotProduct]

variable (P) in
theorem livesOn_alone_leg (U : Chart n N) {a : ℝ} (pos : 0 < a) (b : ℝ) : LivesOn (cls (z (P := P))) {p | N.size < (chain p).leg ∧ z p = 0 ∧ (chain p ∈ U.patch →
    ∀ t ∈ (chain p).times N.mod, ((chain p).ball N t).density ∈ Icc a b → (chain p).ball N t = U.ball (chain p))} := by
  have d := U.density_pos
  have ev {a : ℝ} (pos : 0 < a) (b) := (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_gt_atTop ((N.size : ℝ) ^ n * b)
  obtain ⟨ℓ, prime, big, A, B⟩ := ((Filter.frequently_atTop.2 Nat.exists_infinite_primes).and_eventually
    ((Filter.eventually_gt_atTop N.size).and ((ev pos (2 * U.density)).and (ev (half_pos d) b)))).exists
  refine (livesOn_fibreWeight_ne_zero prime.one_lt).mono fun p ne => ?_
  have s := (mul_eq_zero.1 ((chain p).z_mul_fibreWeight ℓ)).resolve_right ne
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (chain p).leg_prime prime).1 (not_not.1 (mt (chain p).fibreWeight_eq_zero ne))
  refine ⟨big, s, fun m t time ⟨l, r⟩ => ?_⟩
  obtain ⟨τ, m⟩ := Chart.IsSharp.exists_meets ⟨m, s⟩
  obtain ⟨u, v⟩ := m.ball ▸ Chart.density_near m.mem
  refine .trans ?_ m.ball
  rcases le_total t τ with o | o
  · exact ball_eq_of_leg s m.time o (AtomicBall.rank_of_density (pos.trans_le l)) big (lt_of_le_of_lt (by gcongr; linarith) (A.trans_le (by gcongr)))
  · exact (ball_eq_of_leg s time o m.heightLE.rank_eq big (lt_of_le_of_lt (by gcongr) (B.trans_le (by gcongr; linarith)))).symm

variable (P) in
theorem livesOn_alone (U : Chart n N) {a : ℝ} (pos : 0 < a) (b : ℝ) : LivesOn (cls (z (P := P))) {p | z p = 0 ∧ (chain p ∈ U.patch →
    ∀ t ∈ (chain p).times N.mod, ((chain p).ball N t).density ∈ Icc a b → (chain p).ball N t = U.ball (chain p))} :=
  (livesOn_alone_leg P U pos b).mono fun _ => And.right

theorem exists_range (j : ℤ) : ∃ a > 0, ∃ b, ∀ l ∈ uIcc 0 j, ∀ Δ, stepAt l Δ ≠ stepAt 0 Δ → Δ ∈ Icc a b := by
  have mono := zpow_right_mono₀ (a := (11 / 10 : ℝ)) (by norm_num)
  refine ⟨25 / 26 * (11 / 10) ^ min 0 j, by positivity, 26 / 25 * (11 / 10) ^ max 0 j, fun l ⟨a, b⟩ Δ ne => ⟨not_lt.1 fun o => ne ?_, not_lt.1 fun o => ne ?_⟩⟩
  · rw [stepAt_eq_one (by linarith [mono a]), stepAt_eq_one (by linarith [mono (min_le_left 0 j)])]
  · rw [stepAt_eq_zero (by linarith [mono b]), stepAt_eq_zero (by linarith [mono (le_max_left 0 j)])]

variable (P) in
theorem exists_adapted (U : Chart n N) : ∃ j, U.Adapted j ∧ (∀ x ∈ U.box, stepAt j (U.datum.ball x).density = stepAt 0 (U.datum.ball x).density) ∧
    LivesOn (cls (z (P := P))) {p | z p = 0 ∧ (chain p ∈ U.patch →
      ∀ l ∈ uIcc 0 j, ∀ t ∈ (chain p).times N.mod, exactCut N l 0 ((chain p).ball N t) = exactCut N 0 0 ((chain p).ball N t))} := by
  obtain ⟨j, e⟩ : ∃ j, j = max (U.index - 1) (min 0 (U.index + 2)) := ⟨_, rfl⟩
  obtain ⟨a, pos, b, r⟩ := exists_range j
  have k : ∀ l ∈ uIcc 0 j, ∀ x ∈ U.box, stepAt l (U.datum.ball x).density = stepAt 0 (U.datum.ball x).density := fun l ⟨_, _⟩ _ x => by
    obtain rfl | o | o : l = 0 ∨ (l + 1 ≤ U.index ∧ 0 + 1 ≤ U.index) ∨ U.index + 2 ≤ l ∧ U.index + 2 ≤ 0 := by omega
    · rfl
    · rw [Chart.stepAt_eq_zero x o.1, Chart.stepAt_eq_zero x o.2]
    · rw [Chart.stepAt_eq_one x o.1, Chart.stepAt_eq_one x o.2]
  refine ⟨j, U.adapted (by omega) (by omega), k j right_mem_uIcc, (livesOn_alone P U pos b).mono fun p ⟨s, h⟩ => ⟨s, fun m l i t time => ?_⟩⟩
  simp only [exactCut_zero]
  exact by_contra fun ne => ne (h m t time (r l i _ ne) ▸ k l i _ (Chart.IsSharp.point_mem ⟨m, s⟩))

end Grand.Zero
