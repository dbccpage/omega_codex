import Gln.GaussianModel.AllRanks.Chart.FullBalls

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Set Filter Topology
open scoped Classical

variable {n j : ℕ} {N : Window} {R : ℝ} {x y : Coord n} {F G : Coord n → ℝ} {B : AtomicBall n N}

namespace Tube.Datum

variable {d d' : Datum n N}

theorem atoms_eq_iff : d'.atoms = d.atoms ↔ d'.tors = d.tors ∧ ∀ i, (d'.cell - d.cell).col i ∈ d.tors := by
  refine ⟨fun h => ⟨AddSubgroup.ext fun a => ?_, fun i => ?_⟩, fun ⟨e, h⟩ => AddSubgroup.ext fun p => ?_⟩
  · simpa [mem_atoms, ← Pi.zero_def] using SetLike.ext_iff.1 h (0, a)
  · have e : (fun k => ((Pi.single i 1 : Fin n → ℤ) k : ZMod N.size)) = Pi.single i 1 := by ext; simp [Pi.single_apply]
    have := SetLike.ext_iff.1 h (Pi.single i 1, d'.cell.col i)
    simp only [mem_atoms, e, mulVec_single_one, sub_self, zero_mem, true_iff] at this
    exact this
  · have : (d'.cell - d.cell) *ᵥ (fun i => (p.1 i : ZMod N.size)) ∈ d.tors := by
      convert d.tors.sum_mem (t := .univ) fun i _ => d.tors.zsmul_mem (h i) (p.1 i) using 1
      ext; simp [mulVec, dotProduct, mul_comm]
    rw [mem_atoms, mem_atoms, e, ← d.tors.add_mem_cancel_right this, sub_mulVec, sub_add_sub_cancel]

theorem mem_atoms_turn {γ p} : p ∈ (d.turn γ).atoms ↔ (γ.1 *ᵥ p.1, p.2) ∈ d.atoms := by
  have : γ.1.map Int.cast *ᵥ (fun i => (p.1 i : ZMod N.size)) = fun i => ((γ.1 *ᵥ p.1) i : ZMod N.size) := by ext; simp [mulVec, dotProduct]
  simp only [mem_atoms, turn, ← mulVec_mulVec, this]

@[simp] theorem turn_one (d : Datum n N) : d.turn 1 = d := by simp [turn]

theorem turn_turn (d : Datum n N) (γ γ') : (d.turn γ).turn γ' = d.turn (γ * γ') := by
  simp only [turn, mul_assoc, Units.val_mul]; congr 2; exact (Matrix.map_mul (f := Int.castRingHom _)).symm

theorem atoms_turn_congr (h : d.atoms = d'.atoms) (γ) : (d.turn γ).atoms = (d'.turn γ).atoms := by ext; simp [mem_atoms_turn, h]

theorem _root_.Grand.FramedBall.ball_eq_iff_coords {f f' : FramedBall n N n} :
    f.ball = f'.ball ↔ ∃ γ, f'.coords = f.coords.act γ ∧ f'.datum.atoms = (f.datum.turn γ).atoms := by
  rw [FramedBall.ball_eq_iff_matrix]
  exact ⟨fun ⟨a, b, γ, c, d, e⟩ => ⟨γ, Coord.ext c d a, atoms_eq_iff.2 ⟨b, e⟩⟩,
    fun ⟨γ, a, b⟩ => ⟨congr(Coord.q' $a), (atoms_eq_iff.1 b).1, γ, congr(Coord.g $a), congr(Coord.q $a), (atoms_eq_iff.1 b).2⟩⟩

theorem ball_eq_iff (hx : x.Proper) (hy : y.Proper) : d.ball x = d'.ball y ↔ ∃ γ, y = x.act γ ∧ d'.atoms = (d.turn γ).atoms := by
  simp [ball, FramedBall.ball_eq_iff_coords, hx, hy]

theorem ball_turn (hx : x.Proper) (d : Datum n N) (γ) : (d.turn γ).ball (x.act γ) = d.ball x :=
  ((ball_eq_iff hx (hx.act γ)).2 ⟨γ, rfl, rfl⟩).symm

open Classical in
theorem sum_ball (d : Datum n N) (F : Coord n → ℝ) (f : FramedBall n N n) :
    d.sum F f.ball = ∑ᶠ γ, if (f.datum.turn γ).atoms = d.atoms then F (f.coords.act γ) else 0 := by
  have h : ∃ f' : FramedBall n N n, f'.ball = f.ball := ⟨f, rfl⟩
  obtain ⟨γ, a, b⟩ := FramedBall.ball_eq_iff_coords.1 h.choose_spec.symm
  rw [sum, dite_eq_left h]
  refine finsum_eq_of_bijective (γ * ·) (Group.mulLeft_bijective γ) fun δ => ?_
  rw [a, atoms_turn_congr b, turn_turn, Coord.act_act]

theorem exists_of_sum_ne (h : d.sum F B ≠ 0) : ∃ x : Coord n, x.Proper ∧ B = d.ball x ∧ F x ≠ 0 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain rfl : j = n := by_contra fun z => h (d.sum_of_rank F (by simpa))
  contrapose! h
  rw [sum_ball]
  refine finsum_eq_zero_of_forall_eq_zero fun γ => ite_eq_right_iff.2 fun e => h _ (f.proper.act γ) ?_
  rw [← f.ball_coords, ball_eq_iff f.proper (f.proper.act γ)]
  exact ⟨γ, rfl, e.symm⟩

theorem sum_congr (h : ∀ x : Coord n, x.Proper → B = d.ball x → F x = G x) : d.sum F B = d.sum G B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rcases eq_or_ne j n with rfl | z
  · rw [sum_ball, sum_ball]
    refine finsum_congr fun γ => ite_congr rfl (fun e => h _ (f.proper.act γ) ?_) fun _ => rfl
    rw [← f.ball_coords, ball_eq_iff f.proper (f.proper.act γ)]
    exact ⟨γ, rfl, e.symm⟩
  · rw [d.sum_of_rank F (by simpa), d.sum_of_rank G (by simpa)]

theorem sum_mul (d : Datum n N) (F : Coord n → ℝ) (a : ℝ) (B) : d.sum (fun x => F x * a) B = d.sum F B * a := by
  unfold sum; split_ifs <;> simp [finsum_mul]

theorem sum_mul_ball (d : Datum n N) (F : Coord n → ℝ) (W : AtomicBall n N → ℝ) (B) :
    d.sum (fun x => F x * W (d.ball x)) B = d.sum F B * W B :=
  (sum_congr fun x _ e => by rw [e]).trans (d.sum_mul F _ B)

theorem sum_nonneg (d : Datum n N) (h : ∀ x : Coord n, x.Proper → 0 ≤ F x) (B) : 0 ≤ d.sum F B := by
  unfold sum; split_ifs
  · exact finsum_nonneg fun γ => ite_nonneg (h _ ((BallForms.proper _).act γ)) le_rfl
  · rfl

@[simp] theorem rank_ball (d : Datum n N) (x) : (d.ball x).rank = n := by simp [ball]

@[simp] theorem tors_ball (d : Datum n N) (x) : (d.ball x).tors = d.tors := by simp [ball]

theorem q'_ball (d : Datum n N) (h : x.Proper) : (d.ball x).q' = x.q' := by simp [ball, h.forms_q']

theorem isSharp_ball (d : Datum n N) (h : x.Proper) : (d.ball x).IsSharp ↔ x.q = 0 ∧ x.q' = 0 := by simp [ball, h.forms_q', h.forms_q]

theorem density_ball (d : Datum n N) (h : x.Proper) : (d.ball x).density = Nat.card d.tors * x.density := by
  rw [ball, AtomicBall.density_ball, frame_forms, h.coords_forms, frame_tors]

theorem move_ball (d : Datum n N) (h : x.Proper) (a) : (d.ball x).move a = d.ball (x.flow (Real.exp (2 * a))) := by
  rw [ball, AtomicBall.move_ball, ← FramedBall.ball_coords]
  exact congr(d.ball $((x.forms.coords_flow a).trans (by rw [h.coords_forms])))

theorem shapeLE_ball (d : Datum n N) (h : x.Proper) : (d.ball x).ShapeLE R ↔ ∃ γ, (x.act γ).ShapeLE R := by
  refine ⟨fun ⟨f, e, l⟩ => ?_, fun ⟨γ, l⟩ => ⟨_, ball_turn h d γ, by simpa [h.act γ]⟩⟩
  obtain ⟨γ, k, -⟩ := (ball_eq_iff h f.proper).1 (f.ball_coords.trans e).symm
  exact ⟨γ, k ▸ l⟩

theorem heightLE_ball (d : Datum n N) (h : x.Proper) : (d.ball x).HeightLE R ↔ ∃ γ, (x.act γ).HeightLE R := by
  refine ⟨fun ⟨f, e, l⟩ => ?_, fun ⟨γ, l⟩ => ⟨_, ball_turn h d γ, by simpa [h.act γ]⟩⟩
  obtain ⟨γ, k, -⟩ := (ball_eq_iff h f.proper).1 (f.ball_coords.trans e).symm
  exact ⟨γ, k ▸ l⟩

variable (N) in
def point (g : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℤ) × N.Cell n →+ N.Point n :=
  .mk' (fun p => (WithLp.toLp 2 ((N.den : ℝ)⁻¹ • g *ᵥ pt p.1), p.2)) fun p q => by simp [pt_add, mulVec_add]

@[simp] theorem point_apply (g : Matrix (Fin n) (Fin n) ℝ) (p) : point N g p = (WithLp.toLp 2 ((N.den : ℝ)⁻¹ • g *ᵥ pt p.1), p.2) := rfl

def lattice (d : Datum n N) (g : Matrix (Fin n) (Fin n) ℝ) : AddSubgroup (N.Point n) := d.atoms.map (point N g)

theorem points_ball (d : Datum n N) (h : x.Proper) : (d.ball x).points = d.lattice x.g := by
  have e (a : (d.frame x).Atom) : (d.frame x).addr a = point N x.g (a.1, d.cell *ᵥ (fun i => (a.1 i : ZMod N.size)) + a.2.1) := by
    refine Prod.ext ?_ rfl
    rw [FramedBall.addr_fst, BallForms.pos_apply, point_apply, ← mulVec_smul, frame_forms, h.forms_g]
    congr 2; ext; simp [div_eq_inv_mul]
  rw [ball, AtomicBall.points_ball]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩; exact ⟨_, by rw [SetLike.mem_coe, mem_atoms, add_sub_cancel_left]; exact a.2.2, (e a).symm⟩
  · rintro _ ⟨p, m, rfl⟩; exact ⟨(p.1, ⟨_, d.mem_atoms.1 m⟩), by rw [e]; simp⟩

theorem card_tors_le (d : Datum n N) : Nat.card d.tors ≤ N.size ^ n := d.tors.card_le_card_addGroup.trans (by simp)

instance instFinite : Finite (Datum n N) := .of_injective (fun d => (d.tors, d.cell)) fun _ _ h => Datum.ext congr($h.1) congr($h.2)

variable (n N) in
theorem exists_reps : ∃ s : Finset (Datum n N), ∀ d : Datum n N, ∃! d', d' ∈ s ∧ d.atoms = d'.atoms := by
  obtain ⟨s, -, h⟩ := exists_subset_bijOn univ (atoms (n := n) (N := N))
  refine ⟨s.toFinite.toFinset, fun d => ?_⟩
  obtain ⟨d', m, e⟩ := h.surjOn ⟨d, trivial, rfl⟩
  exact ⟨d', ⟨by simpa, e.symm⟩, fun d'' k => h.injOn (by simpa using k.1) m (e.trans k.2).symm⟩

variable (n N) in
def reps : Finset (Datum n N) := (exists_reps n N).choose

theorem existsUnique_rep (d : Datum n N) : ∃! d', d' ∈ reps n N ∧ d.atoms = d'.atoms := (exists_reps n N).choose_spec d

theorem eq_of_atoms (h : d.tors = ⊥) (e : d'.atoms = d.atoms) : d' = d := by
  obtain ⟨a, b⟩ := atoms_eq_iff.1 e
  refine Datum.ext a (Matrix.ext fun i j => sub_eq_zero.1 ?_)
  exact congrFun (AddSubgroup.mem_bot.1 (h.le (b j))) i

theorem mem_reps (h : d.tors = ⊥) : d ∈ reps n N := by
  obtain ⟨d', ⟨m, e⟩, -⟩ := d.existsUnique_rep
  rwa [← eq_of_atoms h e.symm]

theorem clean_clean (k : GL (Fin n) (ZMod N.size)) : (clean k).Clean := ⟨rfl, k.isUnit⟩

theorem Clean.exists_eq (h : d.Clean) : ∃ k, d = clean k := ⟨h.2.unit, Datum.ext h.1 rfl⟩

end Tube.Datum

namespace AtomicBall

theorem exists_datum (h : B.rank = n) : ∃ (d : Datum n N) (x : Coord n), x.Proper ∧ B = d.ball x := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  obtain rfl : j = n := by simpa using h
  exact ⟨_, _, f.proper, f.ball_coords.symm⟩

theorem density_pos (h : B.rank = n) : 0 < B.density := by
  obtain ⟨d, x, p, rfl⟩ := exists_datum h
  rw [d.density_ball p]; exact mul_pos (Nat.cast_pos.2 Nat.card_pos) (Coord.density_pos p.posDef)

theorem density_nonneg (B : AtomicBall n N) : 0 ≤ B.density :=
  (eq_or_ne B.rank n).elim (fun h => (density_pos h).le) fun h => (density_of_rank h).ge

theorem rank_of_density (h : 0 < B.density) : B.rank = n := by_contra fun z => h.ne' (density_of_rank z)

theorem move_move (B : AtomicBall n N) (a b) : (B.move a).move b = B.move (a + b) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp only [move_ball]; congr 1
  ext1 <;> simp only [FramedBall.move, BallForms.flow, smul_smul, ← Real.exp_add, ← mul_add, add_comm]

@[simp] theorem move_zero (B : AtomicBall n N) : B.move 0 = B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp [FramedBall.move, BallForms.flow]

theorem IsSharp.move_eq (h : B.IsSharp) (a) : B.move a = B := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  rw [isSharp_ball] at h
  rw [move_ball]; congr 1
  ext1 <;> simp [FramedBall.move, BallForms.flow, h]

@[simp] theorem rank_move (B : AtomicBall n N) (a) : (B.move a).rank = B.rank := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame; simp

end AtomicBall

namespace Tube

variable {Δ : ℝ} {k : ℤ}

theorem step_eq (h : 0 ≤ Δ) : step Δ = Real.smoothTransition (2⁻¹ + 26 * ((1 - Δ) / (1 + Δ))) :=
  ite_eq_right_iff.2 fun l => (Real.smoothTransition.one_of_one_le (by norm_num [le_antisymm l h])).symm

theorem step_eq_one (h : Δ ≤ 25 / 26) : step Δ = 1 := ite_eq_left_iff.2 fun l => Real.smoothTransition.one_of_one_le <| by
  have : 52⁻¹ ≤ (1 - Δ) / (1 + Δ) := by rw [le_div_iff₀] <;> linarith
  linarith

theorem step_eq_zero (h : 26 / 25 ≤ Δ) : step Δ = 0 := (step_eq (by linarith)).trans <| Real.smoothTransition.zero_of_nonpos <| by
  have : (1 - Δ) / (1 + Δ) ≤ -52⁻¹ := by rw [div_le_iff₀] <;> linarith
  linarith

theorem step_nonneg (Δ) : 0 ≤ step Δ := ite_nonneg zero_le_one (Real.smoothTransition.nonneg _)

theorem step_le_one (Δ) : step Δ ≤ 1 := ite_le_one le_rfl (Real.smoothTransition.le_one _)

theorem step_anti : Antitone step := fun a b l => by
  rcases le_total a 0 with p | p
  · rw [step_eq_one (Δ := a) (by linarith)]; exact step_le_one b
  rw [step_eq p, step_eq (p.trans l)]
  have : (1 - b) / (1 + b) ≤ (1 - a) / (1 + a) := by rw [div_le_div_iff₀] <;> linarith
  exact Real.smoothTransition.monotone (by linarith)

theorem step_inv (h : 0 < Δ) : step Δ⁻¹ = 1 - step Δ := by
  rw [step_eq h.le, step_eq (inv_pos.2 h).le,
    show 2⁻¹ + 26 * ((1 - Δ⁻¹) / (1 + Δ⁻¹)) = 1 - (2⁻¹ + 26 * ((1 - Δ) / (1 + Δ))) by field_simp; ring]
  generalize 2⁻¹ + 26 * ((1 - Δ) / (1 + Δ)) = a
  have := Real.smoothTransition.pos_denom a
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm]; field_simp; ring

@[fun_prop] theorem contDiff_step {r : ℕ∞} : ContDiff ℝ r step := contDiff_iff_contDiffAt.2 fun a => by
  rcases le_or_gt a 0 with p | p
  · exact (contDiffAt_const (c := 1)).congr_of_eventuallyEq ((eventually_le_nhds (by linarith)).mono fun _ => step_eq_one)
  refine ContDiffAt.congr_of_eventuallyEq ?_ ((eventually_ge_nhds p).mono fun _ => step_eq)
  exact Real.smoothTransition.contDiffAt.comp a (by fun_prop (disch := positivity))

@[fun_prop] theorem contDiff_stepAt {r : ℕ∞} (k) : ContDiff ℝ r (stepAt k) := by unfold stepAt; fun_prop

@[fun_prop] theorem continuous_stepAt (k) : Continuous (stepAt k) := (contDiff_stepAt (r := 0) k).continuous

theorem stepAt_eq_one (h : Δ ≤ 25 / 26 * (11 / 10) ^ k) : stepAt k Δ = 1 := step_eq_one ((div_le_iff₀ (by positivity)).2 h)

theorem stepAt_eq_zero (h : 26 / 25 * (11 / 10) ^ k ≤ Δ) : stepAt k Δ = 0 := step_eq_zero ((le_div_iff₀ (by positivity)).2 h)

theorem stepAt_nonneg (k Δ) : 0 ≤ stepAt k Δ := step_nonneg _

theorem stepAt_le_one (k Δ) : stepAt k Δ ≤ 1 := step_le_one _

theorem stepAt_anti (k) : Antitone (stepAt k) := fun _ _ l => step_anti (by gcongr)

theorem stepAt_mono (h : 0 ≤ Δ) : Monotone (stepAt · Δ) := fun _ _ l => step_anti (by gcongr; norm_num)

theorem stepAt_inv (h : 0 < Δ) (k) : stepAt (-k) Δ⁻¹ = 1 - stepAt k Δ := by
  rw [stepAt, stepAt, ← step_inv (by positivity), _root_.zpow_neg, inv_div_inv, inv_div]

theorem stepAt_add (k l : ℤ) (Δ) : stepAt (k + l) (Δ * (11 / 10) ^ l) = stepAt k Δ := by
  rw [stepAt, zpow_add₀ (by norm_num), mul_div_mul_right _ _ (by positivity), stepAt]

@[simp] theorem exactCut_zero (k) (B : AtomicBall n N) : exactCut N k 0 B = stepAt k B.density := by simp [exactCut]

theorem exactCut_nonneg (k a) (B : AtomicBall n N) : 0 ≤ exactCut N k a B := step_nonneg _

theorem exactCut_le_one (k a) (B : AtomicBall n N) : exactCut N k a B ≤ 1 := step_le_one _

theorem exactCut_of_rank (h : B.rank ≠ n) (k a) : exactCut N k a B = 1 :=
  stepAt_eq_one (by rw [AtomicBall.density_of_rank (by simpa)]; positivity)

end Tube

end Grand
