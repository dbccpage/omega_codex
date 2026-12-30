import Gln.GaussianModel.AllRanks.EntryTimes.Defs
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.LatticePackingSums
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.GaussianLaws

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Matrix Set Real

variable {n j : ℕ} {c : Chain n} {N : Window} {t τ w R : ℝ} {x : N.Point n} {d k : ℕ} {b : BlurredBall n j}

variable (c) in
theorem z_cases : c.z = 0 ∨ 0 < c.z := c.z_nonneg.eq_or_lt'

variable (c) in
@[simp] theorem fibreWeight_one : c.zp 1 = 0 := c.fibreWeight_eq_zero c.leg_prime.not_dvd_one

theorem atom_zp_eq_zero_of_z_pos (h : 0 < c.z) (d) : c.zp d = 0 := (mul_eq_zero.1 (c.z_mul_fibreWeight d)).resolve_left h.ne'

theorem q'_of_sharp (s : c.z = 0) (N t) : (c.ball N t).q' = 0 := by
  obtain ⟨j, f, e⟩ := (c.ball N t).exists_frame
  have := AtomicBall.isSharp_sharp (c.atoms N t)
  rw [← c.ball_of_sharp N s, ← e] at this
  exact e ▸ this.2

theorem blur_of_sharp (s : c.z = 0) (t) : blur c t = 0 := q'_of_sharp s _ t

theorem blur_of_blurred (h : c.IsSmoothedChain b) (t) : blur c t = exp (2 * (t / c.z)) • b.q' := by rw [blur, h.ball_eq]; rfl

variable (c N) in
theorem q'_ball (t) : (c.ball N t).q' = blur c t := by
  obtain s | p := z_cases c
  · rw [q'_of_sharp s, blur_of_sharp s]
  · obtain ⟨j, b, h⟩ := c.exists_isBlurred p
    rw [blur_of_blurred h, h.ball_eq]; rfl

theorem spread_of_sharp (s : c.z = 0) (t) : spread c t = 0 := by simp [spread, blur_of_sharp s]

theorem spread_pos (h : 0 < c.z) (t) : 0 < spread c t := by
  obtain ⟨j, b, h⟩ := c.exists_isBlurred h
  rw [spread, blur_of_blurred h, trace_smul, sqrt_pos]
  exact mul_pos (exp_pos _) (b.q'_nonneg.trace_nonneg.lt_of_ne' (mt b.q'_nonneg.trace_eq_zero_iff.1 h.q'_ne_zero))

section

variable (c)

theorem blur_nonneg (t) : (blur c t).PosSemidef := by
  obtain ⟨j, f, e⟩ := (c.ball (.int 1) t).exists_frame
  rw [blur, ← e]
  exact f.q'_nonneg

theorem blur_eq (t τ) : blur c t = exp (2 * (t - τ) / c.z) • blur c τ := by
  obtain s | p := z_cases c
  · simp [blur_of_sharp s]
  · obtain ⟨j, b, h⟩ := c.exists_isBlurred p
    simp only [blur_of_blurred h, smul_smul, ← exp_add]
    ring_nf

theorem blur_eq_sq (t τ) : blur c t = exp ((t - τ) / c.z) ^ 2 • blur c τ := by
  rw [blur_eq c t τ, ← exp_nat_mul, mul_div_assoc]; rfl

theorem spread_nonneg (t) : 0 ≤ spread c t := sqrt_nonneg _

theorem spread_eq (t τ) : spread c t = exp ((t - τ) / c.z) * spread c τ := by
  rw [spread, blur_eq_sq c t τ, trace_smul, smul_eq_mul, sqrt_mul (sq_nonneg _), sqrt_sq (exp_nonneg _), spread]

theorem spread_mono : Monotone (spread c) := fun t τ h =>
  spread_eq c τ t ▸ le_mul_of_one_le_left (spread_nonneg c t) (one_le_exp (div_nonneg (sub_nonneg.2 h) c.z_nonneg))

theorem continuous_spread : Continuous (spread c) := by rw [funext (spread_eq c · 0)]; fun_prop

theorem cap_le (w τ) : cap c w τ ≤ τ := sub_le_self _ (mul_nonneg c.z_nonneg posLog_nonneg)

end

theorem spread_add (h : 0 < c.z) (hw : 0 < w) (τ) : spread c (τ + c.z * log w) = w * spread c τ := by
  rw [spread_eq c _ τ, add_sub_cancel_left, mul_div_cancel_left₀ _ h.ne', exp_log hw]

theorem exists_spread_eq (h : 0 < c.z) (hw : 0 < w) : ∃ t, spread c t = w :=
  ⟨_, (spread_add h (div_pos hw (spread_pos h 0)) 0).trans (div_mul_cancel₀ _ (spread_pos h 0).ne')⟩

theorem le_cap (hw : 0 < w) : t ≤ cap c w τ ↔ t ≤ τ ∧ spread c t ≤ w := by
  obtain s | p := z_cases c
  · simp [cap, s, spread_of_sharp s, hw.le]
  rw [cap, le_sub_comm, ← le_div_iff₀' p, posLog, max_le_iff, log_le_iff_le_exp (div_pos (spread_pos p τ) hw), le_div_iff₀ p,
    zero_mul, sub_nonneg, div_le_iff₀ hw, spread_eq c τ t, mul_le_mul_iff_right₀ (exp_pos _)]

theorem spread_cap_le (hw : 0 < w) (τ) : spread c (cap c w τ) ≤ w := ((le_cap hw).1 le_rfl).2

theorem cap_eq (hw : 0 < w) (h : spread c τ ≤ w) : cap c w τ = τ := (cap_le c w τ).antisymm ((le_cap hw).2 ⟨le_rfl, h⟩)

theorem posLog_spread_le (hw : 0 < w) (l : w ≤ R) (h : spread c τ ≤ R) : log⁺ (spread c τ / w) ≤ log (R / w) :=
  (posLog_le_posLog (neg_one_lt_zero.le.trans (div_nonneg (spread_nonneg c τ) hw.le)) (by gcongr)).trans_eq (posLog_eq_log (((one_le_div hw).2 l).trans (le_abs_self _)))

theorem sub_le_cap (hw : 0 < w) (l : w ≤ R) (h : spread c τ ≤ R) : τ - c.z * log (R / w) ≤ cap c w τ :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (posLog_spread_le hw l h) c.z_nonneg) τ

theorem exists_root (F : BallForms n j) : ∃ ρ : (Fin j → ℝ) →ₗ[ℝ] Euc (Fin j), ∀ t, F.quad t = ‖ρ t‖ ^ 2 := by
  obtain ⟨B, e⟩ := Tube.exists_gram F.q_nonneg
  exact ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ B.mulVecLin, fun t => by rw [BallForms.quad, e, norm_sq_eq_dot]; exact Tube.quad_gram B t⟩

theorem inCell_frame (b : BlurredBall n j) (N : Window) (m : Fin j → ℤ) : N.InCell (b.fin fun i => m i / N.den) ((b.frame N).addr (m, 0)).2 := by
  convert N.inCell_residue (b.gf *ᵥ fun i => (m i : Zhat)) using 1
  · rw [show (fun i => m i / N.den : Fin j → ℚ) = (N.den : ℚ)⁻¹ • fun i => (m i : ℚ) by ext; simp [div_eq_inv_mul], map_smul, b.fin_apply]
    congr 1 with i
    simp [mulVec, dotProduct]
  · ext i
    rw [FramedBall.addr_snd]
    simp [BlurredBall.frame, mulVec, dotProduct]

theorem cell_frame_eq_zero (b : BlurredBall n j) (m : Fin j → ℤ) : ((b.frame N).addr (m, 0)).2 = 0 ↔ ∀ i, (N.size : ℤ) ∣ m i := by
  have h := inCell_frame b N m
  refine Iff.trans (b := N.InCell (b.fin fun i => m i / N.den) 0) ⟨fun e => e ▸ h, h.unique⟩ ?_
  rw [Window.inCell_zero, b.fin_mem_lattice]
  simp only [funext_iff, dvd_def, Classical.skolem, div_eq_iff N.den_ne_zero, ← N.den_mul_mod]
  refine exists_congr fun a => forall_congr' fun i => ?_
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  rw [mul_rotate (N.den : ℚ)]

theorem quad_eq_exp (h : c.IsSmoothedChain b) (N : Window) {a : Fin j → ℤ} (ha : a ≠ 0) :
    b.quad (fun i => a i / N.den) = exp (2 * (c.z / 2 * log (b.quad fun i => a i / N.den)) / c.z) := by
  have := h.quad_pos (t := fun i => a i / N.den) (by simpa [funext_iff, NeZero.ne] using ha)
  push_cast at this
  convert (exp_log this).symm using 2
  field_simp [h.z_pos.ne']

def Atoms.ofBlurred (h : c.IsSmoothedChain b) (N : Window) : Atoms c N where
  carrier := Fin j → ℤ
  addr := (b.frame N).addr.comp (.inl ..)
  time a := c.z / 2 * log (b.quad fun i => a i / N.den)
  time_mem _ := by simp [c.times_of_z_pos _ h.z_pos]
  injective s := (h.z_pos.ne' s).elim
  sharp s := (h.z_pos.ne' s).elim
  blurred _ := ⟨j, b, .refl _, h, fun _ => rfl, fun _ => quad_eq_exp h N⟩

instance : Nonempty (Atoms c N) := by
  obtain s | p := z_cases c
  swap
  · obtain ⟨j, b, h⟩ := c.exists_isBlurred p
    exact ⟨.ofBlurred h N⟩
  let L : AddSubgroup (N.Point n) :=
    { carrier := {x | ∃ t ∈ c.times N.mod, x ∈ c.atoms N t}
      zero_mem' := (c.nonempty_times N.mod).imp fun t h => ⟨h, zero_mem _⟩
      neg_mem' := fun ⟨t, h, m⟩ => ⟨t, h, neg_mem m⟩
      add_mem' := fun ⟨t, h, m⟩ ⟨t', h', m'⟩ =>
        ⟨max t t', max_rec' _ h h', add_mem (c.atoms_mono N (le_max_left ..) m) (c.atoms_mono N (le_max_right ..) m')⟩ }
  have (x : L) : ∃ τ ∈ c.times N.mod, ∀ t, x.1 ∈ c.atoms N t ↔ (x ≠ 0 → τ ≤ t) := by
    obtain ⟨t, ht, m⟩ := x.2
    obtain rfl | ne := eq_or_ne x 0
    · exact ⟨t, ht, by simp⟩
    obtain ⟨t₀, h₀⟩ := Filter.eventually_atBot.1 (c.eventually_atoms N s ‖x.1.1‖)
    have bdd : BddBelow {t | x.1 ∈ c.atoms N t} := ⟨t₀, fun t m => le_of_not_ge fun l => ne (Subtype.ext (h₀ t l _ m le_rfl))⟩
    refine ⟨_, c.isLowerSet_times _ (csInf_le bdd m) ht, fun t' => ⟨fun m _ => csInf_le bdd m, fun l => c.mem_atoms_of_forall_gt N fun r h => ?_⟩⟩
    obtain ⟨r', m', l'⟩ := exists_lt_of_csInf_lt ⟨t, m⟩ ((l ne).trans_lt h)
    exact c.atoms_mono N l'.le m'
  choose τ mem H using this
  exact ⟨⟨L, L.subtype, τ, mem, fun _ => L.subtype_injective,
    fun _ t ht x => ⟨fun m => ⟨⟨x, t, ht, m⟩, rfl, (H _ t).1 m⟩, fun ⟨a, e, l⟩ => e ▸ (H a t).2 l⟩, fun p => (p.ne' s).elim⟩⟩

namespace Atoms

variable (A : Atoms c N) {a a' : A}

theorem addr_mem_atoms (s : c.z = 0) : A.addr a ∈ c.atoms N t ↔ (a ≠ 0 → A.time a ≤ t) := by
  have H {t} (ht : t ∈ c.times N.mod) : A.addr a ∈ c.atoms N t ↔ (a ≠ 0 → A.time a ≤ t) := by simp [A.sharp s t ht, (A.injective s).eq_iff]
  obtain l | l := le_total t (A.time a)
  · exact H (c.isLowerSet_times _ l (A.time_mem a))
  · exact iff_of_true (c.atoms_mono N l ((H (A.time_mem a)).2 fun _ => le_rfl)) fun _ => l

theorem exists_root (p : 0 < c.z) : ∃ j ≤ n, ∃ ρ : A →+ Euc (Fin j), ∀ a ≠ 0, ‖ρ a‖ = exp (A.time a / c.z) := by
  obtain ⟨j, b, e, -, -, h⟩ := A.blurred p
  obtain ⟨ρ, hρ⟩ := Entry.exists_root b.toBallForms
  refine ⟨j, b.rank_le, ρ.toAddMonoidHom.comp ((b.frame N).coord.comp ((AddMonoidHom.inl ..).comp e.toAddMonoidHom)), fun a ne => ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (exp_nonneg _), ← exp_nat_mul, ← mul_div_assoc]
  exact (hρ _).symm.trans (h a ne)

theorem time_neg (a : A) : A.time (-a) = A.time a := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  obtain s | p := z_cases c
  · refine eq_of_forall_ge_iff fun t => ?_
    have := A.addr_mem_atoms s (a := -a) (t := t)
    simpa [A.addr_mem_atoms s, ne] using this.symm
  · obtain ⟨j, -, ρ, h⟩ := A.exists_root p
    simpa [h a ne, p.ne'] using (h (-a) (by simpa)).symm

theorem time_add_le (h : a ≠ 0 → A.time a ≤ t) (h' : a' ≠ 0 → A.time a' ≤ t) (ne : a + a' ≠ 0) : A.time (a + a') ≤ t + c.z * log 2 := by
  obtain s | p := z_cases c
  · rw [← A.addr_mem_atoms s] at h h'
    simpa [s] using (A.addr_mem_atoms s).1 (map_add A.addr a a' ▸ add_mem h h') ne
  obtain ⟨j, -, ρ, H⟩ := A.exists_root p
  have le {a : A} (h : a ≠ 0 → A.time a ≤ t) : ‖ρ a‖ ≤ exp (t / c.z) := by
    obtain rfl | ne := eq_or_ne a 0
    · simp [exp_nonneg]
    · grw [H a ne, h ne]
  rw [← div_le_div_iff_of_pos_right p, ← exp_le_exp, ← H _ ne, add_div, mul_div_cancel_left₀ _ p.ne', exp_add, exp_log two_pos, map_add, mul_two]
  exact norm_add_le_of_le (le h) (le h')

theorem time_sub_le (h : a ≠ 0 → A.time a ≤ t) (h' : a' ≠ 0 → A.time a' ≤ t) (ne : a ≠ a') : A.time (a - a') ≤ t + c.z := by
  rw [← sub_ne_zero, sub_eq_add_neg] at ne
  have := A.time_add_le h (by simpa [A.time_neg] using h') ne
  rw [sub_eq_add_neg]
  nlinarith [c.z_nonneg, log_two_lt_d9]

theorem time_smul (p : 0 < c.z) (hk : k ≠ 0) (ne : a ≠ 0) : k • a ≠ 0 ∧ A.time (k • a) = A.time a + c.z * log k := by
  obtain ⟨j, -, ρ, H⟩ := A.exists_root p
  have e : ‖ρ (k • a)‖ = k * exp (A.time a / c.z) := by rw [map_nsmul, RCLike.norm_nsmul ℝ, H a ne, nsmul_eq_mul]
  have ne' : k • a ≠ 0 := fun h => by simp [h, hk] at e
  refine ⟨ne', ?_⟩
  rw [← div_left_inj' p.ne', ← exp_eq_exp, ← H _ ne', e, add_div, mul_div_cancel_left₀ _ p.ne', exp_add, exp_log (by positivity), mul_comm]

theorem time_smul_le (h : k • a ≠ 0) : A.time (k • a) ≤ A.time a + c.z * log k := by
  obtain s | p := z_cases c
  · simpa [s] using (A.addr_mem_atoms s).1 (map_nsmul A.addr k a ▸ nsmul_mem ((A.addr_mem_atoms s).2 fun _ => le_rfl) k) h
  · exact (A.time_smul p (left_ne_zero_of_smul h) (right_ne_zero_of_smul h)).2.le

theorem _root_.Grand.Entry.size_smul (y : N.Cell n) : N.size • y = 0 := by ext; simp

theorem isOfFinAddOrder_iff : IsOfFinAddOrder a ↔ a = 0 ∨ c.z = 0 ∧ (A.addr a).1 = 0 := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  rw [isOfFinAddOrder_iff_nsmul_eq_zero, or_iff_right ne]
  refine ⟨fun ⟨k, hk, e⟩ => ⟨(z_cases c).resolve_right fun p => (A.time_smul p hk.ne' ne).1 e, ?_⟩,
    fun ⟨s, e⟩ => ⟨N.size, NeZero.pos _, A.injective s ?_⟩⟩
  · have := congrArg (fun a => ‖(A.addr a).1‖) e
    simpa [RCLike.norm_nsmul ℝ, hk.ne'] using this
  · rw [map_nsmul, map_zero]
    exact Prod.ext (by simp [e]) (size_smul _)

theorem exists_smul_eq (hd : ¬c.leg ∣ d) (dv : d ∣ N.size) (ne : a ≠ 0) (h : (A.addr a).2 = 0) :
    ∃ a', d • a' = a ∧ A.time a' + c.z * log d = A.time a := by
  obtain s | p := z_cases c
  · obtain ⟨y, m, e⟩ := c.exists_smul_eq N s hd dv ((A.addr_mem_atoms s (a := a)).2 fun _ => le_rfl) ⟨0, by simp [h]⟩
    obtain ⟨a', rfl, l⟩ := (A.sharp s _ (A.time_mem a) y).1 m
    obtain rfl : d • a' = a := A.injective s (by rwa [map_nsmul])
    exact ⟨a', rfl, le_antisymm (by simpa [s] using l (right_ne_zero_of_smul ne)) (A.time_smul_le ne)⟩
  obtain ⟨j, b, e, -, H, -⟩ := A.blurred p
  choose m hm using fun i => (Int.natCast_dvd_natCast.2 dv).trans ((cell_frame_eq_zero b (e a)).1 (H a ▸ h) i)
  obtain rfl : d • e.symm m = a := e.injective (by ext i; simp [hm])
  exact ⟨_, rfl, (A.time_smul p (left_ne_zero_of_smul ne) (right_ne_zero_of_smul ne)).2.symm⟩

theorem finite_early (ht : t ∈ c.times N.mod) (R : ℝ) : {a : A | (a ≠ 0 → A.time a ≤ t) ∧ ‖(A.addr a).1‖ ≤ R}.Finite := by
  obtain s | p := z_cases c
  · exact ((c.finite_atoms N s ht R).preimage (A.injective s).injOn).subset fun a h => ⟨(A.addr_mem_atoms s).2 h.1, h.2⟩
  obtain ⟨j, b, e, -, H, H'⟩ := A.blurred p
  obtain ⟨ρ, hρ⟩ := Entry.exists_root b.toBallForms
  obtain ⟨K, -, hK⟩ := (ρ.prod b.pos).exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2 fun u h => by_contra fun ne => by
    have := Tube.quad_pos b.posDef ne
    rw [Tube.quad_add, Tube.quad_gram] at this
    change 0 < b.quad u + (b.pos u).ofLp ⬝ᵥ (b.pos u).ofLp at this
    simp [hρ, show ρ u = 0 from congrArg Prod.fst h, show b.pos u = 0 from congrArg Prod.snd h] at this
  refine ((isCompact_closedBall (0 : Fin j → ℤ) (K * max √(exp (2 * t / c.z)) R * N.den)).finite_of_discrete.preimage e.injective.injOn).subset
    fun a ⟨h, h'⟩ => ?_
  rw [mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have : ‖(ρ.prod b.pos) fun i => e a i / N.den‖ ≤ max √(exp (2 * t / c.z)) R := by
    refine max_le_max (le_sqrt_of_sq_le ((hρ _).ge.trans ?_)) (by rwa [H] at h')
    obtain rfl | ne := eq_or_ne a 0
    · simp [BallForms.quad, exp_nonneg]
    · grw [H' a ne, h ne]
  grw [← div_le_iff₀ (by simp [NeZero.pos]), ← this, ← ZeroHomClass.bound_of_antilipschitz _ hK, ← norm_le_pi_norm _ i]
  simp [Int.norm_eq_abs]

theorem exists_embedding (ht : t ∈ c.times N.mod) {f : FramedBall n N j} (hf : f.ball = c.ball N t) : ∃ e : f.Atom →+ A, Function.Injective e ∧
    (∀ a, a ∈ range e ↔ A.Present t a) ∧ (∀ a, A.addr (e a) = f.addr a) ∧ ∀ a, A.quad t (e a) = f.quad (f.coord a) := by
  obtain s | p := z_cases c
  · have sh : f.ball.IsSharp := by rw [hf, c.ball_of_sharp N s]; exact AtomicBall.isSharp_sharp _
    have pts : f.addr.range = c.atoms N t := by rw [← c.points_ball N s ht, ← hf]; rfl
    choose e he l using fun a => (A.sharp s t ht (f.addr a)).1 (pts ▸ ⟨a, rfl⟩)
    refine ⟨.mk' e fun _ _ => A.injective s (by simp only [map_add, he]), fun a a' (h : e a = e a') => sh.injective (by rw [← he, ← he, h]),
      fun a => ⟨fun ⟨a', h⟩ _ => h ▸ l a', fun h => ?_⟩, he, fun a => by simp [quad, s, BallForms.quad, show f.q = 0 from sh.1]⟩
    obtain ⟨a', h⟩ := pts ▸ (A.addr_mem_atoms s).2 (h s)
    exact ⟨a', A.injective s ((he a').trans h)⟩
  obtain ⟨j', b, e, hb, H, H'⟩ := A.blurred p
  obtain ⟨-, e', h⟩ := FramedBall.ball_eq_iff.1 (hf.trans (hb.ball_eq N t)).symm
  have z (a : ((b.flow (t / c.z)).frame N).Atom) : (a.1, 0) = a := Prod.ext rfl (Subtype.ext (AddSubgroup.mem_bot.1 a.2.2).symm)
  refine ⟨.mk' (fun a => e.symm (e' a).1) (by simp), fun a a' h => e'.injective (by rw [← z (e' a), e.symm.injective h, z]),
    fun a => iff_of_true ⟨e'.symm (e a, 0), by simp⟩ fun s => (p.ne' s).elim, fun a => ?_, fun a => ?_⟩
  · rw [← (h a).1, ← z (e' a), H, AddMonoidHom.mk'_apply, e.apply_symm_apply]; rfl
  rw [← (h a).2, AddMonoidHom.mk'_apply]
  change _ = (fun i => ((e' a).1 i / N.den : ℝ)) ⬝ᵥ (exp (-2 * (t / c.z)) • b.q) *ᵥ fun i => ((e' a).1 i / N.den : ℝ)
  obtain ⟨x, hx⟩ := e.surjective (e' a).1
  rw [← hx, e.symm_apply_apply, smul_mulVec, dotProduct_smul]
  obtain rfl | ne := eq_or_ne x 0
  · simp [quad]
  · rw [← BallForms.quad, H' x ne, quad, ite_eq_right (by simp [ne, p.ne']), smul_eq_mul, ← exp_add]
    ring_nf

theorem moderate_iff (ht : t ∈ c.times N.mod) :
    Moderate R (c.ball N t) ↔ spread c t ≤ R ∧ ∀ a, A.Present t a → ¬IsOfFinAddOrder a → R⁻¹ ≤ A.length t a := by
  have H {j} (f : FramedBall n N j) (hf : f.ball = c.ball N t) : (∀ a : f.Atom, a.1 ≠ 0 → R⁻¹ ≤ √(f.quad (f.coord a) + ‖(f.addr a).1‖ ^ 2)) ↔
      ∀ a, A.Present t a → ¬IsOfFinAddOrder a → R⁻¹ ≤ A.length t a := by
    obtain ⟨e, inj, r, ea, eq⟩ := A.exists_embedding ht hf
    have (a : f.Atom) : IsOfFinAddOrder a ↔ a.1 = 0 := by
      simp [IsOfFinAddOrder.prod_iff, isOfFinAddOrder_of_finite a.2, isOfFinAddOrder_iff_eq_zero]
    simp only [← r, forall_mem_range, length, ea, eq, inj.isOfFinAddOrder_iff, this]
  obtain ⟨j, f, hf⟩ := (c.ball N t).exists_frame
  rw [spread, ← q'_ball c N]
  exact ⟨fun h => ⟨h.1, (H f hf).1 (h.2 f hf)⟩, fun h => ⟨h.1, fun f hf => (H f hf).2 h.2⟩⟩

theorem quad_nonneg (t) (a : A) : 0 ≤ A.quad t a := by unfold quad; positivity

theorem quad_eq (p : 0 < c.z) (ne : a ≠ 0) (t) : A.quad t a = exp ((A.time a - t) / c.z) ^ 2 := by
  rw [quad, ite_eq_right (by simp [ne, p.ne']), ← exp_nat_mul, mul_div_assoc]; rfl

theorem norm_le_length (t) (a : A) : ‖(A.addr a).1‖ ≤ A.length t a := le_sqrt_of_sq_le (le_add_of_nonneg_left (A.quad_nonneg t a))

variable {A}

theorem Misses.mono {w' : ℝ} (m : A.Misses τ w x) (l : t ≤ τ) (l' : w' ≤ w) : A.Misses t w' x := fun a ne h => l.trans (m a ne ⟨h.1, h.2.trans l'⟩)

theorem Misses.eq (m : A.Misses τ w 0) (h : a ≠ 0 → A.time a + c.z < τ) (h' : a' ≠ 0 → A.time a' + c.z < τ)
    (near : Within w (A.addr a) (A.addr a')) : a = a' := by
  by_contra ne
  have l := m (a - a') (sub_ne_zero.2 ne) (by simpa [Within, sub_eq_zero] using near)
  have l₁ := fun h h' => A.time_sub_le (t := A.time a) h h' ne
  have l₂ := fun h h' => A.time_sub_le (t := A.time a') h h' ne
  grind

theorem Misses.moderate (m : A.Misses τ w 0) (ht : t ∈ c.times N.mod) (l : t < τ) (hs : spread c t ≤ R) (h : N.size ≤ R) (h' : N.size ≤ R * w) :
    Moderate R (c.ball N t) := by
  have hN : (0 : ℝ) < N.size := by simp [NeZero.pos]
  have hR := hN.trans_le h
  refine (A.moderate_iff ht).2 ⟨hs, fun a pr inf => le_of_not_gt fun short => ?_⟩
  have ne : N.size • a ≠ 0 := fun e => inf (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, NeZero.pos _, e⟩)
  have := (m _ ne ⟨by rw [map_nsmul]; exact size_smul _, ?_⟩).trans (A.time_smul_le ne)
  · obtain s | p := z_cases c
    · linarith [pr s (right_ne_zero_of_smul ne), mul_eq_zero_of_left s (log N.size)]
    refine short.not_ge (le_sqrt_of_sq_le (le_add_of_le_of_nonneg ?_ (sq_nonneg _)))
    rw [A.quad_eq p (right_ne_zero_of_smul ne)]
    gcongr
    rw [← log_le_iff_le_exp (by positivity), log_inv, le_div_iff₀ p]
    nlinarith [log_le_log hN h]
  · grw [map_nsmul, Prod.fst_zero, sub_zero, Prod.smul_fst, norm_nsmul_le, A.norm_le_length t, short]
    rwa [mul_inv_le_iff₀' hR]

end Atoms

end Grand.Entry
