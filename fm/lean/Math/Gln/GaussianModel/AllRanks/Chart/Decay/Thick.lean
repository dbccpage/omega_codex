import Gln.GaussianModel.AllRanks.Chart.Decay.SmoothedBall
import Gln.GaussianModel.AllRanks.Chart.Linear
import Gln.GaussianModel.AllRanks.Chart.Decay.ShortAtomMultiples

noncomputable section

namespace Grand.Tube

open MeasureTheory Real AtomicBall 𝔸
open Matrix hiding vec single
open Limit (big big_pos big_pow_le)
open scoped FourierTransform

variable {n j M : ℕ} [NeZero M] {κ : Type} {c : Chain n} {R T t t₀ ε : ℝ} {θ : κ → Test (Fin n) ℝ} {y : κ → (Window.sym M).Cell n} {ψ : Test (Fin n) ℝ}
  {I : Type} [Fintype I] {A : I → Matrix (Fin n) (Fin n) ℤ} {K : ℝ}

def OnCells (T : ℝ) (θ : κ → Test (Fin n) ℝ) (y : κ → (Window.sym M).Cell n) : Prop :=
  ∀ a ξ, θ a ξ ≠ 0 → 4 * ‖real ξ‖ ^ 2 ≤ T ∧ (Window.sym M).InCell (finite ξ) (y a)

def Independent (A : I → Matrix (Fin n) (Fin n) ℤ) (y : κ → (Window.sym M).Cell n) : Prop := ∀ p, ∃ ℓ ≠ p, ∃ _ : Fact (Nat.Prime ℓ), ∀ w : Fin n → 𝔸f,
  (∃ i, ev ℓ (w i) ≠ 0) → ∃ a, ∀ ξ, (Window.sym M).InCell ξ (y a) → ∃ i, ev ℓ (ξ ⬝ᵥ (A i).map Int.cast *ᵥ w) ≠ 0

def Transverse (A : I → Matrix (Fin n) (Fin n) ℤ) (T : ℝ) (θ : κ → Test (Fin n) ℝ) : Prop :=
  ∀ e ≠ 0, ∃ a i, ∀ ξ, θ a ξ ≠ 0 → e ⬝ᵥ e ≤ T * (real ξ ⬝ᵥ ofInt (A i) *ᵥ e) ^ 2

theorem exists_forall_of_mono {α : Type} [LinearOrder α] [Finite κ] {Q : κ → α → Prop} {S : Set α} (ne : S.Nonempty) (mono : ∀ a, ∀ s ∈ S, ∀ t, s ≤ t → Q a s → Q a t)
    (h : ∀ t ∈ S, ∃ a, Q a t) : ∃ a, ∀ t ∈ S, Q a t := by
  by_contra! z
  choose t m z using z
  have := (h _ ne.some_mem).nonempty
  obtain ⟨a, l⟩ := Finite.exists_min t
  obtain ⟨b, k⟩ := h _ (m a)
  exact z b (mono b _ (m a) _ (l b) k)

theorem exists_lift_cell {N : Window} (a : N.Cell n) : ∃ A : Fin n → ℤ, a = fun i => (A i : ZMod N.size) :=
  ⟨fun i => (a i).cast, funext fun _ => (ZMod.intCast_zmod_cast _).symm⟩

theorem Independent.exists_misses [Finite κ] (h : Independent (fun i => (A i)ᵀ) y) (x : Multiplies A K c) (k : OnCells T θ y) (o : 0 ≤ T) {S : Set ℝ} (ne : S.Nonempty)
    (thin : ∀ t ∈ S, t ∈ c.times M ∧ ¬(c.ball (.sym M) t).Spans (M ^ 2 * (K * T))) :
    ∃ a, ∀ t ∈ S, (∀ u, (θ a).slice 0 u = 0) ∧ Misses (c.ball (.sym M) t) T (θ a) := by
  refine exists_forall_of_mono (α := ℝᵒᵈ) ne (fun a s m t l => .imp_right fun w => Misses.earlier w (thin s m).1 l) fun (t : ℝ) m => ?_
  obtain ⟨ℓ, ne, _, h⟩ := h c.leg
  obtain ⟨j, f, e, w, z, normal⟩ := x.exists_normal (R := M ^ 2 * T) (thin t m).1 ne (mul_left_comm _ K T ▸ (thin t m).2)
  refine (h w z).imp fun a h => ?_
  replace h (u l) (e : (f.addr u).2 = y a) : False := let ⟨ξ, m, z⟩ := normal u l; not_forall.2 (h ξ (e ▸ m)) z
  have z (u l x) : θ a ((Window.sym M).point (x, (f.addr u).2)) = 0 := by_contra fun z => h u l ((Window.inCell_lift _).unique (k a ((Window.sym M).point (x, (f.addr u).2)) z).2)
  refine ⟨fun x => by simpa only [map_zero, Window.point, Prod.snd_zero, Window.lift_zero, Test.slice_apply] using z 0 (by simp; positivity) x, j, f, e, fun u _ l => z u ?_⟩
  rw [coord_eq, quad_smul_vec, inv_pow, inv_mul_lt_iff₀ (pow_pos (Nat.cast_pos.2 (NeZero.pos M)) 2)] at l
  exact l.le

def Separates (H : AddSubgroup (Fin n → 𝔸)) (θ : Test (Fin n) ℝ) : Prop := ∀ ξ, (∀ u ∈ H, psi (ξ ⬝ᵥ u) = 1) → θ ξ = 0

theorem Separates.mono {H H' : AddSubgroup (Fin n → 𝔸)} (h : Separates H ψ) (l : H ≤ H') : Separates H' ψ := fun ξ k => h ξ fun u m => k u (l m)

theorem Separates.mirror {H} (h : Separates H ψ) : Separates H ψ.mirror.mirror := fun ξ k => by
  simp [Test.mirror_mirror, h ξ k, h (-ξ) (by simpa [AddChar.map_neg_eq_inv] using k)]

theorem Separates.late (h : Separates c.core ψ) : c.late ψ.mirror = 0 := by
  have z := h 0 (by simp)
  exact le_antisymm (by simpa using c.tailPart_nonneg (φ := -ψ.mirror) (by simp [integral_neg, z]) fun ξ k => by simp [h.mirror ξ k])
    (c.tailPart_nonneg (by simpa) fun ξ k => (h.mirror ξ k).ge)

theorem Separates.mass (h : Separates (c.group M t) ψ) (s : c.z = 0) : c.mass M t ψ.mirror = 0 :=
  le_antisymm (by simpa using c.mass_nonneg_of_sharp M (φ := -ψ.mirror) s t fun ξ k => by simp [h.mirror ξ k])
    (c.mass_nonneg_of_sharp M s t fun ξ k => (h.mirror ξ k).ge)

theorem exists_int_of_char {x : ℝ} (h : 𝐞 x = 1) : ∃ k : ℤ, x = k :=
  (Circle.exp_eq_one.1 h).imp fun k e => mul_left_cancel₀ two_pi_pos.ne' (e.trans (mul_comm ..))

theorem of_psi_eq_one {ξ u : Fin n → 𝔸} {A B} (a : (Window.sym M).InCell (finite ξ) A) (b : (Window.sym M).InCell (finite u) B) (h : psi (ξ ⬝ᵥ u) = 1)
    (r : 4 * ‖real ξ‖ ^ 2 ≤ T) (l : M ^ 4 * T * (real u ⬝ᵥ real u) ≤ 1) : real ξ ⬝ᵥ real u = 0 ∧ A ⬝ᵥ B = 0 := by
  obtain ⟨A, rfl⟩ := exists_lift_cell A
  obtain ⟨B, rfl⟩ := exists_lift_cell B
  obtain ⟨k, e⟩ := exists_int_of_char ((psi_cell a b).symm.trans h)
  have m := NeZero.ne (M : ℝ)
  replace e : M ^ 2 * (real ξ ⬝ᵥ real u) = (A ⬝ᵥ B + k * (M ^ 2 : ℕ) : ℤ) := by rw [eq_add_of_sub_eq' e]; simp [dotProduct]; field_simp
  have : A ⬝ᵥ B + k * (M ^ 2 : ℕ) = 0 := by
    rw [← Int.abs_lt_one_iff, ← sq_lt_one_iff_abs_lt_one, ← Int.cast_lt (R := ℝ), Int.cast_pow, ← e, Int.cast_one]
    rw [Entry.norm_sq_eq_dot] at r
    linarith [mul_le_mul_of_nonneg_left (dot_sq_le_dot (real ξ) (real u)) (by positivity : (0 : ℝ) ≤ M ^ 4),
      mul_le_mul_of_nonneg_left r (mul_nonneg (by positivity : (0 : ℝ) ≤ M ^ 4) (dot_nonneg (real u)))]
  exact ⟨(mul_eq_zero.1 (e.trans (Int.cast_eq_zero.2 this))).resolve_left (by positivity), by simpa [sq_eq_zero, dotProduct] using congrArg (Int.cast : ℤ → ZMod (M ^ 2)) this⟩

theorem separates_line {v : Fin n → ℝ} {i} (x : Multiplies A K c) (m : ∀ a : ℝ, vec (.toLp 2 (a • v)) 0 ∈ c.core) (z : v ≠ 0)
    (h : ∀ ξ, ψ ξ ≠ 0 → v ⬝ᵥ v ≤ T * (real ξ ⬝ᵥ ofInt (A i) *ᵥ v) ^ 2) : Separates c.core ψ := fun ξ k => by_contra fun w => by
  replace m (a) := x.core i (m a)
  simp only [mulVec_smul, mulVec_zero] at m
  generalize ofInt (A i) *ᵥ v = e at m h
  have d : real ξ ⬝ᵥ e ≠ 0 := fun d => z (dotProduct_self_eq_zero.1 (le_antisymm (by simpa only [d, sq, mul_zero] using h ξ w) (dot_nonneg v)))
  obtain ⟨k, o⟩ := exists_int_of_char ((psi_of_mem (by simp [dotProduct, Prod.snd_sum])).symm.trans (k _ (m (2⁻¹ / (real ξ ⬝ᵥ e)))))
  replace o : real ξ ⬝ᵥ (2⁻¹ / (real ξ ⬝ᵥ e)) • e = k := Prod.fst_sum.symm.trans o
  rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ d] at o
  have : (1 : ℝ) = 2 * k := by linarith
  norm_cast at this; omega

theorem Independent.exists_core (h : Independent A y) (k : OnCells T θ y) (v : Transverse A T θ) (x : Multiplies A K c) : ∃ a, Separates c.core (θ a) := by
  rcases c.hasLine_core with ⟨u, z, m⟩ | m
  · exact (v u (by simpa)).imp fun a ⟨_, v⟩ => separates_line x m (by simpa) v
  obtain ⟨ℓ, -, _, h⟩ := h 0
  obtain ⟨u, z, l, m⟩ := m ℓ Fact.out
  refine (h u ?_).imp fun a h ξ o => by_contra fun z => ?_
  · contrapose! z
    refine funext fun i => ext_ev fun p _ => ?_
    rcases eq_or_ne p ℓ with rfl | ne
    · simpa using z i
    simpa using Multiplies.ev_of_isLocal l Fact.out ne i
  obtain ⟨i, d⟩ := h _ (k a ξ z).2
  replace m (b) := x.core i (m b)
  simp only [mulVec_smul, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero] at m
  generalize (A i).map Int.cast *ᵥ u = w at m d
  have e (b : 𝔸f) : ξ ⬝ᵥ vec 0 (b • w) = (0, finite ξ ⬝ᵥ w * b) := by ext <;> simp [dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, mul_assoc, mul_comm b]
  have := o _ (m (single ℓ ((ℓ : ℚ_[ℓ])⁻¹ / ev ℓ (finite ξ ⬝ᵥ w))))
  rw [e, mul_single, mul_div_cancel₀ _ d, psi_eq (q := (ℓ : ℚ)⁻¹)] at this
  · obtain ⟨k, o⟩ := exists_int_of_char this
    have p : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Nat.Prime.one_lt Fact.out)
    push_cast at o
    have : (-1 : ℝ) < k ∧ (k : ℝ) < 0 := ⟨by linarith [inv_lt_one_of_one_lt₀ p], by linarith [inv_pos.2 (one_pos.trans p)]⟩
    norm_cast at this; omega
  refine mem_Zhat_iff.2 fun p _ => ?_
  rw [map_sub, ev_algebraMap]
  rcases eq_or_ne p ℓ with rfl | ne
  · simp
  · simp [ev_single_ne ne, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Fact.out).2 ne)]

variable (M) in
structure Faint (c : Chain n) (θ : Test (Fin n) ℝ) (ε t₀ : ℝ) : Prop where
  core : Separates c.core θ
  sharp : c.z = 0 → Separates (c.group M t₀) θ
  blurred : 0 < c.z → ∀ t ≥ t₀, |c.mass M t θ.mirror| ≤ ε * exp ((t₀ - t) / c.z)

theorem Faint.mono (h : Faint M c ψ ε t₀) (o : 0 ≤ ε) (l : t₀ ≤ t) : Faint M c ψ ε t :=
  ⟨h.core, fun s => (h.sharp s).mono (c.group_mono M l), fun s u a => (h.blurred s u (l.trans a)).trans (by gcongr)⟩

theorem faint_of_blurred (s : 0 < c.z) (h : Separates c.core ψ) (k : ∀ a ≥ 0, |c.mass M (t + c.z * a) ψ.mirror| ≤ ε * exp (-a)) : Faint M c ψ ε t :=
  ⟨h, fun z => (s.ne' z).elim, fun _ u l => by simpa [mul_div_cancel₀ _ s.ne', ← neg_div] using k _ (div_nonneg (sub_nonneg.2 l) s.le)⟩

theorem Transverse.faint_sharp (v : Transverse A T θ) (X : Multiplies A K c) (k : OnCells T θ y) (T0 : 0 ≤ T) (s : c.z = 0) (m : t ∈ c.times M)
    (h : ¬(c.ball (.sym M) t).Spaced (M ^ 2 * (K * T))) : ∃ a, Faint M c (θ a) ε t := by
  have time := m
  obtain ⟨j, f, e⟩ := (c.ball (.sym M) t).exists_frame
  simp only [← e, spaced_ball, Tube.Spaced, not_forall, not_le] at h
  obtain ⟨u, z, l⟩ := h
  obtain ⟨w, b, m⟩ : f.addr (u, 0) ∈ c.atoms (.sym M) t := by rw [← c.points_ball (.sym M) s m, ← e, points_ball]; exact ⟨_, rfl⟩
  have o := (isSharp_ball f).1 (e ▸ isSharp_of_z s _ t)
  have q : quad f.Q (pt u) = M ^ 2 * ((f.addr (u, 0)).1 ⬝ᵥ (f.addr (u, 0)).1) := by
    simpa only [BallForms.Q, BallForms.quad, o, quad_form_sharp, Entry.norm_sq_eq_dot, zero_mulVec, dotProduct_zero, quad_zero, zero_add] using (length_eq f (u, 0)).symm
  generalize (f.addr (u, 0)).1 = x at q m
  have p := pos_of_mul_pos_right (q ▸ quad_pos f.Q_posDef (mt pt_eq_zero.1 z)) (sq_nonneg _)
  refine (v x fun z => by simp [z] at p).imp fun a ⟨i, h⟩ => ?_
  have : Separates (c.group M t) (θ a) := fun ξ o => by_contra fun z => p.not_ge <| by
    obtain ⟨_, b⟩ := (Window.exists_inCell (N := .sym M)).2 (Multiplies.mulVec_mem (A i) b.mem)
    have : real ξ ⬝ᵥ ofInt (A i) *ᵥ x = 0 := (of_psi_eq_one (u := vec _ _) (k a ξ z).2 b (o _ (X.sharp i s time m)) (k a ξ z).1
      ((mul_le_mul_of_nonneg_left (X.norm i x) (by positivity)).trans (by rw [q] at l; linarith))).1
    simpa only [this, sq, mul_zero] using h ξ z
  exact ⟨this.mono (c.group_le_core M t), fun _ => this, fun p => (p.ne' s).elim⟩

variable (A K) in
theorem exists_faint_wide : ∃ l C : ℕ, ∀ {M} [NeZero M] {κ : Type} {R T t ε : ℝ} {c : Chain n} {θ : κ → Test (Fin n) ℝ},
    Multiplies A K c → Transverse A T θ → (∀ a, (θ a).level ∣ M) →
    0 < c.z → (c.ball (.sym M) t).Spaced R → (Window.sym M).size ≤ R → 1 ≤ T → ¬(c.ball (.sym M) t).BlurLE (K * T ^ 2) →
    (∀ a, big R ^ C * exp (-T / 4) * (θ a).gauge l ≤ ε) → ∃ a, Faint M c (θ a) ε t := by
  obtain ⟨l, C, key⟩ := exists_wide_le n
  refine ⟨l, C, fun {M _ κ R T t ε c θ} X v d s sp r o h e => ?_⟩
  obtain ⟨j, b, k, blur, -⟩ := X.blurred s
  have K0 := zero_le_one.trans X.one_le
  have eq : (c.ball (.sym M) t).q' = (b.flow (t / c.z)).q' := by rw [k.ball_eq, q'_ball]; rfl
  obtain ⟨w, h⟩ := not_forall.1 h
  rw [not_le, eq] at h
  have p := (mul_nonneg (mul_nonneg K0 (sq_nonneg T)) (dot_nonneg w)).trans_lt h
  have z : (b.flow (t / c.z)).q' *ᵥ w ≠ 0 := fun z => by simp [quad, z] at p
  refine (v _ z).imp fun a ⟨i, v⟩ => faint_of_blurred s (separates_line X (fun x => ?_) z v) fun x l => ?_
  · simpa only [BlurredBall.flow, BallForms.flow, smul_mulVec, mulVec_smul] using k.blur_mem_core (x • exp (2 * (t / c.z)) • w)
  have d := (θ a).level_mirror_dvd.trans (d a)
  grw [c.mass_eq_ball (.sym M) (mem_times_of_pos s ..) (Window.fits_of_level d d), ← move_ball_eq, ← e a, mul_right_comm _ _ (exp (-x))]
  refine key sp r o l fun ξ z => ?_
  have q := (b.flow (t / c.z)).q'_nonneg
  replace v := v ξ z
  rw [dotProduct_mulVec _ (ofInt _)] at v
  replace blur : quad (b.flow (t / c.z)).q' (real ξ ᵥ* ofInt (A i)) ≤ K * quad (b.flow (t / c.z)).q' (real ξ) := by
    simp only [BlurredBall.flow, BallForms.flow, quad_smul]; grw [blur, mul_left_comm]
  have u := (dot_sq_le_dot w _).trans (mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left
    ((dot_sq_le q _ w).trans (mul_le_mul_of_nonneg_right blur p.le)) (by linarith))) (dot_nonneg w))
  have : quad (b.flow (t / c.z)).q' w ≤ w ⬝ᵥ w * T * K * quad (b.flow (t / c.z)).q' (real ξ) := le_of_mul_le_mul_right (by rw [← quad] at u; linarith) p
  exact (lt_of_mul_lt_mul_left (by rw [eq]; linarith) (mul_nonneg (mul_nonneg (dot_nonneg w) (zero_le_one.trans o)) K0)).le

variable (A K) in
theorem exists_faint_short : ∃ C : ℕ, ∀ {M} [NeZero M] {κ : Type} {R T t ε : ℝ} {c : Chain n} {θ : κ → Test (Fin n) ℝ} {y : κ → (Window.sym M).Cell n},
    Multiplies A K c → Independent A y → OnCells T θ y → 0 < c.z → (c.ball (.sym M) t).Spaced R → (Window.sym M).size ≤ R → 1 ≤ T →
    ¬(c.ball (.sym M) t).Spaced (M ^ 2 * (K ^ 3 * T)) → (∀ a, big R ^ C * exp (-T / 4) * (θ a).gauge 0 ≤ ε) → ∃ a, Faint M c (θ a) ε t := by
  refine (exists_short_le n).imp fun C key M _ κ R T t ε c θ y X ind on s sp r o h e => ?_
  obtain ⟨j, b, k, -, mul⟩ := X.blurred s
  have m := NeZero.ne M
  have K0 := zero_le_one.trans X.one_le
  simp only [k.ball_eq, spaced_ball, Tube.Spaced, not_forall, not_le] at h
  let f := (b.flow (t / c.z)).frame (.sym M)
  obtain ⟨w, z, l : _ * quad f.Q _ < _⟩ := h
  have Q0 := quad_nonneg f.Q_posDef.posSemidef (pt w)
  choose W fin short using fun i => mul i w
  obtain ⟨ℓ, -, _, ind⟩ := ind 0
  refine (ind (b.fin (w ·)) ?_).imp fun a h => ?_
  · obtain ⟨H, e⟩ := b.exists_retraction
    contrapose! z
    exact funext fun i => by simpa [mulVec, dotProduct, z] using congr(ev ℓ ($(e (w ·)) i)).symm
  obtain ⟨u, le, osc⟩ := Multiplies.exists_oscillating b f.Q_posDef.posSemidef (mul_nonneg K0 Q0) (fun i => short i (t / c.z))
    fun ξ m => (h ξ m).imp fun i z => fin i ▸ ne_zero_of_map z
  replace l : M ^ 2 * T * quad f.Q (pt u) ≤ 1 := by grw [le, X.card_le]; linarith
  obtain ⟨v, hv⟩ : ∃ v, v = b.gf *ᵥ fun i => (u i : Zhat) := ⟨_, rfl⟩
  have cell : f.cell *ᵥ (fun i => (u i : ZMod _)) = fun i => (Window.sym M).residue (v i) := by ext; simp [hv, f, BlurredBall.frame, BlurredBall.flow, mulVec, dotProduct]
  change y a ⬝ᵥ f.cell *ᵥ _ ≠ 0 at osc
  refine faint_of_blurred s (fun ξ h => by_contra fun z => osc ?_) fun x p => ?_
  swap
  · grw [← e a, mul_right_comm _ _ (exp (-x))]
    exact key (k.ball_eq _ t) s rfl (k.ball_eq _ t ▸ sp) r o p l osc ((θ a).norm_le_gauge 0) (on a)
  obtain ⟨x, g, q⟩ := exists_quad_form f.g f.q f.q'_nonneg ((M : ℝ)⁻¹ • pt u)
  have mem : vec (.toLp 2 x) ((M : ℚ)⁻¹ • fun i => (v i).1) ∈ c.core := by
    convert sub_mem (k.atom_mem_core ((M : ℚ)⁻¹ • fun i => (u i : ℚ))) (k.blur_mem_core (exp (2 * (t / c.z)) • x)) using 1
    refine funext fun i => Prod.ext ?_ ?_
    · have : (fun i => ((((M : ℚ)⁻¹ • fun i => (u i : ℚ)) i : ℚ) : ℝ)) = (M : ℝ)⁻¹ • pt u := by ext; simp
      rw [this, mulVec_smul, ← smul_mulVec]; exact eq_sub_of_add_eq (congrFun g i).symm
    · rw [map_smul]; simp [BlurredBall.fin_apply, hv, mulVec, dotProduct]
  refine (of_psi_eq_one (on a ξ z).2 (cell ▸ Window.inCell_residue v) (h _ mem) (on a ξ z).1 (le_trans ?_ l)).2
  have : x ⬝ᵥ x ≤ quad f.Q ((M : ℝ)⁻¹ • pt u) := by rw [BallForms.Q, q]; linarith [quad_nonneg f.q_nonneg ((M : ℝ)⁻¹ • pt u), quad_nonneg f.q'_nonneg x]
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by rw [quad_smul_vec]; field_simp)

theorem abs_sub_half_le {χ : AtomicBall n (.sym M) → ℝ} {A : ℝ} (v : Ample.Converges c _ fun B => χ B * B.mass ψ.mirror) (d : ψ.level ∣ M) (b : ∀ B, |χ B| ≤ A) (o : 0 ≤ ε)
    (core : Separates c.core ψ) (h : ∀ t ∈ c.times M, χ (c.ball _ t) ≠ χ 0 → Faint M c ψ ε t) :
    |half χ ψ.mirror c - χ 0 * c.G ψ.mirror| ≤ 2 * A * ε * (2 * c.z) := by
  have z : ∫ x, ψ.mirror x = 0 := by simpa using core 0 (by simp)
  have A0 := (abs_nonneg _).trans (b 0)
  obtain ⟨τ, m⟩ := c.nonempty_times M
  have d := ψ.level_mirror_dvd.trans d
  have e (t) : (c.times M).indicator (fun t => χ (c.ball _ t) * (c.ball (.sym M) t).mass ψ.mirror) t - (Set.Iic 0).indicator (fun _ => χ 0 * ψ.mirror 0) t =
      χ (c.ball _ t) * c.mass M t ψ.mirror - χ 0 * ψ.mirror 0 * (Set.Iic 0).indicator 1 t := by
    by_cases m : t ∈ c.times M
    · simp [m, Set.indicator_apply, c.mass_eq_ball (.sym M) m (Window.fits_of_level d d)]
    · simp [m, Set.indicator_apply, Chain.mass_apply, c.measure_of_notMem M m]
  have H : Entry.HasTotal (fun t => χ (c.ball _ t) * c.mass M t ψ.mirror) (χ 0 * ψ.mirror 0) (half χ ψ.mirror c) :=
    ⟨by simpa only [Ample.Converges, mass_zero, e] using v, by simp only [half, Chain.total, mass_zero, e]⟩
  have := (H.sub ((Entry.hasTotal_split (c.integrableOn_Iic M m ψ.mirror) (c.integrableOn_Ioi M τ z)).mul (χ 0))).eq
  rw [c.G_eq M τ z, core.late, add_zero, Chain.before, ← this]
  simp only [sub_self, zero_mul, sub_zero, ← sub_mul]
  have k {t} (w : (χ (c.ball _ t) - χ 0) * c.mass M t ψ.mirror ≠ 0) : Faint M c ψ ε t :=
    h t (by_contra fun m => by simp [Chain.mass_apply, c.measure_of_notMem M m] at w) (sub_ne_zero.1 (left_ne_zero_of_mul w))
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [integral_eq_zero_of_ae (.of_forall fun t => by_contra fun w => right_ne_zero_of_mul w (((k w).sharp s).mass s))]; simp [s]
  rw [← integral_neg_eq_self]
  refine abs_integral_le_of_early s (by positivity) fun t t₀ l w => ?_
  grw [abs_mul, (k w).blurred s _ (neg_le_neg l), abs_sub, b, b, neg_sub_neg]
  apply le_of_eq; ring

end Grand.Tube
