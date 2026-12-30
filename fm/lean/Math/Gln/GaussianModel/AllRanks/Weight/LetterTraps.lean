import Gln.GaussianModel.AllRanks.Weight.LawOfLargeNumbers

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField Filter

variable {E : Type} [VField E] {G : Maass.HaarGroup} {F : FunField (lin E) G} {r r' D D' ε ε' η η' c : ℝ} {x : F.Space} {s s' t t' u : F.Space → ℝ}

structure Letter.Traps (M : Letter F) (k : 𝒪 E) (r D : ℝ) (s : F.Space → ℝ) (ε : ℝ) : Prop where
  zeros : HasZeros F.var ⊤ M.B (F.emb (ran (M.op * k : E))) r D
  small (y : F.Space) : cdf M.B (M.op * (1 - k)) (s y) y ≤ ε

theorem Letter.zeros_mono {M : Letter F} {Y X} (h : HasZeros F.var ⊤ M.B Y r D) (l : F.emb X ≤ Y) (p : r' ≤ r := by rfl) :
    HasZeros F.var ⊤ M.B (F.emb X) r' D := h.mono M.bdl (Class.top _) M.ne_top.lt_top (F.const_emb X) l p le_rfl

theorem Letter.Traps.smul {M : Letter F} {k} (h : M.Traps k r D s ε) (g : 𝔖) : (g • M).Traps (g • k) r D s ε :=
  ⟨by simpa [← smul_eq_perm] using h.zeros.copy g, fun x => by simpa [smul_sub] using (cdf_smul (g := g)).trans_le (h.small x)⟩

namespace Word

variable {P Q R : Word F}

def Traps (Q : Word F) (r D : ℝ) (s : F.Space → ℝ) (ε : ℝ) : Prop := Q.lift (fun M => ∃ k, M.Traps k r D s ε) fun g _ =>
  propext ⟨fun ⟨_, h⟩ => ⟨_, by simpa using h.smul g⁻¹⟩, fun ⟨_, h⟩ => ⟨_, h.smul g⟩⟩

theorem Traps.mono (h : Q.Traps r D s ε) (p : r' ≤ r) (q : ∀ x, s' x ≤ s x) (e : ε ≤ ε') : Q.Traps r' D s' ε' := by
  induction Q with | h M =>
  exact Exists.imp (fun k h => ⟨M.zeros_mono h.zeros le_rfl p, fun x => ((Weight.cdf_mono (q x)).trans (h.small x)).trans e⟩) h

theorem traps_zero (Q : Word F) (s) : Q.Traps 0 0 s 0 := by
  induction Q with | h M => exact ⟨1, M.zeros_mono (.top M.bdl M.ne_top) le_top, by simp⟩

theorem Traps.mul (p : P.Traps r D s ε) (q : Q.Traps r' D' s' ε) (a : ∀ x, P.cdf (t x) x ≤ ε) (b : ∀ x, Q.cdf (t' x) x ≤ ε)
    (l : ∀ x, u x ≤ s x + t' x) (l' : ∀ x, u x ≤ t x + s' x) : (P * Q).Traps (r + r') (D + D') u (4 * ε) := by
  induction Q with | h N =>
  obtain ⟨k', q⟩ := q
  obtain ⟨M, k, rfl, p, o⟩ : ∃ (M : Letter F) (k : 𝒪 E), M.word = P ∧ M.Traps k r D s ε ∧ (M, k) ⫫ (N, k') := by
    induction P with | h M =>
    obtain ⟨k, p⟩ := p
    obtain ⟨g, o⟩ := exists_apart_copy (M, k) (N, k')
    exact ⟨_, _, word_smul, p.smul g, o⟩
  obtain ⟨⟨o, _⟩, _, _⟩ := (prod_apart.1 o).imp apart_prod.1 apart_prod.1
  have c : Commute N.op k := Apart.comm (by apart)
  rw [← word_mul o]
  refine ⟨k * k', ?_, fun x => ?_⟩
  · obtain ⟨S, i, j⟩ : (M.B, F.emb (ran (M.op * k : E))) ⫫ (N.B, F.emb (ran (N.op * k' : E))) := by apart
    refine (M.mul N o).zeros_mono (p.zeros.mul q.zeros M.bdl N.bdl M.ne_top N.ne_top (lies_prod.1 i) (lies_prod.1 j)) ?_
    rw [← Hom.map_inf, ← ran_mul (by apart)]
    simp only [← 𝒪.coe_mul, Letter.mul_op, c.mul_mul_mul_comm, le_rfl]
  rw [show (M.mul N o).op * (1 - k * k') = M.op * (1 - k) * N.op + M.op * k * (N.op * (1 - k')) by
    rw [Letter.mul_op, mul_sub, c.mul_mul_mul_comm]; noncomm_ring]
  refine cdf_add_le.trans ((add_le_add ((Weight.cdf_mono (l x)).trans (cdf_mul_le M.ne_top N.ne_top (by apart)))
    ((Weight.cdf_mono (l' x)).trans (cdf_mul_le M.ne_top N.ne_top (by apart)))).trans ?_)
  linarith [p.small x, q.small x, (cdf_le_of_dvd (dvd_mul_right M.op k)).trans (a x), (cdf_le_of_dvd dvd_rfl).trans (b x)]

inductive Row : Word F → Word F → Word F → Prop
  | mk (M N L : Letter F) (a b : 𝒪 E) : M.B = L.B → N.B = L.B → L.op ∣ M.op → L.op ∣ N.op → L.op = M.op * a + N.op * b → Row M.word N.word L.word

theorem exists_row (h : Q.sys = P.sys) : ∃ R, Row P Q R := by
  induction P with | h M =>
  obtain ⟨N, rfl, e⟩ := exists_same h
  obtain ⟨d, k⟩ := exists_isRow (M.op : E) N.op
  obtain ⟨a, b, p, q, e'⟩ := k.span
  lift d to 𝒪 E using by simp [k.v_eq]
  exact ⟨_, .mk M N ⟨M.B, d, M.bdl, M.ne_top, N.within.imp fun _ w => by simpa using k.within (r := 0) (by simp) w⟩
    (.mk a p) (.mk b q) rfl e (𝒪.coe_divides.1 k.left) (𝒪.coe_divides.1 k.right) (𝒪.ext e')⟩

namespace Row

theorem symm : Row P Q R → Row Q P R := fun ⟨M, N, L, a, b, p, q, u, w, e⟩ => ⟨N, M, L, b, a, q, p, w, u, e.trans (add_comm ..)⟩

theorem sys_eq : Row P Q R → R.sys = P.sys := fun ⟨M, _, L, _, _, p, _, _, _, _⟩ => congrArg Letter.word (Letter.ext (x := L.sys) (y := M.sys) p.symm rfl)

theorem le_cdf (h : Row P Q R) : P.cdf r x ≤ R.cdf r x := by
  obtain ⟨M, N, L, a, b, p, -, u, -, -⟩ := h
  simpa only [Word.cdf, lift_word, p] using cdf_le_of_dvd u

theorem cdf_le (h : Row P Q R) : R.cdf r x ≤ P.cdf r x + Q.cdf r x := by
  obtain ⟨M, N, L, a, b, p, q, -, -, e⟩ := h
  simp only [Word.cdf, lift_word, p, q, e]
  exact cdf_add_le.trans (add_le_add (cdf_le_of_dvd (dvd_mul_right ..)) (cdf_le_of_dvd (dvd_mul_right ..)))

theorem bounded (h : Row P Q R) (w : P.Bounded r) : R.Bounded r := by
  obtain ⟨M, N, L, a, b, -, -, u, -, -⟩ := h
  exact within_iff_rks.2 ⟨by simp, (rks_le_one ..).antisymm ((Within.rks_eq_one w le_rfl).ge.trans ((𝒪.coe_divides.2 u).rks_le r))⟩

theorem traps (h : Row P Q R) (w : P.Traps r D s ε) (l : ∀ x, Q.cdf (s x) x ≤ η) : R.Traps r D s (ε + η) := by
  obtain ⟨M, N, L, a, b, p, q, ⟨c, u⟩, -, e⟩ := h
  obtain ⟨k, w⟩ := w
  have i : L.op * (c * k * a) = M.op * k * a := by simp only [u, mul_assoc]
  refine ⟨c * k * a, ?_, fun x => ?_⟩
  · rw [← 𝒪.coe_mul, i, ← p]; exact M.zeros_mono w.zeros (F.emb.mono (ran_mul_le ..))
  rw [show L.op * (1 - c * k * a) = M.op * (1 - k) * a + N.op * b by rw [mul_sub, i, e]; noncomm_ring]
  exact cdf_add_le.trans (add_le_add ((cdf_le_of_dvd (dvd_mul_right ..)).trans (p ▸ w.small x)) ((cdf_le_of_dvd (dvd_mul_right ..)).trans (q ▸ l x)))

end Row

end Word

structure Tracks (M : ℝ → Word F) (f : F.Space → ℝ) : Prop where
  bounded : ∃ C, ∀ᶠ j in atTop, (M j).Bounded (j * C)
  low {ε η : ℝ} : 0 < ε → 0 < η → ∀ᶠ j in atTop, ∀ x, (M j).cdf (j * (f x - ε)) x ≤ η
  high {ε η : ℝ} : 0 < ε → 0 < η → ∀ᶠ j in atTop, ∀ x, 1 - η ≤ (M j).cdf (j * (f x + ε)) x

def HasElementaryDivisorBound (M : ℝ → Word F) (ψ : F.Space → ℝ) (r : ℝ) : Prop :=
  ∃ D, ∀ ⦃ε η : ℝ⦄, 0 < ε → 0 < η → ∀ᶠ j in atTop, (M j).Traps (j * r) (j * D) (fun x => j * (ψ x - ε)) η

variable {M N L : ℝ → Word F} {f f' ψ ψ' χ : F.Space → ℝ}

namespace Tracks

theorem congr (h : Tracks M f) (e : ∀ x, f x = f' x) : Tracks M f' := funext e ▸ h

theorem pure (h : ∀ j > 0, ∃ A : Letter F, A.word = M j ∧ Within (j * c) (j * c) (A.op : E)) : Tracks M fun _ => c := by
  have b j (p : 0 < j) : (M j).Bounded (j * c) := let ⟨A, e, w⟩ := h j p; e ▸ ⟨w.unit, by simp, w.inv⟩
  refine ⟨⟨c, (eventually_gt_atTop 0).mono b⟩, fun p q => ?_, fun p q => ?_⟩ <;> filter_upwards [eventually_gt_atTop 0] with j l x
  · obtain ⟨A, e, w⟩ := h j l
    rw [← e, Word.cdf_eq_zero w.le (by nlinarith)]; exact q.le
  · rw [(b j l).cdf_eq_one (by nlinarith)]; linarith

theorem plain (M : ℝ → Word F) : Tracks (fun j => (M j).sys) fun _ => 0 := pure fun j _ => by
  induction M j with | h A => exact ⟨A.sys, rfl, by simpa using within_one⟩

theorem mul (h : Tracks M f) (k : Tracks N f') : Tracks (M * N) (f + f') := by
  have e j s t x : (M j * N j).cdf (s + t) x ≤ (M j).cdf s x + (N j).cdf t x ∧ (M j).cdf s x + (N j).cdf t x ≤ 1 + (M j * N j).cdf (s + t) x := by
    obtain ⟨_, _, y, rfl⟩ := x.exists_point
    obtain ⟨d', b, -⟩ := (N j).exists_law y ()
    obtain ⟨d, a, i⟩ := (M j).exists_law y d'
    rw [a.mul b i, a, b]; exact ⟨rks_mul_le .., rks_sylvester ..⟩
  obtain ⟨C, a⟩ := h.bounded
  obtain ⟨C', b⟩ := k.bounded
  refine ⟨⟨C + C', by filter_upwards [a, b] with j a b using mul_add j .. ▸ a.mul b⟩, fun {ε η} p q => ?_, fun {ε η} p q => ?_⟩
  · filter_upwards [h.low (half_pos p) (half_pos q), k.low (half_pos p) (half_pos q)] with j a b x
    rw [show j * ((f + f') x - ε) = j * (f x - ε / 2) + j * (f' x - ε / 2) by dsimp; ring]
    exact (e ..).1.trans (by linarith [a x, b x])
  · filter_upwards [h.high (half_pos p) (half_pos q), k.high (half_pos p) (half_pos q)] with j a b x
    rw [show j * ((f + f') x + ε) = j * (f x + ε / 2) + j * (f' x + ε / 2) by dsimp; ring, Pi.mul_apply]
    linarith [(add_le_add (a x) (b x)).trans (e ..).2]

theorem scale (h : Tracks M f) (p : 0 < c) : Tracks (fun j => M (j * c)) fun x => c * f x := by
  have t := (tendsto_id (α := ℝ)).atTop_mul_const p
  obtain ⟨C, b⟩ := h.bounded
  refine ⟨⟨c * C, by simpa only [mul_assoc, id] using t.eventually b⟩, fun e q => ?_, fun e q => ?_⟩
  · simpa only [id, mul_assoc, mul_sub c, mul_div_cancel₀ _ p.ne'] using t.eventually (h.low (div_pos e p) q)
  · simpa only [id, mul_assoc, mul_add c, mul_div_cancel₀ _ p.ne'] using t.eventually (h.high (div_pos e p) q)

theorem row (h : Tracks M f) (k : Tracks N f') (e : ∀ j, (M j).Row (N j) (L j)) : Tracks L (f ⊓ f') := by
  refine ⟨h.bounded.imp fun _ b => b.mono fun j => (e j).bounded, fun p q => ?_, fun p q => ?_⟩
  · filter_upwards [h.low p (half_pos q), k.low p (half_pos q), eventually_ge_atTop 0] with j a b l x
    exact (e j).cdf_le.trans ((add_le_add ((Word.cdf_mono (by gcongr; simp)).trans (a x)) ((Word.cdf_mono (by gcongr; simp)).trans (b x))).trans (by simp))
  · filter_upwards [h.high p q, k.high p q] with j a b x
    obtain l | l := min_choice (f x) (f' x) <;> rw [Pi.inf_apply, l]
    exacts [(a x).trans (e j).le_cdf, (b x).trans (e j).symm.le_cdf]

theorem exponent (h : Tracks M f) (p : 0 < ε) : ∀ᶠ j in atTop, ∀ x, |(M j).exponent x - j * f x| ≤ j * ε := by
  obtain ⟨C, b⟩ := h.bounded
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt (half_pos p) (max C ε)
  have u : η < 1 := by nlinarith [le_max_right C ε]
  have l : C * η ≤ ε / 2 := by nlinarith [le_max_left C ε]
  filter_upwards [b, h.low (half_pos p) q, h.high (half_pos p) q, eventually_ge_atTop 0] with j b lo hi n x
  have := b.le_exponent (lo x) u
  have := b.exponent_le (hi x) u
  rw [abs_le]; constructor <;> nlinarith

end Tracks

namespace HasElementaryDivisorBound

theorem mono (h : HasElementaryDivisorBound M ψ r) (l : ∀ x, ψ' x ≤ ψ x) (k : r' ≤ r) : HasElementaryDivisorBound M ψ' r' := h.imp fun D h ε η p q => by
  filter_upwards [h p q, eventually_ge_atTop 0] with j h n using h.mono (by gcongr) (fun x => by gcongr; exact l x) le_rfl

theorem zero : HasElementaryDivisorBound M ψ 0 := ⟨0, fun _ _ _ q => .of_forall fun j => by simpa using ((M j).traps_zero _).mono le_rfl (fun _ => le_rfl) q.le⟩

theorem mul (h : HasElementaryDivisorBound M (f + χ) r) (k : HasElementaryDivisorBound N (f' + χ) r') (a : Tracks M f) (b : Tracks N f') : HasElementaryDivisorBound (M * N) (f + f' + χ) (r + r') := by
  obtain ⟨D, h⟩ := h
  obtain ⟨D', k⟩ := k
  refine ⟨D + D', fun ε η p q => ?_⟩
  have p := half_pos p
  have q := div_pos q four_pos
  filter_upwards [h p q, k p q, a.low p q, b.low p q] with j h k a b
  rw [mul_add, mul_add, ← mul_div_cancel₀ η four_ne_zero]
  exact h.mul k a b (fun x => by dsimp; linarith) fun x => by dsimp; linarith

theorem scale (h : HasElementaryDivisorBound M ψ r) (p : 0 < c) : HasElementaryDivisorBound (fun j => M (j * c)) (fun x => c * ψ x) (c * r) := by
  obtain ⟨D, h⟩ := h
  refine ⟨c * D, fun ε η e q => ?_⟩
  simpa only [id, mul_assoc, mul_sub c, mul_div_cancel₀ _ p.ne'] using (tendsto_id.atTop_mul_const p).eventually (h (div_pos e p) q)

theorem row (h : HasElementaryDivisorBound M ψ r) (k : Tracks N f') (e : ∀ j, (M j).Row (N j) (L j)) : HasElementaryDivisorBound L (ψ ⊓ f') r :=
  (h.mono (ψ' := ψ ⊓ f') (by simp) le_rfl).imp fun D h ε η p q => by
    filter_upwards [h p (half_pos q), k.low p (half_pos q), eventually_ge_atTop 0] with j h k n
    exact add_halves η ▸ (e j).traps h fun x => (Word.cdf_mono (by gcongr; simp)).trans (k x)

end HasElementaryDivisorBound

theorem Tracks.pow (a : Tracks M f) (h : HasElementaryDivisorBound M (f + χ) r) (n : ℕ) : Tracks (M ^ n) (n • f) ∧ HasElementaryDivisorBound (M ^ n) (n • f + χ) (n * r) := by
  induction n with
  | zero => exact ⟨(Tracks.plain 1).congr (by simp), by simpa using .zero⟩
  | succ n k => rw [pow_succ, succ_nsmul, Nat.cast_succ, add_one_mul]; exact ⟨k.1.mul a, k.2.mul h k.1 a⟩

end Grand.Weight
