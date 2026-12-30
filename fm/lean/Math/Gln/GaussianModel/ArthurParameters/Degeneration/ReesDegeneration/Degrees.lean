import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.SmoothDivisors

noncomputable section
namespace ArthurParameters.Cut.Carrier
open RamanujanBound Variety Function Filter
variable {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime] {X : Variety k} [X.Projective] [IsDomain X.A] [X.Integral] {Γ : Type} [Group Γ]
  {C : X.Covering Γ} [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T}
set_option linter.unusedSectionVars false

variable (𝒦) in
def reach (i : Bool) : ℕ := 𝒦.a i * ((T i).spread * (T i).unit)

variable (𝒦) in
def mix (i : Bool) (p q m n : ℤ) : 𝒦.Deg := (p • 𝒦.L i + q • 𝒦.L !i, fun c => if c.1 = i then m else n)

variable {c : 𝒦.Sites} {i : Bool} {p q m n p' q' m' n' : ℤ} {d e : 𝒦.Deg}

theorem mix_add : 𝒦.mix i p q m n + 𝒦.mix i p' q' m' n' = 𝒦.mix i (p + p') (q + q') (m + m') (n + n') :=
  Prod.ext (by dsimp [mix]; module) (funext fun _ => ite_add_ite ..)

theorem nsmul_mix (j : ℕ) : j • 𝒦.mix i p q m n = 𝒦.mix i (j * p) (j * q) (j * m) (j * n) := Prod.ext (by dsimp [mix]; module) (by ext; simp [mix])

theorem mix_not : 𝒦.mix (!i) p q m n = 𝒦.mix i q p n m := Prod.ext (by simp [mix, add_comm]) (by ext ⟨j, _⟩; cases i <;> cases j <;> rfl)

theorem sum_parity {M : Type} [AddCommMonoid M] (i : Bool) (f : Bool → M) : ∑ j, f j = f i + f !i := by cases i <;> simp [add_comm]

theorem cone_mix : 𝒦.cone c (𝒦.mix c.1 p q m n) = ((q * 𝒦.a c.1) • (T c.1).lam, m) := by simp [mix, 𝒦.near, 𝒦.far, mul_smul]

theorem generated_mix (hp : 0 ≤ p) (hq : 0 ≤ q) : X.Generated (𝒦.mix i p q m n).1 := by
  lift p to ℕ using hp; lift q to ℕ using hq
  simpa [mix] using ((𝒦.generated i).nsmul p).add ((𝒦.generated !i).nsmul q)

theorem le_low (hq : 0 ≤ q) : -(q * 𝒦.reach c.1) ≤ 𝒦.low (𝒦.mix c.1 p q m n).1 c := by
  rw [low_apply, show (𝒦.chart c.2).deg _ = _ from congrArg Prod.fst (cone_mix (c := c) (p := p) (q := q) (m := m) (n := n))]
  simpa [reach, mul_assoc] using mul_le_mul_of_nonneg_left (T c.1).le_low_lam (mul_nonneg hq (Nat.cast_nonneg (𝒦.a c.1)))

variable (𝒦 i p q m n) in
structure WeightInequalities : Prop where
  left : 0 ≤ p
  right : 0 ≤ q
  own : m + q * 𝒦.reach i ≤ 0
  other : n + p * 𝒦.reach (!i) ≤ 0

theorem WeightInequalities.le (h : 𝒦.WeightInequalities i p q m n) : (𝒦.mix i p q m n).2 ≤ 𝒦.low (𝒦.mix i p q m n).1 := fun c => by
  obtain ⟨hp, hq, a, b⟩ := h
  obtain rfl | rfl := Bool.eq_or_eq_not i c.1
  · exact le_trans (by simp [mix]; linarith) (le_low hq)
  · rw [mix_not]; exact le_trans (by simp [mix] at b ⊢; linarith) (le_low hp)

variable (𝒦 c d) in
def Liftable : Prop := ∀ u ∈ (T c.1).sec (𝒦.cone c d), ∃ j : ℕ, 0 < j ∧ ∃ f ∈ 𝒦.part (j • d), (𝒦.chart c.2).coeff ((j • d).2 c) f = u ^ j

theorem liftable {M : ℕ} (hq : 0 ≤ q) (own : m + q * 𝒦.reach c.1 ≤ M) (room : M < p * 𝒦.s * (T c.1).unit) (other : n + p * 𝒦.reach (!c.1) ≤ 0) :
    𝒦.Liftable c (𝒦.mix c.1 p q m n) := fun u hu => by
  classical
  have pos := 𝒦.s_pos
  have unit : (0 : ℝ) < (T c.1).unit := Nat.cast_pos.2 (T c.1).unit_pos
  rw [← div_lt_iff₀ unit, ← div_lt_iff₀ pos] at room
  lift p to ℕ using Int.cast_nonneg_iff.1 (le_trans (by positivity) room.le)
  lift q to ℕ using hq
  obtain ⟨D, H⟩ := 𝒦.jets c.1 0
  obtain ⟨j, hj, le⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 room)).eventually_ge_atTop (1 / 𝒦.s + D))).exists
  have deg : (j • 𝒦.mix c.1 p q m n).1 = 0 + ((j * p) • 𝒦.L c.1 + (j * q) • 𝒦.L !c.1) := by simp [mix, mul_smul]
  have mem (s : 𝒦.Site c.1) : u ^ j ∈ (T c.1).sec ((𝒦.chart s).deg (j • 𝒦.mix c.1 p q m n).1, j * m) :=
    mem_deg_of_eq (SetLike.pow_mem_graded j hu) (by simp [mix, 𝒦.near, 𝒦.far])
  obtain ⟨f, hf, e⟩ := H (j * M / (T c.1).unit + 1) (j * p) (j * q) (by
    have := div_le_div_of_nonneg_right (Nat.cast_div_le (α := ℝ) (m := j * M) (n := (T c.1).unit)) pos.le
    push_cast at this le ⊢; linear_combination this + le) (fun _ => (T c.1).germ (u ^ j)) fun s => mem_deg_of_eq (Cone.germ_mem (mem s)) (by rw [deg]; simp [𝒦.near])
  rw [← deg] at hf
  have key (s : 𝒦.Site c.1) := Chart.lead_of_jet hf (mem s) (e s) (by
    have a := le_low (c := ⟨c.1, s⟩) (p := j * p) (q := j * q) (m := j * m) (n := j * n) (by positivity)
    have b := Int.ofNat_lt.2 (Nat.lt_mul_div_succ (j * M) (T c.1).unit_pos)
    rw [low_apply, ← nsmul_mix] at a
    rw [Nat.cast_mul, Nat.cast_mul] at b
    linear_combination a + b + (j : ℤ) * own)
  refine ⟨j, hj, f, mem_part.2 ⟨hf, fun ⟨i, s⟩ => ?_⟩, by simpa [mix] using (key c.2).2⟩
  obtain rfl | rfl := Bool.eq_or_eq_not i c.1
  · simpa [mix] using (key s).1
  · refine Chart.fil_mono (Chart.fil_low _ hf) ?_
    rw [nsmul_mix, ← mix_not]
    exact le_trans (by simp [mix]; linear_combination (j : ℤ) * other) (le_low (c := ⟨!c.1, s⟩) (by positivity))

namespace Model
variable {R : 𝒦.Model} {x : X.Point} {y : R.M.Point} {a : R.M.A}

def nonvanishingDegrees (y : R.M.Point) : AddSubmonoid 𝒦.Deg := y.cone

theorem mem_nonvanishingDegrees_iff : d ∈ nonvanishingDegrees y ↔ ∃ a ∈ R.part d, a ∉ y.ideal := .rfl

theorem mem_nonvanishingDegrees_out_iff : d ∈ nonvanishingDegrees (R.out x) ↔ ∃ f ∈ R.has d, f ∉ van x :=
  ⟨fun ⟨a, h, n⟩ => ⟨_, ⟨a, h, rfl⟩, mt (mem_out h).2 n⟩, fun ⟨_, ⟨a, h, e⟩, n⟩ => ⟨a, h, fun m => n (e ▸ (mem_out h).1 m)⟩⟩

theorem nonvanishingDegrees_out_mono (h : e ∈ nonvanishingDegrees (R.out x)) (p : d.1 = e.1) (l : d.2 ≤ e.2) : d ∈ nonvanishingDegrees (R.out x) :=
  mem_nonvanishingDegrees_out_iff.2 ((mem_nonvanishingDegrees_out_iff.1 h).imp fun _ => .imp_left (has_mono · p l))

theorem mix_mem_nonvanishingDegrees_of_slack (h : 𝒦.WeightInequalities i p q m n) : 𝒦.mix i p q m n ∈ nonvanishingDegrees (R.out x) :=
  let ⟨_, a, n⟩ := generated_mix (𝒦 := 𝒦) (i := i) (m := m) (n := n) h.left h.right x; mem_nonvanishingDegrees_out_iff.2 ⟨_, has_mono (R.base a) rfl h.le, mt Sat.of_mem_one.1 n⟩

theorem inner_of (h : ∀ u v B : ℤ, ∀ᶠ j : ℕ in atTop, 𝒦.mix i (j * p + u) (j * q + v) (j * m + B) (j * n + B) ∈ nonvanishingDegrees (R.out x)) :
    R.rees.Inner (R.out x) (𝒦.mix i p q m n) := fun b w => by
  obtain ⟨B, l⟩ := Finite.exists_le w
  filter_upwards [h (b i) (b !i) B] with j h
  rw [← mix_add, ← nsmul_mix] at h
  exact nonvanishingDegrees_out_mono h (congrArg (_ + ·) (sum_parity i fun j => b j • 𝒦.L j)) fun c => add_le_add le_rfl ((l c).trans (ite_self B).ge)

theorem exists_slack (P : Ideal R.M.A) [P.IsPrime] (h : 𝒦.WeightInequalities i p q m n) (ha : a ∈ R.part (𝒦.mix i p q m n)) (na : a ∉ P) :
    (∀ c, R.t c ∈ P → (c.1 = i → m + q * 𝒦.reach i = 0) ∧ (c.1 = !i → n + p * 𝒦.reach (!i) = 0)) ∧
      ∃ x : X.Point, ∀ s ∈ X.deg (𝒦.mix i p q m n).1, s ∉ x.ideal → R.ring s ∉ P := by
  obtain ⟨x, -, H⟩ := exists_centre (P := P) (x := X.generic) fun d a h m => by
    obtain ⟨s, n, b, e⟩ := Sat.exists_den (R.val a) X.generic.ideal.one_notMem
    obtain rfl : b = 0 := X.generic_eq_bot.le ((Sat.mem_ideal (Ideal.one_notMem _) n e).1 m)
    exact R.val_inj' h (by simpa [Sat.of_ne (ne_zero_of_notMem n)] using e) ▸ P.zero_mem
  have key (s) (hs : s ∈ X.deg (𝒦.mix i p q m n).1) (ns : s ∉ x.ideal) : ¬ (R.ring s ∈ P ∨ ∃ c, R.t c ∈ P ∧ (𝒦.mix i p q m n).2 c < 𝒦.low (𝒦.mix i p q m n).1 c) := by
    obtain ⟨b, hb, e⟩ := R.mem_has.1 (has_mono (d := 𝒦.mix i p q m n) (R.base hs) rfl h.le)
    exact mt (mem_iff hb (R.ring_mem hs) (by simpa) rfl h.le P).2 (H _ a ha b hb na (by simpa [e]))
  obtain ⟨s, hs, ns⟩ := generated_mix (𝒦 := 𝒦) (i := i) (m := m) (n := n) h.left h.right x
  refine ⟨fun c t => ?_, x, fun s hs ns m => key s hs ns (.inl m)⟩
  have l := not_lt.1 fun l => key s hs ns (.inr ⟨c, t, l⟩)
  refine ⟨fun e => h.own.antisymm ?_, fun e => h.other.antisymm ?_⟩
  · rw [← e] at l ⊢
    simpa [mix, neg_le_iff_add_nonneg] using (le_low h.right).trans l
  · rw [← mix_not, ← e] at l
    simpa [mix, neg_le_iff_add_nonneg, e] using (le_low h.left).trans l

theorem lead_high {z : (T c.1).Pt} (core : z.Core) (hq : 0 ≤ q) (l : q * 𝒦.reach c.1 < m) {u} (h : u ∈ (T c.1).sec (𝒦.cone c (𝒦.mix c.1 p q m n))) : u ∈ z.ideal := by
  lift q to ℕ using hq
  exact by_contra fun n => l.not_ge (by simpa [reach, mul_assoc] using core.le (b := q * 𝒦.a c.1) (n := m) (mem_deg_of_eq h (by simp only [cone_mix, mul_smul, natCast_zsmul])) n)

theorem mix_notMem_nonvanishingDegrees_of_mem_core (h : x ∈ (𝒦.chart c.2).core) (hq : 0 ≤ q) (l : q * 𝒦.reach c.1 < m) : 𝒦.mix c.1 p q m n ∉ nonvanishingDegrees (R.out x) := fun ⟨a, ha, na⟩ => by
  obtain ⟨y, hy, rfl⟩ := h
  have core : (Cone.Pt.of y (Cone.unitForm_notMem hy)).Core := Cone.mem_core.2 fun l => (Cone.Pt.mem_of ((T c.1).π_part l)).2 (Cone.mem_core.1 hy l)
  refine na ((mem_out ha).2 (Sat.ideal_mono (Chart.pt_mono _ core (core_le (X := (T c.1).stack))) ((Chart.mem_van_iff _ core (val_sec ha)).2 fun j => ?_)))
  obtain lt | le := lt_or_ge j m
  · exact Chart.mem_fil.1 (val_fil ha c) j (by simpa [mix]) ▸ zero_mem _
  · exact lead_high (p := p) (n := n) core hq (l.trans_le le) (mem_deg_of_eq (Chart.coeff_mem _ (val_sec ha) j) (by simp [mix]))

theorem eventually_stable (S : Set 𝒦.Deg) (h : ∀ d ∈ S, 𝒦.Liftable c d) : ∀ᶠ R : 𝒦.Model in 𝒦.large, ∀ [R.Full] (z : (T c.1).Pt), ∀ d ∈ S,
    ∀ u ∈ (T c.1).sec (𝒦.cone c d), u ∉ z.ideal → ∃ d ∈ S, ∃ j : ℕ, 0 < j ∧ j • d ∈ nonvanishingDegrees (R.inn c z) := by
  refine (eventually_points (θ := (T c.1).θ) (S := fun x => ∃ o, ∃ d ∈ S, ∃ u ∈ (T c.1).sec (𝒦.cone c d), u ∉ Cone.Pt.ideal ⟨x, o⟩)
    (Q := fun (R : 𝒦.Model) x => ∀ [R.Full] o, ∃ d ∈ S, ∃ j : ℕ, 0 < j ∧ j • d ∈ nonvanishingDegrees (R.inn c ⟨x, o⟩)) fun x ⟨_, d, hd, u, hu, n⟩ => ?_).mono
      fun R H _ z d hd u hu n => H z.up ⟨z.off, d, hd, u, hu, n⟩ z.off
  obtain ⟨j, pos, f, hf, e⟩ := h d hd u hu
  refine ⟨u, n, (eventually_has hf).mono fun R m x n _ o => ?_⟩
  obtain ⟨a, ha, rfl⟩ := R.mem_has.1 m
  exact ⟨d, hd, j, pos, a, ha, fun m => n ((Cone.Pt.isPrime ⟨x, o⟩).mem_of_pow_mem j ((lead_eq ha).trans e ▸ (mem_divisorPoint_ideal_iff_lead ha).1 m))⟩

variable (c) in
theorem eventually_near : ∀ᶠ R in 𝒦.large, ∀ (P : Ideal R.M.A) [P.IsPrime] (x : X.Point), R.t c ∈ P → (∀ s ∈ X.deg (𝒦.L c.1), s ∉ x.ideal → R.ring s ∉ P) → R.σ c ∉ P := by
  obtain ⟨r, s, hs, irr⟩ := (𝒦.generated c.1).exists_forms
  choose j f hf g hg z e using fun l => exists_split (hs l)
  filter_upwards [eventually_all.2 fun l => (eventually_has (mem_least (hf l))).and (eventually_has (mem_update (hg l) (z l)))] with R H P i x t n m
  obtain ⟨l, hl⟩ := (irr_le_radical_span fun l => ⟨_, s l, hs l⟩).1 irr x
  obtain ⟨⟨a, ha, p⟩, b, hb, q⟩ := (H l).imp R.mem_has.1 R.mem_has.1
  refine n _ (hs l) hl (i.mem_of_pow_mem ((𝒦.bump c).b + j l) (Set.mem_of_eq_of_mem ?_ (add_mem (P.mul_mem_right a m) (P.mul_mem_right b t))))
  refine val_inj (SetLike.pow_mem_graded _ (R.ring_mem (hs l))) (add_mem (mul_mem_deg_of_add_eq (R.σ_mem c) ha (by rw [add_smul, map_nsmul, map_nsmul])) (mul_mem_deg_of_add_eq (R.t_mem c) hb ?_)) (by simp [p, q, e])
  ext s; · simp
  obtain rfl | ne := eq_or_ne s c <;> simp [*]

theorem σ_mem_of (P : Ideal R.M.A) (h : ∀ s : 𝒦.Site c.1, s ≠ c.2 → (𝒦.bump c).val ∈ R.has (𝒦.step c, update (𝒦.low (𝒦.step c)) ⟨c.1, s⟩ 1)) [P.IsPrime]
    {s : 𝒦.Sites} (e : s.1 = c.1) (t : R.t s ∈ P) (n : R.σ c ∉ P) : s = c := by
  obtain ⟨_, s⟩ := s
  subst e
  refine congrArg (Sigma.mk c.1) (by_contra fun ne => ?_)
  obtain ⟨a, ha, v⟩ := R.mem_has.1 (h s ne)
  have := low_L_self_eq_zero (𝒦 := 𝒦) ⟨c.1, s⟩
  exact n ((mem_iff (R.σ_mem c) ha (by simp [v]) rfl (le_update_self_iff.2 (by simp [this])) P).2 (.inr ⟨_, t, by simp [this]⟩))

end Model
end ArthurParameters.Cut.Carrier
