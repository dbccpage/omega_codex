import Gln.GaussianModel.AllRanks.ModeratePlaces.MeanPolesToPlaces
import Gln.GaussianModel.AllRanks.ModeratePlaces.LimitSums
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes
import Gln.GaussianModel.AllRanks.Toric.Chow

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory Toric Finset
open Chow (of)

variable {L E : Type} [CField L] [AddCommGroup E] {d d' : ℕ} {Y : Numbers E d'} {H P P' R : Val E → ℝ} {b c : L}

variable (L E) in
structure Sections extends Stage L where
  Γ : (Val E → ℝ) → K
  idem (P : Val E → ℝ) : Γ P * Γ P = Γ P

def Sections.Maps (S : Sections L E) (b : L) (P R : Val E → ℝ) : Prop := ∀ g : 𝔖, g • b ⫫ S.frame → ∃ y, S.Rel (g • b) (S.Γ P) (S.Γ R * y)

def Sections.Fixed (S : Sections L E) (P : Val E → ℝ) : Prop := ∀ {g : 𝔖}, g • S.frame = S.frame → g • S.Γ P = S.Γ P

theorem Sections.Maps.of {S : Sections L E} {g : 𝔖} {y} (f : S.Fixed P) (f' : S.Fixed R) (p : g • b ⫫ S.frame) (h : S.Rel (g • b) (S.Γ P) (S.Γ R * y)) :
    S.Maps b P R := fun g' q => by
  obtain ⟨k, e, i⟩ := p.exists_glue (g := g' * g⁻¹) (h := 1) (by simpa [mul_smul])
  rw [one_smul] at i
  exact ⟨k • y, by simpa [e, mul_smul, f i, f' i] using S.smul i h⟩

variable (L d Y) in
structure Ambient where
  Base : Type
  late : Filter Base
  [neBot : late.NeBot]
  [inter : CountableInterFilter late]
  window : Base → (Val E → ℝ) → Sections L E
  rank {P H : Val E → ℝ} : IsPolytope P → IsPolytope H → 0 < Y.num (of H ^ (d + 1)) → P ≤ H →
    ∀ᶠ i in late, (window i H).Fixed P ∧ ‖(window i H).Γ P‖ = Y.num (of P ^ (d + 1)) / Y.num (of H ^ (d + 1))
  mono {P R H : Val E → ℝ} : IsPolytope P → IsPolytope R → IsPolytope H → 0 < Y.num (of H ^ (d + 1)) → P ≤ R → R ≤ H →
    ∀ᶠ i in late, (window i H).Γ R ∣ (window i H).Γ P
  span {P H : Val E → ℝ} {φ : E} : IsPolytope (P - seg φ) → IsPolytope H → 0 < Y.num (of H ^ (d + 1)) → P + seg φ ≤ H →
    ∀ᶠ i in late, ∃ x y, (window i H).Γ (P + seg φ) = (window i H).Γ P * x + (window i H).Γ (P + lin φ) * y

namespace Ambient

attribute [instance] neBot inter

variable (A : Ambient L d Y)

structure Sec (P : Val E → ℝ) (b : L) : Prop where
  polytope : IsPolytope P
  maps {R H : Val E → ℝ} : IsPolytope R → IsPolytope H → 0 < Y.num (of H ^ (d + 1)) → R ≤ H → R + P ≤ H →
    ∀ᶠ i in A.late, (A.window i H).Maps b R (R + P)

namespace Sec

variable {A}

theorem smul (s : A.Sec P b) (g : 𝔖) : A.Sec P (g • b) :=
  ⟨s.1, fun r h p l k => (s.maps r h p l k).mono fun _ m k => by simpa only [mul_smul] using m (k * g)⟩

theorem mono (s : A.Sec P b) (q : IsPolytope P') (e : P ≤ P') : A.Sec P' b := ⟨q, fun {R H} r h p l k => by
  have e : R + P ≤ R + P' := by gcongr
  filter_upwards [s.maps r h p l (e.trans k), A.mono (r.add s.1) (r.add q) h p e k] with i m ⟨x, e⟩ g a
  exact let ⟨y, m⟩ := m g a; ⟨x * y, by rwa [← mul_assoc, ← e]⟩⟩

theorem const (m : c ∈ consts L) : A.Sec 0 c := ⟨.zero, fun {R H} r h p l _ => (A.rank r h p l).mono fun i f g a => by
  obtain ⟨m, a, -, e⟩ := (A.window i H).const (CField.smul_const g m) a
  exact ⟨m, by simpa [(a.symm.of fun _ => f.1).commute.eq] using (A.window i H).right e ((A.window i H).Γ R)⟩⟩

theorem sub (s : A.Sec P b) (t : A.Sec P c) : A.Sec P (b - c) := ⟨s.1, fun {R H} r h p l k => by
  filter_upwards [s.maps r h p l k, t.maps r h p l k, A.rank r h p l, A.rank (r.add s.1) h p k] with i m n f f'
  obtain ⟨g, a⟩ := exists_apart_copy (b, c) (A.window i H).frame
  obtain ⟨a, a'⟩ := prod_apart.1 a
  obtain ⟨x, m⟩ := m g a
  obtain ⟨y, n⟩ := n g a'
  exact .of (g := g) (y := x - y) f.1 f'.1 (smul_sub g b c ▸ a.sub a') (by simpa [smul_sub, mul_sub] using Stage.sub _ m n)⟩

theorem mul (s : A.Sec P b) (t : A.Sec P' c) (e : P' ≤ (P' + P) ⊔ 0) : A.Sec (P' + P) (b * c) := ⟨t.1.add s.1, fun {R H} r h p l k => by
  have e : R + P' ≤ H := by grw [e, add_sup, add_zero]; exact sup_le k l
  rw [← add_assoc] at k ⊢
  filter_upwards [s.maps (r.add t.1) h p e k, t.maps r h p l e, A.rank r h p l, A.rank ((r.add t.1).add s.1) h p k] with i m n f f'
  obtain ⟨g, a⟩ := exists_apart_copy (b, c) (A.window i H).frame
  obtain ⟨a, a'⟩ := prod_apart.1 a
  obtain ⟨x, m⟩ := m g a
  obtain ⟨y, n⟩ := n g a'
  exact .of (g := g) (y := x * y) f.1 f'.1 (smul_mul' g b c ▸ a.mul a') (by simpa [mul_assoc] using Stage.mul _ (Stage.right _ m y) n)⟩

theorem isPow {φ : E} {n : ℕ} (s : A.Sec (lin φ) b) (p : IsPow b n c) : A.Sec (lin (n • φ)) c := by
  induction p with
  | zero => simpa using const (one_mem _)
  | @succ n c g _ _ t =>
    rw [succ_nsmul', map_add]
    refine t.mul (s.smul g) fun G => ?_
    simpa using (le_total 0 (G φ)).imp_left (mul_nonneg n.cast_nonneg)

theorem exists_sample {ι : Type} [Fintype ι] {b : ι → L} (p : IsPolytope P) (o : 0 ≤ P) (s : ∀ i, A.Sec P (b i)) :
    ∃ c, A.Sec P c ∧ ∀ i, ∃ x ∈ entire L, b i = c * x := by
  obtain ⟨c, h⟩ := exists_entire_row b
  have z : A.Sec P 0 := (const (zero_mem _)).mono p o
  exact ⟨_, sum_induction _ _ (fun _ _ s t => by simpa using s.sub (z.sub t)) z fun i _ => by simpa using (s i).mul (const (c i).mem) le_sup_right, h⟩

end Sec

theorem exists_lattices (h : IsPolytope H) (o : 0 ≤ H) (pos : 0 < Y.num (of H ^ (d + 1))) :
    ∃ (B : A.Base → CSubring L) (M : ∀ i, Filtered (B i)),
      (∀ {P b} {a : ℕ}, A.Sec P b → 0 ≤ P → P ≤ a • H → ∀ᶠ i in A.late, ∃ m : b ∈ B i, (M i).Degree a (.mk b m) ∧
        ∀ g : 𝔖, pole ((M i).act (g • .mk b m)) ≤ .ofReal (Y.num (of P * of H ^ d) / Y.num (of H ^ (d + 1)))) ∧
      ∀ {φ b} {a : ℕ}, A.Sec (lin φ) b → IsUnit b → lin φ ≤ a • H → IsPolytope (a • H - seg φ) → ∀ᶠ i in A.late, ∀ (g : 𝔖) (c : (B i).Ty), g • b = c →
        .ofReal (Y.num (of (seg φ) * of H ^ d) / Y.num (of H ^ (d + 1))) ≤ pole ((M i).act c) := by
  have vol (s : ℕ) : Y.num (of (s • H) ^ (d + 1)) = s ^ (d + 1) * Y.num (of H ^ (d + 1)) := by
    rw [Chow.of_nsmul h.toric, smul_pow, map_nsmul]; simp
  have big (t : ℕ) : 0 < Y.num (of ((t + 1) • H) ^ (d + 1)) := by rw [vol]; positivity
  have le {s t : ℕ} (l : s ≤ t) : (s + 1) • H ≤ (t + 1) • H := nsmul_le_nsmul_left o (by omega)
  have le' {P} {a s t : ℕ} (k : P ≤ a • H) (l : s + a ≤ t) : (s + 1) • H + P ≤ (t + 1) • H := by
    grw [k, ← add_nsmul]; exact nsmul_le_nsmul_left o (by omega)
  obtain ⟨W, same, good⟩ : ∃ W : A.Base → ℕ → Sections L E, (∀ᶠ i in A.late, ∀ t, A.window i ((t + 1) • H) = W i t) ∧ ∀ i t, ∀ s ≤ t,
      ((W i t).Fixed ((s + 1) • H) ∧ ‖(W i t).Γ ((s + 1) • H)‖ = Y.num (of ((s + 1) • H) ^ (d + 1)) / Y.num (of ((t + 1) • H) ^ (d + 1))) ∧
        ∀ r ≤ s, (W i t).Γ ((s + 1) • H) ∣ (W i t).Γ ((r + 1) • H) := by
    have k {p : (ℕ → Sections L E) → Prop} (e : ∀ᶠ i in A.late, p fun t => A.window i ((t + 1) • H)) :
        ∃ W : A.Base → ℕ → Sections L E, (∀ᶠ i in A.late, ∀ t, A.window i ((t + 1) • H) = W i t) ∧ ∀ i, p (W i) := by
      classical
      exact ⟨fun i t => A.window (if p fun t => A.window i ((t + 1) • H) then i else e.exists.choose) ((t + 1) • H),
        e.mono fun _ e => by simp only [e, ite_true, implies_true], fun i => by dsimp only; split; exacts [‹_›, e.exists.choose_spec]⟩
    refine k (p := fun W => ∀ t, ∀ s ≤ t, ((W t).Fixed ((s + 1) • H) ∧
      ‖(W t).Γ ((s + 1) • H)‖ = Y.num (of ((s + 1) • H) ^ (d + 1)) / Y.num (of ((t + 1) • H) ^ (d + 1))) ∧
        ∀ r ≤ s, (W t).Γ ((s + 1) • H) ∣ (W t).Γ ((r + 1) • H)) ?_
    simp only [eventually_countable_forall (ι := ℕ), eventually_imp_distrib_left, eventually_and]
    exact fun t s l => ⟨eventually_and.1 (A.rank (h.nsmul _) (h.nsmul _) (big t) (le l)),
      fun r k => A.mono (h.nsmul _) (h.nsmul _) (h.nsmul _) (big t) (le k) (le l)⟩
  let S (i t) : Level L t := ⟨(W i t).toStage, fun s => (W i t).Γ ((min s t + 1) • H), fun _ => (W i t).idem _,
    ⟨fun s => (good i t _ inf_le_right).2 _ (by omega), isUnit_iff_rank.2 (by rw [min_self, (good i t t le_rfl).1.2, div_self (big t).ne'])⟩,
    fun f s => ((good i t _ inf_le_right).1.1 f).symm.dvd⟩
  have eq (i) {t s} (l : s ≤ t) : (S i t).e s = (W i t).Γ ((s + 1) • H) := by simp only [S, min_eq_left l]
  have thin (i a) : Tendsto (fun t => ‖(S i t).e (t - a)‖) atTop (𝓝 1) := by
    convert (tendsto_shift_div a).pow (d + 1) with t
    · rw [eq i (by omega), (good i t _ (by omega)).1.2, vol, vol, mul_div_mul_right _ _ pos.ne', div_pow]
    · simp
  have lim {P} (p : IsPolytope P) (n a) : Tendsto (fun t : ℕ => ∑ s ∈ Ico n (t - a), (Y.num (of ((s + 1) • H + P) ^ (d + 1)) / Y.num (of ((t + 1) • H) ^ (d + 1)) -
      Y.num (of ((s + 1) • H) ^ (d + 1)) / Y.num (of ((t + 1) • H) ^ (d + 1)))) atTop (𝓝 (Y.num (of P * of H ^ d) / Y.num (of H ^ (d + 1)))) := by
    refine ((tendsto_sum_increment Y.num (of H) (of P) d n a).div_const _).congr fun t => ?_
    rw [div_div, ← vol, sum_div]
    simp only [Chow.of_add (h.nsmul _).toric p.toric, Chow.of_nsmul h.toric, sub_div]
  have deg {P b} {a : ℕ} (s : A.Sec P b) (l : P ≤ a • H) : ∀ᶠ i in A.late, (∀ t s, s + a ≤ t → (W i t).Maps b ((s + 1) • H) ((s + 1) • H + P)) ∧
      HasDegree (S i) a b := by
    have k {P} (s : A.Sec P b) (l : P ≤ a • H) : ∀ᶠ i in A.late, ∀ t s, s + a ≤ t → (W i t).Maps b ((s + 1) • H) ((s + 1) • H + P) := by
      simp only [eventually_countable_forall (ι := ℕ), eventually_imp_distrib_left]
      exact fun t r k => by filter_upwards [same, s.maps (h.nsmul _) (h.nsmul _) (big t) (le (by omega)) (le' l k)] with i e m using e t ▸ m
    refine (k s l).and ((k (s.mono (h.nsmul a) l) le_rfl).mono fun i m g p t => (S i t).exists_rep fun s l => ?_)
    rw [eq i l, eq i (by omega : s ≤ t), add_right_comm, add_nsmul H (s + 1)]
    exact m t s l g (p.symm.apply t).symm
  choose M bound poles using fun i => exists_filtered (S i) (thin i)
  refine ⟨_, M, fun {P b a} s p l => ?_, fun {φ b a} s u l k => ?_⟩
  · have k : ∀ᶠ i in A.late, ∀ t s, s + a ≤ t → (W i t).Γ ((s + 1) • H + P) ∣ (W i t).Γ ((s + 1) • H) ∧
        ‖(W i t).Γ ((s + 1) • H + P)‖ = Y.num (of ((s + 1) • H + P) ^ (d + 1)) / Y.num (of ((t + 1) • H) ^ (d + 1)) := by
      simp only [eventually_countable_forall (ι := ℕ), eventually_imp_distrib_left]
      intro t r k
      filter_upwards [same, A.rank ((h.nsmul _).add s.1) (h.nsmul _) (big t) (le' l k),
        A.mono (h.nsmul _) ((h.nsmul _).add s.1) (h.nsmul _) (big t) (le_add_of_nonneg_right p) (le' l k)] with i e r m using e t ▸ ⟨m, r.2⟩
    filter_upwards [k, deg s l] with i k ⟨maps, deg⟩
    have deg' (g : 𝔖) : HasDegree (S i) a (g • b) := fun k => by simpa only [mul_smul] using deg (k * g)
    refine ⟨⟨a, deg⟩, fun g => bound i (deg' g), fun g => ?_⟩
    obtain ⟨g', p, t⟩ := poles i (g • .mk b ⟨a, deg⟩)
    choose m r using deg' g g' p
    have u := (lim s.1 0 a).add (((thin i a).const_sub 1).const_mul (a : ℝ))
    simp only [sub_self, mul_zero, add_zero] at u
    refine le_of_tendsto_of_tendsto' (t a m r) ((ENNReal.tendsto_ofReal u).mono_left Nat.hyperfilter_le_atTop) fun t => ?_
    grw [(S i t).sum_excess_le (m t) a]
    gcongr with s l
    replace l : s + a ≤ t := by simp at l; omega
    obtain ⟨y, e⟩ := maps t s l (g' * g) (mul_smul g' g b ▸ (p.symm.apply t).symm)
    have n := (k t s l).1
    rw [← (k t s l).2, ← (good i t s (by omega)).1.2]
    rw [← eq i (by omega : s ≤ t)] at e n ⊢
    exact (r t).excess_le l (mul_smul g' g b ▸ e) n
  have l' : seg φ ≤ a • H := sup_le l (nsmul_nonneg o a)
  have k : ∀ᶠ i in A.late, ∀ t s, a ≤ s → s + a ≤ t → ‖(W i t).Γ ((s + 1) • H + lin φ)‖ = ‖(W i t).Γ ((s + 1) • H)‖ ∧
      ∃ x y, ‖(W i t).Γ ((s + 1) • H) * x + (W i t).Γ ((s + 1) • H + lin φ) * y‖ =
        Y.num (of ((s + 1) • H + seg φ) ^ (d + 1)) / Y.num (of ((t + 1) • H) ^ (d + 1)) := by
    simp only [eventually_countable_forall (ι := ℕ), eventually_imp_distrib_left]
    intro t r m n
    have q : IsPolytope ((r + 1) • H - seg φ) := by
      convert (h.nsmul (r + 1 - a)).add k using 1; rw [← add_sub_assoc, ← add_nsmul, Nat.sub_add_cancel (by omega)]
    filter_upwards [same, A.rank ((h.nsmul _).add s.1) (h.nsmul _) (big t) (le' l n), A.span q (h.nsmul _) (big t) (le' l' n),
      A.rank ((h.nsmul _).add (isPolytope_seg φ)) (h.nsmul _) (big t) (le' l' n)] with i e p ⟨x, y, q⟩ w
    rw [(good i t r (by omega)).1.2, ← e]
    exact ⟨p.2.trans (by rw [show of ((r + 1) • H + lin φ) = _ from Chow.of_add_unit (h.nsmul _).toric φ]), x, y, q ▸ w.2⟩
  filter_upwards [k, deg s l] with i k ⟨maps, deg⟩ g c e
  obtain ⟨g', p, t⟩ := poles i c
  rw [← e, ← mul_smul] at p t
  choose m r using deg _ p
  refine le_of_tendsto_of_tendsto' ((ENNReal.tendsto_ofReal (lim (isPolytope_seg φ) a a)).mono_left Nat.hyperfilter_le_atTop) (t a m r) fun t =>
    ENNReal.ofReal_le_ofReal ((sum_le_sum fun s l => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun s => by simp; omega) (by simp)))
  replace l : a ≤ s ∧ s + a ≤ t := by simp at l; omega
  obtain ⟨z, e⟩ := maps t s l.2 _ (p.symm.apply t).symm
  obtain ⟨n, x, y, q⟩ := k t s l.1 l.2
  rw [← q, ← (good i t s (by omega)).1.2]
  rw [← eq i (by omega : s ≤ t)] at e n ⊢
  exact (r t).le_excess l.2 (p.symm.apply t).symm (isUnit_copy_iff.2 u) e n.le x y

theorem exists_measure (h : IsPolytope H) (o : 0 ≤ H) (pos : 0 < Y.num (of H ^ (d + 1))) (dense : Fractions fun b => ∃ a : ℕ, A.Sec (a • H) b) :
    ∃ μ : Measure (Pt (Entire L)), IsProbabilityMeasure μ ∧
      (∀ {P b} {a : ℕ}, A.Sec P b → 0 ≤ P → P ≤ a • H → letI l := ENNReal.ofReal (Y.num (of P * of H ^ d) / Y.num (of H ^ (d + 1)))
        height μ b ≤ l ∧ (IsUnit b → height μ (Ring.inverse b) ≤ l)) ∧
      ∀ {φ b}, A.Sec (lin φ) b → IsUnit b → lin φ ≤ H → IsPolytope (H - seg φ) →
        .ofReal (Y.num (of (seg φ) * of H ^ d) / Y.num (of H ^ (d + 1))) ≤ height μ b := by
  obtain ⟨B, M, up, low⟩ := A.exists_lattices h o pos
  choose S hS using fun i => (M i).exists_eigen
  obtain ⟨μ, prob, k⟩ := Place.exists_measure A.late S (dense.mono fun b ⟨a, s⟩ => (up s (nsmul_nonneg o a) le_rfl).mono fun _ m => m.1)
  refine ⟨μ, prob, fun {P b a} s p l => ?_, fun {φ b} s u l p => ?_⟩
  · obtain ⟨x, y, -⟩ := k b ((up s p l).mono fun _ m => m.1) _ (div_nonneg (Y.mul_pow_nonneg p h d) pos.le)
    refine ⟨x ((up s p l).mono fun i ⟨m, _, l⟩ => ?_), fun u => y u ((up s p l).mono fun i ⟨m, _, l⟩ => ?_)⟩
    all_goals obtain ⟨g, e⟩ := (hS i (.mk b m)).2.1; simp only [(S i).hom_apply m]
    exacts [e.1.trans (l g), e.2.trans (((M i).len_le (by simpa)).trans (l g))]
  have w := up (a := 1) (s.mono h l) o (by simp)
  have n (n : ℕ) := low (a := n) (s.isPow (isPow_tensorPower default n b)) ((isPow_tensorPower default n b).isUnit u) (by rw [map_nsmul]; gcongr)
    (by rw [seg_nsmul, ← smul_sub]; exact p.nsmul n)
  refine (k b (w.mono fun _ m => m.1) _ (div_nonneg (Y.mul_pow_nonneg (seg_nonneg φ) h d) pos.le)).2.2 1 ?_
  filter_upwards [w, eventually_countable_forall.2 n] with i ⟨m, deg, _⟩ n
  simp only [(S i).hom_apply m]
  refine ⟨(hS i _).1 _ deg, (hS i _).2.2 _ fun j c p => ?_⟩
  obtain ⟨g, e⟩ := (isPow_tensorPower default j b).exists_smul (p.map (B i).incl)
  refine le_trans (le_of_eq ?_) (n j g c e)
  rw [seg_nsmul, Chow.of_nsmul (isToric_seg φ), smul_mul_assoc, map_nsmul, nsmul_eq_mul, mul_div_assoc]

end Ambient

end Grand.Place
