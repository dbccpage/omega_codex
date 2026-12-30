import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.ApproximateConstancyAlongLines
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.TwoSidedTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.HilbertPolynomialTwists

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Global
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology _root_.FormsAsCovers.Summit.Far.Line
open Grand.Limit (Divisors)
open FormsAsCovers.Near (ThickOn)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)

variable {P ι R : Type} [Divisors P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d₀ d K : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex}
  {p g o : Deg H} {m η : ℝ} {M : SecMod R X H} {E : (X.self.all.axes H).Mod R}

local notation "𝐀" => X.self.all.rich H

variable (K p m η M E) in
structure IsNearThickComplex : Prop where
  ample : IsAmple 𝐀 p
  nonneg : 0 ≤ p.1
  len_le : ∀ j ≤ d, len (M.obj (j • p)) ≤ m
  thin : ∃ A, ∀ a ∈ upTo 𝐀 K p, len (M.obj a) ≤ A ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, isoError (M.act a (a + θ • p) 1) ≤ A * θ
  thick : ThickOn (X.self.all.cox H) p E
  near : ∃ (Z : _) (u : Z ⟶ M.ground) (v : Z ⟶ coh 0 E), ∀ a ∈ upTo 𝐀 (K + d + 1) p, isoError (u.app a) + isoError (v.app a) + irreg E a ≤ η

theorem IsNearThickComplex.isEven (h : IsNearThickComplex K p m η M E) {δ} (le : (2 ^ (d + 1) * (d + 2) + 2 * Robustness.Ranks.weight d) * η ≤ δ) : IsEven K p m δ M := by
  refine ⟨h.1, h.2, h.3, fun 𝔸 _ e a mem => ?_, h.4⟩
  obtain ⟨Z, u, v, near⟩ := h.near
  replace near k (l : k < d + 2) : isoError (u.app (a + k • 𝔸.h)) ≤ η ∧ isoError (v.app (a + k • 𝔸.h)) ≤ η ∧ irreg E (a + k • 𝔸.h) ≤ η := by
    have := near (a + k • 𝔸.h) (by rw [e]; exact upTo_add h.1.nef mem (nsmul_upTo h.1.nef (le_refl k)) (by omega))
    generalize a + k • 𝔸.h = b at this
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [this, isoError_nonneg (u.app b), isoError_nonneg (v.app b), Frame.irreg_nonneg E b]
  linarith only [le, (Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := 𝔸) u (near · · |>.1)).2, (Robustness.Ranks.defect_le_add_of_isoError_le (𝔸 := 𝔸) v (near · · |>.2.1)).1, Robustness.Ranks.defect_coh_le_of_irreg_le (𝔸 := 𝔸) (near · · |>.2.2)]

theorem IsNearThickComplex.twist (h : IsNearThickComplex K p m η M E) (i : ∀ a, Dom 𝐀 g a → a + o ∈ upTo 𝐀 (K + d + 1) p) : IsNear (M.ground.twist o) ((tw _ _ o).obj E) g η 𝐀 := by
  obtain ⟨⟨Z, u, v, k⟩, ⟨j⟩⟩ := And.intro h.near (Rate.Fast.rows_tw 0 o E)
  refine ⟨_, (GrMod.twistF _ _ o).map u, (GrMod.twistF _ _ o).map v ≫ j.inv, fun a d => ?_⟩
  have : IsIso (j.inv.app a) := ((GrMod.eval _ _ a).mapIso j).isIso_inv
  change isoError (u.app _) + isoError (v.app _ ≫ j.inv.app a) + _ ≤ _
  grw [isoError_comp_le, isoError_of_isIso (j.inv.app a), Frame.irreg_tw, add_zero, k _ (i a d)]

variable (d) in
theorem exists_twists (o n : ℕ) : ∃ w : Fin (d + 1) → ℝ, ∀ {P R : Type} [Divisors P] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d} {H p} (t : Test H) (E : (X.self.all.axes H).Mod R),
    p ∈ (X.self.all.rich H).nef → t ((tw _ _ (-(o • p))).obj E).obj.chi = ∑ j, w j * t ((tw _ _ ((n + j.1) • p)).obj E).obj.chi := by
  obtain ⟨w, eq⟩ := Subquotient₃.exists_weights d (o + n)
  refine ⟨(w ·), fun {_ _ _ _ _ _ X H p} t E nef => ?_⟩
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]
  refine congrArg t (funext fun a => ?_)
  rw [Frame.chi_shift, eq (Robustness.Exact.diff_chi nef E), sum_range, Finset.sum_apply]
  exact sum_congr rfl fun j _ => congrArg (w j * ·) ((congrArg _ (by module)).trans (Frame.chi_shift ..).symm)

theorem abs_weights_le {J : Type} [Fintype J] {w u v : J → ℝ} {a : ℝ} (h : ∀ j, |u j - v j| ≤ a) : |∑ j, w j * u j - ∑ j, w j * v j| ≤ (∑ j, |w j|) * a := by
  grw [← sum_sub_distrib, abs_sum_le_sum_abs, sum_mul]; exact sum_le_sum fun j _ => by grw [← mul_sub, abs_mul, h j]

variable (z : Sizes d₀ d (Fintype.card ι))

def IsSum {P₀ : Type} [Divisors P₀] [Nonempty P₀] {X₀ : Summit.Model P₀ d₀} {f : Product ι X₀ X} {H₀} (L : Levels f.lines H₀ H) (M : SecMod R X H) (p : Deg H) (t : Test H) (N n n' : ℕ)
    (C ε m v a : ℝ) : Prop :=
  ∃ (U : Fin (d + 1) → Ultrafilter (X.self.flat.Fn → X.self.Fn)) (S : ∀ j, Power R (U j)) (Q : ∀ j, (ι → Bool) → (X.self.all.axes H).Mod (S j).S) (w : _ → _ → ℝ), ∃ m' ∈ Set.Icc 0 (C * m),
    (∀ j s, L.IsRounded z n (((M.twist ((N + 1 + j.1) • p + N • (4 ^ n' : ℝ) • L.fits.ends)).freeAt n n' L z s).map (S j).J) (2 * m') (ε * m') (Q j s) ∧ |w j s| ≤ C) ∧
      |v - ∑ j, ∑ s, w j s * ((4 ^ n) ^ Fintype.card ι * t (Q j s).obj.chi)| ≤ a

def IsCapped {P₀ : Type} [Divisors P₀] [Nonempty P₀] {X₀ : Summit.Model P₀ d₀} {f : Product ι X₀ X} {H₀} (L : Levels f.lines H₀ H) (p : Deg H) (t : Test H) (n n' : ℕ) (B : ℝ) : Prop :=
  ∀ ⦃S : Type⦄ [Ring S] [Algebra ℚ S] [BigLength S] (F : (X.self.all.axes H).Mod S),
    (∀ i ≤ n' + n, L.Has F → |t F.obj.chi| ≤ L.norm B i * size (L.pol i) F) ∧ (ThickOn (X.self.all.cox H) p F → |t F.obj.chi| ≤ L.norm B n' * size p F)

def HasSums (c o N : ℕ) (C ε δ : ℝ) (K : ℕ) : Prop := ∀ {P₀ P R : Type} [Divisors P₀] [Divisors P] [Nonempty P₀] [Ring R] [Algebra ℚ R] [BigLength R]
  {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {f : Product ι X₀ X} {H₀ H} {L : Levels f.lines H₀ H} {M : SecMod R X H} {E p t m B n n'} {x : ℝ},
  L.IsOld → L.Late z n → 1 / 2 ^ n ≤ δ → n + d < n' → IsNearThickComplex K p m (δ * m) M E → Dom (X.self.all.rich H) ((c : ℝ) • p) (L.wide n') → (L.pol n').1 ≤ x • p.1 →
  (∀ y ∈ L.kill, Dom (X.self.all.rich H) ((K : ℝ)⁻¹ • p) y.g ∧ ∀ a b, M.ground.act a b y.x = 0) → 0 < B → IsCapped L p t n n' B →
    IsSum z L M p t N n n' C ε m ((4 ^ n') ^ Fintype.card ι * t ((tw _ _ (-(o • p))).obj E).obj.chi) (C * B * ε * m)

set_option maxHeartbeats 1600000 in
theorem exists_hasSums [Nonempty ι] {c : ℕ} (c1 : 1 ≤ c) (o least) : ∃ N ≥ least, ∃ C > 0, ∀ᶠ K in atTop, ∀ ε > 0, ∃ δ > 0, HasSums z c o N C ε δ K := by
  obtain ⟨⟨N, enough, C, C0, centres⟩, N', same⟩ := And.intro (exists_centres_ge z c1 least) (exists_same_value d).exists
  obtain ⟨⟨w, weights⟩, ⟨w', others⟩, A, A0, drift⟩ := And.intro (exists_twists d o (N + 1)) (And.intro (exists_twists d o N') (exists_drift ι d (N + 1)))
  obtain ⟨A', A0', blind⟩ := blind_exists_norm_mul_size_le ι d
  have c0 := cost_twist_constant_pos d c
  obtain ⟨D, l₁, l₂, l₃⟩ := ((eventually_ge_atTop C).and ((eventually_ge_atTop ((∑ j, |w j|) * (32 * (z.M : ℕ)) ^ Fintype.card ι)).and
    (eventually_ge_atTop ((∑ j, |w' j|) * (6 * N') + (∑ j, |w j|) * (2 + 2 ^ Fintype.card ι * C))))).exists
  refine ⟨N, enough, D, by linarith, ((centres (2 * N' + d) 0).and (eventually_ge_atTop (2 * N'))).mono fun K ⟨centres, far⟩ ε ε0 => ?_⟩
  obtain ⟨γ, γ0, centres⟩ := centres ε ε0 ε ε0
  obtain ⟨δ, δ0 : 0 < δ, one, two, three, ⟨four, six⟩, five⟩ := (eventually_mem_nhdsWithin.and <| (eventually_mul_le 1 γ0).and <|
    (eventually_mul_le (2 ^ (d + 1) * (d + 2) + 2 * Robustness.Ranks.weight d) γ0).and <| (eventually_mul_le 1 ε0).and <| 
    ((eventually_mul_le A one_pos).and (eventually_mul_le A' one_pos)).and (eventually_mul_le (cost d c * C) ε0)).exists
  rw [one_mul] at one three
  refine ⟨δ, δ0, ?_⟩
  intro P₀ P R _ _ _ _ _ _ X₀ X f H₀ H L M E p t m B n n' x old late fine apart mature dom le kill B0 capped
  have m0 := (len_nonneg _).trans (mature.len_le _ le_rfl); have nef := mature.ample.nef; have a0 : 0 < L.norm B n' := div_pos B0 (by simp)
  obtain ⟨E', rounding, each⟩ := centres old late (fine.trans one) apart (mature.isEven (by grw [← mul_assoc, two])) dom le kill
  simp only [pow_zero, one_pow, mul_one, Nat.add_zero] at each
  choose U S F Q joins mimics using fun j : Fin (d + 1) => each j j.is_le
  refine ⟨U, S, Q, fun j s => w j * (∏ i, bif s i then -1 else 1) * (32 * (z.M : ℕ)) ^ Fintype.card ι, C * m, ⟨by positivity, by gcongr⟩, fun j s => ⟨(joins j).rounded s, ?_⟩, ?_⟩
  · rw [abs_mul, abs_mul, abs_prod, prod_eq_one fun i _ => by cases s i <;> simp, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ ^ Fintype.card ι), mul_one]
    grw [single_le_sum (f := (|w ·|)) (fun _ _ => abs_nonneg _) (mem_univ j), l₂]
  have scale {x y r : ℝ} (l : |x - y| ≤ L.norm B n' * r) : |(4 ^ n') ^ Fintype.card ι * x - (4 ^ n') ^ Fintype.card ι * y| ≤ B * r := by
    grw [← mul_sub, abs_mul, l, abs_of_pos (by simp), ← mul_assoc, Levels.norm, mul_div_cancel₀ _ (by simp)]
  have first : |t ((tw _ _ (-(o • p))).obj E).obj.chi - t ((tw _ _ (-(o • p))).obj E').obj.chi| ≤ L.norm B n' * ((∑ j, |w' j|) * (6 * N') * (ε * m)) := by
    rw [others t E nef, others t E' nef]
    have iff {E : (X.self.all.axes H).Mod R} := thickOn_iff_loss (E := E) mature.ample mature.nonneg
    have mem (j : Fin (d + 1)) a (u : Dom (X.self.all.rich H) ((N' : ℝ) • p) a) : a + (N' + j.1) • p ∈ upTo (X.self.all.rich H) (2 * N' + d) p :=
      upTo_mono nef (by omega : 2 * N' + j.1 ≤ _) ⟨by convert add_mem u.1 (nsmul_mem nef j.1) using 1; module, by convert u.2 using 1; module⟩
    refine (abs_weights_le fun j => same (Frame.moves X.self H) (t := t) mature.ample a0.le (fun F k => (capped F).2 (iff.1.2 k)) (iff.2.2 (rounding.thick_tw mature.ample _))
      (iff.1.1 (mature.thick.twist (X.self.all.rich H).toAmple _)) (rounding.twist (mem j)) (mature.twist fun a u => upTo_mono nef (by omega) (mem j a u))).trans ?_
    grw [three]; exact le_of_eq (by ring)
  have rate {A} (A0 : 0 ≤ A) (l : A * δ ≤ 1) : A / 4 ^ n ≤ 1 / 2 ^ n :=
    le_of_eq_of_le (b := A * (1 / 2 ^ n) / 2 ^ n) (by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring) (by gcongr; grw [fine, l])
  have second (j : Fin (d + 1)) : |(4 ^ n') ^ Fintype.card ι * t ((tw _ _ ((N + 1 + j.1) • p)).obj E').obj.chi -
      2 ^ Fintype.card ι * ∑ s : ι → Bool, (∏ i, bif s i then -1 else 1) * ((z.period n : ℕ) ^ Fintype.card ι * t (Q j s).obj.chi)| ≤
        B * (2 * (ε * m)) + 2 ^ Fintype.card ι * (B * (ε * (C * m))) := by
    have steady {c : ι × Bool → ℝ} (l : ∀ e, |c e| ≤ (N + 1 : ℕ) * 4 ^ n') {E : (X.self.all.axes H).Mod (S j).S} (has : L.Has E) :=
      (drift B0.le (fun E => (capped E).1 _ le_rfl) l has).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate A0 four) a0.le) (size_nonneg ..))
    refine (abs_sub_le _ ((4 ^ n') ^ Fintype.card ι * t (F j).obj.chi) _).trans (add_le_add (scale ?_) ?_)
    · have back := steady (c := fun _ => N * 4 ^ n') (by simp) ((joins j).has.tw (-(N • (4 ^ n' : ℝ) • L.fits.ends)))
      rw [show ((tw _ _ (L.fits.offset _)).obj _).obj.chi = (F j).obj.chi from funext fun a => by
        rw [Frame.chi_shift, Frame.chi_shift, Lines.Fits.offset, Lines.Fits.ends, ← smul_sum]; exact congrArg _ (by module)] at back
      have below : Dom (X.self.all.rich H) ((c : ℝ) • p) (L.pol n') := dom.trans (.of_nef (L.ample_pol n').nef (Set.mem_of_eq_of_mem (add_sub_cancel_left ..) (L.nef_up n')))
      grw [abs_sub_comm, (abs_sub_le ..).trans (add_le_add back ((mimics j).same a0.le fun F => (capped F).2)), size_le nef below, (mimics j).small, fine]
      linear_combination L.norm B n' * m * five
    have near := (joins j).near (t := (t ·.obj.chi)) (B := B) ⟨B0, fun _ _ _ e _ _ _ => Scales.test_ext t e, fun i E e => (capped E).1 i (by omega),
      fun c l _ => steady fun e => (l e).trans ((half_le_self (by simp)).trans (by simp)), fun E has dead => ((capped E).1 _ le_rfl has).trans
        ((blind n B0.le dead).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rate A0' six) a0.le) (size_nonneg ..)))⟩
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left near (by simp))
    nth_rw 2 [← abs_of_pos (by simp : (0 : ℝ) < 2 ^ Fintype.card ι)]
    rw [← abs_mul, mul_sub, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
  have total := abs_weights_le (w := w) second
  simp only [mul_left_comm (w _) ((4 ^ n') ^ _)] at total
  rw [← mul_sum, ← weights t E' nef] at total
  refine le_trans (le_of_eq (congrArg abs (congrArg _ ?_))) (((abs_sub_le ..).trans (add_le_add (scale first) total)).trans (by linear_combination B * ε * m * l₃))
  simp only [mul_sum, Sizes.period, show (32 : ℝ) = 2 * 16 by norm_num]; push_cast
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [mul_pow]; ring

end FormsAsCovers.Summit.Far.Global
