import Gln.GaussianModel.Arakelov.Digits.LongChainBundle

noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
open GaussianVarieties.Jets (Idx)
variable {k : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] (S : Setup d X)

variable {S} in
theorem window {P : S.Window → Prop} (h : ∀ᶠ w in S.joint, P w.1) : ∀ᶠ p : Finset X.G × ℕ in atTop ×ˢ atTop, ∀ l ν is, P ⟨p.1, p.2, l, ν, is⟩ :=
  (eventually_comap.1 ((comap_prod (fun w : S.Window => (w.T, w.c)) atTop atTop).le (of_joint h))).mono fun _ h _ _ _ => h _ rfl

theorem exists_count (T c) : ∃ l ν, IsCount S.x T c l ν :=
  ⟨(hyperfilter ℕ).map fun n => ⟨n.factorial, n.factorial_pos⟩, 0, fun q => mem_map.2 (Nat.hyperfilter_le_atTop ((eventually_ge_atTop q.1).mono fun _ => Nat.dvd_factorial q.pos)),
    by simp, by simp, by simp, fun _ => ⟨0, by simp⟩⟩

theorem line (g) : ∀ᶠ w in S.joint, w.count.line g = w.ν 0 (.line g) :=
  ((Split.one (S := S) (V := fun _ => Unit) (a := g)).count (r := 0) ⟨1, by simp⟩ ⟨1, by simp⟩).mono fun _ h =>
    .symm (h.2.trans (congrArg _ (funext fun _ => congrArg (Obj.mk · _) (by ext; simp))))

set_option maxHeartbeats 600000 in
theorem kernel : ∃ K : Kernel S.x, Fixes S.x S.F K.coef K.legs K.arrow ∧ Fixes S.x S.F K.coef K.legs fun b => (K.arrow b).pull (flip X X) := by
  obtain ⟨t, κ, sum⟩ := S.exists_combination
  obtain ⟨c, ample⟩ := S.exists_ample t
  obtain ⟨l, H⟩ := ample.eventually_bundle.exists
  choose r f spans split using fun T : Fin (l + 2) → Fin (t + 1) => have ⟨_, a, b⟩ := H (T ·) (T · |>.is_le); exists_spans a b
  let b := -((l + 1) • S.leg c)
  let A (T) : Arrow (X.prod X) := ⟨(-(r T • S.x.deg), b - r T • S.x.deg), (0, b), f T⟩
  obtain ⟨w, fits⟩ := (eventually_all.2 fun T => (split T).isSplit (a := (A T).b - (A T).a)
    ((spans T).1.cast fun n => congrArg₂ (fun a b : X.G => ((n : ℕ) • a, (n : ℕ) • b)) (by simp : r T • S.x.deg = 0 - -(r T • S.x.deg)) (sub_sub_cancel b (r T • S.x.deg)).symm) S.box_irr).exists
  obtain ⟨C, size⟩ := S.size_legs (S.leg c) (l + 1)
  have size' (n : ℕ+) := (Fintype.card_prod S.square.ι _).trans_le ((Nat.mul_le_mul_left _ (size n)).trans_eq (mul_assoc ..).symm)
  have key (B : (Fin (l + 2) → Fin (t + 1)) → Arrow (X.prod X)) (a a' : X.G) (eq : a + a' = b) (φ : Equiv.Perm (Fin (l + 2))) (h : ∀ T g, ∀ᶠ m : ℕ in atTop, ∀ᶠ w in S.joint,
      ((B T).push S.F (g + m • S.x.deg)).Fits S.x w.T w.c ((l + 1) * d + d) ∧ w.ν ((l + 1) * d + d) ((B T).push S.F (g + m • S.x.deg)) =
        w.val ((l + 1) * d + d) fun n => ⟨S.towers (g + a + m • S.x.deg) c (fun j => (T (φ j) : Fin (t + 1))) n, (n : ℕ) • a'⟩) :
      Fixes S.x S.F (fun T => ∏ j, κ (T j)) (fun _ => (l + 1) * d) B := fun g => by
    filter_upwards [eventually_all.2 (h · g), sum c ample (l + 1) (g + a)] with m x y
    obtain ⟨p, h⟩ := (window (S := S) (P := fun w => (∀ T, ((B T).push S.F (g + m • S.x.deg)).Fits S.x w.T w.c ((l + 1) * d + d)) ∧
        ∑ T, (∏ j, κ (T j)) * w.ν ((l + 1) * d + d) ((B T).push S.F (g + m • S.x.deg)) = w.ν 0 (.line (g + m • S.x.deg))) (by
      filter_upwards [eventually_all.2 x, tendsto_joint.eventually (y a'), S.line (g + m • S.x.deg)] with w x y z
      refine ⟨(x · |>.1), (Fintype.sum_equiv (φ.symm.arrowCongr (.refl _)) _ _ fun T => congrArg₂ _ (Equiv.prod_comp φ (κ <| T ·)).symm (x T).2).trans (y.trans (z ▸ congrArg _ ?_))⟩
      rw [eq_sub_of_add_eq eq]; module)).exists
    obtain ⟨_, _, is⟩ := S.exists_count p.1 p.2
    exact ⟨p.1, p.2, (h _ _ is).1, fun l ν is => (h l ν is).2⟩
  refine ⟨⟨.of (Fin (l + 2) → Fin (t + 1)), fun T => ∏ j, κ (T j), fun _ => (l + 1) * d, A, w, fun T => ⟨⟨(-r T, -((l + 1) * (c + c)) - r T), ?_⟩, ⟨(0, -((l + 1) * (c + c))), ?_⟩,
    fits T, _, fun n => (add_le_add (size' n) (size n)).trans_eq (add_mul ..).symm⟩⟩,
    key _ 0 b (zero_add b) 1 fun T => (spans T).count (fun _ => .refl _) ample (T · |>.is_le) ⟨_, size'⟩ (Prod.ext (zero_sub _).symm rfl) rfl,
    key _ b 0 (add_zero b) Fin.revPerm fun T => (spans T).flip.count (f := fun n => (f T n).map turn) (fun _ => Fin.revPerm.arrowCongr (.refl _)) ample (fun _ => Fin.is_le _) ⟨_, size'⟩
      (Prod.ext (zero_add _) ((add_zero _).trans (zero_sub _).symm)) (Prod.ext (zero_add _) (add_zero _))⟩ <;> exact Prod.ext (by dsimp only [A]; module) (by dsimp only [A, b]; module)

variable {S} in
theorem isTaylor {W : ℕ+ → Type} [∀ n, Fintype (W n)] [CardHasFewDigits (fun n : ℕ+ => n) W] {t g a} {f : ∀ n : ℕ+, Matrix (S.F.V ((n : ℕ) • g)) (W n) X.A} (big : S.Big t g)
    (maps : Maps X (fun n => n) (fun n : ℕ+ => (n : ℕ) • a) f) (split : Splits (fun n => n) S.𝒜.1 f) (ker : ∀ n, S.𝒜.ker (f n) = S.row (t * n) _) :
    ∀ᶠ c in atTop, IsTaylor S.x S.F c t g a f := by
  have iff {n b} {v : _ → X.A} (m : ∀ p, v p ∈ X.deg b) : v ᵥ* f n = 0 ↔ ∀ α, S.jet α (S.F.gather v) ∈ high (t * n) := by
    rw [← ker_iff (𝒜 := S.𝒜.1) (maps.2 n) m, ker]; simp only [mem_row, expand_gather]
  filter_upwards [split.inverses maps S.irr, S.eventually_big t 0] with c inv large
  refine ⟨fun n v m => funext fun w => X.O.mem_of_proj_mem (S := ⊥) fun b => ?_, fun j => ?_⟩
  · have part (p) : (X.prod X).O.proj ((n : ℕ) • g, b - (n : ℕ) • a) (left (S.F.vec _ p) * right (v p)) = left (S.F.vec _ p) * right (X.O.proj (b - (n : ℕ) • a) (v p)) :=
      X.O.proj_comm (X.prod X).O (LinearMap.mulLeft k (left (S.F.vec _ p)) ∘ₗ right.toLinearMap) (Prod.mk_right_injective ((n : ℕ) • g))
        (fun _ _ m => mul_deg (left_deg (S.F.vec_mem _ p)) (right_deg m)) _ _
    have := (X.prod X).O.proj_mem_of_mem (S := diagonal X ^ (t * n)) m ((n : ℕ) • g, b - (n : ℕ) • a)
    rw [S.F.gather_eq, map_sum, sum_congr rfl fun p _ => part p] at this
    exact (map_sum ..).trans ((sum_congr rfl fun p _ => X.O.proj_smul_right (maps.2 n p w) b (v p)).trans
      (congrFun ((iff fun p => X.O.proj_mem _ (v p)).2 (S.jet_high · this)) w))
  obtain ⟨H, m, eq⟩ := inv.2 j
  have P := (((Maps.scalar (.power (S.x.val j) (.times c)) fun n : ℕ+ => X.pow_mem (S.x.mem j) (c * n)).cast (e := fun n : ℕ+ => (n : ℕ) • (0 + c • S.x.deg))).sub (maps.mul m)).2
  exact ⟨H, ⟨m.1, m.2⟩, fun n p => (Big.mem_iff (big.smul n) (large.smul n) (S.F.gather_deg (P n p))).2 ((iff (P n p)).1
    (congrFun ((Matrix.sub_mul (S.x.val j ^ (c * n) • 1) (f n * H n) (f n)).trans (sub_eq_zero.2 (by simp [eq]))) p))⟩

theorem jets : ∃ D, ∀ (g b g' b' : X.G) (t₀ : ℕ), ∀ᶠ m : ℕ in atTop,
    ∃ (T : Finset X.G) (c e : ℕ) (W : ℕ → ℕ+ → Idx) (f : ∀ t (n : ℕ+), Matrix (S.F.V ((n : ℕ) • (g + m • S.x.deg + t • g'))) (W t n) X.A),
      letI J (t : ℕ) : Arrow X := ⟨b + t • b', b + t • b' + e • S.x.deg, f t⟩
      (∀ t ∈ Icc 1 t₀, IsTaylor S.x S.F c t _ (e • S.x.deg) (f t) ∧ (J t).Fits S.x T c d) ∧ ∀ l ν, IsCount S.x T c l ν → ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
        d.factorial * p.eval 0 = ν 0 (.line (g + m • S.x.deg + b)) ∧ ∀ t ∈ Icc 1 t₀, ν d (J t) = t ^ d * p.eval ↑t := by
  refine S.exists_slopes.imp fun D slopes g b g' b' N => ?_
  filter_upwards [slopes g' b' N g, (Icc 1 N).eventually_all.2 fun t _ => S.eventually_big t (g + t • g')] with m lead big
  simp only [add_right_comm g _ (m • S.x.deg)] at big
  generalize g + m • S.x.deg = g at *
  obtain ⟨low, le⟩ : ∃ low, ∀ t ≤ N, e.degree low ≤ e.degree (b + t • b') :=
    e.degree.surjective.exists.1 (((Set.finite_Iic N).image fun t => e.degree (b + t • b')).bddBelow.imp fun _ h t l => h ⟨t, l, rfl⟩)
  obtain ⟨r, H⟩ := ((Icc 1 N).eventually_all.2 fun t z => (Big.bundle (big t z)).eventually_ker (.const 0)).exists
  choose! f maps splits ker using H
  have split (t z) : S.Split (fun n => n) (b + t • b') (b + t • b' + r • S.x.deg) (f t) := ⟨(maps t z).cast, splits t z⟩
  have this t (z : t ∈ Icc 1 N) := (split t z).count (S.size_leg _) (have ⟨C, l⟩ := S.size_leg (g + t • g');
    ⟨card S.𝒜.ι * C, fun n => (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul_left _ (l n)).trans_eq (mul_assoc ..).symm)⟩)
  have thick (t) (z : t ∈ Icc 1 N) : ∀ᶠ ν in S.counts low, ν.val d (fun n => ⟨S.𝒜.range (f t n), (n : ℕ) • (b + t • b' + r • S.x.deg)⟩) = ν.thick t (g + t • g') (b + t • b') := by
    have eq (n α v) : S.𝒜.lin α ((f t n).submatrix (Prod.snd (α := Unit)) id) v = S.𝒜.lin α (f t n) (v ⟨(), ·⟩) := by ext; simp [vecMul, dotProduct, Fintype.sum_prod_type]
    have le := le t (mem_Icc.1 z).2
    refine (count_short (S := S) (n := fun n => n) (f := fun n => (f t n).submatrix (Prod.snd (α := Unit)) id) (L := (S.𝒜.range <| f t ·)) (K := fun n : ℕ+ => S.near (t * n) _ ⊤)
      (K' := fun n : ℕ+ => S.near (t * n) _ ⊥) ⟨by simp, fun n α v _ => ⟨_, (eq n α v).symm⟩, fun α => ?_⟩ ((maps t z).submatrix (fun _ => Prod.snd) fun _ => id).cast
      (bundle_near (.times t) (.smul .refl _) (big t z).smul .top) ((splits t z).range (maps t z)) (.of_le le)
      (.of_le (c := b + t • b' + r • S.x.deg) (map_add e.degree .. ▸ le_add_of_le_of_nonneg le (S.nonneg r))) fun n α v => ?_).mono fun ν h => ?_
    · obtain ⟨s, tidy, e⟩ := splits t z α
      exact ⟨fun n => .funLeft _ _ Prod.snd ∘ₗ s n, (Tidy.index fun _ => Prod.snd).comp tidy, fun n _ ⟨v, k⟩ => ⟨fun _ => trivial, sub_eq_zero.2 ((eq ..).trans (k ▸ e n v))⟩⟩
    · rw [mem_near_bot, Unique.forall_iff, ← ker t z, eq]; exact (and_iff_right fun _ => trivial).symm
    · have path : Path ν.l (fun n => n) id := .of_forall fun _ => rfl
      have := path.small (S := S) (.smul .refl (g + t • g'))
      exact eq_sub_of_add_eq' (h d id path).symm
  obtain ⟨p, h, taylor⟩ := ((window (S := S) (P := fun w => (∀ t ∈ Icc 1 N, Arrow.Fits ⟨b + t • b', b + t • b' + r • S.x.deg, f t⟩ S.x w.T w.c d) ∧
      Lead d D N (w.ν 0 (.line (b + g)) / d.factorial) fun t => w.ν d ⟨b + t • b', b + t • b' + r • S.x.deg, f t⟩) (by
    filter_upwards [(Finset.eventually_all _).2 this, tendsto_joint.eventually (((Finset.eventually_all _).2 thick).and (lead low b le)), S.line (b + g)] with w x ⟨y, P, p, q, e⟩ z
    exact ⟨fun t k => (x t k).1, P, p, z ▸ q, fun t k => (x t k).2.trans ((y t k).trans (e t k))⟩)).and
    (((Icc 1 N).eventually_all.2 fun t z => isTaylor (a := r • S.x.deg) (big t z) (maps t z).cast (splits t z) (ker t z)).prod_inr _)).exists
  obtain ⟨_, _, is⟩ := S.exists_count p.1 p.2
  exact ⟨p.1, p.2, r, fun _ _ => .of _, f, fun t z => ⟨taylor t z, (h _ _ is).1 t z⟩,
    fun l ν is => (h l ν is).2.imp fun P h => ⟨h.1, by rw [h.2.1, add_comm, mul_div_cancel₀ _ (by positivity)], h.2.2⟩⟩

end Arakelov.Digit.Setup
