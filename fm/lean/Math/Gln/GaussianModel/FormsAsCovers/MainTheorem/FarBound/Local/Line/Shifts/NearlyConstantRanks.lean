import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.MixedModules

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound Transport Finset GenericFibreTheory.Rational
open Grand.Limit (Divisors)

theorem sub_le_of_concave {f : ℕ → ℝ} {η m : ℝ} {q : ℕ} (pos : 0 < q) (η0 : 0 ≤ η) (h : ∀ k < q, f k + f (k + 2) ≤ 2 * f (k + 1) + η) (ends : f 0 ≤ f q + m) :
    f 0 ≤ f 1 + (m / q + q * η) := by
  have key k (l : k ≤ q) : f (k + 1) - f k ≤ f 1 - f 0 + k * η ∧ f k ≤ f 0 + k * (f 1 - f 0) + k ^ 2 * η := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; constructor <;> linarith [ih (by omega), h k l, mul_nonneg k.cast_nonneg η0]
  have p : (0 : ℝ) < q := Nat.cast_pos.2 pos
  exact le_of_mul_le_mul_left (by linarith [(key q le_rfl).2, mul_div_cancel₀ m p.ne']) p

section
variable {P ι R : Type} [Divisors P] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  (W : WideMod Y H R) {Z : Shifts Y.C (ι → ℚ)} {U V g a b c a' b' : Deg H} {u : AddChar ℚ (Subring.center Y.Fn)} {t : ℚ} {η m : ℝ} {Δ : Set (Deg H)}

def onward (g a : Deg H) : ℝ := rank (by' W a (a + g) 1)

def IsLevel (g a : Deg H) (η : ℝ) : Prop := onward W g a + onward W g (a - 2 • g) ≤ 2 * onward W (5 • g) (a - 3 • g) + η

theorem rank_by_le (x : a'.1 ≤ a) (y : a.1 ≤ b) (z : b.1 ≤ b') : rank (by' W a' b' 1) ≤ rank (by' W a b 1) := by
  have := rank_comp_comp_le (by' W a' a 1) (by' W a b 1) (by' W b b' 1)
  have one {a b : Deg H} (l : a.1 ≤ b) : 1 ∈ Y.wideSec ↑(b - a) := Y.wide.one (sub_nonneg.2 l)
  rwa [by_by W (one y) (one z), one_mul, by_by W (one x) (one (y.trans z)), one_mul] at this

variable {W}

theorem by_onward {x} (pos : 0 ≤ g.1) (m : x ∈ Y.wideSec ↑(b - a)) : by' W a b x ≫ by' W b (b + g) 1 = by' W a (a + g) 1 ≫ by' W _ _ x := by
  have one (a : Deg H) : 1 ∈ Y.wideSec ↑(a + g - a) := Y.wide.one (by rwa [add_sub_cancel_left])
  rw [by_by W m (one _), by_by W (one _) (by rwa [add_sub_add_right_eq_sub]), one_mul, mul_one]

theorem IsCoord.onward_le (coord : IsCoord Z U V u) (pos : 0 ≤ g.1) (t : ℚ) (e : b - a = (t : ℝ) • U - (t : ℝ) • V) : onward W g a ≤ onward W g b := by
  have unit (q : ℚ) {g : Deg H} : g = (q : ℝ) • U - (q : ℝ) • V → scalar Z u q ∈ Y.wideSec g := fun e => coord (fun _ => .inr ⟨q, by simp, rfl⟩) e
  have := rank_comp_comp_le (by' W a b (scalar Z u t)) (by' W b (b + g) 1) (by' W _ (a + g) (scalar Z u (-t)))
  rwa [reassoc_of% by_onward pos (unit t e), by_by W (unit t (by rwa [add_sub_add_right_eq_sub])) (unit (-t) (by rw [add_sub_add_right_eq_sub, ← neg_sub, e]; module)),
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, by_one, Category.comp_id] at this

theorem Straight.concave (h : Straight W U η Δ (scalar Z u)) (coord : IsCoord Z U V u) (pos : 0 ≤ g.1) (p : 0 < t) (e : b - a = (t : ℝ) • U) (e' : c - b = (t : ℝ) • U)
    (mem : a + g ∈ Δ ∧ b + g ∈ Δ ∧ b ∈ Δ ∧ c ∈ Δ) : onward W g a + onward W g c ≤ 2 * onward W g b + 2 * η := by
  have one {g} (e : g = (t : ℝ) • U) : 1 ∈ Y.wideSec g.1 := (scalar Z u).map_zero_eq_one ▸ coord.mem 0 t ⟨le_rfl, p.le⟩ e
  have top {g} (e : g = (t : ℝ) • U) := coord.mem t t ⟨p.le, le_rfl⟩ e
  have ker := h.ker (kernel.ι (biprod.lift (by' W (a + g) (b + g) (scalar Z u t)) (-by' W _ (b + g) 1))) p mem.1 mem.2.1 (by rwa [add_sub_add_right_eq_sub])
    (by simpa [-kernel.condition] using kernel.condition (biprod.lift (by' W (a + g) (b + g) (scalar Z u t)) (-by' W _ (b + g) 1)) =≫ biprod.snd)
    (by simpa [-kernel.condition] using kernel.condition (biprod.lift (by' W (a + g) (b + g) (scalar Z u t)) (-by' W _ (b + g) 1)) =≫ biprod.fst)
  have coker := h.coker (cokernel.π (biprod.desc (by' W b c 1) (by' W b c (scalar Z u t)))) p mem.2.2.1 mem.2.2.2 e'
  have key {A B C A' B' C' : Spaces R} {x y : A ⟶ B} {x₁ y₁ : B ⟶ C} {x' y' : A' ⟶ B'} {x₂ y₂ : B' ⟶ C'} {α β γ} (a : x ≫ β = α ≫ x') (b : y ≫ β = α ≫ y') (c : x₁ ≫ γ = β ≫ x₂)
      (d : y₁ ≫ γ = β ≫ y₂) (e : y ≫ x₁ = x ≫ y₁) (ker : rank (kernel.ι (biprod.lift y' (-x'))) ≤ η)
      (coker : letI q := cokernel.π (biprod.desc x₁ y₁); rank q ≤ rank (x₁ ≫ q) + rank (y₁ ≫ q) + η) : rank α + rank γ ≤ 2 * rank β + 2 * η := by
    have law := rank_frobenius (biprod.lift y (-x)) (biprod.map β β) (biprod.desc x₂ y₂)
    rw [show biprod.map β β ≫ biprod.desc x₂ y₂ = biprod.desc x₁ y₁ ≫ γ from biprod.hom_ext' _ _ (by simp [c]) (by simp [d]), biprod.lift_desc_assoc, e, Preadditive.neg_comp,
      add_neg_cancel, zero_comp, show biprod.lift y (-x) ≫ biprod.map β β = α ≫ biprod.lift y' (-x') from biprod.hom_ext _ _ (by simp [b]) (by simp [a]), rank_biprod_map] at law
    have u := biprod.inl ≫= cokernel.condition (biprod.desc x₁ y₁); have v := biprod.inr ≫= cokernel.condition (biprod.desc x₁ y₁)
    simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, comp_zero] at u v
    rw [u, v, rank_of_epi, len_cokernel] at coker; rw [rank_of_mono, len_kernel] at ker; rw [RamanujanBound.rank_zero] at law coker
    linarith only [law, ker, coker, rank_sylvester α (biprod.lift y' (-x')), rank_sylvester (biprod.desc x₁ y₁) γ]
  exact key (by_onward pos (one e)) (by_onward pos (top e)) (by_onward pos (one e')) (by_onward pos (top e'))
    (by rw [by_by W (top e) (one e'), by_by W (one e) (top e'), one_mul, mul_one]) ker coker

theorem Straight.onward_le (h : Straight W U η Δ (scalar Z u)) (coord : IsCoord Z U V u) (pos : 0 ≤ g.1) (t : ℚ) {q : ℕ} (q0 : 0 < q) (small : RamanujanBound.len (W.obj a) ≤ m)
    (mem : ∀ k ≤ q + 1, a + (k * t : ℝ) • U ∈ Δ ∧ a + (k * t : ℝ) • U + g ∈ Δ) : onward W g a ≤ onward W g (a + (t : ℝ) • U) + (m / q + q * (2 * η)) := by
  have η0 := mul_nonneg zero_le_two h.nonneg
  simpa only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.cast_one, one_mul] using sub_le_of_concave (f := fun k => onward W g (a + (k * t : ℝ) • U)) (m := m) q0 η0
    (fun k l => by
      have x := mem k (by omega); have y := mem (k + 1) (by omega); have z := mem (k + 2) (by omega)
      obtain p | rfl | p := lt_trichotomy t 0
      · exact (add_comm ..).trans_le (h.concave coord pos (neg_pos.2 p) (by module) (by module) ⟨z.2, y.2, y.1, x.1⟩)
      · simp only [Rat.cast_zero, mul_zero]; linarith only [η0]
      exact h.concave coord pos p (by module) (by module) ⟨x.2, y.2, y.1, z.1⟩)
    (le_add_of_nonneg_of_le (rank_nonneg _) ((rank_le_src _).trans (by simpa only [Nat.cast_zero, zero_mul, zero_smul, add_zero])))

end

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℚ R] [BigLength R] {d d' n q : ℕ} {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {f : Product ι X X'} {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X'.Over} {W : WideMod Y H' R} {m η : ℝ} {J : Finset ι}

def Lines.Fits.endsOn (k : f.lines.Fits H H') (J : Finset ι) : Deg H' := ∑ i ∈ J, ∑ b, k.tip (i, b)

theorem endsOn_mono (k : f.lines.Fits H H') {J'} (sub : J ⊆ J') : (k.endsOn J).1 ≤ k.endsOn J' := by
  simp only [Lines.Fits.endsOn, Submodule.coe_sum]; exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ => le_sup_right

theorem endsOn_nonneg (k : f.lines.Fits H H') (J) : 0 ≤ (k.endsOn J).1 := endsOn_mono k J.empty_subset

theorem endsOn_univ (k : f.lines.Fits H H') : k.endsOn univ = k.ends := (Fintype.sum_prod_type _).symm

theorem endsOn_insert (k : f.lines.Fits H H') {i} (new : i ∉ J) : k.endsOn (insert i J) = k.tip (i, true) + k.tip (i, false) + k.endsOn J :=
  (sum_insert new).trans (congrArg (· + _) (Fintype.sum_bool _))

namespace Scale
variable {L : Scale f H H' n} {z : Windows (Fintype.card ι * (d' + 1))}

local notation "𝐀" => X'.self.all.rich H'

theorem dom_endsOn (J) {x : ℝ} (l : |x| ≤ 4 ^ n) : Dom 𝐀 ((1 : ℝ) • L.wide) (x • L.fits.endsOn J) :=
  (L.dom_tips J (fun _ _ => x) zero_le_one fun _ _ => by simpa).congr rfl (by simp only [Lines.Fits.endsOn, smul_sum])

theorem IsPlain.line (h : L.IsPlain z W m η) (i) : Straight W (L.fits.tip (i, true)) η (L.rows z) (scalar (f.steps Y) (f.coord Y i)) := by
  convert h.straight i with t; exact (congrArg Y.flat.embed (spread_const _ (f.coord Y i t))).trans (byTerms_mk₂ Y fun _ => f.x (Pi.single i t)).symm

variable (L z) in
def IsInner (a : Deg H') : Prop := ∀ ⦃g⦄, Dom 𝐀 ((4 : ℝ) • L.wide) g → a + g ∈ L.rows z

theorem IsPlain.slide (h : L.IsPlain z W m η) {a} (mem : L.IsInner z a) (q0 : 0 < q) {w y : ℝ} (x : ℚ) (wide : w ∈ Set.Icc 0 (4 ^ n)) (near : |y| ≤ 4 ^ n)
    (small : 2 * (q + 1) * |(x : ℝ)| ≤ 4 ^ n) (S) : onward W (w • L.fits.endsOn J) (a + y • L.fits.endsOn J) ≤
      onward W (w • L.fits.endsOn J) (a + y • L.fits.endsOn J + (x : ℝ) • L.fits.endsOn S) + #S * (m / q + q * (2 * η)) := by
  have pos : 0 ≤ (w • L.fits.endsOn J).1 := smul_nonneg wide.1 (endsOn_nonneg L.fits J)
  induction S using Finset.induction with
  | empty => rw [show L.fits.endsOn ∅ = 0 from rfl]; simp
  | insert i S new ih =>
  have row {w : ℝ} (k : ℕ) (le : k ≤ q + 1) (l : |w| ≤ 4 ^ n) {b}
      (e : b = a + y • L.fits.endsOn J + (x : ℝ) • L.fits.endsOn S + (k * (2 * x : ℚ) : ℝ) • L.fits.tip (i, true) + w • L.fits.endsOn J) : b ∈ L.rows z := by
    have tip := L.dom_tips {i} (fun _ b => bif b then k * (2 * x) else 0) zero_le_one fun _ => Bool.forall_bool.2 ⟨by simp, by
      grw [one_mul, ← small, cond, abs_mul, abs_mul, Nat.abs_cast, le]; exact le_of_eq (by simp; ring)⟩
    refine Set.mem_of_eq_of_mem ?_ (mem (((((L.dom_endsOn J near).add (L.dom_endsOn S (x := x)
      ((le_mul_of_one_le_left (abs_nonneg _) (by norm_cast; omega)).trans small))).add tip).add (L.dom_endsOn J l)).congr (by module) rfl))
    rw [e, sum_singleton, Fintype.sum_bool]; simp only [cond]; module
  grw [ih, (h.line i).onward_le (Product.isCoord Y L.fits i) pos (2 * x) q0 (h.len_le (row (w := 0) 0 (by simp) (by simp) (by module))) fun k le =>
      ⟨row (w := 0) k le (by simp) (by module), row k le ((abs_of_nonneg wide.1).trans_le wide.2) rfl⟩,
    (Product.isCoord Y L.fits i).onward_le (b := a + y • L.fits.endsOn J + (x : ℝ) • L.fits.endsOn (insert i S)) pos (-x) (by rw [endsOn_insert _ new]; module),
    card_insert_of_notMem new]
  exact le_of_eq (by push_cast; ring)

theorem IsPlain.exists_level (h : L.IsPlain z W m η) {I : Type} (s : Finset I) {a : I → _} (mem : ∀ j ∈ s, L.IsInner z (a j)) (J) (q0 : 0 < q) {x₀ : ℚ} (pos : 0 < x₀)
    (small : 6 * (q + 1) * (5 ^ q * x₀ : ℝ) ≤ 4 ^ n) : ∃ x ∈ Set.Icc x₀ (5 ^ q * x₀), ∀ j ∈ s,
      IsLevel W ((x : ℝ) • L.fits.endsOn J) (a j) ((2 * #s + 3 * Fintype.card ι) * (m / q + q * (2 * η))) := by
  obtain ⟨m0, η0⟩ := h.nonneg
  let w (k : ℕ) j := onward W (((5 ^ k * x₀ : ℚ) : ℝ) • L.fits.endsOn J) (a j)
  have next k j : w (k + 1) j = onward W ((5 * (5 ^ k * x₀ : ℚ) : ℝ) • L.fits.endsOn J) (a j) := congrArg (onward W · _) (by module)
  have less k j : w (k + 1) j ≤ w k j := rank_by_le W le_rfl (le_add_of_nonneg_right (smul_nonneg (by positivity) (endsOn_nonneg L.fits J)))
    (add_le_add le_rfl (smul_le_smul_of_nonneg_right (by gcongr <;> simp) (endsOn_nonneg L.fits J)))
  obtain ⟨k, lt, gap⟩ := exists_le_of_sum_le (f := fun k => ∑ j ∈ s, (w k j - w (k + 1) j)) (g := fun _ => #s * (m / q)) (nonempty_range_iff.2 q0.ne') <| by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ m fun j i => (sum_range_sub' (w · j) q).trans_le ((sub_le_self _ (rank_nonneg _)).trans ((rank_le_src _).trans (h.len_le ?_)))).trans_eq (by simp; field_simp)
    simpa using mem j i (.zero (PointedCone.smul_mem _ (by simp) L.nef_wide))
  have top : 5 ^ k * x₀ ≤ 5 ^ q * x₀ := by gcongr; exacts [by simp, (mem_range.1 lt).le]
  refine ⟨5 ^ k * x₀, ⟨le_mul_of_one_le_left pos.le (one_le_pow₀ (by simp)), top⟩, fun j i => ?_⟩
  replace gap := (single_le_sum (fun j _ => sub_nonneg.2 (less k j)) i).trans gap
  replace small : 6 * (q + 1) * ((5 ^ k * x₀ : ℚ) : ℝ) ≤ 4 ^ n := by grw [top, ← small]; simp
  have x0 : (0 : ℝ) < (5 ^ k * x₀ : ℚ) := by positivity
  rw [next] at gap; dsimp only [w] at gap
  generalize 5 ^ k * x₀ = x at gap small x0
  have more := mul_nonneg q.cast_nonneg x0.le
  have u := h.slide (J := J) (w := x) (y := -(2 * x)) (mem j i) q0 (2 * x) ⟨x0.le, by linarith only [small, x0, more]⟩
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith only [small, x0, more]) (by push_cast; rw [abs_of_pos (by positivity)]; linarith only [small, x0, more]) J
  have v := h.slide (J := J) (w := 5 * x) (y := 0) (mem j i) q0 (-(3 * x)) ⟨by positivity, by linarith only [small, x0, more]⟩ (by simp)
    (by push_cast; rw [abs_neg, abs_of_pos (by positivity)]; linarith only [small]) J
  grw [card_le_univ J] at u v
  generalize L.fits.endsOn J = E at u v gap
  rw [show a j + -(2 * x : ℝ) • E + ((2 * x : ℚ) : ℝ) • E = a j by module, show a j + -(2 * x : ℝ) • E = a j - 2 • (x : ℝ) • E by module] at u
  rw [zero_smul, add_zero, show a j + ((-(3 * x) : ℚ) : ℝ) • E = a j - 3 • (x : ℝ) • E by module] at v
  rw [IsLevel, show 5 • (x : ℝ) • E = (5 * x : ℝ) • E by module]; linarith only [u, v, gap, show 0 ≤ #s * (q * η) by positivity]

end Scale
end FormsAsCovers.Summit.Far.Line
