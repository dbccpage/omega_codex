import Gln.GaussianModel.Arakelov.Digits.Main
import Gln.GaussianModel.Arakelov.MatrixModules.FreeModules
import Gln.GaussianModel.Arakelov.Digits.FormMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Finset RamanujanBound RamanujanBound.Variety Digit
open Maass (Scale)
open GaussianVarieties.Jets (evalFst evalFst_mul box_deg_induction box_induction)
open Fintype (card)
variable {τ : Scale} {k R R' G G' H H' I : Type} [CommRing k] [CommRing R] [CommRing R'] [AddCommGroup G] [AddCommGroup G'] [AddCommGroup H] [AddCommGroup H']
  {X Y : Variety k} {u : I → ℕ} {d : ℕ}

def Admissible (x : τ → R) : Prop := ∃ y, Digits τ.N y ∧ ∀ᶠ i in τ.𝒰, y i = x i

theorem Digits.admissible {u : τ → ℕ} {x : τ → R} (h : Digits u x) (l : Short τ.N u) : Admissible x := ⟨x, h.unit l, by simp⟩

theorem DigitsOn.admissible {u : τ → ℕ} {F : τ → Set R} (h : DigitsOn u F) (l : Short τ.N u) {x : τ → R} (e : ∀ᶠ i in τ.𝒰, x i ∈ F i) : Admissible x := by
  classical
  exact ⟨fun i => if x i ∈ F i then x i else 0, ((h.unit l).union (Digits.const 0)).seq id fun i => by split <;> simp [*], e.mono (by simp +contextual)⟩

theorem Admissible.map {x : τ → R} (φ : R →+* R') : Admissible x → Admissible fun i => φ (x i) | ⟨_, h, e⟩ => ⟨_, h.map φ, e.mono fun _ => congrArg _⟩

theorem Admissible.uniform [Countable R] {F : τ → Set R} (fin : ∀ i, (F i).Finite) (h : ∀ x : τ → R, (∀ᶠ i in τ.𝒰, x i ∈ F i) → Admissible x) :
    ∃ G, DigitsOn τ.N G ∧ ∀ᶠ i in τ.𝒰, F i ⊆ G i := by
  classical
  obtain ⟨r, onto⟩ := exists_surjective_nat R
  let P (i : τ) (f : R) (n : ℕ) := HasGeneratedWeightLeCost (r '' .Iio n) f (n ^ (τ.N i + 1))
  have up {i f m n} (p : P i f m) (l : m ≤ n) : P i f n := (p.mono (Set.image_mono (Set.Iio_subset_Iio l))).le (by gcongr)
  have big (S : Finset R) (C) : ∃ n, ∀ i f, HasGeneratedWeightLeCost S f (C ^ (τ.N i + 1)) → P i f n := by
    obtain ⟨n, a, b⟩ := ((eventually_ge_atTop C).and ((S.eventually_all).2 fun f _ => eventually_gt_atTop (onto f).choose)).exists
    exact ⟨n, fun i f h => (h.mono (T := r '' .Iio n) fun f m => ⟨_, b f m, (onto f).choose_spec⟩).le (by gcongr)⟩
  have ex (i f) : ∃ n, P i f n := (big {f} 2).imp fun _ h => h _ _ ((HasGeneratedWeightLeCost.mem (by simp)).le (Nat.le_self_pow (by simp) _))
  have big' (i : τ) : ∃ x, (F i).Nonempty → x ∈ F i ∧ ∀ f ∈ F i, Nat.find (ex i f) ≤ Nat.find (ex i x) :=
    (_root_.em (F i).Nonempty).elim (fun n => (Set.exists_max_image _ _ (fin i) n).imp fun _ h _ => h) fun n => ⟨0, fun h => (n h).elim⟩
  choose x p using big'
  obtain n | n := τ.𝒰.em fun i => (F i).Nonempty
  · obtain ⟨y, ⟨S, C, h⟩, e⟩ := h x (n.mono fun i n => (p i n).1)
    obtain ⟨m, l⟩ := big S C
    exact ⟨fun i => {f | P i f m}, .cost_digitsOn_of_hasFewDigits ((Set.finite_Iio m).image r) ⟨m, fun _ => le_rfl⟩ fun _ _ => id,
      e.mono fun i e f z => up (Nat.find_spec (ex i f)) (((p i ⟨f, z⟩).2 f z).trans (Nat.find_min' _ (l _ _ (h i _ e.symm))))⟩
  · exact ⟨_, .finite Set.finite_empty, n.mono fun _ n f m => n ⟨f, m⟩⟩

instance [Countable R] : RingClosed (Admissible (τ := τ) (R := R)) where
  congr h k := h.imp fun _ h => ⟨h.1, EventuallyEq.trans h.2 k⟩
  neg | ⟨_, h, e⟩ => ⟨_, h.neg, e.mono fun _ => congrArg _⟩
  one := (Digits.const 1).admissible .refl
  mul | ⟨_, h, e⟩, ⟨_, k, f⟩ => ⟨_, h.mul k, EventuallyEq.mul e f⟩
  long_sum {V _ x} l h := by
    classical
    obtain ⟨G, h, e⟩ := Admissible.uniform (fun i => Set.finite_range (x i)) h
    obtain ⟨j, l⟩ := l
    have := h.sums (Digits.const 1) (Short.refl.hasFewDigits_of_short.pow j) (H := fun i => {y | (.range (x i) ⊆ G i ∧ card (V i) ≤ τ.N i ^ j) ∧ y = ∑ v, x i v})
      fun i y m => ⟨V i, univ, x i, 1, m.1.2, fun v _ => ⟨m.1.1 (Set.mem_range_self v), rfl⟩, by simp [m.2]⟩
    exact this.admissible .refl ((e.and l).mono fun _ h => ⟨h, rfl⟩)

instance instCountableAOfProjective [Countable k] [X.Projective] : Countable X.A :=
  have ⟨_, _, h⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType k X.A)
  h.countable

variable (τ G H) in
structure Degrees where
  val : G → τ → H
  add (a b) : ∀ᶠ i in τ.𝒰, val (a + b) i = val a i + val b i
  short (a) : ShortDeg τ.N (val a)

namespace Degrees

@[simps] def ofUnit (u : τ → ℕ) (h : Short τ.N u) : Degrees τ G G := ⟨fun a i => u i • a, by simp, .smul h⟩

@[simps] def rat {ι : Type} [Fintype ι] (u : τ → ℕ) (h : Short τ.N u) (dvd : ∀ q > 0, ∀ᶠ i in τ.𝒰, q ∣ u i) : Degrees τ (ι → ℚ) (ι → ℤ) where
  val a i j := (a j).num * (u i / (a j).den : ℕ)
  add a b := by
    have (a : ℚ) : ∀ᶠ i in τ.𝒰, (a.num * (u i / a.den : ℕ) : ℤ) = a * u i := (dvd _ a.pos).mono fun i ⟨n, e⟩ => by
      rw [e, Nat.mul_div_cancel_left _ a.pos]; simp [← mul_assoc]
    refine (eventually_all.2 fun j => ((this (a j)).and (this (b j))).and (this (a j + b j))).mono fun i h => funext fun j => Int.cast_injective (α := ℚ) ?_
    exact (h j).2.trans (by rw [add_mul, ← (h j).1.1, ← (h j).1.2]; exact (Int.cast_add ..).symm)
  short a := .pi fun j => (h.mul (a j).num.natAbs).mono fun i => by rw [Int.natAbs_mul, Int.natAbs_natCast]; gcongr; exact Nat.div_le_self ..

@[simps] def prod (D : Degrees τ G H) (E : Degrees τ G' H') : Degrees τ (G × G') (H × H') :=
  ⟨fun a i => (D.val a.1 i, E.val a.2 i), fun a b => ((D.add a.1 b.1).and (E.add a.2 b.2)).mono (by simp), fun _ => (D.short _).prod (E.short _)⟩

@[simps] def map (D : Degrees τ G H) (f : G' →+ G) (g : H →+ H') : Degrees τ G' H' :=
  ⟨fun a i => g (D.val (f a) i), fun a b => (D.add (f a) (f b)).mono (by simp +contextual), fun _ => (D.short _).map g⟩

theorem sub (D : Degrees τ G H) (a b) : ∀ᶠ i in τ.𝒰, D.val (b - a) i = D.val b i - D.val a i := (D.add (b - a) a).mono (by simp +contextual)

end Degrees

namespace Digit
variable [Countable k] [X.Projective] [Y.Projective] (D : Degrees τ G X.G) (E : Degrees τ G' Y.G) (F : Frame X d)

variable (X) in
def forms : Forms τ X.A G where
  deg a x := Admissible x ∧ ∀ᶠ i in τ.𝒰, x i ∈ X.deg (D.val a i)
  closed a := ⟨fun h e => ⟨SumClosed.congr h.1 e, h.2.mp (e.mono fun _ e => e ▸ id)⟩, fun h => ⟨SumClosed.neg h.1, h.2.mono fun _ => neg_mem⟩,
    fun l h => ⟨SumClosed.long_sum l fun x e => (h x e).1,
      (eventually_forall (p := fun i x => x ∈ X.deg (D.val a i)) fun x e => (h x e).2).mono fun _ h => sum_mem fun _ _ => h _⟩⟩
  one := ⟨RingClosed.one, (D.sub 0 0).mono fun _ e => by rw [sub_self, sub_self] at e; exact e ▸ X.one_mem⟩
  mul {a b _ _} h k := ⟨RingClosed.mul h.1 k.1, by filter_upwards [h.2, k.2, D.add a b] with i p q e using X.mul_mem p q e.symm⟩

variable {D} in
theorem Matrices.entries {V W : I → Type} {g} {f : ∀ i, Matrix (V i) (W i) X.A} (h : Matrices X u g f) (n : τ → I) (l : Short τ.N (u <| n ·)) {a}
    (e : ∀ᶠ i in τ.𝒰, u (n i) • g = D.val a i) : Entries ((forms X D).deg a) fun i => f (n i) :=
  fun _ m => ⟨(DigitsOn.comp h.digits n).admissible l m, by filter_upwards [m, e] with i ⟨v, w, m⟩ e using m ▸ e ▸ h.mem ..⟩

theorem entries_of {V W : τ → Type} {P : (τ → R) → Prop} [SumClosed P] {f f' : ∀ i, Matrix (V i) (W i) R} (h : Digits₂ τ.N f) (e : ∀ᶠ i in τ.𝒰, f i = f' i)
    (imp : ∀ x, (∀ᶠ i in τ.𝒰, ∃ v w, f' i v w = x i) → Admissible x → P x) : Entries P f' :=
  fun x m => imp x m (DigitsOn.admissible h .refl (m.mp (e.mono fun _ e => e ▸ id)))

theorem Frame.fits (a) : Fits (τ := τ) (fun i => F.V (D.val a i)) (card (Fin d)) :=
  have ⟨C, h⟩ := F.card_le (D.short a)
  ⟨C * 2 ^ d, .of_forall fun i => (h i).trans (by rw [Fintype.card_fin, mul_assoc, ← mul_pow]; gcongr; linarith [τ.N_pos i])⟩

def Frame.expansion (P : (τ → k) → Prop) [RingClosed P] (imp : ∀ {x}, Admissible x → P x) : (Forms.numbers P).Expansion (forms X D) (Fin d) where
  Γ a i := F.V (D.val a i)
  place a := (F.fits D a).nonempty.some
  deg _ := ()
  mat _ _ _ := F.mat _ _
  entries {a b x} := fun ⟨⟨y, h, e⟩, _⟩ => entries_of (P := P) (f := fun i => F.mat _ _ (y i))
    (digits₂_iff.2 (F.mat_digits _ _ ((D.short a).comp _) ((D.short b).comp _) (h.comp _))) (e.mono fun _ => congrArg _) fun _ _ => imp
  mul {a b _ _ _} h _ := by filter_upwards [h.2, D.sub a b] with i h e using F.mat_mul (e ▸ h) _

def Frame.product {Z : Variety k} [Z.Projective] (p : Map (X.prod Y) Z) (C : Degrees τ H Z.G) (left : H →+ G) (right : H →+ G')
    (eq : ∀ a i, p.deg (C.val a i) = (D.val (left a) i, E.val (right a) i)) : (forms Y E).Expansion (forms Z C) (Fin d) where
  Γ a i := F.V (D.val (left a) i)
  place a := (F.fits D _).nonempty.some
  deg := right
  mat _ _ _ := (F.push _ _).comp p.ring.toAddMonoidHom
  entries {a b x} := by
    rintro ⟨⟨y, h, e⟩, m⟩
    refine entries_of (f := fun i => F.push _ _ (p.ring (y i))) (digits₂_iff.2 (F.push_digits _ _ ((D.short _).comp _) ((D.short _).comp _) ((h.map p.ring).comp _)))
      (e.mono fun _ e => by rw [e]; rfl) fun z n h => ⟨h, ?_⟩
    filter_upwards [m, n] with i m ⟨v, w, n⟩
    rw [← n, ← map_sub]
    exact GaussianVarieties.Jets.evalFst_mem _ (g := (_, _)) ((X.prod Y).mul_mem ((X.fst Y).map_mem (F.vec_mem _ v)) (eq .. ▸ p.map_mem m) (Prod.ext rfl (zero_add _)))
  mul {a b _ _ _} h _ := by
    filter_upwards [h.2, D.sub (left a) (left b)] with i h e
    exact (F.push_mul (e ▸ map_sub left b a ▸ eq .. ▸ p.map_mem h) _).trans (congrArg _ (p.ring.map_mul ..).symm)

abbrev Frame.first : (forms Y E).Expansion (forms (X.prod Y) (D.prod E)) (Fin d) := F.product D E (.id _) _ (.fst ..) (.snd ..) fun _ _ => rfl

abbrev Frame.second : (forms Y E).Expansion (forms (Y.prod X) (E.prod D)) (Fin d) :=
  F.product D E (flip Y X) _ (.snd ..) (.fst ..) fun _ _ => Prod.ext (zero_add _) (add_zero _)

end Digit
end Arakelov
