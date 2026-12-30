import Gln.GaussianModel.Arakelov.Digits.SubbundleCounts

noncomputable section
namespace Arakelov.Digit
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
open GaussianVarieties.Jets (Idx)
open Fintype (card)
open scoped Kronecker
variable {k I J σ : Type} [CommRing k] {d : ℕ} {X : Variety k}

structure Copy (G : Set J) (V : J → Type) where
  T : J → Idx
  good {j} : T j → j ∈ G
  equiv {j} : j ∈ G → T j ≃ V j

namespace Copy
variable {G G' : Set J} {U V W : J → Type} (A : Copy G U) (B : Copy G V) (C : Copy G W)

def map {j} (v : A.T j) : U j := A.equiv (A.good v) v

def mat (f : ∀ j, Matrix (U j) (V j) X.A) (j) := (f j).submatrix A.map B.map

abbrev sum : Copy G fun j => U j ⊕ V j := ⟨fun j => .of (A.T j ⊕ B.T j), Sum.rec A.good B.good, fun g => (A.equiv g).sumCongr (B.equiv g)⟩

abbrev prod (W : J → Type) [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)] : Copy G fun j => U j × W j :=
  ⟨fun j => .of (A.T j × W j), (A.good ·.1), fun g => (A.equiv g).prodCongr (.refl _)⟩

abbrev shrink (G') [DecidablePred (· ∈ G')] (l : G' ⊆ G) : Copy G' U :=
  ⟨fun j => .of (A.T j × {_u : Unit // j ∈ G'}), (·.2.2), fun g => .trans ⟨Prod.fst, (·, ⟨(), g⟩), fun _ => rfl, fun _ => rfl⟩ (A.equiv (l g))⟩

theorem mul [∀ j, Fintype (V j)] (f g j) : A.mat (X := X) B f j * B.mat C g j = A.mat C (fun j => f j * g j) j :=
  Matrix.ext fun v w => (B.equiv (A.good v)).sum_comp fun p => f j (A.map v) p * g j p (C.map w)

theorem one [∀ j, DecidableEq (U j)] : A.mat (X := X) A (fun _ => 1) = fun _ => 1 := by ext; simp [mat, map, Matrix.one_apply]

variable {n : I → ℕ+} {u : J → ℕ+} {p : J → I} (unit : ∀ j ∈ G, n (p j) = u j) {U V W : I → Type} (A : Copy G (U <| p ·)) (B : Copy G (V <| p ·)) (C : Copy G (W <| p ·))
  {x : X.System σ} {c : ℕ} {a b : X.G} {f : ∀ i, Matrix (U i) (V i) X.A} {g : ∀ i, Matrix (V i) (W i) X.A}
include unit

theorem matrices (h : Matrices X (n ·) a f) : Matrices X (u ·) a (A.mat B (f <| p ·)) :=
  ⟨.of fun φ v w => (h.1.seq (p <| φ ·) (A.map <| v ·) (B.map <| w ·)).unit (Short.refl.mono fun j => by rw [unit _ (A.good (v j))]), fun j v _ => unit j (A.good v) ▸ h.2 ..⟩

variable [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]

theorem isSplit (h : IsSplit x (n ·) c a f) : IsSplit x (u ·) c a (A.mat B (f <| p ·)) := ⟨matrices unit A B h.1, fun j => have ⟨_, m, e⟩ := h.2 j
  ⟨_, matrices unit B A m, fun i => by rw [mul, mul]; ext v w; rw [← unit i (A.good v)]; exact congrFun₂ (e (p i)) (A.map v) (B.map w)⟩⟩

theorem isExact [∀ i, DecidableEq (V i)] (h : IsExact x (n ·) c a b f g) : IsExact x (u ·) c a b (A.mat B (f <| p ·)) (B.mat C (g <| p ·)) :=
  ⟨matrices unit A B h.1, matrices unit B C h.2, fun i => (mul ..).trans (congrArg (submatrix · A.map C.map) (h.3 (p i))), fun j => have ⟨_, _, m, m', e⟩ := h.4 j
    ⟨_, _, matrices unit B A m, matrices unit C B m', fun i => by
      rw [mul, mul, ← congrFun B.one i]; ext v w; rw [← unit i (B.good v)]; exact congrFun₂ (e (p i)) (B.map v) (B.map w)⟩⟩

end Copy

section
variable [X.Projective] [Fintype σ] {x : X.System σ} {𝒜 : Atlas X x.deg} {n : I → ℕ+} {V W : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W]
  {a : X.G} {f : ∀ i, Matrix (V i) (W i) X.A}

theorem Splits.isSplit (s : Splits n 𝒜 f) (m : Maps X n (fun i => (n i : ℕ) • a) f) (irr : ∀ j, x.val j ∈ X.irr.radical) : ∀ᶠ c in atTop, IsSplit x (n ·) c a f :=
  (s.inverses m irr).mono fun _ h => ⟨⟨m.1, m.2⟩, fun j => (h.2 j).imp fun _ p => ⟨⟨p.1.1, p.1.2⟩, p.2⟩⟩
end

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

structure Window where
  T : Finset X.G
  c : ℕ
  l : Ultrafilter ℕ+
  ν : ℕ → Arrow X → ℝ
  is : IsCount S.x T c l ν

def windows : Filter S.Window := .comap (·.T) atTop ⊓ .comap (·.c) atTop

variable {S} {n : I → ℕ+} {U V W Z : I → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (Z i)] {a b c : X.G} {r s : ℕ} {p : ℕ+ → I} {w : S.Window}

theorem wide {P : ℕ → Prop} (h : ∀ᶠ c in atTop, P c) : ∀ᶠ w in S.windows, P w.c := (h.comap _).filter_mono inf_le_right

theorem twist (a) : ∀ᶠ w in S.windows, a ∈ w.T := ((eventually_finset_mem_atTop a).comap _).filter_mono inf_le_left

def Sized (r : ℕ) {G} {V : ℕ+ → Type} (A : Copy G V) : Prop := ∃ C, ∀ m : ℕ+, card (A.T m) ≤ C * m ^ r

theorem Small.copy {l : Ultrafilter ℕ+} (r) (V : ℕ+ → Type) [∀ m, Fintype (V m)] [h : Small l r V] : ∀ᶠ G in l.1.smallSets, ∃ A : Copy G V, Sized r A := by
  classical
  obtain ⟨C, h⟩ := h
  exact (eventually_smallSets_forall.2 h).mono fun G h => ⟨.shrink (G := .univ) ⟨(.of <| V ·), by simp, fun _ => .refl _⟩ G (by simp), C, fun m => by by_cases g : m ∈ G <;> simp [g, h]⟩

variable (S n a b) in
structure Split (f : ∀ i, Matrix (V i) (W i) X.A) : Prop where
  maps : Maps X n (fun i => (n i : ℕ) • (b - a)) f
  splits : Splits n S.𝒜.1 f

variable {f : ∀ i, Matrix (V i) (W i) X.A}

variable (a b r p w f) in
def Window.Has (y : ℝ) : Prop := ∃ᶠ G in w.l.1.smallSets, G ∈ w.l ∧
  ∃ (A : Copy G (V <| p ·)) (B : Copy G (W <| p ·)), Sized r A ∧ Sized r B ∧ w.ν r ⟨a, b, A.mat B (f <| p ·)⟩ = y

variable (a b r p w f) in
def Window.at : ℝ := Classical.epsilon (w.Has a b r p f)

variable [CardHasFewDigits (n ·) U] [CardHasFewDigits (n ·) V] [CardHasFewDigits (n ·) W] [CardHasFewDigits (n ·) Z]

theorem Split.fits (h : S.Split n a b f) : ∀ᶠ w in S.windows, ∀ {r} {p : ℕ+ → I} {G} {A : Copy G (V <| p ·)} {B}, (∀ m ∈ G, n (p m) = m) → Sized r A → Sized r B →
    Arrow.Fits ⟨a, b, A.mat B (f <| p ·)⟩ S.x w.T w.c r := by
  filter_upwards [twist a, twist b, wide (h.2.isSplit h.1 S.irr)] with w x y z r p G A B unit ⟨C, l⟩ ⟨C', l'⟩
  exact ⟨x, y, Copy.isSplit (u := id) unit A B z, C + C', fun m => add_mul C C' _ ▸ add_le_add (l m) (l' m)⟩

theorem Split.isExact [∀ i, DecidableEq (W i)] {g : ∀ i, Matrix (W i) (Z i) X.A} (h : S.Split n a b f) (k : S.Split n b c g) (eq : ∀ i, S.𝒜.range (f i) = S.𝒜.ker (g i)) :
    ∀ᶠ m in atTop, IsExact S.x (n ·) m (b - a) (c - b) f g := by
  obtain ⟨m₀, first⟩ := (k.2.inverses k.1 S.irr).exists
  have zero (i) : f i * g i = 0 := funext fun v => (ker_iff (𝒜 := S.𝒜.1) (k.1.2 i) (h.1.2 i v)).1 fun α => by classical exact eq i ▸ ⟨Pi.single v 1, single_one_vecMul ..⟩
  rw [← map_add_atTop_eq_nat m₀]
  refine (h.2.inverses h.1 S.irr).mono fun m second => ⟨⟨h.1.1, h.1.2⟩, ⟨k.1.1, k.1.2⟩, zero, fun j => ?_⟩
  obtain ⟨G, mG, eG⟩ := first.2 j; obtain ⟨F, mF, eF⟩ := second.2 j
  have scalar (m : ℕ) : Maps X n (fun i => (n i : ℕ) • m • S.x.deg) fun i => S.x.val j ^ (m * n i) • (1 : Matrix (W i) (W i) X.A) :=
    (Maps.scalar (.power _ (.times m)) fun i => X.pow_mem (S.x.mem j) (m * n i)).cast
  obtain ⟨P, def'⟩ : ∃ P, P = fun i => S.x.val j ^ (m₀ * n i) • 1 - g i * G i := ⟨_, rfl⟩
  have mP : Maps X n _ P := def' ▸ (scalar m₀).sub (k.1.mul mG)
  have key (i) : P i * (S.x.val j ^ (m * n i) • 1 - F i * f i) = 0 := funext fun v => (ker_iff (𝒜 := S.𝒜.1) (((scalar m).sub (mF.mul h.1)).2 i) (mP.2 i v)).1 fun α => by
    obtain ⟨y, e⟩ := (congrFun (eq i) α).ge ((ker_iff (k.1.2 i) (mP.2 i v)).2 (congrFun (show P i * g i = 0 by simp [def', Matrix.sub_mul, eG]) v) α)
    rw [← e, Submodule.mem_comap, ← Atlas.lin_mul]; simp [Matrix.mul_sub, ← Matrix.mul_assoc, eF]
  have x := mP.mul mF (e := fun i => (n i : ℕ) • ((m + m₀) • S.x.deg - (b - a)))
  have y := mG.mul (scalar m) (e := fun i => (n i : ℕ) • ((m + m₀) • S.x.deg - (c - b)))
  refine ⟨_, _, ⟨x.1, x.2⟩, ⟨y.1, y.2⟩, fun i => ?_⟩
  rw [Matrix.mul_assoc, ← sub_eq_zero.1 ((Matrix.mul_sub ..).symm.trans (key i))]
  simp [def', smul_sub, add_mul, pow_add, mul_smul]

theorem Split.next (h : S.Split n a b f) : ∃ (c : _) (g : ∀ i, Matrix (W i) (S.𝒜.ι × W i) X.A), S.Split n b c g ∧ ∀ i, S.𝒜.range (f i) = S.𝒜.ker (g i) :=
  have ⟨c, g, m, s, e⟩ := ((h.2.range h.1).eventually_ker (.const 0)).exists
  ⟨b + c • S.x.deg, g, ⟨m.cast, s⟩, (e · |>.symm)⟩

theorem Split.value (h : S.Split n a b f) : ∀ᶠ w in S.windows, ∀ {r} {p : ℕ+ → I} {G} {A : Copy G (V <| p ·)} {B}, G ∈ w.l → (∀ m ∈ G, n (p m) = m) → Sized r A → Sized r B →
    w.at a b r p f = w.ν r ⟨a, b, A.mat B (f <| p ·)⟩ := by
  classical
  obtain ⟨c, g, hg, eg⟩ := h.next
  obtain ⟨m, o, mo, so, eo⟩ := ((h.2.ker h.1).eventually_range (.const 0)).exists
  have ho : S.Split n (a - m • S.x.deg) a o := ⟨mo.cast, so⟩
  filter_upwards [h.fits, hg.fits, ho.fits, wide (h.isExact hg eg), wide (ho.isExact h eo)] with w ff fg fo xg xo r p G A B mem unit sA sB
  have up {G} {V : ℕ+ → Type} {A : Copy G V} : Sized r A → ∃ B : Copy G (S.𝒜.ι × V ·), Sized r B := fun ⟨C, l⟩ =>
    ⟨⟨(.of <| S.𝒜.ι × A.T ·), (A.good ·.2), fun g => .prodCongr (.refl _) (A.equiv g)⟩, card S.𝒜.ι * C, fun m => by simpa [mul_assoc] using Nat.mul_le_mul_left (card S.𝒜.ι) (l m)⟩
  have down {G G'} (l : G' ⊆ G) {V : ℕ+ → Type} {A : Copy G V} (s : Sized r A) : Sized r (A.shrink G' l) := s.imp fun C l m => by by_cases g : m ∈ G' <;> simp [g, l]
  have shrink {G G'} {A : Copy G (V <| p ·)} {B} (unit : ∀ m ∈ G, n (p m) = m) (sA : Sized r A) (sB : Sized r B) (l : G' ⊆ G) (mem : G' ∈ w.l) :
      w.ν r ⟨a, b, (A.shrink G' l).mat (B.shrink G' l) (f <| p ·)⟩ = w.ν r ⟨a, b, A.mat B (f <| p ·)⟩ := by
    have := ff (fun m g => unit m (l g)) (down l sA) (down l sB)
    rw [show (A.shrink G' l).mat (B.shrink G' l) (f <| p ·) = fun m => A.mat B (f <| p ·) m ⊗ₖ 1 from funext₃ fun _ _ _ => .symm (mul_one _)] at this ⊢
    exact (w.is.times (s := 0) _ (ff unit sA sB) this (tendsto_const_nhds.congr' (mem_of_superset mem fun m g => by simp [g]))).trans (one_mul _)
  have has : w.Has a b r p f (w.at a b r p f) := Classical.epsilon_spec (p := w.Has a b r p f) ⟨w.ν r ⟨a, b, A.mat B (f <| p ·)⟩, frequently_smallSets.2 fun G' m =>
    ⟨G' ∩ G, by simp, inter_mem m mem, _, _, down Set.inter_subset_right sA, down _ sB, shrink unit sA sB _ (inter_mem m mem)⟩⟩
  obtain ⟨G', l, mem, A', B', sA', sB', eq⟩ := frequently_smallSets.1 has G mem
  rw [← eq, ← shrink unit sA sB l mem]
  replace unit (m g) := unit m (@l m g)
  obtain ⟨O, sO⟩ := up sA'; obtain ⟨C, sC⟩ := up sB'
  have one {A} (s : Sized r A) := w.is.exact (ff unit s sB') (fg unit sB' sC) (Copy.isExact (u := id) (W := (S.𝒜.ι × W ·)) unit A B' C xg)
  have two {B} (s : Sized r B) := w.is.exact (fo unit sO (down l sA)) (ff unit (down l sA) s) (Copy.isExact (u := id) (U := (S.𝒜.ι × V ·)) unit O _ B xo)
  linarith [one sA', one (down l sA), two sB', two (down l sB)]

theorem Split.one [∀ i, DecidableEq (V i)] : S.Split n a a fun i => (1 : Matrix (V i) (V i) X.A) := ⟨Maps.one.cast, fun _ => ⟨fun _ => .id, .id, by simp⟩⟩

theorem Path.exists {l : Ultrafilter ℕ+} (h : Path l n p) {P : Set ℕ+ → Prop} (k : ∀ᶠ G in l.1.smallSets, P G) : ∃ G ∈ l, (∀ m ∈ G, n (p m) = m) ∧ P G :=
  ((eventually_smallSets_forall.2 h).and k).exists_mem_of_smallSets

theorem Split.exact [∀ i, DecidableEq (W i)] {g : ∀ i, Matrix (W i) (Z i) X.A} (h : S.Split n a b f) (k : S.Split n b c g) (eq : ∀ i, S.𝒜.range (f i) = S.𝒜.ker (g i)) :
    ∀ᶠ w in S.windows, ∀ r p, Path w.l n p → ∀ [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)] [Small w.l r (Z <| p ·)],
      w.at a b r p f + w.at b c r p g = w.at b b r p fun i => (1 : Matrix (W i) (W i) X.A) := by
  filter_upwards [h.fits, k.fits, h.value, k.value, (one (n := n) (V := W) (a := b)).value, wide (h.isExact k eq)] with w ff fg vf vg v x r p path _ _ _
  obtain ⟨G, m, u, ⟨A, sA⟩, ⟨B, sB⟩, C, sC⟩ := path.exists ((Small.copy r (V <| p ·)).and ((Small.copy r (W <| p ·)).and (Small.copy r (Z <| p ·))))
  rw [vf m u sA sB, vg m u sB sC, v m u sB sB, Copy.one]
  exact w.is.exact (ff u sA sB) (fg u sB sC) (Copy.isExact (u := id) u A B C x)

theorem Split.extend [∀ i, DecidableEq (W i)] {f : ∀ i, Matrix (U i) (V i ⊕ W i) X.A} {g : ∀ i, Matrix _ (Z i) X.A} (h : S.Split n a b f) (k : S.Split n b c g)
    (eq : ∀ i, S.𝒜.range (f i) = S.𝒜.ker (g i)) (h' : S.Split n a b (f · |>.toCols₁)) (k' : S.Split n b c (g · |>.toRows₂)) :
    ∀ᶠ w in S.windows, ∀ r p, Path w.l n p → ∀ [Small w.l r (U <| p ·)] [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)] [Small w.l r (Z <| p ·)],
      w.at a b r p f + w.at b c r p (g · |>.toRows₂) = w.at a b r p (f · |>.toCols₁) + w.at b b r p fun i => (1 : Matrix (W i) (W i) X.A) := by
  have (i : I) := Classical.decEq (V i)
  filter_upwards [h.fits, k.fits, h'.fits, k'.fits, h.value, k.value, h'.value, k'.value, (one (n := n) (V := W) (a := b)).value, wide (h.isExact k eq)]
    with w ff fg ff' fg' vf vg vf' vg' v x r p path _ _ _ _
  obtain ⟨G, m, u, ⟨O, sO⟩, ⟨A, sA⟩, ⟨B, sB⟩, C, sC⟩ := path.exists ((Small.copy r (U <| p ·)).and ((Small.copy r (V <| p ·)).and ((Small.copy r (W <| p ·)).and (Small.copy r (Z <| p ·)))))
  have s : Sized r (A.sum B) := have ⟨a, l⟩ := sA; have ⟨b, l'⟩ := sB; ⟨a + b, fun m => by simpa [add_mul] using add_le_add (l m) (l' m)⟩
  rw [vf m u sO s, vf' m u sO sA, vg' m u sB sC, v m u sB sB, Copy.one]
  exact w.is.extend (V := (A.T ·)) (V' := (B.T ·)) (ff u sO s) (fg u s sC) (Copy.isExact (u := id) (V := fun i => V i ⊕ W i) u O (A.sum B) C x) (ff' u sO sA) (fg' u sB sC)

theorem Split.times [∀ i, DecidableEq (Z i)] (h : S.Split n a b f) (k : S.Split n a b fun i => f i ⊗ₖ (1 : Matrix (Z i) (Z i) X.A)) :
    ∀ᶠ w in S.windows, ∀ r s p t, Path w.l n p → ∀ [Small w.l r (V <| p ·)] [Small w.l r (W <| p ·)], Tendsto (fun m : ℕ+ => (card (Z (p m)) / m ^ s : ℝ)) w.l (𝓝 t) →
      w.at a b (r + s) p (fun i => f i ⊗ₖ (1 : Matrix (Z i) (Z i) X.A)) = t * w.at a b r p f := by
  filter_upwards [h.fits, k.fits, h.value, k.value] with w ff fg vf vg r s p t path _ _ lim
  obtain ⟨C, le⟩ := Small.of_tendsto lim
  obtain ⟨G, m, u, ⟨A, sA⟩, ⟨B, sB⟩, le⟩ := path.exists ((Small.copy r (V <| p ·)).and ((Small.copy r (W <| p ·)).and (eventually_smallSets_forall.2 le)))
  have up {V : ℕ+ → Type} {A : Copy G V} : Sized r A → Sized (r + s) (A.prod (Z <| p ·)) := fun ⟨B, l⟩ => ⟨B * C, fun m => by
    obtain _ | ⟨⟨v⟩⟩ := isEmpty_or_nonempty (A.T m)
    exacts [by simp, (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul (l m) (le m (A.good v))).trans_eq (by ring))]⟩
  rw [vf m u sA sB, vg m u (up sA) (up sB)]
  exact w.is.times (Z <| p ·) (ff u sA sB) (fg u (up sA) (up sB)) lim

theorem Split.bounded (h : S.Split n a b f) : ∀ᶠ w in S.windows, ∃ C, ∀ r p (t : ℝ), Path w.l n p → (∀ᶠ m : ℕ+ in w.l, card (V (p m)) + card (W (p m)) ≤ t * m ^ r) →
    |w.at a b r p f| ≤ C * t := by
  filter_upwards [h.fits, h.value, wide (h.2.isSplit h.1 S.irr)] with w fits value split
  by_contra! bad
  choose r p t path le lt using fun j : ℕ => bad j
  have small (j) (V : ℕ+ → Type) [∀ m, Fintype (V m)] (h : ∀ᶠ m : ℕ+ in w.l, card (V m) ≤ t j * m ^ r j) :=
    @Small.copy w.l (r j) V _ ⟨⌈t j⌉₊, h.mono fun m l => mod_cast l.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))⟩
  choose G mem unit A B le using fun j => (path j).exists ((small j (V <| p j ·) ((le j).mono fun _ => le_trans (by simp))).and
    ((small j (W <| p j ·) ((le j).mono fun _ => le_trans (by simp))).and (eventually_smallSets_forall.2 (le j))))
  choose A sA using A; choose B sB using B
  obtain ⟨C, bound⟩ := w.is.bounded (Copy.isSplit (G := {i : ℕ × ℕ+ | i.2 ∈ G i.1}) (u := (·.2)) (p := fun i => p i.1 i.2) (fun i => unit i.1 i.2)
    ⟨fun i => (A i.1).T i.2, (A _).good, (A _).equiv⟩ ⟨fun i => (B i.1).T i.2, (B _).good, (B _).equiv⟩ split)
  obtain ⟨j, l⟩ := exists_nat_ge C
  obtain ⟨m, g⟩ := w.l.nonempty_of_mem (mem j)
  refine (lt j).not_ge ((congrArg _ (value (mem j) (unit j) (sA j) (sB j))).trans_le ((bound j (r j) (t j) (fits (unit j) (sA j) (sB j)) (mem_of_superset (mem j) fun m g => ?_)).trans
    (mul_le_mul_of_nonneg_right l (nonneg_of_mul_nonneg_left (le_trans (by positivity) (le j m g)) (by have := m.pos; positivity)))))
  simpa only [← Fintype.card_congr ((A j).equiv g), ← Fintype.card_congr ((B j).equiv g)] using! le j m g

end Setup
end Arakelov.Digit
