import Gln.GaussianModel.Arakelov.MatrixModules.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Legs
open Maass (Scale)
open GaussianFoundations (Site)
variable {τ : Scale} {Λ Λ' A B : Type} [CommRing A] [CommRing B] {U V W V' W' : τ → Type}

variable (Λ V) in
structure Place where
  κ : Type
  [fintype : Fintype κ]
  [dec : DecidableEq κ]
  block (i) : V i → κ
  conf (i) : V i → Λ → Fin (τ.N i)
  inj : ∀ᶠ i in τ.𝒰, ∀ u v, block i u = block i v → conf i u = conf i v → u = v

attribute [instance] Place.fintype Place.dec

variable (V) in
def Fits [∀ i, Fintype (V i)] (n : ℕ) : Prop := ∃ C : ℕ, ∀ᶠ i in τ.𝒰, Fintype.card (V i) ≤ C * τ.N i ^ n

namespace Place

abbrev comap (P : Place Λ V) (e : ∀ i, W i → V i) (h : ∀ i, Injective (e i)) : Place Λ W :=
  ⟨P.κ, fun i w => P.block i (e i w), fun i w => P.conf i (e i w), P.inj.mono fun i k _ _ a b => h i (k _ _ a b)⟩

abbrev prod (P : Place Λ V) (Q : Place Λ' W) : Place (Λ ⊕ Λ') fun i => V i × W i :=
  ⟨P.κ × Q.κ, fun i v => (P.block i v.1, Q.block i v.2), fun i v => Sum.elim (P.conf i v.1) (Q.conf i v.2), (P.inj.and Q.inj).mono fun _ h _ _ a b =>
    Prod.ext (h.1 _ _ congr($a.1) congr($b ∘ .inl)) (h.2 _ _ congr($a.2) congr($b ∘ .inr))⟩

abbrev sum (P : Place Λ V) (Q : Place Λ W) : Place Λ fun i => V i ⊕ W i :=
  ⟨P.κ ⊕ Q.κ, fun i => .map (P.block i) (Q.block i), fun i => Sum.elim (P.conf i) (Q.conf i), (P.inj.and Q.inj).mono (by simp)⟩

abbrev copies (P : Place Λ V) (ι : Type) [Fintype ι] [DecidableEq ι] : Place Λ fun i => ι × V i :=
  ⟨ι × P.κ, fun i v => (v.1, P.block i v.2), fun i v => P.conf i v.2, P.inj.mono fun _ h _ _ a b => Prod.ext congr($a.1) (h _ _ congr($a.2) b)⟩

variable (τ Λ) in
abbrev full : Place Λ fun i : τ => Λ → Fin (τ.N i) := ⟨Unit, fun _ _ => (), fun _ => id, by simp⟩

variable [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V' i)] [∀ i, Fintype (W' i)]

theorem fits [Fintype Λ] (P : Place Λ V) : Fits V (Fintype.card Λ) := by
  classical
  exact ⟨Fintype.card P.κ, P.inj.mono fun i h => by
    simpa using Fintype.card_le_of_injective (fun v => (P.block i v, P.conf i v)) fun _ _ e => h _ _ congr($e.1) congr($e.2)⟩

theorem _root_.Arakelov.Fits.poly {n} : Fits V n → τ.Poly fun i => Fintype.card (V i) | ⟨C, h⟩ => .mono (.mul (.const C) (.pow .N n)) h
theorem poly [Fintype Λ] (P : Place Λ V) : τ.Poly fun i => Fintype.card (V i) := P.fits.poly

theorem _root_.Arakelov.Fits.nonempty [Fintype Λ] (h : Fits V (Fintype.card Λ)) : Nonempty (Place Λ V) := by
  classical
  obtain ⟨C, h⟩ := h
  have (i : τ) : NeZero (τ.N i) := ⟨(τ.N_pos i).ne'⟩
  obtain ⟨e, k⟩ := (skolem (P := fun i (e : V i → Fin (C + 1) × (Λ → Fin (τ.N i))) => Injective e)).1 <| h.mono fun i h =>
    (Embedding.nonempty_of_card_le (β := Fin (C + 1) × (Λ → Fin (τ.N i))) (h.trans (by simp [add_mul]))).elim fun e => ⟨e, e.injective⟩
  exact ⟨⟨_, fun i v => (e i v).1, fun i v => (e i v).2, k.mono fun _ k _ _ a b => k (Prod.ext a b)⟩⟩

variable (l : Λ ↪ Site) (O : Place Λ U) (P : Place Λ V) (Q : Place Λ W)

def unit {i : τ} (p q : Λ → Fin (τ.N i)) : Stage A i := Rows.shift l (.single p q)

def stage (i) (f : Matrix (V i) (W i) (Stage A i)) : Matrix P.κ Q.κ (Stage A i) :=
  ∑ v, ∑ w, .single (P.block i v) (Q.block i w) (unit l (P.conf i v) (Q.conf i w) * f v w)

def flat (f : ∀ i, Matrix (V i) (W i) (Stage A i)) : Matrix P.κ Q.κ (Legs τ A) := .of fun k k' => .mk fun i => stage l P Q i (f i) k k'

def mat (f : ∀ i, Matrix (V i) (W i) A) : Matrix P.κ Q.κ (Legs τ A) := flat l P Q fun i => (f i).map Rows.scalar

theorem stage_apply (i) (f : Matrix (V i) (W i) (Stage A i)) (k k') : stage l P Q i f k k' =
    ∑ v, ∑ w, if P.block i v = k ∧ Q.block i w = k' then unit l (P.conf i v) (Q.conf i w) * f v w else 0 := by
  simp only [stage, Matrix.sum_apply, Matrix.single_apply]

section
variable {f f' : ∀ i, Matrix (V i) (W i) (Stage A i)} {g : ∀ i, Matrix (U i) (V i) (Stage A i)} {l}

theorem flat_congr (h : ∀ᶠ i in τ.𝒰, f i = f' i) : flat l P Q f = flat l P Q f' := Matrix.ext fun _ _ => mk_eq.2 (h.mono fun _ h => by rw [h])

theorem flat_add : flat l P Q (fun i => f i + f' i) = flat l P Q f + flat l P Q f' :=
  Matrix.ext fun _ _ => mk_congr fun _ => by simp [stage, mul_add, Matrix.single_add, Finset.sum_add_distrib]

theorem flat_mul (c : ∀ᶠ i in τ.𝒰, ∀ u v, g i u v ∈ Rows.lying (Set.range l)ᶜ) : flat l O P g * flat l P Q f = flat l O Q fun i => g i * f i := by
  ext k k'
  simp only [flat, Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum, mk_eq]
  filter_upwards [c, P.inj] with i c inj
  simp only [Finset.sum_apply, Pi.mul_apply, ← Matrix.mul_apply]
  congr! 1
  simp only [stage, Matrix.sum_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [← Matrix.singleAddMonoidHom_apply, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e (p q r s x) : unit l p q * g i u v * (unit l r s * x) = Rows.shift l (.single p q * .single r s) * (g i u v * x) := by
    rw [unit, unit, (Rows.commute_on (c u v) (Rows.shift_mem Set.mem_range_self (.single r s)) disjoint_compl_left).mul_mul_mul_comm, map_mul]
  simp only [Matrix.singleAddMonoidHom_apply, Matrix.mul_sum]
  rw [Fintype.sum_eq_single v fun v' n => Finset.sum_eq_zero fun w _ => ?_]
  · simp only [Matrix.single_mul_single_same, e, Rows.single_mul_single, ite_true]; rfl
  · by_cases b : P.block i v = P.block i v'
    · rw [b, Matrix.single_mul_single_same, e, Rows.single_mul_single, ite_eq_right fun h => n (inj _ _ b h).symm]; simp
    · exact Matrix.single_mul_single_of_ne (h := b) ..

theorem flat_shift (e : Site ↪ Site) : (flat l P Q f).map (shift e) = flat (l.trans e) P Q fun i => (f i).map (Rows.shift e) :=
  Matrix.ext fun _ _ => mk_congr fun _ => by simp [stage_apply, apply_ite (Rows.shift e), unit, Rows.shift_shift]

theorem flat_mem [Fintype Λ] {C : (τ → A) → Prop} [SumClosed C] {T : Finset Site} {S : Set Site} (h : Entries (Sized C T) f) (s : ↑T ⊆ S) (m : ∀ j, l j ∈ S) (k k') :
    flat l P Q f k k' ∈ sized C S := by
  classical
  refine ⟨T ∪ .map l .univ, _, by simpa [s, Set.range_subset_iff], ?_, rfl⟩
  simp only [stage_apply, ← Fintype.sum_prod_type']; simp only [← Finset.sum_filter]
  refine SumClosed.sum (.mono (P.poly.mul Q.poly) (.of_forall fun i => (Finset.card_le_univ _).trans (by simp))) fun y e => ?_
  have (i : τ) : NeZero (τ.N i) := ⟨(τ.N_pos i).ne'⟩
  obtain ⟨z, e⟩ := (skolem (P := fun i (z : _ × _ × Stage A i) => (∃ v w, f i v w = z.2.2) ∧ unit l z.1 z.2.1 * z.2.2 = y i)).1 <|
    e.mono fun _ ⟨_, _, e⟩ => ⟨(_, _, _), ⟨_, _, rfl⟩, e⟩
  refine SumClosed.congr (Sized.mul (P := fun x => ∀ i, x i = 1 ∨ x i = 0) ⟨.of_forall fun _ => Rows.shift_mem (by simp) _, fun _ _ _ => ?_⟩
    ((h _ (e.mono fun _ => And.left)).mono Finset.subset_union_left) fun {u v} a b => ?_) (e.mono fun _ => And.right)
  · simp only [unit, Rows.shift, Rows.Lens.hom_apply, Rows.single_apply]; split_ifs <;> simp
  · exact SumClosed.congr (SumClosed.ite (c := (u · = 1)) fun _ => b) (.of_forall fun i => by grind)
end

variable {f f' : ∀ i, Matrix (V i) (W i) A} {g : ∀ i, Matrix (U i) (V i) A} {l}

theorem mat_congr (h : ∀ᶠ i in τ.𝒰, f i = f' i) : mat l P Q f = mat l P Q f' := flat_congr P Q (h.mono fun _ h => by rw [h])
theorem mat_add : mat l P Q (fun i => f i + f' i) = mat l P Q f + mat l P Q f' := by simp only [mat, ← flat_add, Matrix.map_add _ (map_add _)]
@[simp] theorem mat_zero : mat l P Q (fun _ => 0) = (0 : Matrix _ _ (Legs τ A)) := by simpa using mat_add (l := l) P Q (f := fun _ => 0) (f' := fun _ => (0 : Matrix _ _ A))
theorem mat_neg : mat l P Q (fun i => -f i) = -mat l P Q f := eq_neg_of_add_eq_zero_left (by simp [← mat_add])
theorem mat_sub : mat l P Q (fun i => f i - f' i) = mat l P Q f - mat l P Q f' := by simp only [sub_eq_add_neg, mat_add, mat_neg]
theorem mat_mul : mat l O P g * mat l P Q f = mat l O Q fun i => g i * f i :=
  (flat_mul O P Q (g := fun i => (g i).map Rows.scalar) (.of_forall fun _ _ _ => Rows.scalar_on _)).trans (by simp only [mat, Matrix.map_mul])
theorem mat_shift (e : Site ↪ Site) : (mat l P Q f).map (shift e) = mat (l.trans e) P Q f := by simp [mat, flat_shift, comp_def]

theorem flat_smul (x : ∀ i : τ, Stage A i) (k k') : flat l P Q (fun i => (f i).map (Rows.scalar · * x i)) k k' = mat l P Q f k k' * .mk x :=
  mk_congr fun _ => by simp [stage_apply, Finset.sum_mul, mul_assoc]

theorem mat_smul (x : τ → A) : mat l P Q (fun i => x i • f i) = const x • mat l P Q f := Matrix.ext fun k k' => by
  rw [Matrix.smul_apply, smul_eq_mul, commute_const, const_eq, ← flat_smul, mat]; congr; ext : 3; simp [← map_mul, mul_comm]

theorem _root_.Arakelov.Entries.map {V W A B : τ → Type} [∀ i, Nonempty (A i)] {C : (∀ i, A i) → Prop} {C' : (∀ i, B i) → Prop} {f : ∀ i, Matrix (V i) (W i) (A i)}
    (h : Entries C f) (φ : ∀ i, A i → B i) (m : ∀ {x}, C x → C' fun i => φ i (x i)) [∀ i, AddCommGroup (B i)] [SumClosed C'] : Entries C' fun i => (f i).map (φ i) := fun y e => by
  obtain ⟨z, e⟩ := (skolem (P := fun i z => (∃ v w, f i v w = z) ∧ φ i z = y i)).1 (e.mono fun _ ⟨_, _, e⟩ => ⟨_, ⟨_, _, rfl⟩, e⟩)
  exact SumClosed.congr (m (h z (e.mono fun _ => And.left))) (e.mono fun _ => And.right)

theorem mat_mem [Fintype Λ] {C : (τ → A) → Prop} [SumClosed C] {S : Set Site} (h : Entries C f) (k k') (m : ∀ j, l j ∈ S := by simp) : mat l P Q f k k' ∈ sized C S :=
  flat_mem P Q (T := ∅) (h.map _ .scalar) (by simp) m ..

def entries {V W : Type} {i : τ} (φ : A →+ Matrix V W B) : Stage A i →+ Matrix V W (Stage B i) :=
  .mk' (fun x => .of fun v w => Rows.map ((Matrix.entryAddMonoidHom B v w).comp φ) x) fun _ _ => by ext : 2; simp

theorem lift_stage (φ : ∀ i : τ, Stage A i → Matrix (V i) (W i) (Stage B i)) (x) :
    (.of fun k k' => lift (fun i x => stage l P Q i (φ i x) k k') (.mk x)) = flat l P Q fun i => φ i (x i) := by simp only [lift_mk, flat]

def expand (l : Λ ↪ Site) (P : Place Λ V) (Q : Place Λ W) (φ : ∀ i, A →+ Matrix (V i) (W i) B) : Legs τ A →+ Matrix P.κ Q.κ (Legs τ B) :=
  .mk' (fun x => .of fun k k' => lift (fun i x => stage l P Q i (entries (φ i) x) k k') x)
    (ind fun x => ind fun y => by simp only [← map_add, lift_stage P Q (entries <| φ ·), ← flat_add]; rfl)

theorem expand_mk (φ : ∀ i, A →+ Matrix (V i) (W i) B) (x) : expand l P Q φ (.mk x) = flat l P Q fun i => entries (φ i) (x i) := lift_stage P Q (entries <| φ ·) x

@[simp] theorem expand_const (φ : ∀ i, A →+ Matrix (V i) (W i) B) (x) : expand l P Q φ (const x) = mat l P Q fun i => φ i (x i) := by
  rw [const_eq, expand_mk, mat]; exact flat_congr P Q (.of_forall fun _ => Matrix.ext fun _ _ => Rows.map_scalar ..)

variable {C C' : (τ → A) → Prop} [SumClosed C] [SumClosed C'] {x y : Legs τ A} {S : Set Site}

theorem expand_mul {φ : ∀ i, A →+ Matrix (U i) (V i) B} {ψ : ∀ i, A →+ Matrix (V i) (W i) B} {χ : ∀ i, A →+ Matrix (U i) (W i) B}
    (hx : x ∈ sized C (Set.range l)ᶜ) (hy : y ∈ sized C' S) (h : ∀ {a b}, C a → C' b → ∀ᶠ i in τ.𝒰, φ i (a i) * ψ i (b i) = χ i (a i * b i)) :
    expand l O P φ x * expand l P Q ψ y = expand l O Q χ (x * y) := by
  obtain ⟨⟨T, x, t, hx, rfl⟩, _, y, -, hy, rfl⟩ := hx, hy
  rw [← map_mul, expand_mk, expand_mk, expand_mk, flat_mul O P Q (g := fun i => entries (φ i) (x i)) (hx.1.mono fun _ h _ _ => Rows.map_on (Rows.on_mono h t) _)]
  have (i : τ) : NeZero (τ.N i) := ⟨(τ.N_pos i).ne'⟩
  refine flat_congr O Q ((eventually_forall (a := fun _ => id) (p := fun i (z : Fin 3 → Site → Fin (τ.N i)) =>
    φ i ((x i).row (z 0) (z 1)) * ψ i ((y i).row (z 1) (z 2)) = χ i ((x i).row (z 0) (z 1) * (y i).row (z 1) (z 2)))
      fun _ _ => h (hx.2 ..) (hy.2 ..)).mono fun i k => Matrix.ext fun u w => (Rows.map_mul_eq _ _ _ _ _ fun p q r => ?_).symm)
  exact congr($(k ![p, q, r]) u w).symm

theorem expand_mem [Fintype Λ] {φ : ∀ i, A →+ Matrix (V i) (W i) B} {D : (τ → B) → Prop} [SumClosed D] (hx : x ∈ sized C S)
    (h : ∀ {a}, C a → Entries D fun i => φ i (a i)) (k k') (m : ∀ j, l j ∈ S := by simp) : expand l P Q φ x k k' ∈ sized D S := by
  obtain ⟨T, x, t, hx, rfl⟩ := hx
  refine flat_mem P Q (fun y e => ⟨(e.and hx.1).mono fun _ ⟨⟨_, _, e⟩, h⟩ => e ▸ Rows.map_on h _, fun p q => ?_⟩) t m k k'
  exact h (hx.2 p q) _ (e.mono fun _ ⟨v, w, e⟩ => ⟨v, w, e ▸ rfl⟩)

end Place
end Arakelov
