import Gln.GaussianModel.Arakelov.MatrixModules.FreeModules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Legs
open Maass (Scale)
open GaussianFoundations (Site)
open scoped Kronecker
variable {τ : Scale} {A B G Λ Λ' : Type} [CommRing A] [CommRing B] [AddCommGroup G] {U V W V' W' : τ → Type}

instance instNeZeroNatN_gaussianModel (i : τ) : NeZero (τ.N i) := ⟨(τ.N_pos i).ne'⟩

namespace Entries
variable {P Q R : (τ → A) → Prop} {f f' : ∀ i, Matrix (V i) (W i) A} {g : ∀ i, Matrix (V' i) (W' i) A} {x : τ → A}

theorem imp (h : Entries P f) (m : ∀ {x}, P x → Q x) : Entries Q f := fun _ e => m (h _ e)
theorem congr (h : Entries P f) (e : ∀ᶠ i in τ.𝒰, f i = f' i) : Entries P f' := fun _ k => h _ (k.mp (e.mono fun _ e => e ▸ id))
theorem submatrix (h : Entries P f) (u : ∀ i, V' i → V i) (v : ∀ i, W' i → W i) : Entries P fun i => (f i).submatrix (u i) (v i) :=
  fun _ k => h _ (k.mono fun _ ⟨_, _, e⟩ => ⟨_, _, e⟩)
theorem transpose (h : Entries P f) : Entries P fun i => (f i).transpose := fun _ k => h _ (k.mono fun _ ⟨_, _, e⟩ => ⟨_, _, e⟩)
theorem iff_each : Entries P f ↔ Each P fun i (p : V i × W i) => f i p.1 p.2 := by simp [Entries, Each]

theorem cases {ι : Type} [Finite ι] {V W : ι → τ → Type} {f : ∀ j i, Matrix (V j i) (W j i) A} (h : ∀ j, Entries P (f j))
    (e : ∀ i u v, ∃ j u' v', f j i u' v' = g i u v) : Entries P g := fun _ k =>
  (Ultrafilter.eventually_exists_iff.1 (k.mono fun i ⟨u, v, k⟩ => k ▸ e i u v)).elim (h · _)

theorem fromCols {g : ∀ i, Matrix (V i) (W' i) A} (h : Entries P f) (k : Entries P g) : Entries P fun i => (f i).fromCols (g i) := fun _ e =>
  (Ultrafilter.eventually_or.1 (e.mono fun _ => by rintro ⟨u, v | v, e⟩; exacts [.inl ⟨u, v, e⟩, .inr ⟨u, v, e⟩])).elim (h _) (k _)

theorem fromRows {g : ∀ i, Matrix (V' i) (W i) A} (h : Entries P f) (k : Entries P g) : Entries P fun i => (f i).fromRows (g i) := by
  simpa [Matrix.transpose_fromCols] using (h.transpose.fromCols k.transpose).transpose

theorem map₂ [SumClosed R] {U' : τ → Type} {m : ∀ i, Matrix (U i) (U' i) A} (h : Entries P f) (k : Entries Q g) (φ : A → A → A)
    (c : ∀ {x y}, P x → Q y → R fun i => φ (x i) (y i)) (e : ∀ i u v, ∃ a b c d, φ (f i a b) (g i c d) = m i u v) : Entries R m := fun y n => by
  obtain ⟨z, n⟩ := (skolem (P := fun i (z : A × A) => (∃ a b, f i a b = z.1) ∧ (∃ a b, g i a b = z.2) ∧ φ z.1 z.2 = y i)).1 <|
    n.mono fun i ⟨u, v, n⟩ => have ⟨_, _, _, _, e⟩ := e i u v; ⟨(_, _), ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, e.trans n⟩
  simp only [eventually_and] at n
  exact SumClosed.congr (c (h _ n.1) (k _ n.2.1)) n.2.2

theorem kronecker [SumClosed R] (h : Entries P f) (k : Entries Q g) (c : ∀ {x y}, P x → Q y → R fun i => x i * y i) : Entries R fun i => f i ⊗ₖ g i :=
  h.map₂ k (· * ·) c fun _ _ _ => ⟨_, _, _, _, rfl⟩

theorem mul [SumClosed R] [∀ i, Fintype (W i)] {g : ∀ i, Matrix (W i) (U i) A} (h : Entries P f) (k : Entries Q g) (p : τ.Poly fun i => Fintype.card (W i))
    (c : ∀ {x y}, P x → Q y → R fun i => x i * y i) : Entries R fun i => f i * g i := fun y n => by
  obtain ⟨z, n⟩ := (skolem (P := fun i (z : W i → A) => (∃ u v, z = fun w => f i u w * g i w v) ∧ ∑ w, z w = y i)).1 <| n.mono fun _ ⟨u, v, n⟩ => ⟨_, ⟨u, v, rfl⟩, n⟩
  refine SumClosed.congr (SumClosed.long_sum p fun _ e => h.kronecker k c _ ?_) (n.mono fun _ => And.right)
  filter_upwards [n, e] with i ⟨⟨u, v, n⟩, _⟩ ⟨w, e⟩ using ⟨(u, w), (w, v), (congrFun n w).symm.trans e⟩

variable [SumClosed P]

theorem of_zero (h : Entries P f) (e : ∀ᶠ i in τ.𝒰, 0 = x i ∨ ∃ u v, f i u v = x i) : P x := (Ultrafilter.eventually_or.1 e).elim (SumClosed.congr SumClosed.zero) (h x)

theorem mono (h : Entries P f) (e : ∀ i u v, 0 = g i u v ∨ ∃ u' v', f i u' v' = g i u v) : Entries P g := fun _ k => h.of_zero (k.mono fun i ⟨u, v, k⟩ => k ▸ e i u v)

theorem const (h : P x) (e : ∀ i u v, f i u v = 0 ∨ f i u v = x i) : Entries P f := fun y k =>
  (Ultrafilter.eventually_or.1 (k.mono fun i ⟨u, v, k⟩ => (e i u v).imp (·.symm.trans k) (·.symm.trans k))).elim (SumClosed.congr SumClosed.zero) (SumClosed.congr h)

theorem zero : Entries P fun i => (0 : Matrix (V i) (W i) A) := const SumClosed.zero fun _ _ _ => .inl rfl
theorem one [∀ i, DecidableEq (V i)] (h : P fun _ => 1) : Entries P fun i => (1 : Matrix (V i) (V i) A) := const h fun _ _ _ => (ite_eq_or_eq ..).symm
theorem add (h : Entries P f) (k : Entries P f') : Entries P fun i => f i + f' i := h.map₂ k (· + ·) SumClosed.add fun _ _ _ => ⟨_, _, _, _, rfl⟩
theorem sub (h : Entries P f) (k : Entries P f') : Entries P fun i => f i - f' i := h.map₂ k (· - ·) SumClosed.sub fun _ _ _ => ⟨_, _, _, _, rfl⟩
theorem neg (h : Entries P f) : Entries P fun i => -f i := h.map (fun _ => Neg.neg) SumClosed.neg
theorem smul (h : Entries Q f) (c : ∀ {y}, Q y → P fun i => x i * y i) : Entries P fun i => x i • f i := h.map (x · * ·) c

end Entries

theorem Forms.mul_mem (C : Forms τ A G) {a b c x y} (h : C.deg a x) (k : C.deg b y) (e : a + b = c := by degrees) : C.deg c fun i => x i * y i := e ▸ C.mul h k

theorem Forms.pow_mem (C : Forms τ A G) {a x} (h : C.deg a x) (n : ℕ) : C.deg (n • a) (x · ^ n) := by
  induction n with
  | zero => simpa using C.one
  | succ n k => simpa only [pow_succ, succ_nsmul] using C.mul k h

theorem Entries.cast {C : Forms τ A G} {a b} {f : ∀ i, Matrix (V i) (W i) A} (h : Entries (C.deg a) f) (e : a = b := by degrees) : Entries (C.deg b) f := e ▸ h

theorem Entries.comp [Fintype Λ] [∀ i, Fintype (V i)] {C : Forms τ A G} {a b c} {f : ∀ i, Matrix (U i) (V i) A} {g : ∀ i, Matrix (V i) (W i) A}
    (h : Entries (C.deg a) f) (P : Place Λ V) (k : Entries (C.deg b) g) (e : a + b = c := by degrees) : Entries (C.deg c) fun i => f i * g i :=
  h.mul k P.poly (C.mul_mem · · e)

namespace Rows
variable {n : Type}
open scoped Classical

theorem shift_single (e : Λ' ↪ Λ) (p q : Λ' → n) (x) : (shift e (single p q : Rows _ A)).row x = if x ∘ e = p then .single (extend e q x) 1 else 0 := by
  simp only [shift, Lens.hom_row, single, lens]; split_ifs <;> simp

theorem single_elim (p q : Λ → n) (p' q' : Λ' → n) : (single (Sum.elim p p') (Sum.elim q q') : Rows _ A) = shift .inl (single p q) * shift .inr (single p' q') := ext fun x => by
  have a : extend Sum.inr q' (extend Sum.inl q x) = Sum.elim q q' := by
    ext (s | s)
    · rw [extend_apply' _ _ _ (by simp)]; exact Sum.inl_injective.extend_apply ..
    · exact Sum.inr_injective.extend_apply ..
  have b : x = Sum.elim p p' ↔ x ∘ Embedding.inl = p ∧ x ∘ Embedding.inr = p' := by simp [funext_iff]
  rw [mul_row, shift_single]
  by_cases h : x ∘ Embedding.inl = p
  · simp only [h, ite_true, Finsupp.linearCombination_single, shift_single, extend_comp_of_ne (e := .inl) (e' := .inr) (fun _ _ => Sum.inl_ne_inr), one_smul]
    simp only [single, b, h, true_and, ← a]; congr
  · simp only [single, b, h]; simp

theorem shift_equiv (e : Λ' ≃ Λ) (p q : Λ → n) : shift e.toEmbedding (single (p ∘ e) (q ∘ e) : Rows _ A) = single p q := ext fun x => by
  have : extend e (q ∘ e) x = q := e.surjective.injective_comp_right (extend_comp e.injective ..)
  rw [shift_single]; simp [single, this, e.surjective.injective_comp_right.eq_iff]

def ofMatrix {α : Type} [Fintype α] [DecidableEq α] : Matrix α α A ≃+* Rows α A where
  toFun f := ⟨fun x => Finsupp.equivFunOnFinite.symm (f x)⟩
  invFun f := .of (f.row ·)
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rw [mul_apply _ _ _ _ (Finset.subset_univ _)]; rfl

theorem shift_apply (e : Λ' ↪ Λ) (f : Rows (Λ' → n) A) (x p q) : (shift e f).row ((lens e).put x p) ((lens e).put x q) = f.row p q := by
  simp [shift, Lens.hom_apply, -lens_put, -lens_get]

theorem shift_injective [Nonempty n] (e : Λ' ↪ Λ) : Injective (shift e : Rows (Λ' → n) A → _) := fun f g h => by
  ext p q; rw [← shift_apply e f (Classical.arbitrary _), h, shift_apply]

end Rows

namespace Place
variable [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V' i)] [∀ i, Fintype (W' i)] (P : Place Λ V) (Q : Place Λ W) (P' : Place Λ' V') (Q' : Place Λ' W')

abbrev reindex (e : Λ' ≃ Λ) : Place Λ' V := ⟨P.κ, P.block, (P.conf · · ∘ e), P.inj.mono fun _ h _ _ a b => h _ _ a (e.surjective.injective_comp_right b)⟩

theorem flat_reindex (e : Λ' ≃ Λ) (l) (f : ∀ i, Matrix (V i) (W i) (Stage A i)) : flat (e.toEmbedding.trans l) (P.reindex e) (Q.reindex e) f = flat l P Q f := by
  simp only [flat, stage, unit, ← Rows.shift_shift, Rows.shift_equiv]

theorem flat_flat (l : Λ ⊕ Λ' ↪ Site) (f : ∀ i, Matrix (V i × V' i) (W i × W' i) (Stage A i)) (k n) : flat l (P.prod P') (Q.prod Q') f k n =
    flat (.trans .inl l) P Q (fun i => .of fun v w => stage (.trans .inr l) P' Q' i ((f i).submatrix (v, ·) (w, ·)) k.2 n.2) k.1 n.1 := mk_congr fun i => by
  simp only [stage_apply, Fintype.sum_prod_type, Matrix.of_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ => ?_)
  by_cases P.block i v = k.1 <;> by_cases Q.block i w = n.1 <;> simp [*, Prod.ext_iff, Finset.mul_sum, unit, Rows.single_elim, Rows.shift_shift, mul_assoc]

theorem mat_kronecker (l : Λ ⊕ Λ' ↪ Site) (f : ∀ i, Matrix (V i) (W i) A) (g : ∀ i, Matrix (V' i) (W' i) A) :
    mat l (P.prod P') (Q.prod Q') (fun i => f i ⊗ₖ g i) = mat (.trans .inl l) P Q f ⊗ₖ mat (.trans .inr l) P' Q' g := Matrix.ext fun k n => by
  refine (flat_flat ..).trans (.trans ?_ (flat_smul P Q ..))
  congr; ext i v w : 3
  simp [stage_apply, Finset.mul_sum, (Rows.commute_scalar _ (f i v w)).left_comm]

end Place

namespace Legs
variable [Fintype Λ] [DecidableEq Λ] (l : Λ ↪ Site) {f g : ∀ i : τ, Matrix (Λ → Fin (τ.N i)) (Λ → Fin (τ.N i)) A}

def ofMatrix : (∀ i : τ, Matrix (Λ → Fin (τ.N i)) (Λ → Fin (τ.N i)) A) →+* Legs τ A :=
  mk.comp (.pi fun i => ((Rows.shift l).comp Rows.ofMatrix.toRingHom).comp (Pi.evalRingHom _ i))

theorem ofMatrix_apply : ofMatrix l f = mk fun i => Rows.shift l (Rows.ofMatrix (f i)) := rfl
theorem ofMatrix_eq : ofMatrix l f = ofMatrix l g ↔ ∀ᶠ i in τ.𝒰, f i = g i := by simp [ofMatrix_apply, mk_eq, (Rows.shift_injective l).eq_iff]
theorem shift_ofMatrix (e) : shift e (ofMatrix l f) = ofMatrix (l.trans e) f := mk_congr fun _ => Rows.shift_shift ..

theorem mat_full (k n) : Place.mat l (.full τ Λ) (.full τ Λ) f k n = ofMatrix l f := mk_congr fun i => by
  have (a : A) : Rows.scalar a = Rows.shift (n := Fin (τ.N i)) l (Rows.scalar a) := by simp
  simp only [Place.stage_apply, and_self, ite_true, Place.unit, Matrix.map_apply, this, ← map_mul, ← map_sum]
  refine congrArg (Rows.shift l) ?_
  ext x y
  simp [← (Rows.commute_scalar _ _).eq, Rows.mul_row, Rows.single_apply, ite_and]; rfl

theorem ofMatrix_smul (x : τ → A) : ofMatrix l (fun i => x i • f i) = const x * ofMatrix l f := by
  simp only [← mat_full l () (), Place.mat_smul]; rfl

theorem ofMatrix_mem {P : (τ → A) → Prop} [SumClosed P] {S : Set Site} (h : Entries P f) (m : ∀ j, l j ∈ S := by simp) : ofMatrix l f ∈ sized P S :=
  mat_full l (f := f) () () ▸ Place.mat_mem _ _ h _ _ m

theorem exists_ofMatrix {P : (τ → A) → Prop} [SumClosed P] {x} (h : x ∈ sized P (.range l)) : ∃ f, Entries P f ∧ ofMatrix l f = x := by
  obtain ⟨T, x, s, h, rfl⟩ := h
  obtain ⟨f, e⟩ := (skolem (P := fun i f => Rows.shift l (Rows.ofMatrix f) = x i)).1 <| h.1.mono fun i m => by
    obtain ⟨f, e⟩ := Rows.on_mono m s
    refine ⟨Rows.ofMatrix.symm (Rows.shift (Equiv.ofInjective l l.injective).symm.toEmbedding f), ?_⟩
    rw [← e, RingEquiv.apply_symm_apply, Rows.shift_shift]; congr 2; ext; simp [Equiv.apply_ofInjective_symm]
  refine ⟨f, fun y k => ?_, mk_eq.2 e⟩
  simp only [skolem] at k
  obtain ⟨p, q, k⟩ := k
  exact SumClosed.congr (h.2 (fun i => (Rows.lens l).put 0 (p i)) fun i => (Rows.lens l).put 0 (q i)) ((e.and k).mono fun _ e => by rw [← e.1, Rows.shift_apply]; exact e.2)

theorem exists_legs {ι : Type} [Finite ι] {P : ι → (τ → A) → Prop} [∀ j, SumClosed (P j)] {x : ι → Legs τ A} {S} (h : ∀ j, x j ∈ sized (P j) S) :
    ∃ (n : ℕ) (l : Fin n ↪ Site) (f : ι → _), (∀ s, l s ∈ S) ∧ ∀ j, Entries (P j) (f j) ∧ ofMatrix l (f j) = x j := by
  choose T s h using fun j => exists_finset (h j)
  obtain ⟨n, l, e⟩ := (Set.finite_iUnion fun j => (T j).finite_toSet).fin_embedding
  choose f k using fun j => exists_ofMatrix l (sized_mono (h j) (e ▸ Set.subset_iUnion (fun j => (T j : Set Site)) j))
  exact ⟨n, l, f, fun j => Set.iUnion_subset s (e.le ⟨j, rfl⟩), k⟩

end Legs
end Arakelov
