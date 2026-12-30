import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.IndexMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RiseAndFall

open Filter Topology Matrix Fintype
noncomputable section
namespace TranscendenceDegreeOne.E.Ca.BJ
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
open MumfordTateTateForms (slotwiseTensorAction)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {g δ J i a i' a' x x' z z' : ℕ} [NeZero J] {S C : Type} [CommRing S] {y y' y'' w : Lt} {s t : LetterRow g δ → LetterRow g δ → S} {T : Mx g S} {u : S}
  {X : TensorCoordinates₂ g δ S} {b : Bool} {μ : Fin (g + g) → S} {B : Mx g ℤ}
abbrev MS' (g δ J : ℕ) (S : Type) := Matrix (LetterRow g δ × Fin J) (LetterRow g δ × Fin J) S
theorem rowMatrix_congr (h : ∀ r' r, y'.Has r' → y.Has r → s r' r = t r' r) : (arr y y' s : MS' g δ J S) = arr y y' t := by
  ext r' r; simp only [arr]; split_ifs with q; exacts [h _ _ q.1 q.2.1, rfl]
theorem arrow_mul_arrow_eq_zero (h : w.c < J) (h' : y'.c < J) (n : w.c ≠ y'.c) : (arr w y'' s * arr y y' t : MS' g δ J S) = 0 := by
  ext r r'
  refine Finset.sum_eq_zero fun q _ => ?_
  simp only [arr]; split_ifs with p p'
  exacts [absurd (((of_iff h _).1 p.2.2.2).symm.trans ((of_iff h' _).1 p'.2.2.1)) n, mul_zero _, zero_mul _, zero_mul _]
theorem mul_arrow_apply (M : MS' g δ J S) (r' r) : (M * arr y y' t : MS' g δ J S) r' r =
    if y.Has r.1 ∧ r.2 = Fin.ofNat J y.c then ∑ ρ, if y'.Has ρ then M r' (ρ, Fin.ofNat J y'.c) * t ρ r.1 else 0 else 0 := by
  rw [mul_apply, sum_prod_type]
  split_ifs with q
  · refine Finset.sum_congr rfl fun ρ _ => (Finset.sum_eq_single (Fin.ofNat J y'.c) (fun d _ n => ?_) (by simp)).trans ?_
    · rw [arr, if_neg fun o => n o.2.2.1, mul_zero]
    · simp only [arr, q, and_true, mul_ite, mul_zero]
  · exact Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun d _ => by rw [arr, if_neg fun o => q ⟨o.2.1, o.2.2.2⟩, mul_zero]
theorem arrow_mul_apply (M : MS' g δ J S) (r' r) : (arr y y' t * M : MS' g δ J S) r' r =
    if y'.Has r'.1 ∧ r'.2 = Fin.ofNat J y'.c then ∑ ρ, if y.Has ρ then t r'.1 ρ * M (ρ, Fin.ofNat J y.c) r else 0 else 0 := by
  rw [mul_apply, sum_prod_type]
  split_ifs with q
  · refine Finset.sum_congr rfl fun ρ _ => (Finset.sum_eq_single (Fin.ofNat J y.c) (fun d _ n => ?_) (by simp)).trans ?_
    · rw [arr, if_neg fun o => n o.2.2.2, zero_mul]
    · simp only [arr, q, and_true, true_and, ite_mul, zero_mul]
  · exact Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun d _ => by rw [arr, if_neg fun o => q ⟨o.1, o.2.2.1⟩, zero_mul]
theorem arrowMatrix_mul : (arr y' y'' s * arr y y' t : MS' g δ J S) = arr y y'' fun r' r => ∑ ρ, if y'.Has ρ then s r' ρ * t ρ r else 0 := by
  ext r' r
  rw [mul_arrow_apply, arr]
  by_cases p : y''.Has r'.1 ∧ r'.2 = Fin.ofNat J y''.c
  · simp only [p, true_and]
    exact if_congr .rfl (Finset.sum_congr rfl fun ρ _ => if_ctx_congr .rfl (fun o => by rw [arr, if_pos ⟨p.1, o, p.2, rfl⟩]) fun _ => rfl) rfl
  · rw [if_neg (fun o : _ ∧ _ ∧ _ ∧ _ => p ⟨o.1, o.2.2.1⟩), Finset.sum_eq_zero fun ρ _ => by rw [arr, if_neg (fun o : _ ∧ _ ∧ _ ∧ _ => p ⟨o.1, o.2.2.1⟩), zero_mul, ite_self], ite_self]
def wt (T : Mx g S) (o o' : Option (Fin (g + g))) : S := o.elim (o'.elim 1 fun _ => 0) fun a => o'.elim 0 (T a)
def tk (T : Mx g S) (u : S) (r r' : LetterRow g δ) : S := if r.2 = r'.2 then u ^ (r.2 : ℕ) * ∏ s, wt T (r.1 s) (r'.1 s) else 0
theorem nilpotentPart_tensor_identity (r r' : LetterRow g δ) (q : Fin J) : (tens (C := C) T u).a (r, q) (r', q) = tk T u r r' := by simp [tens, Aff.lin, tk, wt]
theorem tensor_rowMatrix : ((tens (C := C) T u).a * arr y y' t : MS' g δ J S) = arr y' y' (tk T u) * arr y y' t := by
  ext r' r
  simp only [mul_arrow_apply]
  refine if_congr .rfl (Finset.sum_congr rfl fun ρ _ => if_ctx_congr .rfl (fun o => congrArg (· * _) ?_) fun _ => rfl) rfl
  rw [arr]; split_ifs with p
  · rw [← p.2.2.1]; exact nilpotentPart_tensor_identity _ _ _
  · exact by_contra fun n => p ⟨(tens_ne n).2.2 o, o, (tens_ne (y := y) n).1, rfl⟩
theorem arrow_mul_tensor : (arr y y' t * (tens (C := C) T u).a : MS' g δ J S) = arr y y' t * arr y y (tk T u) := by
  ext r' r
  simp only [arrow_mul_apply]
  refine if_congr .rfl (Finset.sum_congr rfl fun ρ _ => if_ctx_congr .rfl (fun o => congrArg (_ * ·) ?_) fun _ => rfl) rfl
  rw [arr]; split_ifs with p
  · rw [← p.2.2.2]; exact nilpotentPart_tensor_identity _ _ _
  · exact by_contra fun n => p ⟨o, (tens_ne n).2.1 o, rfl, (tens_ne (y := y) n).1.symm⟩
abbrev OperatorSpace₂ (g : ℕ) := Option (Fin (g + g))
def hi (τ : Fin (2 * δ) → Fin (g + g)) (o : OperatorSpace₂ g) : Fin (2 * δ + 1) → OperatorSpace₂ g := Fin.snoc (α := fun _ => OperatorSpace₂ g) (fun s => some (τ s)) o
def lo (δ : ℕ) (o : OperatorSpace₂ g) : Fin (2 * δ + 1) → OperatorSpace₂ g := Fin.cons o fun _ => none
def kx (X : TensorCoordinates₂ g δ S) (r' r : LetterRow g δ) : S := ∑ τ, X τ * if r'.1 (Fin.last _) = r.1 0 ∧ ∀ s, r'.1 s.castSucc = some (τ s) then 1 else 0
theorem hi_iff {f : Fin (2 * δ + 1) → OperatorSpace₂ g} {τ o} : (f (Fin.last _) = o ∧ ∀ s, f s.castSucc = some (τ s)) ↔ f = hi τ o :=
  ⟨fun h => funext fun s => s.lastCases (by simp [hi, h.1]) fun s => by simp [hi, h.2], fun h => by simp [h, hi]⟩
theorem hi_inj {τ τ' : Fin (2 * δ) → Fin (g + g)} {o o'} : hi τ o = hi τ' o' ↔ o = o' ∧ τ = τ' := by
  rw [← hi_iff]; simp [hi, funext_iff]
theorem has_hi (h : i ≤ 1) {r : LetterRow g δ} : Lt.Has ⟨2 * δ + i, a, x⟩ r ↔ (r.2 : ℕ) = a ∧ ∃ τ o, r.1 = hi τ o ∧ (o.isSome ↔ 0 < i) :=
  and_congr .rfl ⟨fun q => ⟨fun s => (r.1 s.castSucc).get ((q _).2 (by have := s.2; simp; omega)), _, hi_iff.1 ⟨rfl, by simp⟩, by simpa using q (Fin.last _)⟩,
    fun ⟨τ, o, e, q⟩ s => s.lastCases (by simpa [e, hi] using q) fun s => by have := s.2; simp [e, hi]; omega⟩
theorem has_lo (h : i ≤ 1) {r : LetterRow g δ} : Lt.Has ⟨i, a, x⟩ r ↔ (r.2 : ℕ) = a ∧ ∃ o, r.1 = lo δ o ∧ (o.isSome ↔ 0 < i) :=
  and_congr .rfl ⟨fun q => ⟨r.1 0, funext fun s => s.cases rfl fun s => by
      have := (q s.succ).not.2 (by simp; omega)
      simpa [lo] using this, by simpa using q 0⟩,
    fun ⟨o, e, q⟩ s => s.cases (by simpa [e, lo] using q) fun s => by simp [e, lo]; omega⟩
theorem sumL (h : i ≤ 1) {d d' : Fin (2 * δ + 1)} (e : (d' : ℕ) = a) {o : OperatorSpace₂ g} (q : o.isSome ↔ 0 < i) (f : LetterRow g δ → S) :
    (∑ ρ, if Lt.Has ⟨2 * δ + i, a, x⟩ ρ then f ρ * kx X ρ (lo δ o, d) else 0) = ∑ τ, f (hi τ o, d') * X τ := by
  simp only [kx, hi_iff, Finset.mul_sum, show ∀ (p : Prop) [Decidable p] (F : (Fin (2 * δ) → Fin (g + g)) → S), (if p then ∑ τ, F τ else 0) = ∑ τ, if p then F τ else 0 from
    fun p _ F => by split_ifs <;> simp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => (Finset.sum_eq_single (hi τ o, d') (fun ρ _ n => ?_) (by simp)).trans ?_
  · split_ifs with p p'
    exacts [absurd (Prod.ext p' (Fin.ext (p.1.trans e.symm))) n, by simp, rfl]
  · rw [if_pos ((has_hi h).2 ⟨e, τ, o, rfl, q⟩), if_pos (by rfl), mul_one]
theorem sumR (h : i ≤ 1) {d d' : Fin (2 * δ + 1)} (e : (d : ℕ) = a) {o : OperatorSpace₂ g} (q : o.isSome ↔ 0 < i) (f : LetterRow g δ → S) (τ) :
    (∑ ρ, if Lt.Has ⟨i, a, x⟩ ρ then kx X (hi τ o, d') ρ * f ρ else 0) = X τ * f (lo δ o, d) := by
  simp only [kx, hi_iff, hi_inj]
  refine (Finset.sum_eq_single (lo δ o, d) (fun ρ _ n => ?_) (by simp)).trans ?_
  · split_ifs with p
    · obtain ⟨p, o', e', -⟩ := (has_lo h).1 p
      rw [Finset.sum_eq_zero fun _ _ => by
        rw [if_neg fun k => n (Prod.ext (e'.trans (congrArg _ (by simpa [e', lo] using k.1.symm))) (Fin.ext (p.trans e.symm))), mul_zero], zero_mul]
    · rfl
  · rw [if_pos ((has_lo h).2 ⟨e, o, rfl, q⟩)]; simp [lo]
def ph (μ : Fin (g + g) → S) (o o' : OperatorSpace₂ g) : S := ∑ b, if o' = none ∧ o = some b then μ b else 0
theorem fill_hi (τ τ' o o') (d d' : Fin (2 * δ + 1)) : fill μ (hi τ o, d) (hi τ' o', d') = if τ = τ' then ph μ o o' else 0 := by
  have : ∀ b, update (hi τ' o') (Fin.last _) (some b) = hi τ' (some b) := fun b => by unfold hi; convert Fin.update_snoc_last (α := fun _ => OperatorSpace₂ g) o' (fun s => some (τ' s)) (some b)
  rw [fill, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun s _ => by simp [hi], zero_add]
  simp only [this, hi_inj, ph]
  split_ifs with q <;> simp [q, hi]
theorem fill_lo (o o') (d d' : Fin (2 * δ + 1)) : fill μ (lo δ o, d) (lo δ o', d') = ph μ o o' := by
  rw [fill, Fin.sum_univ_succ, Finset.sum_eq_zero (s := .univ) (f := fun s : Fin (2 * δ) => _) fun s _ => Finset.sum_eq_zero fun b _ => if_neg fun k => by
    simpa [lo] using congrFun k.2 s.succ, add_zero]
  simp [lo, ph]
def kb (b : Bool) (X : TensorCoordinates₂ g δ S) : LetterRow g δ → LetterRow g δ → S := cond b (kx X) fun r' r => if r' = r then 1 else 0
def nm (J : ℕ) [NeZero J] (b : Bool) (i a x x' : ℕ) (X : TensorCoordinates₂ g δ S) : MS' g δ J S := arr ⟨i, a, x⟩ ⟨2 * cond b δ 0 + i, cond b δ 0 + a, x'⟩ (kb b X)
theorem sq_f {r' r : LetterRow g δ} (p : y'.Has r') (q : y.Has r) : (∑ ρ, if y.Has ρ then s r' ρ * kb false X ρ r else 0) = s r' r ∧
    (∑ ρ, if y'.Has ρ then kb false X r' ρ * s ρ r else 0) = s r' r :=
  ⟨(Finset.sum_eq_single r (fun ρ _ n => by simp [kb, n]) (by simp)).trans (by simp [kb, q]),
    (Finset.sum_eq_single r' (fun ρ _ n => by simp [kb, n.symm]) (by simp)).trans (by simp [kb, p])⟩
theorem nilpotentPart_matrix_tensor (h : i ≤ 1) : (tens (C := C) T u).a * nm J b i a x x' X = nm J b i a x x' (u ^ δ • slotwiseTensorAction (fun _ => T) X) * (tens (C := C) T u).a := by
  rw [nm, nm, tensor_rowMatrix, arrow_mul_tensor, arrowMatrix_mul, arrowMatrix_mul]
  refine rowMatrix_congr fun ⟨r', d'⟩ ⟨r, d⟩ p q => ?_
  cases b
  · simp only [cond, mul_zero, zero_add] at p ⊢
    exact (sq_f (y := ⟨i, a, x'⟩) p q).1.trans (sq_f (y' := ⟨i, a, x⟩) p q).2.symm
  obtain ⟨p, τ, o', rfl : r' = _, p'⟩ := (has_hi h).1 p
  obtain ⟨q, o, rfl : r = _, q'⟩ := (has_lo h).1 q
  refine (sumL h p q' _).trans (.trans ?_ (sumR h q p' _ τ).symm)
  simp only [tk, if_true, Pi.smul_apply, slotwiseTensorAction, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, show (d' : ℕ) = δ + d from p.trans (congrArg _ q.symm)]
  simp [hi, lo, show ∀ a b, wt T (some a) (some b) = T a b from fun _ _ => rfl, show wt T none none = 1 from rfl]
  ring
abbrev fk (B : Mx g ℤ) (μ : Fin (g + g) → S) (r' r : LetterRow g δ) : S := fill μ r' r + fill (μ ᵥ* B.map (↑)) r r'
theorem arrow_mul_matrix_intertwine (h : i ≤ 1) (h' : i' ≤ 1) (ha : a ≤ δ) (ha' : a' ≤ δ) :
    arr ⟨2 * cond b δ 0 + i, cond b δ 0 + a, x'⟩ ⟨2 * cond b δ 0 + i', cond b δ 0 + a', z'⟩ (fk B μ) * nm J b i a x x' X =
      nm J b i' a' z z' X * arr ⟨i, a, x⟩ ⟨i', a', z⟩ (fk B μ) := by
  rw [nm, nm, arrowMatrix_mul, arrowMatrix_mul]
  refine rowMatrix_congr fun ⟨r', d'⟩ ⟨r, d⟩ p q => ?_
  cases b
  · simp only [cond, mul_zero, zero_add] at p ⊢
    exact (sq_f (y := ⟨i, a, x'⟩) p q).1.trans (sq_f (y' := ⟨i', a', z⟩) p q).2.symm
  obtain ⟨p, τ, o', rfl : r' = _, p'⟩ := (has_hi h').1 p
  obtain ⟨q, o, rfl : r = _, q'⟩ := (has_lo h).1 q
  refine (sumL (d' := ⟨δ + a, by omega⟩) h rfl q' _).trans (.trans ?_ (sumR (d := ⟨a', by omega⟩) h' rfl p' _ τ).symm)
  simp [fk, fill_hi, fill_lo, add_mul, mul_add, Finset.sum_add_distrib, mul_comm]
theorem nilpotent_commute_matrix {q : SignedMove} (h : x < J) (h' : x' < J) (o : ∀ t ∈ q, (t.2.1.c < J ∧ t.2.2.c < J) ∧ t.2.2.c ≠ x ∧ t.2.1.c ≠ x') : Commute (q.nil B μ) (nm J b i a x x' X) :=
  Commute.list_sum_left _ _ fun _ m' => by
    obtain ⟨t, m, rfl⟩ := List.mem_map.1 m'
    exact Commute.smul_left ((arrow_mul_arrow_eq_zero (o t m).1.1 h' (o t m).2.2).trans (arrow_mul_arrow_eq_zero h (o t m).1.2 (o t m).2.1.symm).symm) _
theorem nil_two (h : i ≤ 1) (h' : i' ≤ 1) (ha : a ≤ δ) (ha' : a' ≤ δ) (l : ∀ t ∈ [x, x', z, z'], t < J) (n : [x, x', z, z'].Nodup) :
    Commute (SignedMove.nil [(1, ⟨2 * cond b δ 0 + i, cond b δ 0 + a, x'⟩, ⟨2 * cond b δ 0 + i', cond b δ 0 + a', z'⟩), (1, ⟨i, a, x⟩, ⟨i', a', z⟩)] B μ)
      (nm J b i a x x' X + nm J b i' a' z z' X) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at l n
  have e := arrow_mul_matrix_intertwine (J := J) (b := b) (x := x) (x' := x') (z := z) (z' := z') (B := B) (μ := μ) (X := X) h h' ha ha'
  simp only [SignedMove.nil, List.map, List.sum_cons, List.sum_nil, one_smul, add_zero]
  change _ * _ = _ * _
  simp only [mul_add, add_mul, e]
  simp only [nm]
  rw [arrow_mul_arrow_eq_zero (w := ⟨_, _, x⟩) (y' := ⟨_, _, x'⟩) l.1 l.2.1 n.1.1, arrow_mul_arrow_eq_zero (w := ⟨_, _, x'⟩) (y' := ⟨_, _, z'⟩) l.2.1 l.2.2.2 n.2.1.2,
    arrow_mul_arrow_eq_zero (w := ⟨_, _, x⟩) (y' := ⟨_, _, z'⟩) l.1 l.2.2.2 n.1.2.2, arrow_mul_arrow_eq_zero (w := ⟨_, _, x⟩) (y' := ⟨_, _, z'⟩) l.1 l.2.2.2 n.1.2.2,
    arrow_mul_arrow_eq_zero (w := ⟨_, _, z⟩) (y' := ⟨_, _, z'⟩) l.2.2.1 l.2.2.2 n.2.2.1, arrow_mul_arrow_eq_zero (w := ⟨_, _, x⟩) (y' := ⟨_, _, z⟩) l.1 l.2.2.1 n.1.2.1]
  simp

end TranscendenceDegreeOne.E.Ca.BJ
