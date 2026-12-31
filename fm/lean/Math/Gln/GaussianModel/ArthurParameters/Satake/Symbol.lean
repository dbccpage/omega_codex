import Gln.GaussianModel.ArthurParameters.Satake.QuasiMinuscule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι m n m' n' y y' R : Type} {B : Type*} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype m']
  [DecidableEq m'] [Fintype n'] [DecidableEq n'] [Fintype y] [DecidableEq y] [Fintype y'] [DecidableEq y'] [CommRing R] [AddCommGroup B] [Module ℂ B]
  {l : Level C} {V : Rep C m} {W : Rep C n} {V' : Rep C m'} {W' : Rep C n'} {Y : Rep C y} {Y' : Rep C y'} {i j : ℤ} {q : ℕ}

def mix (A : Matrix y' y ℂ) (F : y → B) (k : y') : B := ∑ j, A k j • F j

variable (l V W Y) in
structure IsSymbol (d : ℤ) (F : y → Matrix n m (Frac ι)) : Prop where
  mem (k a b) : F k a b ∈ forms ι (ht (V.wt b) + d - ht (W.wt a) - ht (Y.wt k))
  comm (k) : ∑ j, l.op Y k j • F j = F k * l.op V - l.op W * F k

theorem sum_both {X : Type*} [AddCommGroup X] [Module R X] (A : Matrix y y R) (A' : Matrix y' y' R) (F : y × y' → X) (k) :
    ∑ j, both A A' k j • F j = ∑ j, A k.1 j • F (j, k.2) + ∑ j, A' k.2 j • F (k.1, j) := by
  simp [both_apply, add_smul, Finset.sum_add_distrib, Fintype.sum_prod_type]

namespace IsSymbol
variable {F : y → Matrix n m (Frac ι)} (h : IsSymbol l V W Y i F)
include h

theorem map {A} (a : Y.Maps Y' A) : IsSymbol l V W Y' i (mix A F) where
  mem k c b := by
    rw [mix, Matrix.sum_apply]; refine sum_mem fun j _ => ?_
    by_cases z : A k j = 0; simp [z]; exact Submodule.smul_mem _ _ (a.wt z ▸ h.mem j c b)
  comm k := by
    rw [show ∑ j, l.op Y' k j • mix A F j = ∑ j, (l.op Y' * cst ι A) k j • F j by
      simp only [mix, mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul, cst_apply, algebraMap_smul]; exact Finset.sum_comm,
      show l.op Y' * cst ι A = cst ι A * l.op Y from (l.isMap_cst a).2]
    simp only [mul_apply, Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
    simp [← Finset.smul_sum, h.comm, mix, smul_sub, Matrix.sum_mul, Matrix.mul_sum]

theorem comp {ψ} (p : IsMap (l.Z V') (l.Z V) j ψ) : IsSymbol l V' W Y (i + j) (F · * ψ) :=
  ⟨fun k a b => sum_mem fun c _ => mul_mem_forms (h.mem k a c) (isHom_free.1 p.1 c b), fun k => by
    simpa [Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_assoc, show l.op V * ψ = ψ * l.op V' from p.2] using congr($(h.comm k) * ψ)⟩

theorem mul {F'} (p : IsSymbol l V' W' Y' j F') : IsSymbol l (V.tensor V') (W.tensor W') (Y.tensor Y') (i + j) fun k => F k.1 ⊗ₖ F' k.2 where
  mem k a b := mul_mem_forms (h.mem ..) (p.mem ..) (by simp; ring)
  comm k := by
    simp only [l.op_tensor, sum_both]
    trans (∑ j, l.op Y k.1 j • F j) ⊗ₖ F' k.2 + F k.1 ⊗ₖ ∑ j, l.op Y' k.2 j • F' j
    · ext; simp [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]
    simp only [h.comm, p.comm, both, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul]; ext; simp; ring

end IsSymbol

variable (l V W) in
theorem isSymbol_single : IsSymbol l W V (W.tensor V.dual) 0 fun k => single k.2 k.1 1 where
  mem k a b := by rw [single_apply]; split_ifs with e <;> simp [e, one_mem_forms, ← sub_eq_add_neg]
  comm k := by
    rw [l.op_tensor, sum_both, l.op_dual]; ext a b
    by_cases p : k.2 = a <;> by_cases q : k.1 = b <;> simp [Matrix.sum_apply, single_apply, mul_apply, p, q, sub_eq_add_neg]

variable (l Y) in
structure Symbol where
  {m : Type}
  [fin : Fintype m]
  [dec : DecidableEq m]
  V : Rep C m
  good : l.Good V
  d : ℤ
  F : y → Matrix m m (Frac ι)
  is : IsSymbol l V V Y d F

attribute [instance] Symbol.fin Symbol.dec

theorem Rep.maps_equiv (e : m ≃ n) (h : ∀ i a b, W.gen i (e a) (e b) = V.gen i a b) : V.Maps W ((1 : Matrix n n ℂ).submatrix id e) := fun i => by
  ext a b; obtain ⟨a, rfl⟩ := e.surjective a; simp [mul_apply, one_apply, h]

theorem Rep.Maps.transpose {A} (h : V.Maps W A) : W.dual.Maps V.dual Aᵀ := fun i => by simp [← transpose_mul, h i]

variable (m) in
def contract : Matrix (m × m) ((m × m) × m × m) ℂ := .of fun k j => ∑ b, if j = ((k.1, b), b, k.2) then 1 else 0

theorem mix_contract (F : _ → B) (k) : mix (contract m) F k = ∑ b, F ((k.1, b), b, k.2) := by
  simp only [mix, contract, of_apply, Finset.sum_smul]; rw [Finset.sum_comm]; simp

variable (V) in
theorem maps_contract : (V.square.tensor V.square).Maps V.square (contract m) := fun i => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec]; ext k
  change mix _ (mix (contract m) v) k = mix _ (mix _ v) k
  rw [mix_contract, mix]; simp only [mix_contract]; simp only [mix, Rep.gen_tensor, sum_both]
  simp only [Finset.smul_sum, Finset.sum_add_distrib, Rep.gen_dual, Matrix.neg_apply, transpose_apply, neg_smul, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]; nth_rw 4 [Finset.sum_comm]; ring

namespace Symbol

abbrev map (s : Symbol l Y) {A} (a : Y.Maps Y' A) : Symbol l Y' := ⟨s.V, s.good, _, _, s.is.map a⟩

abbrev mul (s : Symbol l Y) (t : Symbol l Y') : Symbol l (Y.tensor Y') := ⟨_, s.good.tensor t.good, _, _, s.is.mul t.is⟩

abbrev comp (s t : Symbol l V.square) : Symbol l V.square := (s.mul t).map (maps_contract V)

variable (l) in
abbrev one : Symbol l (.unit C) := ⟨_, l.good_unit, 0, 1, by simp [one_mem_forms], by simp⟩

abbrev point (good : l.Good V) : Symbol l V.square := ⟨V, good, _, _, isSymbol_single l V V⟩

abbrev ofMap {ψ} (h : IsMap (l.Z V) (l.Z V) i ψ) : Symbol l V.square := ⟨_, l.good_unit, i, fun k => .of fun _ _ => ψ k.1 k.2,
  fun k _ _ => by convert isHom_free.1 h.1 k.1 k.2 using 2; exacts [by simp; ring, rfl], fun k => by
    rw [l.op_tensor, sum_both, l.op_dual]; ext
    simpa [Matrix.sum_apply, mul_apply, add_neg_eq_zero, mul_comm] using congr($(h.2) k.1 k.2)⟩

end Symbol

variable (l) in
structure Entry where
  {y : Type}
  [fin : Fintype y]
  [dec : DecidableEq y]
  {Y : Rep C y}
  s : Symbol l Y
  k : y

attribute [instance] Entry.fin Entry.dec

variable (q) in
structure IsDist (T : Entry l → B) : Prop where
  natural {y y' : Type} [Fintype y] [DecidableEq y] [Fintype y'] [DecidableEq y'] {Y : Rep C y} {Y' : Rep C y'} {A} (a : Y.Maps Y' A) (s : Symbol l Y) (k) :
    T ⟨s.map a, k⟩ = mix A (T ⟨s, ·⟩) k
  cyclic {y : Type} [Fintype y] [DecidableEq y] {Y : Rep C y} (s t : Symbol l Y) {i j ψ F} : IsMap (l.Z s.V) (l.Z t.V) i ψ → IsSymbol l t.V s.V Y j F →
    s.d = i + j → t.d = i + j → (∀ k, s.F k = F k * ψ) → (∀ k, t.F k = ψ * F k) → ∀ k, T ⟨t, k⟩ = (q : ℂ) ^ i • T ⟨s, k⟩

namespace IsDist
variable {T : Entry l → B} (h : IsDist q T)
include h

theorem reindex (s : Symbol l Y) (t : Symbol l Y') (e : s.m ≃ t.m) (f : y ≃ y') (d : s.d = t.d) (p : ∀ i a b, t.V.gen i (e a) (e b) = s.V.gen i a b)
    (r : ∀ i a b, Y'.gen i (f a) (f b) = Y.gen i a b) (eq : ∀ k a b, t.F (f k) (e a) (e b) = s.F k a b) (k) : T ⟨t, f k⟩ = T ⟨s, k⟩ := by
  have a := Rep.maps_equiv f r; have b := Rep.maps_equiv e p
  rw [h.cyclic (s.map a) t (l.isMap_cst b) ((s.is.map a).comp (l.isMap_cst b.adj)) (by simp) (by simp [d]) (fun k => ?_) (f.surjective.forall.2 fun k => ?_), h.natural]
  · simp [mix, one_apply]
  · ext; simp [mul_apply, one_apply]
  · ext a b; obtain ⟨a, rfl⟩ := e.surjective a; obtain ⟨b, rfl⟩ := e.surjective b; simp [mul_apply, one_apply, mix, eq]

theorem comm (s : Symbol l Y) (t : Symbol l Y') (k j) : T ⟨s.mul t, k, j⟩ = T ⟨t.mul s, j, k⟩ :=
  h.reindex (t.mul s) (s.mul t) (.prodComm ..) (.prodComm ..) (add_comm ..) (by simp [both_apply, add_comm]) (by simp [both_apply, add_comm]) (by simp [mul_comm]) (j, k)

theorem mul (t : Symbol l Y') (k') : IsDist q fun x => T ⟨x.s.mul t, x.k, k'⟩ where
  natural a s k := by
    refine (h.reindex ((s.mul t).map (a.kron .one)) ((s.map a).mul t) (.refl _) (.refl _) rfl (by simp) (by simp) (by
      simp [mix, Fintype.sum_prod_type, one_apply]; simp [Matrix.sum_apply, Finset.sum_mul]) (k, k')).trans ((h.natural ..).trans ?_)
    simp [mix, Fintype.sum_prod_type, one_apply]
  cyclic {_ _ _ _} s s' {i j ψ F} p f d d' e e' k := h.cyclic (s.mul t) (s'.mul t) (ψ := ψ ⊗ₖ 1) ((p.kron_one _).submatrix (l.iso_tensor ..).symm (l.iso_tensor ..).symm) (f.mul t.is)
    (by simp [d, add_assoc]) (by simp [d', add_assoc]) (by simp [e, ← mul_kronecker_mul]) (by simp [e', ← mul_kronecker_mul]) _

theorem gen (i) : IsDist q fun x => mix (x.Y.gen i) (T ⟨x.s, ·⟩) x.k where
  natural {y y' _ _ _ _ Y Y' A} a s k := by
    have e := congr(mix $(a i) (T ⟨s, ·⟩) k)
    simp only [h.natural, mix, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] at e ⊢
    rw [Finset.sum_comm, e, Finset.sum_comm]
  cyclic s s' _ _ _ _ p f d d' e e' k := by simp only [mix, h.cyclic s s' p f d d' e e', Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_comm ..

end IsDist

variable (l q) in
structure Model where
  B : Type 1
  [ring : CommRing B]
  [alg : Algebra ℂ B]
  x : Entry l → B
  dist : IsDist q x
  one : x ⟨.one l, ()⟩ = 1
  mul (a b : Entry l) : x ⟨a.s.mul b.s, a.k, b.k⟩ = x a * x b
  universal {T : Entry l → ℂ} : IsDist q T → ∃ f : B →ₗ[ℂ] ℂ, ∀ a, f (x a) = T a

attribute [instance] Model.ring Model.alg

theorem exists_commRing {X : Type 1} {D : Type 1} [AddCommGroup D] [Module ℂ D] (op : X → Module.End ℂ D) (h : ∀ a b, op a * op b = op b * op a) :
    ∃ (B : Type 1) (_ : CommRing B) (_ : Algebra ℂ B) (f : B →ₐ[ℂ] Module.End ℂ D) (x : X → B), Function.Injective f ∧ ∀ a, f (x a) = op a := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := .range op) (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact h a b)
  exact open IsMulCommutative in ⟨Algebra.adjoin ℂ (.range op), inferInstance, inferInstance, Subalgebra.val _, fun a => ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩,
    Subtype.val_injective, fun _ => rfl⟩

variable (l q) in
def dists : Submodule ℂ (Entry l → ℂ) where
  carrier := {T | IsDist q T}
  zero_mem' := ⟨by simp [mix], by simp⟩
  add_mem' p r := ⟨fun a s k => by simp [p.natural, r.natural, mix, mul_add, Finset.sum_add_distrib],
    fun s t _ _ _ _ a b c d e f k => by simp [p.cyclic s t a b c d e f, r.cyclic s t a b c d e f, mul_add]⟩
  smul_mem' z _ p := ⟨fun a s k => by simp [p.natural, mix, Finset.mul_sum, mul_left_comm], fun s t _ _ _ _ a b c d e f k => by simp [p.cyclic s t a b c d e f, mul_left_comm]⟩

variable (l q) in
theorem nonempty_model : Nonempty (Model l q) := by
  let op (a : Entry l) : Module.End ℂ (dists l q) := ⟨⟨fun T => ⟨_, IsDist.mul T.2 a.s a.k⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have swap (a b T) : (op a T).1 b = (op b T).1 a := IsDist.comm T.2 ..
  have mul (a b : Entry l) : op ⟨a.s.mul b.s, a.k, b.k⟩ = op a * op b := by
    ext T c
    exact IsDist.reindex T.2 ((c.s.mul a.s).mul b.s) (c.s.mul (a.s.mul b.s)) (.prodAssoc ..) (.prodAssoc ..) (add_assoc ..)
      (by simp [both_apply]; grind) (by simp [both_apply]; grind) (by simp [mul_assoc]) ((c.k, a.k), b.k)
  have one (T c) : (op ⟨.one l, ()⟩ T).1 c = T.1 c :=
    (IsDist.reindex T.2 (c.s.mul (.one l)) c.s (.prodPUnit _) (.prodPUnit _) (add_zero _) (by simp [both_apply]) (by simp [both_apply]) (by simp) (c.k, ())).symm
  obtain ⟨B, _, _, f, x, inj, e⟩ := exists_commRing op fun a b => by
    rw [← mul, ← mul]; ext T c; rw [swap, swap _ c]; exact IsDist.comm (op c T).2 ..
  clear_value op
  refine ⟨B, x, ⟨fun a s k => inj ?_, fun s t _ _ _ _ a b c d p r k => inj ?_⟩, inj (by ext; simp [e, one]), fun a b => inj (by simp [e, mul]),
    fun {T} h => ⟨⟨⟨fun b => (f b ⟨T, h⟩).1 ⟨.one l, ()⟩, by simp⟩, by simp⟩, fun a => by simp [e, swap a, one]⟩⟩
  · ext T c; simpa [mix, e, swap c] using IsDist.natural (op c T).2 a s k
  · ext T z; simpa [e, swap z] using IsDist.cyclic (op z T).2 s t a b c d p r k

variable (l q Y) in
structure RepTrace where
  tr {m : Type} [Fintype m] [DecidableEq m] (V : Rep C m) (d : ℤ) : (y → Matrix m m (Frac ι)) →ₗ[ℂ] ℂ
  cyclic {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {V : Rep C m} {W : Rep C n} {i j ψ F} : l.Good V → l.Good W →
    IsMap (l.Z V) (l.Z W) i ψ → IsSymbol l W V Y j F → tr W (i + j) (ψ * F ·) = (q : ℂ) ^ i * tr V (i + j) (F · * ψ)

theorem RepTrace.eq_zero (t : RepTrace l Y q) (M : Model l q) (s : Symbol l Y) (z : ∀ k, M.x ⟨s, k⟩ = 0) : t.tr s.V s.d s.F = 0 := by
  choose R maps tr using fun (y' : Type) (_ : Fintype y') (_ : DecidableEq y') (Y' : Rep C y') => Y'.exists_mean Y
  have key (k) : t.tr s.V s.d (mix (R _ _ _ Y (single k k 1)) s.F) = 0 := by
    obtain ⟨f, e⟩ := M.universal (T := fun a => t.tr a.s.V a.s.d (mix (R _ _ _ a.Y (single k a.k 1)) a.s.F)) ⟨fun {_ _ _ _ _ _ Y₁ Y₂ A} a s j => by
        have : R _ _ _ Y₂ (single k j 1) * A = ∑ i, A j i • R _ _ _ Y₁ (single k i 1) :=
          ((maps _ _ _ _ _).mul a).ext ((Rep.Maps.space _ _).sum_mem fun _ _ => (maps _ _ _ _ _).smul _) fun X h => by
            simp [Matrix.mul_assoc, Matrix.sum_mul, tr _ _ _ _ _ _ h, tr _ _ _ _ _ _ (a.mul h), trace_single_mul, mul_apply]
        rw [mix]; simp only [← map_smul]; refine .trans (congrArg _ ?_) (map_sum ..); funext c
        have := congr(mix $this s.F c)
        simp only [mix, mul_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul, smul_assoc, Finset.sum_apply, Pi.smul_apply] at this ⊢
        rw [Finset.sum_comm, this, Finset.sum_comm]; refine .trans ?_ (Finset.sum_apply c .univ fun x => A j x • mix (R _ _ _ Y₁ (single k x 1)) s.F).symm; simp [mix, Finset.smul_sum], fun s s' _ _ ψ F p f d d' e e' j => by
        dsimp only; rw [d, d']
        convert t.cyclic s.good s'.good p (f.map (maps _ _ _ _ (single k j 1))) <;> simp [mix, e, e', Matrix.mul_sum, Matrix.sum_mul]
        left; congr 1; funext; simp [mix, e]⟩
    simpa [z] using (e ⟨s, k⟩).symm
  have : ∑ k, R _ _ _ Y (single k k 1) = 1 := Rep.Maps.ext ((Rep.Maps.space Y Y).sum_mem fun _ _ => maps _ _ _ _ _) .one fun X h => by
    simp [Finset.sum_mul, tr _ _ _ _ _ _ h, trace_single_mul]; rfl
  rw [← Finset.sum_eq_zero (s := .univ) fun k _ => key k, ← map_sum]; congr 1; funext c
  simp only [Finset.sum_apply, mix]; rw [Finset.sum_comm]; simp only [← Finset.sum_smul, ← Matrix.sum_apply, this]; simp [one_apply]

end ArthurParameters.Satake
