import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.HomologyClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Tate
open Function Finset

structure CyclicComplex (p : ℕ) where
  {M : Type}
  [grp : AddCommGroup M]
  [dg : DifferentialGrading M]
  cyclicIsDifferentialGraded : IsDifferentialGraded ℤ M
  g : M → M
  cm : IsAdditiveChainMap g
  pow : ∀ x, g^[p] x = x

attribute [instance] CyclicComplex.grp CyclicComplex.dg
variable {p : ℕ}

instance : CoeSort (CyclicComplex p) Type := ⟨fun X => X.M⟩

namespace CyclicComplex
variable (X : CyclicComplex p) {Y : CyclicComplex p} {n : ℤ}

theorem cm_del (a) : IsAdditiveChainMap (del p X.g a) := by
  unfold del; split_ifs
  exacts [X.cm.minus .id, .sum X.cm.iterate _]

def dl (a : ℕ) : X →+ X := (X.cm_del a).hom

theorem periodicDifferential_apply (a x) : X.dl a x = if Even a then X.g x - x else ∑ k ∈ range p, X.g^[k] x := rfl

theorem chainMap_periodicDifferential (a) : IsAdditiveChainMap (X.dl a) := X.cm_del a

theorem map_dl_of_equivariant (f : X →+ Y) (e : ∀ x, f (X.g x) = Y.g (f x)) (a x) : f (X.dl a x) = Y.dl a (f x) := by
  simp only [periodicDifferential_apply, apply_ite f, map_sub, map_sum, e, fun k => Semiconj.iterate_right e k x]

theorem periodicDifferential_comp_succ (a x) : X.dl a (X.dl (a + 1) x) = 0 := by
  have := sum_range_sub (X.g^[·] x) p
  simp only [X.pow, iterate_zero_apply, sub_self] at this
  by_cases h : Even a <;> simp only [periodicDifferential_apply, Nat.even_add_one, h, not_true_eq_false, not_false_eq_true, if_true, if_false]
  · rw [show X.g _ = ∑ k ∈ range p, X.g _ from map_sum X.cm.hom _ _, ← sum_sub_distrib]
    simpa only [iterate_succ_apply'] using this
  · simpa only [fun k => (X.cm.iterate k).sub, iterate_succ_apply] using this

def D : (ℕ → X) →+ ℕ → X := .mk' (borel p X.g) fun x y => funext fun a => by
  simp only [borel, Pi.add_apply, map_add, (X.cm_del a).add, smul_add]; abel

theorem D_apply (x a) : X.D x a = (-1 : ℤ) ^ a • d (x a) + X.dl a (x (a + 1)) := rfl

@[simp] theorem DD (x) : X.D (X.D x) = 0 := funext fun a => by
  simp [D_apply, map_zsmul, X.cyclicIsDifferentialGraded.dd, periodicDifferential_comp_succ, (X.chainMap_periodicDifferential a).comm, pow_succ]

def C (n : ℤ) : AddSubgroup (ℕ → X) := ⟨⟨⟨{x | HasTotalDegree n x}, fun a b i => add_mem (a i) (b i)⟩, fun _ => zero_mem _⟩, fun a i => neg_mem (a i)⟩

def V (a : ℕ) : AddSubgroup (ℕ → X) := ⟨⟨⟨{x | ∀ i < a, x i = 0}, fun a b i l => by simp [a i l, b i l]⟩, fun _ _ => rfl⟩, fun a i l => by simp [a i l]⟩

def Z (n : ℤ) : AddSubgroup (ℕ → X) := X.C n ⊓ X.D.ker

def H (n : ℤ) : AddCommGrpCat := .of (X.Z n ⧸ ((X.C (n + 1)).map X.D).addSubgroupOf (X.Z n))

def cls : X.Z n →+ X.H n := QuotientAddGroup.mk' _

theorem cls_surj (v : X.H n) : ∃ x, X.cls x = v := QuotientAddGroup.mk'_surjective _ v

variable {X}

theorem Z.cyc (x : X.Z n) : X.D x = 0 := x.2.2
theorem Z.mem (x : X.Z n) : x.1 ∈ X.C n := x.2.1

theorem cls_zero {x : X.Z n} : X.cls x = 0 ↔ ∃ w ∈ X.C (n + 1), X.D w = x := QuotientAddGroup.eq_zero_iff x

theorem cls_eq {x y : X.Z n} : X.cls x = X.cls y ↔ ∃ w ∈ X.C (n + 1), x.1 = y + X.D w := by
  rw [← sub_eq_zero, ← map_sub, cls_zero]
  exact exists_congr fun w => and_congr_right fun _ => eq_comm.trans sub_eq_iff_eq_add'

theorem D_mem {x} (m : x ∈ X.C (n + 1)) : X.D x ∈ X.C n := fun a =>
  add_mem (zsmul_mem (mem_cast (X.cyclicIsDifferentialGraded.d_mem (m a))) _) ((X.chainMap_periodicDifferential a).mem (mem_cast (m (a + 1))))

theorem vanish {x} (m : x ∈ X.C n) {a : ℕ} (l : n < a) : x a = 0 := by simpa [X.cyclicIsDifferentialGraded.neg (n - a) (by omega)] using m a

theorem single_mem {a : ℕ} {x : X} (m : x ∈ DifferentialGrading.X (n - a)) : Pi.single a x ∈ X.C n := fun i => by
  obtain rfl | h := eq_or_ne i a <;> simp [*]

theorem mem_V₀ (x) : x ∈ X.V 0 := fun _ l => (Nat.not_lt_zero _ l).elim

end CyclicComplex
open CyclicComplex
variable (X Y : CyclicComplex p) {U W : CyclicComplex p} {n : ℤ}

structure IsEquivariantChainMap (f : X → Y) : Prop extends IsAdditiveChainMap f where
  eqv : ∀ x, f (X.g x) = Y.g (f x)

structure EquivariantHomotopy where
  h : X →+ Y
  deg : Deg 1 h
  eqv : ∀ x, h (X.g x) = Y.g (h x)

variable {X Y}

namespace EquivariantHomotopy
variable (h : EquivariantHomotopy X Y)

def seq : (ℕ → X) →+ ℕ → Y := .mk' (fun x a => (-1 : ℤ) ^ a • h.h (x a)) fun x y => funext fun a => by simp

theorem seq_apply (x a) : h.seq x a = (-1 : ℤ) ^ a • h.h (x a) := rfl

theorem seq_mem {x} (m : x ∈ X.C n) : h.seq x ∈ Y.C (n + 1) := fun a => zsmul_mem (mem_cast (h.deg (m a))) _

theorem D_seq (x a) : Y.D (h.seq x) a = d (h.h (x a)) + h.h (d (x a)) - h.seq (X.D x) a := by
  obtain e | e := neg_one_pow_eq_or ℤ a <;> simp [D_apply, seq_apply, pow_succ, e, X.map_dl_of_equivariant h.h h.eqv] <;> abel

end EquivariantHomotopy

namespace IsEquivariantChainMap
variable {f : X → Y} (h : IsEquivariantChainMap X Y f)

def seq : (ℕ → X) →+ ℕ → Y := h.hom.compLeft ℕ

theorem seq_apply (x a) : h.seq x a = f (x a) := rfl

theorem seq_mem {x} (m : x ∈ X.C n) : h.seq x ∈ Y.C n := fun a => h.mem (m a)

theorem seq_V {x a} (m : x ∈ X.V a) : h.seq x ∈ Y.V a := fun i l => by rw [seq_apply, m i l, h.zero]

include h in
theorem dl (a x) : f (X.dl a x) = Y.dl a (f x) := X.map_dl_of_equivariant h.hom h.eqv a x

theorem D_seq (x) : Y.D (h.seq x) = h.seq (X.D x) := funext fun a => by simp only [D_apply, seq_apply, h.add, h.zsmul, h.comm, h.dl]

def onZ : X.Z n →+ Y.Z n := (h.seq.comp (X.Z n).subtype).codRestrict _ fun x =>
  ⟨h.seq_mem x.2.1, (h.D_seq x).trans (by rw [Z.cyc, map_zero])⟩

def map (n : ℤ) : X.H n →+ Y.H n := QuotientAddGroup.map _ _ h.onZ fun _ ⟨w, m, e⟩ => ⟨h.seq w, h.seq_mem m, (h.D_seq w).trans (congrArg h.seq e)⟩

theorem map_cls (x : X.Z n) : h.map n (X.cls x) = Y.cls (h.onZ x) := rfl

include h in
theorem trans {g} (k : IsEquivariantChainMap Y U g) : IsEquivariantChainMap X U fun x => g (f x) := ⟨k.comp h.1, by simp [h.eqv, k.eqv]⟩

theorem map_trans {g} (k : IsEquivariantChainMap Y U g) (v) : (h.trans k).map n v = k.map n (h.map n v) := by obtain ⟨x, rfl⟩ := X.cls_surj v; rfl

theorem square {g f' g'} (k : IsEquivariantChainMap Y W g) (h' : IsEquivariantChainMap X U f') (k' : IsEquivariantChainMap U W g') (t : EquivariantHomotopy X W) (e : ∀ x, g (f x) - g' (f' x) = d (t.h x) + t.h (d x)) (v) :
    k.map n (h.map n v) = k'.map n (h'.map n v) := by
  obtain ⟨x, rfl⟩ := X.cls_surj v
  simp only [map_cls]
  refine cls_eq.2 ⟨_, t.seq_mem x.2.1, funext fun a => ?_⟩
  rw [Pi.add_apply, t.D_seq, ← e, Z.cyc, map_zero, Pi.zero_apply, sub_zero]
  exact (add_sub_cancel _ _).symm

theorem borelIso (b : Bijective (h.map n)) : BorelIso p X.g Y.g n f := by
  refine ⟨fun x y m c my e => cls_zero.1 ((injective_iff_map_eq_zero _).1 b.1 (X.cls ⟨x, m, c⟩) (cls_zero.2 ⟨y, my, e⟩)), fun y m c => ?_⟩
  obtain ⟨v, e⟩ := b.2 (Y.cls ⟨y, m, c⟩)
  obtain ⟨x, rfl⟩ := X.cls_surj v
  obtain ⟨w, e⟩ := cls_eq.1 e
  exact ⟨x, w, x.2.1, x.2.2, e⟩

structure Pair (n : ℤ) (x : ℕ → X) (y : ℕ → Y) : Prop where
  left : x ∈ X.C n
  right : y ∈ Y.C (n + 1)
  cyc : X.D x = 0
  eq : Y.D y = h.seq x

def Fill (n : ℤ) (a : ℕ) (x : ℕ → X) (y : ℕ → Y) : Prop :=
  ∃ x' ∈ X.C (n + 1) ⊓ X.V a, ∃ y' ∈ Y.C (n + 1 + 1) ⊓ Y.V a, X.D x' = x ∧ h.seq x' = y + Y.D y'

variable {h} in
theorem Pair.step {x y x' y' a} (P : h.Pair n x y) (mx : x' ∈ X.C (n + 1) ⊓ X.V a) (my : y' ∈ Y.C (n + 1 + 1) ⊓ Y.V a)
    (ih : h.Pair n (x - X.D x') (y - h.seq x' + Y.D y') → h.Fill n a (x - X.D x') (y - h.seq x' + Y.D y')) : h.Fill n a x y := by
  obtain ⟨u, mu, v, mv, e, e'⟩ := ih ⟨sub_mem P.1 (D_mem mx.1), add_mem (sub_mem P.2 (h.seq_mem mx.1)) (D_mem my.1), by simp [P.cyc], by simp [P.eq, h.D_seq]⟩
  exact ⟨_, add_mem mu mx, _, add_mem mv my, by simp [e], by rw [map_add, map_add, e']; abel⟩

theorem pair_zero (y : Y.Z (n + 1)) : h.Pair n 0 y := ⟨zero_mem _, y.2.1, map_zero _, by rw [Z.cyc, map_zero]⟩

theorem bijective_of_fill (H : ∀ m ≥ n - 1, ∀ x y, h.Pair m x y → h.Fill m 0 x y) : Bijective (h.map n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v e => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := X.cls_surj v
    obtain ⟨y, m, e⟩ := cls_zero.1 e
    obtain ⟨u, mu, _, -, e, -⟩ := H n (by omega) x y ⟨x.2.1, m, x.2.2, e⟩
    exact cls_zero.2 ⟨u, mu.1, e⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨y, rfl⟩ := Y.cls_surj v
    obtain ⟨u, mu, w, mw, c, e⟩ := H n (by omega) _ _ (h.pair_zero y)
    exact ⟨X.cls ⟨u, mu.1, c⟩, cls_eq.2 ⟨w, mw.1, e⟩⟩

theorem fill (i : Injective (h.map n)) (s : Surjective (h.map (n + 1))) {x y} (P : h.Pair n x y) : h.Fill n 0 x y := by
  obtain ⟨u, mu, rfl : _ = x⟩ := cls_zero.1 ((injective_iff_map_eq_zero _).1 i (X.cls ⟨x, P.1, P.cyc⟩) (cls_zero.2 ⟨y, P.2, P.eq⟩))
  refine P.step ⟨mu, mem_V₀ _⟩ (zero_mem _) fun P => ?_
  obtain ⟨v, e⟩ := s (Y.cls ⟨_, P.2, P.eq.trans (by simp)⟩)
  obtain ⟨v, rfl⟩ := X.cls_surj v
  obtain ⟨w, mw, e⟩ := cls_eq.1 e
  exact ⟨v, ⟨v.2.1, mem_V₀ _⟩, w, ⟨mw, mem_V₀ _⟩, by rw [Z.cyc, sub_self], e⟩

theorem bijective_map_of_quasiIso (q : IsQuasiIsomorphism f) (n) : Bijective (h.map n) := h.bijective_of_fill fun n _ => by
  suffices ∀ (a : ℕ) x y, h.Pair n x y → (∀ i ≥ a, x i = 0 ∧ y i = 0) → h.Fill n 0 x y from
    fun x y P => this (n + 2).toNat x y P fun i l => ⟨vanish P.1 (by omega), vanish P.2 (by omega)⟩
  intro a
  induction a with
  | zero => exact fun x y _ z => ⟨0, zero_mem _, 0, zero_mem _, funext fun i => by simp [z i], funext fun i => by simp [z i]⟩
  | succ a ih =>
    intro x y P z
    obtain ⟨u, mu, v, mv, e, e'⟩ := h.cone X.cyclicIsDifferentialGraded Y.cyclicIsDifferentialGraded q a (P.1 a) (mem_cast (P.2 a))
      (by simpa only [D_apply, z _ le_rfl, map_zero, add_zero, Pi.zero_apply] using congrFun P.cyc a)
      (by simpa only [D_apply, z _ le_rfl, map_zero, add_zero, seq_apply] using congrFun P.eq a)
    refine P.step ⟨single_mem (a := a) (mem_cast mu), mem_V₀ _⟩ ⟨single_mem (a := a) (mem_cast mv), mem_V₀ _⟩ fun P => ih _ _ P fun i l => ?_
    obtain rfl | l := eq_or_lt_of_le l
    · simp [D_apply, seq_apply, e, e']
    · simp [D_apply, seq_apply, z i l, l.ne', show i + 1 ≠ a by omega, h.zero]

theorem bijective_push {g f' g'} (k : IsEquivariantChainMap X U g) (h' : IsEquivariantChainMap Y W f') (k' : IsEquivariantChainMap U W g') (t : EquivariantHomotopy X W) (e : ∀ x, f' (f x) - g' (g x) = d (t.h x) + t.h (d x))
    (surj : ∀ n, ∀ w ∈ DifferentialGrading.X n, ∃ x ∈ DifferentialGrading.X (n - 1), ∃ y ∈ DifferentialGrading.X n, ∃ z ∈ DifferentialGrading.X n, t.h x + f' y + g' z = w)
    (inj : ∀ x y z, t.h x + f' y + g' z = 0 → x = 0 ∧ y = 0 ∧ z = 0) (b : ∀ m ≥ n - 1, Bijective (h.map m)) : Bijective (k'.map n) := by
  have Dt (x) : W.D (t.seq x) = h'.seq (h.seq x) - k'.seq (k.seq x) - t.seq (X.D x) := funext fun a => by rw [t.D_seq, ← e]; rfl
  have inj (x y z) (e : t.seq x + h'.seq y + k'.seq z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
    have (a : ℕ) := inj ((-1 : ℤ) ^ a • x a) (y a) (z a) (by rw [map_zsmul]; exact congrFun e a)
    exact ⟨funext fun a => (isUnit_neg_one.pow a).smul_eq_zero.1 (this a).1, funext fun a => (this a).2.1, funext fun a => (this a).2.2⟩
  refine k'.bijective_of_fill fun m l u w P => ?_
  obtain ⟨x, mx, y, my, z, mz, rfl⟩ : ∃ x ∈ X.C m, ∃ y ∈ Y.C (m + 1), ∃ z ∈ U.C (m + 1), t.seq x + h'.seq y + k'.seq z = w := by
    choose x mx y my z mz e using fun a => surj _ _ (P.2 a)
    exact ⟨fun a => (-1 : ℤ) ^ a • x a, fun a => zsmul_mem (mem_cast (mx a)) _, y, my, z, mz, funext fun a => by
      simp [seq_apply, t.seq_apply, map_zsmul, smul_smul, ← mul_pow, e]⟩
  obtain ⟨e₁, e₂, e₃⟩ := inj (-X.D x) (Y.D y - h.seq (-x)) (U.D z + k.seq (-x) - u) (by
    simp only [map_sub, ← P.eq, map_add, map_neg, Dt, D_seq]; abel)
  obtain ⟨x', mx', y', my', c, c'⟩ := h.fill (b m l).1 (b _ (by omega)).2 ⟨neg_mem mx, my, by rw [map_neg, e₁], sub_eq_zero.1 e₂⟩
  refine ⟨z + k.seq x', ⟨add_mem mz (k.seq_mem mx'.1), mem_V₀ _⟩, h'.seq y' - t.seq x', ⟨(W.C _).sub_mem (h'.seq_mem my'.1) (t.seq_mem mx'.1), mem_V₀ _⟩, ?_, ?_⟩
  · rw [map_add, D_seq, c]; exact sub_eq_zero.1 e₃
  · simp only [map_sub, Dt, D_seq, c, c', map_add, map_neg]; abel

open Filter in
theorem tel {z : X → X} {π : ℕ → X → Y} (hz : IsEquivariantChainMap X X z) (hπ : ∀ k, IsEquivariantChainMap X Y (π k)) (t : IsTelescopeColimit hz.hom fun k => (hπ k).hom) (n) :
    IsTelescopeColimit (hz.map n) fun k => (hπ k).map n := by
  have steps : ∀ k m x, π (k + m) (z^[m] x) = π k x := t.steps
  have it (m) : IsEquivariantChainMap X X z^[m] := ⟨hz.iterate m, Function.Commute.iterate_left hz.eqv m⟩
  have st (k m x) : (hπ (k + m)).seq ((it m).seq x) = (hπ k).seq x := funext fun a => steps k m _
  have fin (n : ℤ) (Q : ℕ → ℕ → Prop) (a : ∀ a, ∃ k, ∀ m, Q a (k + m)) (b : ∀ a : ℕ, n < a → ∀ k, Q a k) : ∃ k, ∀ a, Q a k := by
    choose k a using a
    refine ⟨(range (n.toNat + 1)).sup k, fun i => (lt_or_ge n i).elim (b i · _) fun l => ?_⟩
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (mem_range.2 (show i < n.toNat + 1 by omega)))
    exact e ▸ a i m
  have ker {n k x} (m : x ∈ X.C n) (e : (hπ k).seq x = 0) : ∃ l, (it l).seq x = 0 :=
    (fin n (fun a l => z^[l] (x a) = 0) (fun a => (t.ker k _ (congrFun e a)).imp fun l (e : z^[l] (x a) = 0) m => by
      rw [add_comm, iterate_add_apply, e, (it m).zero]) fun a l k => by rw [vanish m l, (it k).zero]).imp fun _ => funext
  have surj {n y} (m : y ∈ Y.C n) : ∃ k, ∃ x ∈ X.C n, (hπ k).seq x = y := by
    obtain ⟨k, e⟩ := fin n (fun a k => ∃ x, π k x = y a) (fun a => (t.surj (y a)).imp fun k ⟨x, e⟩ m => ⟨_, (steps k m x).trans e⟩)
      fun a l k => ⟨0, by rw [vanish m l, (hπ k).zero]⟩
    choose x e using e
    exact ⟨k, fun a => X.cyclicIsDifferentialGraded.part (n - a) (x a), fun a => X.cyclicIsDifferentialGraded.part_mem _ _, funext fun a => by
      rw [seq_apply, (hπ k).part _ Y.cyclicIsDifferentialGraded, e, Y.cyclicIsDifferentialGraded.part_self (m a)]⟩
  have itm (m) (x : X.Z n) : (hz.map n)^[m] (X.cls x) = X.cls ((it m).onZ x) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih => exact ih (hz.onZ x)
  refine ⟨fun k v => ?_, fun v => ?_, fun k v e => ?_⟩
  · obtain ⟨x, rfl⟩ := X.cls_surj v
    exact congrArg Y.cls (Subtype.ext (st k 1 x))
  · obtain ⟨y, rfl⟩ := Y.cls_surj v
    obtain ⟨k, x, m, e⟩ := surj (Z.mem y)
    obtain ⟨l, c⟩ := ker (k := k) (D_mem (x := x) (n := n - 1) (by simpa)) (by rw [← D_seq, e, Z.cyc])
    exact ⟨k + l, X.cls ⟨_, (it l).seq_mem m, (D_seq _ _).trans c⟩, congrArg Y.cls (Subtype.ext ((st k l x).trans e))⟩
  · obtain ⟨x, rfl⟩ := X.cls_surj v
    obtain ⟨y, my, e⟩ := cls_zero.1 e
    obtain ⟨l, y, m, rfl⟩ := surj my
    obtain ⟨a, c⟩ := ker (k := k + l) (sub_mem (D_mem ((it k).seq_mem m)) ((it l).seq_mem (Z.mem x)))
      (by rw [map_sub, st, ← D_seq, add_comm k l, st, e]; exact sub_self _)
    refine ⟨a + l, ?_⟩
    rw [iterate_add_apply, itm, itm]
    rw [map_sub, sub_eq_zero, ← D_seq] at c
    exact cls_zero.2 ⟨_, (it a).seq_mem ((it k).seq_mem m), c⟩

end IsEquivariantChainMap
end Tate

end ArtinAllFields.SphereSpectrum.Pat
