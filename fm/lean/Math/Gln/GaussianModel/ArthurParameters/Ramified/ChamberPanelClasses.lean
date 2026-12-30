import Gln.GaussianModel.ArthurParameters.Ramified.DominantRays
import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Soergel LaurentPolynomial Satake Module
variable {ι V W : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {s t : C.Node} {u : List C.Node}
  {y : C.AffWeyl} {A : Set C.AffWeyl} {d : ℤ}

theorem finrank_split (S : Submodule ℂ V) [FiniteDimensional ℂ S] (f : V →ₗ[ℂ] W) : finrank ℂ S = finrank ℂ (S.map f) + finrank ℂ (S ⊓ f.ker :) := by
  rw [← (f.domRestrict S).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

instance finite_forms : FiniteDimensional ℂ (forms ι d) := by
  refine @Module.Finite.map _ _ _ _ _ _ _ _ _ (Submodule.finiteDimensional_of_le (S₂ := MvPolynomial.restrictTotalDegree _ ℂ d.toNat) fun p h m k => ?_) _
  have := h (MvPolynomial.mem_support_iff.1 k)
  simp only [Finsupp.weight_apply, Pi.one_apply, nsmul_one, ← Nat.cast_finsupp_sum] at this
  simp [← this, -Nat.cast_finsupp_sum]

variable (u A d) in
def onto : Submodule ℂ (Sub u → Frac ι) := (H u).L d ⊓ .pi {x | walk u x.1 ∉ A} ⊥

theorem mem_over {v} : v ∈ onto u A d ↔ v ∈ (H u).L d ∧ ∀ x, walk u x.1 ∉ A → v x = 0 := .rfl

instance : FiniteDimensional ℂ (onto u A d) := .of_injective (LinearMap.pi fun x =>
  (LinearMap.proj x).restrict (p := onto u A d) (q := forms ι d) fun _ m => word_forms m.1 x) fun _ _ e => Subtype.ext (funext fun x => congr($e x))

open scoped Classical

theorem kazhdanLusztigWordProduct_eq_sum (u y) : kazhdanLusztigWordProduct u y = ∑ j : Sub u, if walk u j.1 = y then T (u.length + y.length - 2 * birkhoff (C := C).codim u j.1) else 0 := by
  induction u generalizing y with
  | nil => by_cases e : 1 = y <;> simp [kazhdanLusztigWordProduct, e, Half.codim]; simp [← e]
  | cons s u ih =>
    have (z : _) : s.refl * z = y ↔ z = s.refl * y := by constructor <;> rintro rfl <;> simp
    simp only [kazhdanLusztigWordProduct, coe_mulC, onLeft_apply, ih, Sub.sum_cons, Finset.mul_sum, mul_ite, mul_zero, ← T_add, Sub.moves_cons, walk_cons, step_false, step_true, one_mul, this]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun j _ => ite_congr rfl (fun e => congrArg T ?_) fun _ => rfl
    all_goals obtain ⟨p, _⟩ | ⟨p, _⟩ := left_cases s y <;>
      simp [Half.codim, e, show birkhoff.Low s y ↔ (y⁻¹ • s.aff).Pos from .rfl, p] <;> omega

variable (ι) in
def hilbert (n : ℤ) : ℤ[T;T⁻¹] →+ ℤ := .mk' (fun p => Finsupp.linearCombination ℤ (fun k => (finrank ℂ (forms ι ((n - k) / 2)) : ℤ)) p.coeff) (by simp)

theorem hilbert_T (n k) : hilbert ι n (T k) = finrank ℂ (forms ι ((n - k) / 2)) := (Finsupp.linearCombination_single ..).trans (one_smul ..)

theorem finrank_over (u y) (d : ℤ) : finrank ℂ (onto (C := C) u {y} d) = hilbert ι (2 * d - u.length - y.length) (kazhdanLusztigWordProduct u y) := by
  have S := stalks u
  have e : onto u {y} d ≃ₗ[ℂ] ∀ j : {j : Sub u // walk u j.1 = y}, forms ι (d + excess j.1 - u.length) := by
    refine .ofBijective (.pi fun j : {j : Sub u // walk u j.1 = y} => ((integral u).restrictScalars ℂ ∘ₗ .mulRight ℂ (S.P j)).restrict (p := onto u {y} d)
        (q := forms ι (d + excess j.1 - u.length)) fun _ m => integral_mem (mul_mem_word m.1 (S.P_mem j) rfl))
      ⟨(injective_iff_map_eq_zero _).2 fun v e => Subtype.ext (funext fun x => ?_), fun r => ?_⟩
    · have : ∑ j : Sub u with walk u j.1 = y, integral u (v.1 * S.P j) * S.c j x = 0 :=
        Finset.sum_eq_zero fun j m => mul_eq_zero_of_left congr(($e ⟨j, by simpa using m⟩).1) _
      simp only [integral_apply, Finset.sum_mul, Finset.sum_comm (t := Finset.univ)] at this
      refine (Fintype.sum_ite_eq' x v.1).symm.trans (.trans (Finset.sum_congr rfl fun z _ => ?_) this)
      by_cases k : walk u z.1 = y
      · simp_rw [Pi.mul_apply, mul_div_right_comm, mul_assoc, ← Finset.mul_sum, k ▸ S.sum z x]; simp
      · simp [(mem_over.1 v.2).2 z k]
    refine ⟨⟨∑ j, (r j).1 • S.c j, sum_mem fun j _ => mem_over.2 ⟨Obj.left _ (r j).2 (S.c_mem j), fun x no =>
      mul_eq_zero_of_right _ (by_contra fun ne => no ((S.supp j x ne).trans j.2))⟩⟩, funext fun k => Subtype.ext ?_⟩
    change integral u (_ * _) = _
    simp [Finset.sum_mul, fun j : {j : Sub u // walk u j.1 = y} => S.dual j k (j.2.trans k.2.symm), Subtype.val_inj]
  rw [e.finrank_eq, finrank_pi_fintype, kazhdanLusztigWordProduct_eq_sum, ← Finset.sum_filter, map_sum, Nat.cast_sum, Finset.sum_subtype (p := fun j : Sub u => walk u j.1 = y) _ (by simp)]
  congr! 1 with j
  rw [hilbert_T, excess, j.2]; exact congrArg (fun d => (finrank ℂ (forms ι d) : ℤ)) (by omega)

def snoc (t) (x : Sub u) (b : Bool) : Sub (u ++ [t]) := ⟨x.1 ++ [b], by simp⟩

@[simp] theorem walk_snoc (x : Sub u) (b) : walk (u ++ [t]) (snoc t x b).1 = walk u x.1 * step t.aff b := (walk_append (w := [t]) x).trans (by simp)

theorem forall_snoc {P : Sub (u ++ [t]) → Prop} (h : ∀ x b, P (snoc t x b)) : ∀ x, P x := Sub.append.surjective.forall.2 fun | (x, ⟨[b], _⟩) => h x b

theorem mem_snoc {v} : v ∈ (H (u ++ [t])).L (d + 1) ↔
    (fun x => v (snoc t x false)) ∈ (H u).L (d + 1) ∧ (fun x => (v (snoc t x false) - v (snoc t x true)) / root (walk u x.1 • t.aff)) ∈ (H u).L d := by
  induction u generalizing d with
  | nil =>
    have (a b : Frac ι) (m : a ∈ forms ι (d + 1)) (k : (a - b) / root t.aff ∈ forms ι d) : (a - t.refl • b) / root t.aff ∈ forms ι d := by
      have := diff_mem_forms t.aff (sub_mem m (mul_mem_forms k (root_mem t.aff)))
      rw [div_mul_cancel₀ _ (root_ne_zero _), sub_sub_cancel, add_sub_cancel_right] at this
      simpa [← add_div] using add_mem k this
    refine (mem_cons (w := [])).trans ?_
    simp only [wordOf, Obj.mem_free, Unique.forall_iff, Pi.zero_apply, sub_zero, add_sub_cancel_right, walk_nil, one_smul]
    exact and_congr_right fun m => ⟨fun k => by simpa only [refl_refl] using! this _ _ m k, this _ _ m⟩
  | cons s u ih =>
    refine (mem_cons (w := u ++ [t])).trans ?_
    rw [show d + 1 - 1 = d - 1 + 1 by omega, ih, ih, mem_cons, mem_cons, and_and_and_comm, show d + 1 - 1 = d - 1 + 1 by omega]
    refine and_congr .rfl ?_
    congr! 2 <;> ext x
    · simp; rfl
    have (b c : _) : Sub.cons (s := s) (b, snoc t x c) = snoc t (Sub.cons (s := s) (b, x)) c := rfl
    simp [this, smul_sub, mul_smul]; ring

def mask (t : C.Node) (y : C.AffWeyl) : End ℂ (Sub u → Frac ι) := .mulLeft ℂ fun x => if walk u x.1 = y then root (y • t.aff) else 0

@[simp] theorem mask_apply (v) (x : Sub u) : mask t y v x = if walk u x.1 = y then root (y • t.aff) * v x else 0 := by simp [mask]

def prolongByNode (t : C.Node) (y : C.AffWeyl) : (Sub u → Frac ι) →ₗ[ℂ] Sub (u ++ [t]) → Frac ι := mask t y ∘ₗ .funLeft ℂ _ (.of u ·.1)

@[simp] theorem prolongByNode_apply (v) (x : Sub u) (b) : prolongByNode t y v (snoc t x b) = if walk u x.1 = y * step t.aff b then root (y • t.aff) * v x else 0 := by
  simp [prolongByNode, ← eq_mul_inv_iff_mul_eq]; simp [snoc]

@[simp] theorem refl_ne_one (t : C.Node) : t.aff.refl ≠ 1 := fun e => by simpa using congr(AffWeyl.length $e)

theorem mask_mem {v} (m : v ∈ onto u {y, y * t.refl} d) : mask t y v ∈ onto u {y} (d + 1) := mem_over.2 <| by
  refine ⟨Obj.congr (i := d + 1) (Submodule.smul_mem _ (2⁻¹ : ℂ) (add_mem (Obj.left _ (root_mem (y • t.aff)) m.1) (Obj.right _ (root_mem t.aff) m.1))) fun x => ?_,
    by simp +contextual⟩
  obtain (e | e) | e := em (walk u x.1 = y ∨ walk u x.1 = y * t.refl)
  · simp [wordOf_endpoint, e]; module
  · simp [wordOf_endpoint, e, mul_smul]
  · simp [(mem_over.1 m).2 x e]

theorem map_prolongByNode : (onto u {y, y * t.refl} d).map (prolongByNode t y) = onto (u ++ [t]) {y} (d + 1) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => mem_over.2 ⟨mem_snoc.2 ⟨Obj.congr (mask_mem m).1 (by simp), Obj.congr m.1 fun x => ?_⟩,
    by simp +contextual [prolongByNode]⟩) fun v m => ?_
  · obtain (e | e) | e := em (walk u x.1 = y ∨ walk u x.1 = y * t.refl)
    · simp [e]
    · simp [e, mul_smul]
    · simp [(mem_over.1 m).2 x e]
  have z (x b) (ne : walk u x.1 ≠ y * step t.aff b) : v (snoc t x b) = 0 := (mem_over.1 m).2 _ (by simpa [← eq_mul_inv_iff_mul_eq])
  refine ⟨_, mem_over.2 ⟨(mem_snoc.1 m.1).2, by simp +contextual [z]⟩, funext (forall_snoc fun x b => ?_)⟩
  rw [prolongByNode_apply]; split_ifs with e
  · have := z x (!b); cases b <;> simp [e] at this <;> simp [this, e, mul_smul, mul_div_cancel₀]
  · exact (z x b e).symm

theorem ker_prolongByNode : onto u {y, y * t.refl} d ⊓ (prolongByNode t y).ker = ⊥ := (Submodule.eq_bot_iff _).2 fun v ⟨m, (z : _ = _)⟩ => funext fun x => by
  obtain (e | e) | e := em (walk u x.1 = y ∨ walk u x.1 = y * t.refl)
  exacts [by simpa [e] using congrFun z (snoc t x false), by simpa [e] using congrFun z (snoc t x true), (mem_over.1 m).2 x e]

theorem ker_mask : onto u {y, y * t.refl} d ⊓ (mask t y).ker = onto u {y * t.refl} d := by
  ext v
  simp only [Submodule.mem_inf, mem_over, LinearMap.mem_ker, funext_iff, and_assoc, ← forall_and]
  refine and_congr .rfl (forall_congr' fun x => ?_)
  by_cases e : walk u x.1 = y <;> simp [e]

theorem map_mask (p : ¬(y • t.aff).Pos) : (onto u {y, y * t.refl} d).map (mask t y) = onto u {y} (d + 1) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun _ => mask_mem) ?_
  have a := (finrank_split (onto u {y, y * t.refl} d) (mask t y)).symm.trans (finrank_split _ (prolongByNode t y))
  rw [map_prolongByNode, ker_prolongByNode, ker_mask, finrank_bot] at a
  obtain ⟨-, r, l⟩ := (right_cases t y).resolve_left (p ·.1)
  have shift (n q) : hilbert ι n (T (-1) * q) = hilbert ι (n + 1) q := q.induction_on' (by simp +contextual [mul_add, -T_mul]) fun k c => by
    rw [mul_left_comm, ← T_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_zsmul, map_zsmul, hilbert_T, hilbert_T, show n - (-1 + k) = n + 1 - k by ring]
  suffices (finrank ℂ (onto (u ++ [t]) {y} (d + 1)) : ℤ) = finrank ℂ (onto u {y * t.refl} d) + finrank ℂ (onto u {y} (d + 1)) by omega
  simp only [finrank_over, kazhdanLusztigWordProduct_snoc, onRight_apply, r, map_add, shift, List.length_append, List.length_singleton]
  congr 3 <;> omega

end ArthurParameters.Ramified
