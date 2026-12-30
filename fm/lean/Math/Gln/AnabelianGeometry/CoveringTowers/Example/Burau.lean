import Gln.AnabelianGeometry.CoveringTowers.Example.LineSteps
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Birman

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Function Topology Matrix AnabelianReciprocity.Forms.HyperbolicCurveLGroup

namespace Burau

@[ext] structure Dihedral (V : Type) where
  shift : V
  sign : ℤˣ

namespace Dihedral

variable {V : Type}

instance instTopologicalSpace : TopologicalSpace (Dihedral V) := ⊥

instance instDiscreteTopology : DiscreteTopology (Dihedral V) := ⟨rfl⟩

instance instFinite [Finite V] : Finite (Dihedral V) :=
  .of_surjective (fun x : V × ℤˣ => ⟨x.1, x.2⟩) fun x => ⟨(x.1, x.2), rfl⟩

variable [AddCommGroup V]

instance instMul : Mul (Dihedral V) := ⟨fun x y => ⟨x.shift + x.sign • y.shift, x.sign * y.sign⟩⟩

instance instOne : One (Dihedral V) := ⟨⟨0, 1⟩⟩

instance instInv : Inv (Dihedral V) := ⟨fun x => ⟨-(x.sign • x.shift), x.sign⟩⟩

@[simp] theorem mul_def (x y : Dihedral V) : x * y = ⟨x.shift + x.sign • y.shift, x.sign * y.sign⟩ := rfl

@[simp] theorem one_def : (1 : Dihedral V) = ⟨0, 1⟩ := rfl

@[simp] theorem inv_def (x : Dihedral V) : x⁻¹ = ⟨-(x.sign • x.shift), x.sign⟩ := rfl

instance instGroup : Group (Dihedral V) := .ofLeftAxioms (by simp [mul_smul, add_assoc, mul_assoc]) (by simp) (by simp)

def map (T : V →+ V) : Dihedral V →ₜ* Dihedral V :=
  ⟨.mk' (fun x => ⟨T x.shift, x.sign⟩) (by simp [Units.smul_def]), continuous_of_discreteTopology⟩

@[simp] theorem map_apply (T : V →+ V) (x : Dihedral V) : map T x = ⟨T x.shift, x.sign⟩ := rfl

end Dihedral

variable {m : ℕ}

def loop (i : Fin m) : ProSurface 0 (m + 1) := η (SurfaceGroup.c i.succ)

theorem loop_induction {P : ProSurface 0 (m + 1) → Prop} (closed : IsClosed {x | P x}) (one : P 1)
    (step : ∀ x i, P x → P (x * loop i) ∧ P (x * (loop i)⁻¹)) (x) : P x := by
  refine denseRange_η.induction_on x closed fun w => ?_
  let H := Subgroup.closure (Set.range fun i : Fin m => SurfaceGroup.c (g := 0) i.succ)
  have hs (i : Fin m) : SurfaceGroup.c i.succ ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
  have h₀ : SurfaceGroup.c 0 * (List.ofFn fun i : Fin m => SurfaceGroup.c (g := 0) i.succ).prod = 1 := by
    simpa [AnabelianReciprocityLaw.surfaceWord] using SurfaceGroup.relation (g := 0) (n := m + 1)
  have hw : w ∈ H := SurfaceGroup.mem_of_generators H (·.elim0) (·.elim0) (Fin.cases
    (eq_inv_of_mul_eq_one_left h₀ ▸ inv_mem (list_prod_mem (List.forall_mem_ofFn_iff.2 hs))) hs) w
  induction hw using Subgroup.closure_induction_right with
  | one => rwa [map_one]
  | mul_right _ _ _ h ih => obtain ⟨i, rfl⟩ := h; rw [map_mul]; exact (step _ i ih).1
  | mul_inv_cancel _ _ _ h ih => obtain ⟨i, rfl⟩ := h; rw [map_mul, map_inv]; exact (step _ i ih).2

theorem loop_ext {A : Type} [Group A] [TopologicalSpace A] [T2Space A] (f f' : ProSurface 0 (m + 1) →ₜ* A)
    (h : ∀ i, f (loop i) = f' (loop i)) : ∀ x, f x = f' x :=
  loop_induction (isClosed_eq (map_continuous f) (map_continuous f')) (by simp) (by simp +contextual [h])

variable (p : ℕ)

def colour : Fin (m + 1) → Fin m → ZMod p := Fin.snoc (fun j => Pi.single j 1) 0

def intersection (i j : Fin m) : ZMod p := if j < i then 2 else if i < j then -2 else 0

def picardLefschetz (i : Fin m) : (Fin m → ZMod p) →+ Fin m → ZMod p :=
  .mk' (fun v => v + Pi.single i (intersection p i ⬝ᵥ v)) fun _ _ => by
    rw [dotProduct_add, Pi.single_add, add_add_add_comm]

def standardPush (i : Fin m) : Aut (ProSurface 0 (m + 1 + 1)) := hatAut (Push.push (.inr (.inr i.succ)))

theorem standardPush_mem (i : Fin m) : standardPush i ∈ pushes 0 (m + 1) := by
  simpa [standardPush] using Push.proPush_mem (η (Push.gen (g := 0) (.inr (.inr i.succ))))

variable [NeZero p]

def colouring : ProSurface 0 (m + 1 + 1) →ₜ* Dihedral (Fin m → ZMod p) :=
  Completion.lift <| SurfaceGroup.lift (·.elim0) (·.elim0)
    (Fin.cons (List.ofFn fun i => ⟨colour p i, -1⟩).prod⁻¹ fun i => ⟨colour p i, -1⟩) <| by
      rw [AnabelianReciprocityLaw.surfaceWord, List.ofFn_succ (n := m + 1)]
      simp only [List.ofFn_zero, List.prod_nil, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
        inv_mul_cancel, mul_one]

@[simp] theorem colouring_loop (i : Fin (m + 1)) : colouring p (loop i) = ⟨colour p i, -1⟩ := by
  rw [colouring, loop, Completion.lift_η, SurfaceGroup.lift_c, Fin.cons_succ]

theorem colouring_standardPush (i : Fin m) :
    ∀ x, colouring p (standardPush i x) = (colouring p x).map (picardLefschetz p i) := by
  have hτ : colouring (m := m) p (η Push.τ) = ⟨0, -1⟩ := (colouring_loop p (.last m)).trans (by simp [colour])
  have hg (j : Fin m) : colouring p (η (Push.gen (.inr (.inr j.succ)))) = ⟨Pi.single j 1, -1⟩ :=
    (colouring_loop p j.castSucc).trans (by simp [colour])
  refine loop_ext ((colouring p).comp (standardPush i).hom) ((Dihedral.map _).comp (colouring p))
    (Fin.lastCases ?_ fun j => ?_)
  · change colouring p (standardPush i (η Push.τ)) = Dihedral.map _ (colouring p (η Push.τ))
    simp [standardPush, hτ]
  · change colouring p (standardPush i (η (Push.gen (.inr (.inr j.succ))))) =
      Dihedral.map _ (colouring p (η (Push.gen (.inr (.inr j.succ)))))
    rcases lt_trichotomy j i with h | rfl | h
    · simp [standardPush, Push.push_gen, Push.left, Push.right, hτ, hg, h, Fin.val_inj, h.ne',
        picardLefschetz, intersection, ← one_add_one_eq_two (R := ZMod p), Pi.single_add]
      abel
    · simp [standardPush, hg, picardLefschetz, intersection]
    · simp [standardPush, Push.push_gen, Push.left, Push.right, hτ, hg, h, Fin.val_inj, h.ne, h.not_gt,
        picardLefschetz, intersection, ← one_add_one_eq_two (R := ZMod p), Pi.single_add, Pi.single_neg]
      abel

theorem eventually_colouring :
    ∀ᶠ α in 𝓝 (1 : Aut (ProSurface 0 (m + 1 + 1))), ∀ x, colouring p (α x) = colouring p x := by
  refine (Filter.eventually_all.2 fun i => ?_).mono fun α => loop_ext ((colouring p).comp α.hom) (colouring p)
  exact ((IsLocallyConstant.iff_continuous _).2
    ((map_continuous (colouring p)).comp (Aut.continuous_apply (loop i)))).eventually_eq 1

end Burau

namespace IsDoubleCover

open Burau

variable {m : ℕ} {Δ : Type} [Group Δ] [TopologicalSpace Δ] {N : Subgroup (ProSurface 0 (m + 1 + 1))}
  {q : N →ₜ* Δ} (H : IsDoubleCover N q)

include H

theorem mul_loop_mem {x} (i) : x * loop i ∈ N ↔ x ∉ N := by
  simp [Subgroup.mul_mem_iff_of_index_two H.index, loop, H.notMem]

def pair (i j : Fin (m + 1)) : N := ⟨loop i * loop j, (H.mul_loop_mem j).2 (H.notMem _)⟩

theorem pair_ext {A : Type} [Group A] [TopologicalSpace A] [T2Space A] (f f' : N →ₜ* A)
    (h : ∀ i j, f (H.pair i j) = f' (H.pair i j)) (x : N) : f x = f' x := by
  let S := (f.toMonoidHom.eqLocus f'.toMonoidHom).map N.subtype
  have closed : IsClosed (S : Set (ProSurface 0 (m + 1 + 1))) :=
    (N.isClosed_of_isOpen H.isOpen).isClosedMap_subtype_val _ (isClosed_eq f.continuous f'.continuous)
  have hS (i j) : loop i * loop j ∈ S := ⟨H.pair i j, h i j, rfl⟩
  have key : ∀ y, y ∈ S ∨ y * loop 0 ∈ S := by
    refine loop_induction (closed.union (closed.preimage (f := (· * loop 0)) (by fun_prop))) (.inl S.one_mem) ?_
    rintro y i (hy | hy)
    · exact ⟨.inr (mul_assoc y _ _ ▸ mul_mem hy (hS i 0)),
        .inr (by simpa [mul_assoc] using mul_mem (mul_mem hy (inv_mem (hS i i))) (hS i 0))⟩
    · exact ⟨.inl (by simpa [mul_assoc] using mul_mem (mul_mem hy (inv_mem (hS 0 0))) (hS 0 i)),
        .inl (by simpa [mul_assoc] using mul_mem hy (inv_mem (hS i 0)))⟩
  exact (Subgroup.mem_map_iff_mem (K := f.toMonoidHom.eqLocus f'.toMonoidHom) N.subtype_injective).1 <|
    (key x).resolve_right fun hx => (H.mul_loop_mem 0).1 (Subgroup.map_subtype_le _ hx) x.2

theorem map_pair_self (i) : q (H.pair i i) = 1 :=
  (H.ker _).2 <| Subgroup.le_topologicalClosure _ <| Subgroup.subset_normalClosure ⟨i.succ, sq _⟩

theorem map_pair (i j k) : q (H.pair i j) = q (H.pair i k) / q (H.pair j k) := by
  have : H.pair i j = H.pair i k * (H.pair j k)⁻¹ * H.pair j j := by ext; simp [pair, mul_assoc]
  rw [this, map_mul, H.map_pair_self, mul_one, map_mul, map_inv, div_eq_mul_inv]

variable (p : ℕ) [NeZero p]

theorem sign_eq_one {x} : (colouring p x).sign = 1 ↔ x ∈ N := by
  have key : ∀ y : N, (colouring p y.1).sign = 1 := H.pair_ext
    ⟨.mk' (fun y => (colouring p y.1).sign) (by simp), (continuous_of_discreteTopology (f := Dihedral.sign)).comp
      ((map_continuous (colouring p)).comp continuous_subtype_val)⟩ 1 fun i j =>
      show (colouring p (loop i * loop j)).sign = 1 by simp
  refine ⟨fun h => by_contra fun hx => ?_, fun h => key ⟨x, h⟩⟩
  simpa [h] using key ⟨_, (H.mul_loop_mem 0).2 hx⟩

theorem colouring_eq_one {x : N} (h : q x = 1) : colouring p x.1 = 1 := by
  refine Subgroup.topologicalClosure_minimal (t := (colouring p).toMonoidHom.ker) _
    (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun i => ?_))
    (isClosed_eq (colouring p).continuous continuous_const) ((H.ker x).1 h)
  simp [sq, (Int.units_eq_one_or _).resolve_left ((H.sign_eq_one p).not.2 (H.notMem i))]

theorem exists_homology [T2Space Δ] : ∃ h : Δ →ₜ* Multiplicative (Fin m → ZMod p), IsHomologyMod h ∧
    ∀ x, (h (q x)).toAdd = (colouring p x.1).shift := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen H.isOpen).isCompact
  obtain ⟨h, hh⟩ : ∃ h : Δ →ₜ* Multiplicative (Fin m → ZMod p), ∀ x, h (q x) = .ofAdd (colouring p x.1).shift := by
    let t : N →* Multiplicative (Fin m → ZMod p) :=
      .mk' (fun x => .ofAdd (colouring p x.1).shift) fun x y => by simp [(H.sign_eq_one p).2 x.2]
    let h := q.toMonoidHom.liftOfSurjective H.surjective ⟨t, fun x hx => by simp [t, H.colouring_eq_one p hx]⟩
    have hh (x) : h (q x) = t x := MonoidHom.liftOfRightInverse_comp_apply q.toMonoidHom ..
    refine ⟨⟨h, ((map_continuous q).isClosedMap.isQuotientMap q.continuous H.surjective).continuous_iff.2 ?_⟩, hh⟩
    exact ((continuous_of_discreteTopology (f := fun d : Dihedral _ => Multiplicative.ofAdd d.shift)).comp
      ((map_continuous (colouring p)).comp continuous_subtype_val)).congr fun x => (hh x).symm
  have basis (j : Fin m) : h (q (H.pair j.castSucc (.last m))) = .ofAdd (Pi.single j 1) := by
    simp [hh, pair, colour]
  refine ⟨h, ⟨fun v => ?_, fun f => H.surjective.forall.2 fun x hx => ?_⟩, fun x => congr($(hh x).toAdd)⟩
  · have : v = ∏ j, Multiplicative.ofAdd (Pi.single j 1) ^ (v.toAdd j).val :=
      Multiplicative.toAdd.injective <| funext fun k => by simp [Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    exact this ▸ h.toMonoidHom.range.prod_mem fun j _ => pow_mem (MonoidHom.mem_range.2 ⟨_, basis j⟩) _
  · let l : Multiplicative (Fin m → ZMod p) →ₜ* Multiplicative (ZMod p) :=
      ⟨.mk' (fun v => .ofAdd ((fun j : Fin m => (f (q (H.pair j.castSucc (.last m)))).toAdd) ⬝ᵥ v.toAdd))
        (by simp), continuous_of_discreteTopology⟩
    have hl : ∀ i, l (h (q (H.pair i (.last m)))) = f (q (H.pair i (.last m))) :=
      Fin.lastCases (by simp [H.map_pair_self]) fun j => by
        rw [basis]; exact congrArg Multiplicative.ofAdd (dotProduct_single_one _ j)
    simpa [hx] using H.pair_ext (f.comp q) (l.comp (h.comp q))
      (fun i j => by simp [H.map_pair i j (.last m), hl]) x

end IsDoubleCover

open Burau in
theorem picardLefschetzStep : PicardLefschetzStep := fun p g _ hp _ => by
  refine ⟨_, eventually_colouring p, fun Δ _ _ _ _ N q H => ?_⟩
  obtain ⟨h, homology, hh⟩ := H.exists_homology p
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨h, homology, fun i => ⟨_, standardPush_mem i, (2 : ZMod p) • intersection p i, fun j => ?_,
    fun β hβ x => ?_⟩⟩
  · rcases lt_trichotomy j i with h | rfl | h
    · simp [intersection, h, h.ne, two]
    · simp [intersection]
    · simp [intersection, h, h.ne', h.not_gt, two]
  · have key (y) : colouring p (β y) = (colouring p y).map (picardLefschetz p i) := by
      rw [← hβ y, ← colouring_standardPush, Aut.mul_apply, Aut.apply_inv_self]
    refine ⟨⟨β (β x), (H.sign_eq_one p).1 (by simp [key, (H.sign_eq_one p).2 x.2])⟩, rfl, ?_⟩
    simp [hh, key, picardLefschetz, show intersection p i i = 0 by simp [intersection], two_mul,
      Pi.single_add, add_assoc]

end MainClauses.AnabelianReciprocity.Tower.Example
