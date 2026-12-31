import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Cycle

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Pairing

open Function

variable {p g : ℕ} [Fact p.Prime] {Q Q' R V : Type} [Group Q] [TopologicalSpace Q] [Group Q']
  [TopologicalSpace Q'] [Ring R] [AddCommGroup V] [Module R V] [TopologicalSpace V] {σ : Q →* R}
  {z z' : Q → V}

def cap (x : Fin g ⊕ Fin g → Q) (z : Q → V) (j : Fin g ⊕ Fin g) : V :=
  z (positive x j)⁻¹ - z (negative x j)⁻¹

variable (σ z) in
structure IsCrossed : Prop where
  continuous : Continuous z
  mul : ∀ x y, z (x * y) = z x + σ x • z y

namespace IsCrossed

variable (h : IsCrossed σ z)
include h

theorem one : z 1 = 0 := by simpa using h.mul 1 1

theorem inv (x : Q) : z x⁻¹ = -(σ x⁻¹ • z x) := by
  rw [eq_neg_iff_add_eq_zero, ← h.mul, inv_mul_cancel, h.one]

theorem conj (x : Q) {y : Q} (hy : σ y = 1) : z (x * y * x⁻¹) = σ x • z y := by
  rw [h.mul, h.mul, map_mul, hy, mul_one, add_right_comm, ← h.mul, mul_inv_cancel, h.one, zero_add]

theorem comp (f : Q' →ₜ* Q) : IsCrossed (σ.comp f.toMonoidHom) fun x => z (f x) :=
  ⟨h.continuous.comp f.continuous, fun x y => by simp [h.mul]⟩

def zeros : Subgroup Q where
  carrier := {x | z x = 0}
  one_mem' := h.one
  mul_mem' {x y} (hx : _ = _) (hy : _ = _) := by simp [h.mul, hx, hy]
  inv_mem' {x} (hx : _ = _) := by simp [h.inv, hx]

@[simp]
theorem mem_zeros {x : Q} : x ∈ h.zeros ↔ z x = 0 := .rfl

theorem sum_smul_apply (x : Fin g ⊕ Fin g → Q) :
    ∑ j, (σ (positive x j) - σ (negative x j)) • z (x j) = z (surfaceRelator x) := by
  simpa only [evaluate, sub_sub_sub_cancel_right, sub_smul, h.one, sub_zero] using
    evaluate_eq_sub x (c := fun u v => σ u • z v - z v) z fun u v => by rw [h.mul]; abel

theorem sum_smul_cap (x : Fin g ⊕ Fin g → Q) :
    ∑ j, (σ (x j)⁻¹ - 1) • cap x z j = z (surfaceRelator x)⁻¹ := by
  simpa only [evaluate, cap, smul_sub, inv_one, h.one, sub_zero] using
    evaluate_eq_sub x (c := fun u v => (σ v⁻¹ - 1) • z u⁻¹) (z ·⁻¹) fun u v => by
      rw [mul_inv_rev, h.mul, sub_smul, one_smul]; abel

theorem smul_cap (x : Fin g ⊕ Fin g → Q) (j : Fin g ⊕ Fin g) :
    σ (negative x j) • cap x z j = z (negative x j * (positive x j)⁻¹) := by
  simp [cap, h.mul, h.inv (negative x j), smul_smul, ← map_mul, add_comm]

theorem mem_of_generates {X : Set Q} (hX : TopologicallyGenerates X) {S : AddSubgroup V}
    (hS : IsClosed (S : Set V)) (hσ : ∀ x, ∀ v ∈ S, σ x • v ∈ S) (hz : ∀ x ∈ X, z x ∈ S) (x : Q) :
    z x ∈ S :=
  let U : Subgroup Q :=
    { carrier := {x | z x ∈ S}
      one_mem' := by simp [h.one]
      mul_mem' {x y} hx hy := show z _ ∈ S from h.mul x y ▸ S.add_mem hx (hσ _ _ hy)
      inv_mem' {x} hx := show z _ ∈ S from h.inv x ▸ S.neg_mem (hσ _ _ hx) }
  hX.mem (U := U) (hS.preimage h.continuous) hz x

variable [IsTopologicalAddGroup V]

theorem sub (h' : IsCrossed σ z') : IsCrossed σ (z - z') :=
  ⟨h.continuous.sub h'.continuous, fun x y => by simp only [Pi.sub_apply, h.mul, h'.mul, smul_sub]; abel⟩

variable [T2Space V]

theorem ext (h' : IsCrossed σ z') {ι : Type} {x : ι → Q} (hx : TopologicallyGenerates (Set.range x))
    (hz : ∀ i, z (x i) = z' (x i)) : z = z' :=
  sub_eq_zero.1 <| funext <| (h.sub h').mem_of_generates hx (S := ⊥) isClosed_singleton (by simp)
    (by simp [hz])

theorem eq_of_cap_eq (h' : IsCrossed σ z') (P : Presentation p g Q)
    (hz : ∀ j, cap P.gen z j = cap P.gen z' j) : z = z' :=
  h.ext h' (topologicallyGenerates_dual.range_comp P.hom P.surjective) fun j => by
    simp only [map_mul, map_inv, map_positive, map_negative, P.hom_gen, ← h.smul_cap, ← h'.smul_cap, hz]

end IsCrossed

omit [Fact p.Prime] in
theorem Presentation.exists_descend [T2Space Q] [T2Space V] (P : Presentation p g Q)
    {d : FreeProP p (Fin g ⊕ Fin g) → V} (h : IsCrossed (σ.comp P.hom.toMonoidHom) d)
    (hr : d (relator p g) = 0) : ∃ z, IsCrossed σ z ∧ ∀ u, z (P.hom u) = d u := by
  have : (P.hom.toMonoidHom.ker ⊓ h.zeros).Normal :=
    ⟨fun v ⟨(hv : P.hom v = 1), (hd : d v = 0)⟩ u => by simp [h.conj u (y := v), hv, hd]⟩
  have hker := P.ker_eq.trans_le <| consequences_le (N := P.hom.toMonoidHom.ker ⊓ h.zeros)
    ((Profinite.isClosed_ker _).inter (isClosed_eq h.continuous continuous_const)) ⟨P.hom_relator, hr⟩
  have hd (u) : d (surjInv P.surjective (P.hom u)) = d u := by
    have : d (u⁻¹ * surjInv P.surjective (P.hom u)) = 0 := (hker (by simp [surjInv_eq])).2
    simpa [this] using h.mul u (u⁻¹ * surjInv P.surjective (P.hom u))
  refine ⟨fun x => d (surjInv P.surjective x), ⟨?_, P.surjective.forall₂.2 fun u v => ?_⟩, hd⟩
  · exact (Profinite.isQuotientMap_of_surjective _ P.surjective).continuous_iff.2
      (h.continuous.congr fun u => (hd u).symm)
  · rw [← map_mul, hd, hd, hd]
    exact h.mul u v

variable (p σ V) in
def IsIntegrable : Prop :=
  ∃ ε : Iwasawa p Q →+* R, (∀ v : V, Continuous fun a => ε a • v) ∧ ∀ x, ε (Iwasawa.of p x) = σ x

namespace IsIntegrable

variable [IsTopologicalAddGroup V] (hσ : IsIntegrable p V σ)
include hσ

theorem isCrossed_coboundary [IsTopologicalGroup Q] (v : V) : IsCrossed σ fun x => σ x • v - v := by
  obtain ⟨ε, hε, h⟩ := hσ
  refine ⟨(((hε v).comp Iwasawa.continuous_of).congr fun x => by simp [h]).sub continuous_const,
    fun x y => by simp [mul_smul, smul_sub]⟩

theorem exists_free {ι : Type} [Fintype ι] [DecidableEq ι] (π : FreeProP p ι →ₜ* Q)
    {y : ι → FreeProP p ι} (hy : TopologicallyGenerates (Set.range y)) (β : ι → V) :
    ∃ d, IsCrossed (σ.comp π.toMonoidHom) d ∧ ∀ j, d (y j) = β j := by
  obtain ⟨ε, hε, h⟩ := hσ
  have hs := FreeProP.lift_surjective p hy
  obtain ⟨e, he⟩ : ∃ e : FreeProP p ι ≃ₜ* FreeProP p ι, ∀ j, e (FreeProP.gen p j) = y j :=
    ⟨Profinite.equivOfBijective _ ⟨IsTopologicallyFG.injective_of_surjective _ hs, hs⟩,
      FreeProP.lift_gen p y⟩
  refine ⟨fun u => ∑ j, ε (fox (π.comp (e : _ →ₜ* FreeProP p ι)) (e.symm u) j) • β j,
    ⟨continuous_finsetSum _ fun j _ => (hε _).comp (by fun_prop), fun u v => ?_⟩, fun j => ?_⟩
  · simp [fox_mul, h, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · simp [← he, Pi.single_apply]

variable [T2Space Q] [T2Space V] (P : Presentation p g Q)

theorem exists_apply_gen (β : Fin g ⊕ Fin g → V)
    (hβ : ∑ j, (σ (positive P.gen j) - σ (negative P.gen j)) • β j = 0) :
    ∃ z, IsCrossed σ z ∧ ∀ j, z (P.gen j) = β j := by
  obtain ⟨d, h, hd⟩ := hσ.exists_free P.hom (FreeProP.topologicallyGenerates p _) β
  obtain ⟨z, hz, hzd⟩ := P.exists_descend h <| by
    simpa [← h.sum_smul_apply, hd, map_positive, map_negative] using hβ
  exact ⟨z, hz, fun j => (hzd _).trans (hd j)⟩

theorem exists_cap (w : Fin g ⊕ Fin g → V) (hw : ∑ j, (σ (P.gen j)⁻¹ - 1) • w j = 0) :
    ∃ z, IsCrossed σ z ∧ ∀ j, cap P.gen z j = w j := by
  obtain ⟨d, h, hd⟩ := hσ.exists_free P.hom topologicallyGenerates_dual
    fun j => σ.comp P.hom.toMonoidHom (negative (FreeProP.gen p) j) • w j
  have hd (j) : cap (FreeProP.gen p) d j = w j :=
    ((Group.isUnit _).map (σ.comp P.hom.toMonoidHom)).smul_left_cancel.1 ((h.smul_cap _ j).trans (hd j))
  obtain ⟨z, hz, hzd⟩ := P.exists_descend h <| h.zeros.inv_mem_iff.1 <| by
    rw [h.mem_zeros, ← h.sum_smul_cap]
    simpa [hd] using hw
  exact ⟨z, hz, fun j => by simp [← hd, cap, ← hzd, map_positive, map_negative]⟩

end IsIntegrable

end MainClauses.AnabelianReciprocity.Tower.Exact.Pairing
