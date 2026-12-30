import Mathlib
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
open Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.InvariantFormRiesz
variable {H Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup Y] [Module ℂ Y]
theorem riesz {W : Submodule ℂ Y} [FiniteDimensional ℂ W] (P : Y →ₗ[ℂ] Y →ₗ⋆[ℂ] ℂ)
    (pos : ∀ a, a ≠ 0 → P a a ≠ 0) (l : Y →ₗ⋆[ℂ] ℂ) : ∃ w ∈ W, ∀ x ∈ W, P w x = l x := by
  let b := Module.finBasis ℂ W
  let D : W →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    LinearMap.pi fun i => (P.flip (b i : Y)).comp W.subtype
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun w hw => ?_
    by_contra hne
    have h0 : (P (w : Y)).comp W.subtype = 0 := b.ext fun i => congrFun hw i
    exact pos (w : Y) (fun h => hne (Subtype.ext h)) (by simpa using congr($h0 w))
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨w, hw⟩ := hsurj fun i => l (b i)
  refine ⟨w, w.2, fun x hx => ?_⟩
  have h1 : (P (w : Y)).comp W.subtype = l.comp W.subtype := b.ext fun i => congrFun hw i
  simpa using congr($h1 ⟨x, hx⟩)
theorem avg {ρ : Representation ℂ H Y} (hs : SymplecticTransfer.Smooth ρ) {J : Subgroup H} (hJ : IsCompact (J : Set H))
    (Q : Y →ₗ⋆[ℂ] ℂ) (hQ : ∀ k ∈ J, ∀ x, Q (ρ k x) = Q x) (h0 : ∀ x, (∀ k ∈ J, ρ k x = x) → Q x = 0) (x : Y) :
    Q x = 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let S : Subgroup H :=
    { carrier := {h | ρ h x = x}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  let J' := S.subgroupOf J
  have : Finite (J ⧸ J') := Subgroup.quotient_finite_of_isOpen J' ((hs x).preimage continuous_subtype_val)
  have := Fintype.ofFinite (J ⧸ J')
  have n0 : (Fintype.card (J ⧸ J') : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ a : J, ρ ((QuotientGroup.mk a : J ⧸ J').out : H) x = ρ (a : H) x := fun a => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J' a
    rw [hj, Subgroup.coe_mul, map_mul, Module.End.mul_apply, show ρ (j.1 : H) x = x from j.2]
  have fix : ∀ k ∈ J, ρ k (∑ c : J ⧸ J', ρ (c.out : H) x) = ∑ c : J ⧸ J', ρ (c.out : H) x := fun k hk => by
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : J)) _ _ fun c => ?_
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, e]
    simp [map_mul]
  have h1 := h0 _ fix
  rw [map_sum, Finset.sum_congr rfl fun c _ => hQ _ c.out.2 x, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left n0
theorem rep_form {ρ : Representation ℂ H Y} (ha : SymplecticTransfer.Admis ρ) {J : Subgroup H} (hJo : IsOpen (J : Set H))
    (hJ : IsCompact (J : Set H)) (P : Y →ₗ[ℂ] Y →ₗ⋆[ℂ] ℂ) (inv : ∀ g a b, P (ρ g a) (ρ g b) = P a b)
    (pos : ∀ a, a ≠ 0 → P a a ≠ 0) (l : Y →ₗ⋆[ℂ] ℂ) (hl : ∀ k ∈ J, ∀ x, l (ρ k x) = l x) :
    ∃ y, (∀ k ∈ J, ρ k y = y) ∧ ∀ x, P y x = l x := by
  obtain ⟨W0, hf, hW0⟩ := ha.2 J hJo
  let W : Submodule ℂ Y :=
    { carrier := {x | ∀ k ∈ J, ρ k x = x}
      add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun c x hx k hk => by rw [map_smul, hx k hk] }
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (show W ≤ W0 from hW0)
  obtain ⟨y, hy, hyl⟩ := riesz (W := W) P pos l
  refine ⟨y, hy, fun x => sub_eq_zero.1 ?_⟩
  refine avg ha.1 hJ (P y - l) (fun k hk x => ?_) (fun x hx => ?_) x
  · simp only [LinearMap.sub_apply]
    rw [hl k hk, ← inv k y x, hy k hk]
  · simp only [LinearMap.sub_apply]
    rw [hyl x hx, sub_self]
end GT.InvariantFormRiesz
