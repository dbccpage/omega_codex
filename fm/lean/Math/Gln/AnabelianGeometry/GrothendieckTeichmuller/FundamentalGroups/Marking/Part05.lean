import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

private theorem eval_firstGenerator (a b : P) : ev a b fx = a := by
  simp [ev, fx, Hat.lift_of]

private theorem evy (a b : P) : ev a b fy = b := by
  simp [ev, fy, Hat.lift_of]
end

private theorem ind (S : Subgroup F2) (hc : IsClosed (S : Set F2)) (hx : fx ∈ S) (hy : fy ∈ S)
    (w : F2) : w ∈ S := by
  refine Hat.dense.induction_on (p := fun w => w ∈ S) w hc fun v => ?_
  induction v using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => rw [map_one]; exact S.one_mem
  | of i => fin_cases i; exacts [hx, hy]
  | inv_of i h => rw [map_inv]; exact S.inv_mem h
  | mul a b ha hb => rw [map_mul]; exact S.mul_mem ha hb

variable {G : Type} [Group G]

private def pA (x : G) : Equiv.Perm (G × G × Prop) :=
  Function.Involutive.toPerm (fun p => (x * p.2.1, x⁻¹ * p.1, p.2.2)) fun p => by simp

private def signedSwapPerm : Equiv.Perm (G × G × Prop) :=
  Function.Involutive.toPerm (fun p => (p.2.1, p.1, (p.2.2 ↔ (p.1 = 1 ∧ p.2.1 = 1)))) fun p => by
    obtain ⟨u, v, e⟩ := p
    refine Prod.ext rfl (Prod.ext rfl (propext ?_))
    dsimp only
    tauto

private theorem cj (x : G) : (pA x * signedSwapPerm)⁻¹ = signedSwapPerm * (pA x * signedSwapPerm) * signedSwapPerm⁻¹ := by
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  rfl

private theorem key [Finite G] [TopologicalSpace G] [DiscreteTopology G] (q : F2 →* G)
    (hq : Continuous q) (g : F2) (hg : io g = g) : q g = 1 := by
  let _ : TopologicalSpace (Equiv.Perm (G × G × Prop)) := ⊥
  have : DiscreteTopology (Equiv.Perm (G × G × Prop)) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm (G × G × Prop)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let φ : F2 →ₜ* Equiv.Perm (G × G × Prop) := ev (pA (q fx) * signedSwapPerm) (pA (q fy) * signedSwapPerm)
  have px : φ fx = pA (q fx) * signedSwapPerm := eval_firstGenerator _ _
  have py : φ fy = pA (q fy) * signedSwapPerm := evy _ _
  have h1 : φ (io g) = signedSwapPerm * φ g * signedSwapPerm⁻¹ := by
    refine ind (MonoidHom.eqLocus (φ.comp io).toMonoidHom
      ((MulAut.conj signedSwapPerm).toMonoidHom.comp φ.toMonoidHom)) ?_ ?_ ?_ g
    · exact isClosed_eq (φ.comp io).continuous
        ((continuous_of_discreteTopology (f := MulAut.conj signedSwapPerm)).comp φ.continuous)
    · show φ (io fx) = signedSwapPerm * φ fx * signedSwapPerm⁻¹
      rw [io, eval_firstGenerator, map_inv, px, cj]
    · show φ (io fy) = signedSwapPerm * φ fy * signedSwapPerm⁻¹
      rw [io, evy, map_inv, py, cj]
  have h2 : ∀ p, (φ g p).1 = q g * p.1 := by
    let S : Subgroup F2 :=
      { carrier := {w | ∀ p, (φ w p).1 = q w * p.1}
        one_mem' := fun p => by simp
        mul_mem' := fun {a b} ha hb p => by
          rw [map_mul, map_mul, Equiv.Perm.mul_apply, ha, hb, mul_assoc]
        inv_mem' := fun {a} ha p => by
          have := ha ((φ a)⁻¹ p)
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
          rw [map_inv, map_inv, this, Equiv.Perm.coe_inv, inv_mul_cancel_left] }
    refine ind S ?_ ?_ ?_ g
    · exact (isClosed_discrete {z : Equiv.Perm (G × G × Prop) × G |
        ∀ p, (z.1 p).1 = z.2 * p.1}).preimage (φ.continuous.prodMk hq)
    · intro p
      rw [px]; rfl
    · intro p
      rw [py]; rfl
  rw [hg, eq_mul_inv_iff_mul_eq] at h1
  have h3 : φ g (signedSwapPerm (1, 1, True)) = signedSwapPerm (φ g (1, 1, True)) :=
    congrArg (fun s : Equiv.Perm (G × G × Prop) => s (1, 1, True)) h1
  have h4 : (signedSwapPerm (1, 1, True) : G × G × Prop) = (1, 1, True) := by
    exact Prod.ext rfl (Prod.ext rfl (eq_true ⟨fun _ => ⟨rfl, rfl⟩, fun _ => trivial⟩))
  rw [h4] at h3
  have h5 := h2 (1, 1, True)
  generalize φ g (1, 1, True) = z at h3 h5
  have h6 : z.2.2 = (z.2.2 ↔ (z.1 = 1 ∧ z.2.1 = 1)) := congrArg (fun t => t.2.2) h3
  have h7 := iff_of_eq h6
  have h8 : z.1 = 1 := by tauto
  simpa [h8] using h5.symm

theorem mk_m4 : M4 := fun g hg => by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := F2) (U := {g}ᶜ) isOpen_compl_singleton (fun h => hne (Set.mem_singleton_iff.1 h).symm)
  have : DiscreteTopology (F2 ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  have : Finite (F2 ⧸ N.toSubgroup) := finite_of_compact_of_discrete
  have := key (QuotientGroup.mk' N.toSubgroup) QuotientGroup.continuous_mk g hg
  exact hN ((QuotientGroup.eq_one_iff g).1 this) rfl

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
