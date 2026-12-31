import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.BaseChange.LimitForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
namespace ArtinSoluble.L.PatchedFamilies.SliceLimitForms
open Fam Fam.LimitFormBaseChange Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {π π₁ : ℕ → Z.Form} {K L : LimitField p} {f e : ℕ}

omit [Fact p.Prime] in
theorem reach (h : Relation.ReflTransGen Z.IsPrimeDegreeGaloisExt K L) : Purity₂.Reach K.toSubgroup L.toSubgroup := by
  induction h with
  | refl => exact .refl
  | @tail L M _ s ih =>
    refine ih.tail ⟨s.1.le, Subgroup.commutator_le.2 fun a ha b hb => ?_⟩
    have : (M.toSubgroup.subgroupOf L).Normal := ⟨fun n hn g => s.1.2 g g.2 n hn⟩
    have := Fact.mk s.2
    have := isCyclic_of_prime_card (α := L.toSubgroup ⧸ M.toSubgroup.subgroupOf L) (p := M.toSubgroup.relIndex L) rfl
    exact (QuotientGroup.eq_one_iff (N := M.toSubgroup.subgroupOf L) _).1 ((map_commutatorElement (QuotientGroup.mk' (M.toSubgroup.subgroupOf L)) ⟨a, ha⟩ ⟨b, hb⟩).trans
      (commutatorElement_eq_one_iff_mul_comm.2 (mul_comm' _ _)))

theorem of_mul (h : Fam.Generic B W K π (f * e)) : Fam.Generic B W K π f := fun v hv => by
  obtain ⟨d, α, deg, t, ne, q⟩ := h v hv
  exact ⟨d, α, deg, t, fun i j x l y => ne x (l * e) (by simpa [pow_mul, zpow_mul, mul_pow] using congrArg (· ^ e) y),
    q.imp_right (And.imp_right fun ⟨g, i, n⟩ => ⟨g, i, fun h => n (by rw [pow_mul, h, one_pow])⟩)⟩

variable {D : Setting p} [IsIso D.B] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] (X : Z.Family D.B.toZ D.K Λ)

structure IsLayer (Y : Z.Family D.B.toZ L Λ) : Prop where
  rank : Y.N = p
  level : Y.S₀ = D.pR
  sub : Y.pts ⊆ X.pts
  bc : ∃ d ∈ nonZeroDivisors Λ, ∀ x ∈ X.pts, x d ≠ 0 → x ∈ Y.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (Y.π x m)
  roots : ∀ w ∉ D.pR, Z.RootsPow (w.resDeg L / w.resDeg D.K) (X.H w) (Y.H w)
  polarised : (∀ g ∈ L, D.c * g * D.c⁻¹ ∈ L) → D.c * D.c ∈ L → Y.Polarised D.c
  interpolates : (∃ x ∈ Y.pts, ∀ᶠ m in NatHyperfilter, ∀ g, (Y.π x m).wt g = D.basic.weights) → Interpolates D.basic.weights Y

end ArtinSoluble.L.PatchedFamilies.SliceLimitForms
