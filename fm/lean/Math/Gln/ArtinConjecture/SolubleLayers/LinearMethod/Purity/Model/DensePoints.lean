import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.LimitFormPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.CharacterLists
namespace ArtinSoluble.L.Purity₂.Mod
open Fam
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {D : Setting p} [IsIso D.B] {V : Values D.B D.basic}
  {𝔏 : Multivectors.Locals p} {Λ : Type} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]

theorem step_comm {L M : LimitField p} (s : Z.IsPrimeDegreeGaloisExt L M) : ⁅L.toSubgroup, L.toSubgroup⁆ ≤ M.toSubgroup := by
  have : (M.toSubgroup.subgroupOf L).Normal := ⟨fun x h g => s.1.conj_mem g g.2 x h⟩
  have := Fact.mk s.2
  let _ := (isCyclic_of_prime_card (α := _ ⧸ M.toSubgroup.subgroupOf L) (p := M.toSubgroup.relIndex L) rfl).commGroup
  refine Subgroup.commutator_le.2 fun a x b y =>
    (QuotientGroup.eq_one_iff (N := M.toSubgroup.subgroupOf L) (⟨a, x⟩ * ⟨b, y⟩ * ⟨a, x⟩⁻¹ * ⟨b, y⟩⁻¹)).1 ?_
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact mul_inv_eq_one.2 (mul_inv_cancel_comm _ _)

theorem reach_of_steps {L M : LimitField p} (h : Relation.ReflTransGen Z.IsPrimeDegreeGaloisExt L M) : Reach L.toSubgroup M.toSubgroup := by
  induction h with
  | refl => exact .refl
  | tail _ s r => exact r.tail ⟨s.1.le, step_comm s⟩

theorem euler_unique {L : LimitField p} [D.B.Over L.toSubgroup] {π S O w Q Q'} (h : IsLim D.B D.basic L π S O) {ν : Ch L}
    (a : h.forms.Euler ν w Q) (b : h.forms.Euler ν w Q') : Q = Q' := by
  obtain ⟨_, v, l, ⟨g, hg, e⟩, a⟩ := a _ rfl
  obtain ⟨_, v', l', ⟨g', hg', e'⟩, b⟩ := b _ rfl
  refine Polynomial.map_injective O.WW.subtype Subtype.val_injective (Polynomial.ext fun i => (a i).unique ((b i).congr ?_))
  filter_upwards [(l.unique l' h.field).2, (h.field.prime v v').1 ⟨g' * g⁻¹, mul_mem hg' (inv_mem hg), by simp [← e, ← e', mul_smul]⟩,
    h.basic, l'.alg _ h.field] with m e ⟨g, hg, k⟩ ba al
  rw [IsLim.forms_π, twist_congr e, ← k, Z.Form.H, Z.Form.H, Z.Form.place_smul₄ ((isTwist_twist ba.le_E al).field.ge hg)]

end ArtinSoluble.L.Purity₂.Mod
