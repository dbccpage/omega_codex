import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates

namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
section
variable {p k g : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {a b : Fin g → (⊤ : Subgroup Q)} (h : SurfSys p ⊤ g a b)
theorem secondDerived_le_ker_of_locallyConstant {R : Type} [CommRing R] (t : Q →* elH R R) (c : IsLocallyConstant t) : D2 ⊤ ≤ t.ker := by
  have : (commutator Q).topologicalClosure ≤ (Subgroup.center _).comap t := Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x _ y _ => Subgroup.mem_center_iff.2 fun u => by
    ext <;> simp [commutatorElement_def, heisenberg_mul_def₂, heisenberg_inv_def₂] <;> ring) ⟨c (Subgroup.center (elH R R)).carrierᶜ⟩
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x _ y m => (map_commutatorElement t x y).trans (commutatorElement_eq_one_iff_mul_comm.2
    (Subgroup.mem_center_iff.1 (this m) _))) (c.isClosed_fiber 1)
theorem isPGroup_multiplicative_zmod_pow₇ : IsPGroup p (Multiplicative (ZMod (p ^ k))) := .of_card (n := k) (Nat.card_zmod _)
include h in
theorem character_eq_one_of_generators_eq_one {z : Q} (m : z ∈ Z2 Q) (κ : (⊤ : Subgroup Q) →* Multiplicative (ZMod (p ^ k))) (c : IsLocallyConstant κ) (j : Fin g) (u : κ (a j) = 1) (v : κ (b j) = 1) : κ ⟨z, trivial⟩ = 1 := by
  classical
  have : Finite (elH (ZMod (p ^ k)) (ZMod (p ^ k))) := .of_equiv _ tripleGroupEquiv.symm
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h.2.2 (elH (ZMod (p ^ k)) (ZMod (p ^ k))) (.of_card (n := 3 * k) (by rw [Nat.card_congr tripleGroupEquiv, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring))
    (fun i => ⟨(κ (a i)).toAdd, if i = j then 1 else 0, 0⟩) (fun i => ⟨(κ (b i)).toAdd, 0, 0⟩) (List.prod_eq_one (List.forall_mem_ofFn_iff.2 fun i => by
      ext <;> by_cases e : i = j <;> simp [heisenberg_mul_def₂, heisenberg_inv_def₂, heisenberg_one_def, e, u, v]))
  have e : elA.comp t = κ := (h.2.2 _ isPGroup_multiplicative_zmod_pow₇ (fun i => κ (a i)) (fun i => κ (b i)) (by simp [List.prod_ofFn])).unique ⟨t1.comp elA, fun i => congrArg elA (t2 i), fun i => congrArg elA (t3 i)⟩
    ⟨c, fun _ => rfl, fun _ => rfl⟩
  have w : t (⟨z, trivial⟩ * a j * ⟨z, trivial⟩⁻¹ * (a j)⁻¹) = 1 := secondDerived_le_ker_of_locallyConstant (t.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial)) (t1.comp_continuous (continuous_id.subtype_mk _)) (m (a j))
  rw [mul_assoc, ← mul_inv_rev, map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, t2] at w
  have := congrArg elH.c w
  rw [← e]
  simpa [heisenberg_mul_def₂, u, elA] using this
end
theorem profiniteGroupLemma_holds (p : ℕ) [Fact p.Prime] : ProfiniteGroupLemma p := by
  classical
  intro Q _ _ _ _ _ _ g a b h z m l ⟨c, d⟩
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  let κ : (⊤ : Subgroup Q) →* Multiplicative (ZMod (p ^ k)) := .mk' (fun x => .ofAdd (PadicInt.toZModPow k (l x))) fun x y => by rw [Subgroup.coe_mul, d _ x.2 _ y.2, map_add]; rfl
  have c1 : IsLocallyConstant κ := (FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous c.restrict
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h.1
  obtain ⟨μ, ⟨m1, m2, m3⟩, -⟩ := h.2.2 _ isPGroup_multiplicative_zmod_pow₇ (Pi.mulSingle 0 (κ (a 0))) (Pi.mulSingle 0 (κ (b 0))) (by simp [List.prod_ofFn])
  have u := character_eq_one_of_generators_eq_one h m μ m1 1 (by simp [m2]) (by simp [m3])
  have v := character_eq_one_of_generators_eq_one h m (κ / μ) (c1.div m1) 0 (by simp [m2]) (by simp [m3])
  rw [MonoidHom.div_apply, u, div_one] at v
  rwa [map_zero]
end ProPGrothendieck.MetabelianQuotients
