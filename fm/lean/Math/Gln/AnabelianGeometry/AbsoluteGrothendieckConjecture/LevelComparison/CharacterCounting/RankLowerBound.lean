import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.CharacterSurjectivity

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (p) in
def charactersKilling (O S : Subgroup G) : Subgroup (S →* Multiplicative (ZMod p)) where
  carrier := {χ | IsLocallyConstant χ ∧ ∀ d : S, (d : G) ∈ O → χ d = 1}
  one_mem' := ⟨IsLocallyConstant.const _, fun _ _ => rfl⟩
  mul_mem' := fun {χ χ'} h h' => ⟨h.1.mul h'.1, fun d hd => by rw [MonoidHom.mul_apply, h.2 d hd, h'.2 d hd, mul_one]⟩
  inv_mem' := fun {χ} h => ⟨h.1.inv, fun d hd => by rw [MonoidHom.inv_apply, h.2 d hd, inv_one]⟩
variable [CompactSpace G] [TotallyDisconnectedSpace G] {a b : ℕ} {D : GraphActionData G a b} {J : Finset (Fin b)} {O : Subgroup G}
theorem character_rank_lower_bound (hp : p ≠ 2) (hc : D.Con p) (he : D.InvariantFamilyCondition p) (hJ : ∀ j ∈ J, ∀ t ∈ D.R j, ¬ D.SwapsEnds j t) (i0 : Fin a)
    (ν : Fin b → G) (hν : ∀ (j : Fin b) (χ : charactersKilling p O (D.St (D.i1 j))) (χ' : charactersKilling p O (D.St (D.i2 j))),
      characterExtendZero χ'.1 ((D.n2 j)⁻¹ * ν j * D.n2 j) = characterExtendZero χ.1 ((D.n1 j)⁻¹ * ν j * D.n1 j) → ∀ t ∈ D.R j, D.FixesEnds j t →
      characterExtendZero χ'.1 ((D.n2 j)⁻¹ * t * D.n2 j) = characterExtendZero χ.1 ((D.n1 j)⁻¹ * t * D.n1 j))
    {h : Fin a → ℕ} (hh : ∀ i : Fin a, HasCharacterRank p O (D.St i) (h i)) {d : ℕ}
    (hd : Nat.card {χ : G →* Multiplicative (ZMod p) // IsLocallyConstant χ} = p ^ d) :
    ∑ i : Fin a, h i + J.card + 1 ≤ b + (d + a) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hh' : ∀ i : Fin a, Nat.card (charactersKilling p O (D.St i)) = p ^ h i := hh
  let κ : (∀ i : Fin a, charactersKilling p O (D.St i)) →* (Fin b → Multiplicative (ZMod p)) := MonoidHom.mk'
    (fun χ j => Multiplicative.ofAdd (characterExtendZero (χ (D.i2 j)).1 ((D.n2 j)⁻¹ * ν j * D.n2 j) -
      characterExtendZero (χ (D.i1 j)).1 ((D.n1 j)⁻¹ * ν j * D.n1 j))) fun χ χ' => funext fun j => by
        simp only [Pi.mul_apply, Subgroup.coe_mul, characterExtendZero_mul, ← ofAdd_add]; congr 1; ring
  have h1 : p ^ ∑ i : Fin a, h i ≤ Nat.card κ.ker * p ^ b := by
    have e := κ.ker.card_mul_index
    rw [Subgroup.index_ker, Nat.card_pi] at e
    simp only [hh', Finset.prod_pow_eq_pow_sum] at e
    rw [← e]
    refine Nat.mul_le_mul_left _ ((Subgroup.card_le_card_group _).trans_eq ?_)
    rw [Nat.card_fun, (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p), Nat.card_eq_fintype_card, Fintype.card_fin]
  choose ψ c e1 e2 e3 using fun z : κ.ker × (J → ZMod p) × ZMod p =>
    exists_character_with_vertex_edge_values hp hc he hJ i0 (fun i => (z.1.1 i).1) (fun i => (z.1.1 i).2.1) (fun j => hν j _ _
      (sub_eq_zero.1 (ofAdd_eq_one.1 (congrFun (MonoidHom.mem_ker.1 z.1.2) j)))) z.2.1 z.2.2
  have : Finite {χ : G →* Multiplicative (ZMod p) // IsLocallyConstant χ} :=
    Nat.finite_of_card_ne_zero (hd ▸ pow_ne_zero _ hp0)
  have h2 := Nat.card_le_card_of_injective (fun z => (ψ z, c z)) fun z z' e => by
    obtain ⟨k1, k2⟩ := Prod.mk.inj e
    refine Prod.ext (Subtype.ext (funext fun i => Subtype.ext (characterExtendZero_inj fun s hs => ?_))) (Prod.ext (funext fun j => ?_) ?_)
    · rw [← e1 z i s hs, ← e1 z' i s hs, k1]
    · rw [← e2 z j, ← e2 z' j, k1, k2]
    · rw [← e3 z, ← e3 z', k2]
  simp only [Nat.card_prod, Nat.card_fun, hd, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin a),
    Nat.card_eq_fintype_card (α := J), Fintype.card_fin, Fintype.card_coe, ← pow_add, ← pow_succ] at h2
  refine (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 ?_
  calc p ^ (∑ i : Fin a, h i + J.card + 1) = p ^ (∑ i : Fin a, h i) * p ^ (J.card + 1) := by rw [← pow_add, add_assoc]
    _ ≤ Nat.card κ.ker * p ^ b * p ^ (J.card + 1) := Nat.mul_le_mul_right _ h1
    _ = p ^ b * (Nat.card κ.ker * p ^ (J.card + 1)) := by ring
    _ ≤ p ^ b * p ^ (d + a) := Nat.mul_le_mul_left _ h2
    _ = _ := (pow_add _ _ _).symm
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
