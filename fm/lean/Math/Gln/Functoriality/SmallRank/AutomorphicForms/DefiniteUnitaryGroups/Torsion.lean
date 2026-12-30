import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open scoped TensorProduct

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
theorem tors : Tors := fun K _ _ B _ _ _ _ _ N C S D δ hδ p hp ho => by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : Bˣ, (1 : Ad K) ⊗ₜ[K] (β : B) = (δ.1 : Ad K ⊗[K] B) := by
    obtain ⟨β, h⟩ := Subgroup.mem_subgroupOf.1 hδ
    exact ⟨β, congrArg Units.val h⟩
  have inj : Function.Injective (Algebra.TensorProduct.includeRight (R := K) (A := Ad K) (B := B)) := by
    have : Nontrivial (Ad K) := by
      obtain ⟨w⟩ : Nonempty (Pl K) := by
        obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
        exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)⟩⟩
      exact (DefiniteUnitaryGroup.ev w).toRingHom.domain_nontrivial
    exact RingHom.injective (Algebra.TensorProduct.includeRight (R := K) (A := Ad K) (B := B)).toRingHom
  have hβ' : Algebra.TensorProduct.includeRight (R := K) (A := Ad K) (β : B) = (δ.1 : Ad K ⊗[K] B) := hβ
  have b1 : (β : B) ^ p = 1 := inj (by
    rw [map_pow, hβ', map_one, ← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, ← ho, pow_orderOf_eq_one]; rfl)
  have b2 : (β : B) ≠ 1 := fun h => by
    have : δ = 1 := Subtype.ext (Units.ext (by rw [← hβ', h, map_one]; rfl))
    rw [this, orderOf_one] at ho
    exact hp.one_lt.ne ho
  have N0 : 0 < N := Nat.pos_of_ne_zero fun h => by
    have := D.dim
    rw [h] at this
    exact (Module.finrank_pos (R := K) (M := B)).ne' (by simpa using this)
  have nf := DefiniteUnitaryGroup.reducedNormStatement_holds N K B N0 D.central D.dim
  obtain ⟨q, hq⟩ := nf.ex K ((1 : K) ⊗ₜ[K] (β : B))
  have q0 : aeval (β : B) q = 0 := by
    have := congrArg (Algebra.TensorProduct.lid K B) (nf.root K _ q hq)
    rwa [map_zero, ← aeval_algHom_apply, Algebra.TensorProduct.lid_tmul, one_smul] at this
  have qd : q.natDegree = N := by
    have := congrArg natDegree hq.2
    rw [hq.1.natDegree_pow, LinearMap.charpoly_natDegree, Module.finrank_baseChange, D.dim, sq] at this
    exact Nat.eq_of_mul_eq_mul_left N0 this
  have hi : IsIntegral K (β : B) := Algebra.IsIntegral.isIntegral _
  set m := minpoly K (β : B)
  have md : m.natDegree ≤ N := qd ▸ natDegree_le_of_dvd (minpoly.dvd K _ q0) hq.1.ne_zero
  have mi : Irreducible m := minpoly.irreducible hi
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero Qb m (degree_pos_of_irreducible mi).ne'
  have z1 : ζ ^ p = 1 := by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd K (β : B) (p := X ^ p - 1) (by simp [b1])) hζ
    simpa [sub_eq_zero] using this
  have z2 : ζ ≠ 1 := fun h => by
    have h1 : m.IsRoot 1 := by
      rw [h, ← map_one (algebraMap K Qb), aeval_algebraMap_apply, map_eq_zero] at hζ
      simpa using hζ
    have h2 := (irreducible_X_sub_C (1 : K)).associated_of_dvd mi (dvd_iff_isRoot.2 h1)
    have := aeval_eq_zero_of_dvd_aeval_eq_zero h2.symm.dvd (minpoly.aeval K (β : B))
    exact b2 (by simpa [sub_eq_zero] using this)
  have := Fact.mk hp
  have pr : IsPrimitiveRoot ζ p := (orderOf_eq_prime z1 z2) ▸ IsPrimitiveRoot.orderOf ζ
  have fix : ∀ g : G, g ζ = ζ → g ∈ Gal (cyc p) := fun g hg => by
    have : cyc p ≤ IntermediateField.fixedField (Subgroup.zpowers g) := IntermediateField.adjoin_le_iff.2
      fun z hz => by
        have := NeZero.mk hp.ne_zero
        obtain ⟨i, -, rfl⟩ := pr.eq_pow_of_pow_eq_one hz
        refine pow_mem ((IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_) i
        exact (Subgroup.zpowers_le (H := MulAction.stabilizer G ζ)).2 hg hf
    exact fun x => (IntermediateField.mem_fixedField_iff _ _).1 (this x.2) g (Subgroup.mem_zpowers g)
  have rt : ∀ g : Gal K, g.1 ζ ∈ (m.aroots Qb).toFinset := fun g => by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨mi.ne_zero, ?_⟩
    let f : Qb →ₐ[K] Qb := { g.1.toRingEquiv.toRingHom with commutes' := fun x => g.2 x }
    exact (aeval_algHom_apply f ζ m).trans (by rw [hζ, map_zero])
  let F : Gal K ⧸ (Gal (cyc p)).subgroupOf (Gal K) → (m.aroots Qb).toFinset := fun c => ⟨_, rt c.out⟩
  have Fi : Function.Injective F := fun c c' h => by
    rw [← c.out_eq, ← c'.out_eq]
    refine Quotient.sound (QuotientGroup.leftRel_apply.2 (Subgroup.mem_subgroupOf.2 (fix _ ?_)))
    have h' : (c.out : G) ζ = (c'.out : G) ζ := congrArg Subtype.val h
    simp [← h']
  calc _ ≤ Nat.card (m.aroots Qb).toFinset := Nat.card_le_card_of_injective F Fi
    _ ≤ N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans md))
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
