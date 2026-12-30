import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGeneratorsUnit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_embedding_valuationSubring_conj₂ (M K : Type) [Field M] [CharZero M] [Field K] [Algebra M K] [IsGalois M K] :
    ∃ ι : K →+* AlgebraicClosure M, (∀ r, ι (algebraMap M K r) = algebraMap M (AlgebraicClosure M) r) ∧
      (∀ γ : GaM M, ∃ g : K ≃ₐ[M] K, ∀ z, γ (ι z) = ι (g z)) ∧
      (∀ T0 : K ≃+* K, ∃ T : AlgebraicClosure M ≃+* AlgebraicClosure M, ∀ z, T (ι z) = ι (T0 z)) ∧
      ∀ O O' : ValuationSubring (AlgebraicClosure M), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : GaM M, (∀ z, γ (ι z) = ι z) ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  let ι0 : K →ₐ[M] AlgebraicClosure M := IsAlgClosed.lift
  letI : Algebra K (AlgebraicClosure M) := ι0.toRingHom.toAlgebra
  have : IsScalarTower M K (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun m => (ι0.commutes m).symm
  have : Algebra.IsAlgebraic K (AlgebraicClosure M) := Algebra.IsAlgebraic.tower_top (K := M) K
  have : IsAlgClosure K (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  have : CharZero K := (RingHom.charZero_iff ι0.toRingHom.injective).2 inferInstance
  have : IsGalois K (AlgebraicClosure M) := inferInstance
  refine ⟨ι0.toRingHom, ι0.commutes, fun γ => ?_, fun T0 => ?_, fun O O' h => ?_⟩
  · exact ⟨γ.restrictNormal K, fun z => (AlgEquiv.restrictNormal_commutes γ K z).symm⟩
  · exact ⟨IsAlgClosure.equivOfEquiv _ _ T0, fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ T0 z⟩
  · obtain ⟨δ, hδ⟩ := valuationSubring_conj_of_isGalois (L := K) O O' h
    exact ⟨δ.restrictScalars M, fun z => δ.commutes z, hδ⟩

variable {X : Ctx p} {A : Arith X} (T : Pre0 A)

theorem exists_galois_quotient_valuationSubring_conj (hG : CrossedProductTowers.GaloisTheoryStatement p) (hE : T.E = ⊤) :
    ∃ (ι : T.KK →+* AlgebraicClosure (T.M ⊤)) (π : GaM (T.M ⊤) →* X.F),
      (∀ r : T.M ⊤, ι r = algebraMap (T.M ⊤) (AlgebraicClosure (T.M ⊤)) r) ∧
      Continuous π ∧ Function.Surjective π ∧ (∀ γ z, γ (ι z) = ι (lnA T hE (π γ) z)) ∧
      (∀ T0 : T.KK ≃+* T.KK, ∃ T1 : AlgebraicClosure (T.M ⊤) ≃+* AlgebraicClosure (T.M ⊤),
        ∀ z, T1 (ι z) = ι (T0 z)) ∧
      ∀ O O' : ValuationSubring (AlgebraicClosure (T.M ⊤)), (∀ z, ι z ∈ O ↔ ι z ∈ O') →
        ∃ γ : GaM (T.M ⊤), π γ = 1 ∧ ∀ ω, ω ∈ O ↔ γ ω ∈ O' := by
  obtain ⟨-, hgal, h3, -⟩ := hG X A T ⊤ isOpen_univ
  have : CharZero (T.M ⊤) := algebraRat.charZero _
  obtain ⟨ι, e1, e2, e3, e5⟩ := exists_embedding_valuationSubring_conj₂ (T.M ⊤) T.KK
  have hex : ∀ γ : GaM (T.M ⊤), ∃ d : X.F, ∀ z, γ (ι z) = ι (lnA T hE d z) := fun γ => by
    obtain ⟨g, hg⟩ := e2 γ
    obtain ⟨d, ⟨-, hd⟩, -⟩ := h3 g
    exact ⟨d, fun z => by rw [hg, hd, action_eq_lineAction]⟩
  choose π0 hπ0 using hex
  have huq : ∀ (γ : GaM (T.M ⊤)) (d : X.F), (∀ z, γ (ι z) = ι (lnA T hE d z)) → π0 γ = d := fun γ d h =>
    eq_of_lineAction_eq T hE fun z => ι.injective ((hπ0 γ z).symm.trans (h z))
  let π : GaM (T.M ⊤) →* X.F := MonoidHom.mk' π0 fun γ γ' => huq _ _ fun z => by
    rw [AlgEquiv.mul_apply, hπ0, hπ0, lineAction_mul]
  have h1' : ∀ γ : GaM (T.M ⊤), (∀ z, γ (ι z) = ι z) → π γ = 1 := fun γ h => huq γ 1 fun z => by rw [h, map_one]; rfl
  refine ⟨ι, π, e1, ?_, fun d => ?_, hπ0, e3, fun O O' h => ?_⟩
  · refine continuous_of_continuousAt_one π fun W hW => ?_
    rw [map_one] at hW
    obtain ⟨W', hW1, hW2, hW3⟩ := mem_nhds_iff.1 hW
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW2 hW3
    obtain ⟨B, hB⟩ := exists_finset_fixer_le_of_isOpen T hG hE N.isOpen
    have ho : IsOpen (⋂ z ∈ B, {γ : GaM (T.M ⊤) | γ (ι z) = ι z}) :=
      isOpen_biInter_finset fun z _ => open_eval (F := T.M ⊤) (ι z) fun w => w = ι z
    refine Filter.mem_map.2 <| Filter.mem_of_superset 
      (ho.mem_nhds (x := 1) (Set.mem_iInter₂.2 fun _ _ => rfl)) fun γ hγ => hW1 (hN (hB _ fun z hz => ?_))
    exact ι.injective ((hπ0 γ z).symm.trans (Set.mem_iInter₂.1 hγ z hz))
  · obtain ⟨T1, hT⟩ := e3 (lnA T hE d)
    refine ⟨{ T1 with commutes' := fun r => ?_ }, huq _ _ hT⟩
    rw [← e1]
    refine (hT _).trans (congrArg ι ?_)
    exact (mem_fixedField_iff_lineAction T hE ⊤ _).1 r.2 d (Subgroup.mem_top d)
  · obtain ⟨γ, h6, h7⟩ := e5 O O' h
    exact ⟨γ, h1' γ h6, h7⟩

theorem exists_valuation_pow_prime_pow_eq (hG : CrossedProductTowers.GaloisTheoryStatement p) (hE : T.E = ⊤) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
    (O : Place (Qb p) T.KK) {y : X.F} (hy : T.MapsPlaceTo₃ y O O) (k : ℕ) (hk : y ^ p ^ k ≠ 1) {t : T.M ⊤}
    (ht : IsUnif (GA.fixedFieldPlace T ⊤ O) t) : ∃ s : T.KK, O.1.valuation s ^ p ^ k = O.1.valuation (t : T.KK) := by
  have hgal := (hG X A T ⊤ isOpen_univ).2.1
  have hp : p.Prime := Fact.out
  obtain ⟨z, hz⟩ : ∃ z, lnA T hE (y ^ p ^ k) z ≠ z := by
    by_contra h
    push Not at h
    exact hk (eq_of_lineAction_eq T hE fun z => by rw [h, map_one]; rfl)
  let E := FiniteGaloisIntermediateField.adjoin (T.M ⊤) ({z} : Set T.KK)
  obtain ⟨s, e, -, s0, -, h1, h2, -, -, h3, h4, -⟩ := stabiliser_action_finite_level (O := O.1) (GA.fixedFieldPlace_val T ⊤ O).symm ht
    E.toIntermediateField
  obtain ⟨n, hn⟩ := GA.proP_galoisGroup_tower T ⊤ isOpen_univ E.toIntermediateField.fixingSubgroup
    (IntermediateField.fixingSubgroup_isOpen _) ((InfiniteGalois.normal_iff_isGalois _).mpr inferInstance)
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, hn] at h1
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h1
  let σ : T.KK ≃ₐ[T.M ⊤] T.KK := { lnA T hE y with
    commutes' := fun r => (mem_fixedField_iff_lineAction T hE ⊤ _).1 r.2 y (Subgroup.mem_top y) }
  have hσ : stabilisesValuationRing O.1 σ := (moves_place_iff_lineAction T hE _ _ _).1 hy
  have hpow : ∀ (m : ℕ) (a : T.KK), (σ ^ m) a = lnA T hE (y ^ m) a := fun m => by
    induction m with
    | zero => intro a; rw [pow_zero, pow_zero, map_one]; rfl
    | succ m ih => intro a; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, ih, lineAction_mul]; rfl
  rcases le_total k j with h5 | h5
  · exact ⟨s ^ p ^ (j - k), by rw [map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel h5]; exact h2.symm⟩
  · obtain ⟨c, c1, c2⟩ := h3 σ hσ
    have c3 := acts_npow O.2.1 hσ s0 c2 (p ^ k)
    rw [← Nat.add_sub_cancel' h5, pow_add, pow_mul c, c1, one_pow, ← pow_add, Nat.add_sub_cancel' h5] at c3
    exact (hz ((hpow _ z).symm.trans (h4 _ ((valuationRingStabiliser O.1).pow_mem hσ _) c3 z
      (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl)))).elim

end
end AbsoluteGrothendieck.W83.En
