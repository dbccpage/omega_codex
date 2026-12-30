import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.CanonicalGeneratorUniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.ProPGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places

namespace AbsoluteGrothendieck.CrossedProductTowers.GA
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem exists_finrank_eq_prime_pow_of_isGalois_atEveryPrime (hV : IsOpen (V : Set X.F)) (E : IntermediateField (T.M V) T.KK)
    [FiniteDimensional (T.M V) E] [IsGalois (T.M V) E] : ∃ n, Module.finrank (T.M V) E = p ^ n := by
  have := isGalois_fixedField_tower_atEveryPrime T V
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact proP_galoisGroup_tower_atEveryPrime T V hV _ (IntermediateField.fixingSubgroup_isOpen E)
    ((InfiniteGalois.normal_iff_isGalois E).mpr inferInstance)

theorem mem_inf_and_stabilizes_place_of_gen_atEveryPrime {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν ∈ T.D ⊓ V ∧ ∀ z, z ∈ O.1 ↔ T.a ν z ∈ O.1 := by
  obtain ⟨hv, hd, hm⟩ := (h.1 ν).mp (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))
  exact ⟨⟨hd, hv⟩, hm⟩

theorem gen_eq_of_gen_atEveryPrime (hV : IsOpen (V : Set X.F)) (O : Place (Qb p) T.KK) {ν1 ν2 : X.F}
    (h1 : T.Gen V O ν1) (h2 : T.Gen V O ν2) : ν1 = ν2 := by
  have := finiteDimensional_ratFunc_fixedField₃_atEveryPrime T hV
  have := isGalois_fixedField_tower_atEveryPrime T V
  obtain ⟨t, ht, hpar⟩ := exists_isUnif_fixedFieldPlace_and_par_atEveryPrime T V hV O
  obtain ⟨m1, s1⟩ := mem_inf_and_stabilizes_place_of_gen_atEveryPrime T V h1
  obtain ⟨m2, s2⟩ := mem_inf_and_stabilizes_place_of_gen_atEveryPrime T V h2
  set σ1 := towerGaloisHomAtEveryPrime T V ⟨ν1, m1⟩
  set σ2 := towerGaloisHomAtEveryPrime T V ⟨ν2, m2⟩
  have hk : ∀ c : Qb p, algebraMap (Qb p) T.KK c ∈ O.1 := O.2.1
  have hst1 : stabilisesValuationRing O.1 σ1 := fun z => by rw [towerGaloisHom_apply_atEveryPrime]; exact s1 z
  have hst2 : stabilisesValuationRing O.1 σ2 := fun z => by rw [towerGaloisHom_apply_atEveryPrime]; exact s2 z
  have hfix : ∀ z, (σ1⁻¹ * σ2) z = z := by
    intro z
    let E := FiniteGaloisIntermediateField.adjoin (T.M V) {z}
    obtain ⟨s, e, -, hs0, -, hediv, hval, -, -, -, hf, -⟩ :=
      stabiliser_action_finite_level (O := O.1) (V := fixedFieldPlaceAtEveryPrime T V O) rfl ht E.toIntermediateField
    obtain ⟨n, hn⟩ := exists_finrank_eq_prime_pow_of_isGalois_atEveryPrime T V hV E.toIntermediateField
    rw [hn] at hediv
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hediv
    have a1 : actsByConstant O.1 σ1 s (algClosureRootOfUnity p a) := by
      have := h1.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [towerGaloisHom_apply_atEveryPrime]
    have a2 : actsByConstant O.1 σ2 s (algClosureRootOfUnity p a) := by
      have := h2.2 _ s a hpar hval.symm
      unfold actsByConstant congruentToConstant; rwa [towerGaloisHom_apply_atEveryPrime]
    have a3 := acts_comp hk (stabilisesValuationRing_inv hst1) hs0 (actsByConstant_inv hk hst1 hs0 (epsK_ne_zero p a) a1) a2
    rw [inv_mul_cancel₀ (epsK_ne_zero p a)] at a3
    exact hf _ (stabilisesValuationRing_mul (stabilisesValuationRing_inv hst1) hst2) a3 z
      (FiniteGaloisIntermediateField.subset_adjoin (T.M V) {z} rfl)
  have e : σ1 = σ2 := by
    have : σ1⁻¹ * σ2 = 1 := AlgEquiv.ext hfix
    exact (inv_mul_eq_one.mp this)
  exact congrArg Subtype.val (towerGaloisHom_injective_atEveryPrime T V e)

end

end AbsoluteGrothendieck.CrossedProductTowers.GA
