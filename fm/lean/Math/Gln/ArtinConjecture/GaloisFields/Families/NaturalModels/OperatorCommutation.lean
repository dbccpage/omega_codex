import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.UniformiserOperator
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.OperatorBaseChange
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Expansion
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p}
  (χ : Arith D) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ) (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
  (hε : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p))
  (hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ u ∈ LevelSubgroup D 0 cc, (ε u : Ql B.p) * ArtinGalois.Fam.algebraicNebentypusPart χ u ^ s = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0))
  {R : Type} [CommRing R] [Algebra c.O R] (φR : f0.range →+* R)

section same
variable {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w)

include hε hs hw in
theorem opEval (t0 : GL (Fin D.N) (w.adicCompletion D.K))
    {Rb : Finset (GL (Fin D.N) (w.adicCompletion D.K))} (hR : ArtinGaloisProofs.DoubleCosetLeftReps.IsDoubleCosetLeftReps (ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ w D.N) t0 Rb)
    (hRt : ∀ x ∈ Rb, x * t0⁻¹ ∈ ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ w D.N)
    {ψ : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)}
    (hψ : ∀ t, IsLocAt D w t0.val t → IsDoubleCosetOperatorOnReps D _ _ t LinearMap.id ψ) (f : Fu D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
    (g : FiniteAdelicGL₁₁ D) : (Rep.fn D ψ f).1 g = ∑ x ∈ Rb, f.1 (g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N x) := by
  have hl : IsLocAt D w t0.val (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N t0) :=
    ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self], fun w' h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h t0⟩
  obtain ⟨hRs, hUN⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.glob_reps (cc := cc) hw t0 hR hRt
  rw [ArtinGaloisProofs.DoubleCosetLeftReps.doubleCosetOperator_apply_eq_sum_of_trivial_action (hψ _ hl) hRs (fun x hx => (hUN x hx).1) (ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w) (fun x hx => (hUN x hx).2)
    (rho_triv W χ ε εA cc hε hs φR hw) f g]
  exact Finset.sum_image fun x _ y _ h => ArtinGaloisProofs.DoubleCosetLeftReps.loc_inj w h

include hε hs hw in
theorem fInv (f : Fu D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)) (g : FiniteAdelicGL₁₁ D) {k : GL (Fin D.N) (w.adicCompletion D.K)}
    (hk : k ∈ ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ w D.N) : f.1 (g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N k) = f.1 g := by
  have hkU := ArtinGaloisProofs.DoubleCosetLeftReps.loc_mem_U (cc := cc) hw hk
  rw [f.2 ⟨_, hkU⟩ g]
  have hN : ((⟨_, hkU⟩ : LevelSubgroup D 0 cc)⁻¹ : LevelSubgroup D 0 cc).1 ∈ ArtinGaloisProofs.DoubleCosetSumOperator.SupportedAtPlaceSubgroup D w :=
    inv_mem (ArtinGaloisProofs.DoubleCosetSumOperator.mem_supportedAtPlaceSubgroup_iff.2 fun w' h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h k)
  rw [rho_triv W χ ε εA cc hε hs φR hw _ hN]
  rfl

include hε hs hw in
theorem heckeOperators_comm_same_place (i j : ℕ)
    (ψ ψ' : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
    (hi : IsTop D _ _ w i ψ) (hj : IsTop D _ _ w j ψ') : ψ ≫ ψ' = ψ' ≫ ψ := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ i : ℕ, ∀ j : Fin D.N, (if j.val < i then π else 1) ≠ 0 := fun i j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  have hTop : ∀ i (φ : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)),
      IsTop D _ _ w i φ → ∃ Rb, ArtinGaloisProofs.DoubleCosetLeftReps.IsDoubleCosetLeftReps (ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ w D.N) (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ (he i)) Rb ∧
        ∀ f g, (Rep.fn D φ f).1 g = ∑ x ∈ Rb, f.1 (g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N x) := by
    intro i φ hφ
    obtain ⟨Rb, hR, hRt⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_reps (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ (he i))
    exact ⟨Rb, hR, opEval W χ ε εA cc hε hs φR hw _ hR hRt (fun t ht => hφ π hπ t ht)⟩
  obtain ⟨R1, hR1, E1⟩ := hTop i ψ hi
  obtain ⟨R2, hR2, E2⟩ := hTop j ψ' hj
  apply ArtinGaloisProofs.DoubleCosetLeftReps.hom_eq
  intro f g
  rw [ArtinGaloisProofs.DoubleCosetLeftReps.fn_comp, ArtinGaloisProofs.DoubleCosetLeftReps.fn_comp]
  simp only [E1, E2]
  have H := ArtinGaloisProofs.DoubleCosetLeftReps.hecke_comm ArtinGaloisProofs.DoubleCosetLeftReps.gelfand_groupElement_integralGeneralLinear_transpose hR1 hR2 (fun h => f.1 (g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N h))
    (fun h k hk => by
      show f.1 (g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (h * k)) = f.1 (g * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N h)
      rw [map_mul, ← mul_assoc]
      exact fInv W χ ε εA cc hε hs φR hw f _ hk)
  simp only [map_mul, ← mul_assoc] at H
  exact H.symm
end same

section diff

theorem mask_mem_level (C : RamanujanSelberg.Pl D.K → Prop) : ∀ u ∈ LevelSubgroup D 0 cc, ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ LevelSubgroup D 0 cc := by
  intro u hu
  have hs : ((LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) = LevelSubgroupConditions D 0 cc := (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D 0 cc).1
  have hu' : u ∈ LevelSubgroupConditions D 0 cc := by rw [← hs]; exact hu
  show ArtinGaloisProofs.LocalLevelHeckeOperator.adelicRestrictToPlaces D C u ∈ (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))
  rw [hs]
  intro w
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.localComponent_adelicRestrictToPlaces]
  split_ifs
  · exact hu' w
  · exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup (D := D), fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _,
      fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_parahoric₂ (D := D) _ _, fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints (D := D)⟩

theorem locReps (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C t) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D 0 cc) t Rs ∧ (∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D 0 cc) ∧
      ∀ x ∈ Rs, ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C x := by
  have h6 := ArtinGaloisProofs.LevelSubgroupCompactOpen.main D 0 cc
  obtain ⟨Rs0, hR, hT⟩ := ArtinGalois.Fam.repsEx_holds B D (LevelSubgroup D 0 cc) h6.2.1 h6.2.2 t
  obtain ⟨a, b, c⟩ := ArtinGaloisProofs.OperatorSupportExpansion.proj_reps (mask_mem_level cc C) ht hR
  exact ⟨_, a, b hT, c⟩

theorem rhoGen1 (C : RamanujanSelberg.Pl D.K → Prop) (u : LevelSubgroup D 0 cc) (hu : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C u.1) :
    ArtinGaloisProofs.OperatorSupportExpansion.Gen1 (WeylModuleLattice (CoeffIntegerSubring c) W) R C (twistedLatticeRep W εA R φR cc u) := by
  unfold twistedLatticeRep twistedWeightModuleRep twRep
  split_ifs with hact
  · show ArtinGaloisProofs.OperatorSupportExpansion.Gen1 (WeylModuleLattice (CoeffIntegerSubring c) W) R C (twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1)
      (fun u => Units.map φR.toMonoidHom (εA u.1)) u)
    unfold twAct
    split_ifs with hst
    · rw [ArtinGaloisProofs.OperatorSupportExpansion.baseChange_restrict_eq_scaledAction_one]
      exact ⟨_, 1, _, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_pPart hu, rfl⟩
    · exact ⟨0, 1, 1, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_one C, (zero_smul _ _).symm⟩
  · exact ⟨1, 1, 1, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_one C, by rw [ArtinGaloisProofs.OperatorSupportExpansion.scAct_one, one_smul]; rfl⟩

def HasLocalCosetExpansion (C : RamanujanSelberg.Pl D.K → Prop)
    (ψ : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)) : Prop :=
  ∃ (Rs : Finset (FiniteAdelicGL₁₁ D)) (a : FiniteAdelicGL₁₁ D → Module.End R (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R)),
    (∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, a x (f.1 (g * x))) ∧
    ∀ x ∈ Rs, ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C x ∧ ArtinGaloisProofs.OperatorSupportExpansion.Gen (WeylModuleLattice (CoeffIntegerSubring c) W) R C (a x)

theorem expansion_of_doubleCoset_operator (C : RamanujanSelberg.Pl D.K → Prop) {t : FiniteAdelicGL₁₁ D} (ht : ArtinGaloisProofs.OperatorSupportExpansion.IsSupportedOnPlaces C t)
    {A : Module.End R (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R)} (hA : ArtinGaloisProofs.OperatorSupportExpansion.Gen1 (WeylModuleLattice (CoeffIntegerSubring c) W) R C A)
    {ψ : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc)}
    (hψ : IsDoubleCosetOperatorOnReps D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) t A ψ) : HasLocalCosetExpansion W εA cc φR C ψ := by
  obtain ⟨Rs, hR, hT, hS⟩ := locReps cc C ht
  refine ⟨Rs, fun x => if h : x * t⁻¹ ∈ LevelSubgroup D 0 cc then twistedLatticeRep W εA R φR cc ⟨_, h⟩ ∘ₗ A else 0,
    hψ Rs hR hT, fun x hx => ⟨hS x hx, ?_⟩⟩
  dsimp only
  rw [dif_pos (hT x hx), ← Module.End.mul_eq_comp]
  exact ArtinGaloisProofs.OperatorSupportExpansion.gen_mul (rhoGen1 W εA cc φR C ⟨_, hT x hx⟩
    (ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPlaces_mul (hS x hx) (ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPlaces_inv ht))) hA

theorem gen1Z (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif (D := D) π) :
    ArtinGaloisProofs.OperatorSupportExpansion.Gen1 (WeylModuleLattice (CoeffIntegerSubring c) W) R (· = w) (weightDiagonalAction W R w π) := by
  unfold weightDiagonalAction
  split_ifs with hp
  · have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
    have he : ∀ i : Fin D.N, (if i = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) ≠ 0 := fun i => by
      split_ifs
      · exact one_ne_zero
      · exact hπ0
      · exact inv_ne_zero hπ0
    have hex : ∃ g, IsUniformiserDiagonalElement (D := D) ⟨w, hp⟩ π g := by
      refine ⟨Pi.mulSingle (⟨w, hp⟩ : PlP D) (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ he), fun w' h => Pi.mulSingle_eq_of_ne h _, ?_⟩
      rw [Pi.mulSingle_eq_same, ArtinGaloisProofs.DoubleCosetLeftReps.diagonalUnit_val_eq_diagonal]
    have hz := Classical.epsilon_spec hex
    exact ⟨1, _, _, fun w' h => hz.1 w' (fun e => h (by rw [e])), (one_smul _ _).symm⟩
  · exact ⟨0, 1, 1, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_one _, (zero_smul _ _).symm⟩

theorem hasLocalCosetExpansion_of_isHeckeOperator (w : PlaceOutsideLevel D 0) (i : ℕ)
    (ψ : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
    (hψ : IsTop D _ _ w.1 i ψ) : HasLocalCosetExpansion W εA cc φR (· = w.1) ψ := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w.1
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < i then π else 1) ≠ 0 := fun j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  have ht := locAt w.1 _ he
  exact expansion_of_doubleCoset_operator W εA cc φR _ ht.2 ⟨1, 1, 1, ArtinGaloisProofs.OperatorSupportExpansion.isSupportedOnPPlaces_one _, by rw [ArtinGaloisProofs.OperatorSupportExpansion.scAct_one, one_smul]; rfl⟩
    (hψ π hπ _ ht)

theorem hasLocalCosetExpansion_of_isUpOperator (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    (ψ : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
    (hψ : IsUpOperator D _ _ w π (weightDiagonalAction W R w π) ψ) : HasLocalCosetExpansion W εA cc φR (· = w) ψ := by
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hψ.1
  have he : ∀ i : Fin D.N, (if i = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) ≠ 0 := fun i => by
    split_ifs
    · exact one_ne_zero
    · exact hπ0
    · exact inv_ne_zero hπ0
  have ht := locAt w _ he
  exact expansion_of_doubleCoset_operator W εA cc φR _ ht.2 (gen1Z W w π hψ.1) (hψ.2 _ ht)

theorem commExp {w w' : RamanujanSelberg.Pl D.K} (hne : w ≠ w')
    (ψ ψ' : FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc) ⟶ FuR D (LevelSubgroup D 0 cc) (twistedLatticeRep W εA R φR cc))
    (h1 : HasLocalCosetExpansion W εA cc φR (· = w) ψ) (h2 : HasLocalCosetExpansion W εA cc φR (· = w') ψ') : ψ ≫ ψ' = ψ' ≫ ψ := by
  obtain ⟨Rs, a, h1, hS⟩ := h1
  obtain ⟨Rs', b, h2, hS'⟩ := h2
  have hd : ArtinGaloisProofs.OperatorSupportExpansion.Disj (D := D) (· = w) (· = w') := fun u h h' => hne (h.symm.trans h')
  exact ArtinGaloisProofs.OperatorSupportExpansion.comm_of ψ ψ' Rs Rs' a b h1 h2 fun x hx y hy =>
    ⟨ArtinGaloisProofs.OperatorSupportExpansion.mul_comm_of_isSupportedOnPlaces_disjoint hd (hS x hx).1 (hS' y hy).1, ArtinGaloisProofs.OperatorSupportExpansion.gen_comm hd (hS x hx).2 (hS' y hy).2⟩
end diff

set_option maxHeartbeats 800000 in
theorem twistedWeightOperatorsCommute_holds : TwistedWeightOperatorsCommute := by
  unfold TwistedWeightOperatorsCommute
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ _ _ _ I _ _ _ W ε εA cc U Uw hD πU hπ R _ _ φR _ ψT ψU hops
  obtain ⟨-, -, -, -, hεA, hs⟩ := hD
  obtain ⟨hT, hU⟩ := hops
  have hPS : ∀ w, D.LiesAbovePlaceSet₂ D.P w → D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := fun w ⟨v, hv, h⟩ =>
    ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), h⟩
  refine ⟨fun t t' => ?_, fun t w => ?_, fun w w' => ?_⟩
  · rcases t with ⟨w1, i1⟩
    rcases t' with ⟨w2, i2⟩
    by_cases h : w1 = w2
    · subst h
      exact heckeOperators_comm_same_place W χ ε εA cc hεA hs φR w1.2 _ _ _ _ (hT w1 i1) (hT w1 i2)
    · exact commExp W εA cc φR (fun e => h (Subtype.ext e)) _ _
        (hasLocalCosetExpansion_of_isHeckeOperator W εA cc φR w1 _ _ (hT w1 i1)) (hasLocalCosetExpansion_of_isHeckeOperator W εA cc φR w2 _ _ (hT w2 i2))
  · have hne : t.1.1 ≠ w.1 := fun e => t.1.2 (e ▸ hPS w.1 w.2)
    exact commExp W εA cc φR hne _ _ (hasLocalCosetExpansion_of_isHeckeOperator W εA cc φR t.1 _ _ (hT t.1 t.2))
      (hasLocalCosetExpansion_of_isUpOperator W εA cc φR w.1 (πU w) _ (hU w))
  · by_cases h : w = w'
    · subst h
      rfl
    · exact commExp W εA cc φR (fun e => h (Subtype.ext e)) _ _ (hasLocalCosetExpansion_of_isUpOperator W εA cc φR w.1 (πU w) _ (hU w))
        (hasLocalCosetExpansion_of_isUpOperator W εA cc φR w'.1 (πU w') _ (hU w'))

end ArtinGaloisProofs.WeightModuleCoefficientChange
