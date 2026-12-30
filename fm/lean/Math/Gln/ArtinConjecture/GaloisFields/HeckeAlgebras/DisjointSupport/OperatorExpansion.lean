import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.DisjointSupport.Expansion
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorSupportExpansion
open ArtinGalois.Fam CategoryTheory
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

lemma isLocAt_diagonal_loc (w : RamanujanSelberg.Pl D.K) (e : Fin D.N → w.adicCompletion D.K) (he : ∀ i, e i ≠ 0) :
    IsLocAt D w (Matrix.diagonal e) (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (ArtinGaloisProofs.DoubleCosetLeftReps.dg e he)) :=
  ⟨by rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, ArtinGaloisProofs.DoubleCosetLeftReps.diagonalUnit_val_eq_diagonal], fun _ h => ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h _⟩

lemma gen1_id (C : RamanujanSelberg.Pl D.K → Prop) :
    Gen1 (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) C (LinearMap.id : Module.End (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LatticeCoefficientModule D c W0 n 𝔞)) :=
  ⟨1, 1, 1, isSupportedOnPPlaces_one C, by rw [scAct_one, one_smul]; rfl⟩

lemma gen1_zMa (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (hπ : IsUnif (D := D) π) :
    Gen1 (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (· = w) (normalizedActionOnCoefficients D c W0 n 𝔞 w π) := by
  unfold normalizedActionOnCoefficients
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
    refine ⟨1, _, _, fun w' h => hz.1 w' (fun e => h (by rw [e])), (one_smul _ _).symm⟩
  · exact ⟨0, 1, 1, isSupportedOnPPlaces_one _, (zero_smul _ _).symm⟩

lemma expansion_of_operatorAtPlace (hop : OpHyp D c W0 n 𝔞 cc) (w : RamanujanSelberg.Pl D.K)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (h : IsLocalOperatorOnDomain D c W0 n 𝔞 cc w ψ) : Exp c W0 n 𝔞 cc (· = w) ψ ∧ ¬ ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D w := by
  rcases h with ⟨hw, hT⟩ | ⟨hP, π, hπ, hU⟩ | ⟨hR, hB⟩
  · refine ⟨?_, fun ⟨v, hv, hov⟩ => hw ⟨v, Or.inl hv.1, hov⟩⟩
    obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
    have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
    rcases hT with ⟨i, -, -, hi⟩ | hinv
    · have he : ∀ j : Fin D.N, (if j.val < i then π else 1) ≠ 0 := fun j => by
        split_ifs
        · exact hπ0
        · exact one_ne_zero
      have ht := isLocAt_diagonal_loc w _ he
      exact expansion_of_isDoubleCosetOperatorOnReps hop _ ht.2 (gen1_id _) (hi π hπ _ ht)
    · have he : ∀ _ : Fin D.N, π⁻¹ ≠ 0 := fun _ => inv_ne_zero hπ0
      have ht := isLocAt_diagonal_loc w _ he
      exact expansion_of_isDoubleCosetOperatorOnReps hop _ ht.2 (gen1_id _) (hinv π hπ _ ht)
  · refine ⟨?_, fun h' => ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_P_of_isPlaceOutsideP D h' hP⟩
    have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
    have he : ∀ i : Fin D.N, (if i = lastIndex₂ D then 1 else if Str D w then π else π⁻¹) ≠ 0 := fun i => by
      split_ifs
      · exact one_ne_zero
      · exact hπ0
      · exact inv_ne_zero hπ0
    have ht := isLocAt_diagonal_loc w _ he
    exact expansion_of_isDoubleCosetOperatorOnReps hop _ ht.2 (gen1_zMa w π hπ) (hU _ ht)
  · refine ⟨?_, fun h' => ArtinGaloisProofs.LocalLevelHeckeOperator.not_in_auxiliary_of_isPlaceOutsideP D h' hR⟩
    have hk : ∃ k, IsPosK D _ _ w k (positiveMonoidAction D c W0 n 𝔞) ψ := by
      rcases hB with ⟨i, -, hi⟩ | ⟨i, -, hi⟩ | hz
      · exact ⟨_, hi⟩
      · exact ⟨_, hi⟩
      · exact ⟨_, hz⟩
    obtain ⟨k, hk⟩ := hk
    obtain ⟨v, hv, hov⟩ := hR
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split_ifs at hv with hn
    · exact absurd hv (Set.notMem_empty v)
    obtain ⟨j, rfl⟩ := hv
    obtain ⟨e, he⟩ := (ArtinGalois.Fam.eUnif_holds B D j n w hov).1
    have hu0 : D.unif j n ≠ 0 := fun h0 => by
      have := D.hunif j n
      rw [h0, map_zero] at this
      exact WithZero.exp_ne_zero this.symm
    have heu : e (D.unif j n) ≠ 0 := fun h0 => hu0 (e.injective (h0.trans (map_zero e).symm))
    have hd : ∀ j' : Fin D.N, (if j'.val < k then (if Str D w then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) ≠ 0 :=
      fun j' => by
        split_ifs
        · exact heu
        · exact inv_ne_zero heu
        · exact one_ne_zero
    have ht := isLocAt_diagonal_loc w _ hd
    exact expansion_of_isDoubleCosetOperator hop _ ht.2 (hk n j hov e he _ ht)

theorem main : OperatorsAtDistinctPlacesCommute (B := B) := by
  intro D c W0 n 𝔞 cc ψ ψ' w hop hψ hψ'
  obtain ⟨⟨Rs, a, h1, hS⟩, hcw⟩ := expansion_of_operatorAtPlace hop w ψ hψ
  rcases hψ' with ⟨w', hne, hψ'⟩ | ⟨hh, hH⟩
  · obtain ⟨⟨Rs', b, h2, hS'⟩, -⟩ := expansion_of_operatorAtPlace hop w' ψ' hψ'
    have hd : Disj (D := D) (· = w) (· = w') := fun u h h' => hne (h'.symm.trans h)
    exact comm_of ψ ψ' Rs Rs' a b h1 h2 fun x hx y hy =>
      ⟨mul_comm_of_isSupportedOnPlaces_disjoint hd (hS x hx).1 (hS' y hy).1, gen_comm hd (hS x hx).2 (hS' y hy).2⟩
  · obtain ⟨Rs', b, h2, hS'⟩ := exp_of_isHeckeAlgebraOperator hop hh hH
    have hd : Disj (D := D) (· = w) (ArtinGaloisProofs.LocalLevelHeckeOperator.IsPlaceOutsideP D) := fun u h h' => hcw (h ▸ h')
    exact comm_of ψ ψ' Rs Rs' a b h1 h2 fun x hx y hy =>
      ⟨mul_comm_of_isSupportedOnPlaces_disjoint hd (hS x hx).1 (hS' y hy).1, gen_comm hd (hS x hx).2 (hS' y hy).2⟩

end ArtinGaloisProofs.OperatorSupportExpansion
