import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.WeightFactorisation
import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.Nilpotence
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.NebentypusRelation
import Gln.ArtinConjecture.GaloisFields.Families.TwistedAction.LargeLevel
import Gln.ArtinConjecture.GaloisFields.Families.Matching.ChainMaps
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusionWeight
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql)

section gen
variable {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W))
  (A : Type) [CommRing A] [Algebra O A]

lemma gen1_id (C : RamanujanSelberg.Pl D.K → Prop) : Gen1 Lt A C (1 : Module.End A (TensorProduct O A Lt)) :=
  ⟨1, 1, 1, isSupportedOnPPlaces_one C, by rw [scAct_one, one_smul]⟩

lemma gen1_zero (C : RamanujanSelberg.Pl D.K → Prop) : Gen1 Lt A C (0 : Module.End A (TensorProduct O A Lt)) :=
  ⟨0, 1, 1, isSupportedOnPPlaces_one C, (zero_smul _ _).symm⟩

lemma gen1_rep {U : Type} [Group U] (act : U → PadicGeneralLinearProduct D) (ε : U → Aˣ) (C : RamanujanSelberg.Pl D.K → Prop) (u : U)
    (hu : IsSupportedOnPPlaces C (act u)) : Gen1 Lt A C (twRep Lt A act ε u) := by
  unfold twRep
  split_ifs with h
  · show Gen1 Lt A C (twAct Lt A act ε u)
    unfold twAct
    split_ifs with h'
    · exact ⟨_, 1, _, hu, by rw [baseChange_restrict_eq_scaledAction_one]⟩
    · exact gen1_zero Lt A C
  · exact gen1_id Lt A C
end gen

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (A : Type)
  [CommRing A] [Algebra c.O A] (ε : FiniteAdelicGL₁₁ D → Aˣ) {n cc : ℕ}

lemma expand (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces (· = w) t)
    {Z : MaW D c Lt A →ₗ[A] MaW D c Lt A} (hZ : Gen1 Lt A (· = w) Z)
    {ψ : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) ⟶ FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε)}
    (h : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) t Z ψ) :
    ∃ (Rs : Finset (FiniteAdelicGL₁₁ D)) (a : FiniteAdelicGL₁₁ D → Module.End A (MaW D c Lt A)),
      (∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, a x (f.1 (g * x))) ∧
      ∀ x ∈ Rs, IsSupportedOnPlaces (· = w) x ∧ Gen Lt A (· = w) (a x) := by
  obtain ⟨Rs, hR, hT, hS⟩ := loc_reps (n := n) hcc (· = w) ht
  refine ⟨Rs, fun x => if h : x * t⁻¹ ∈ LevelSubgroup D n cc then twistedWeightModuleRep D c Lt A n cc ε ⟨_, h⟩ ∘ₗ Z else 0,
    h Rs hR hT, fun x hx => ⟨hS x hx, ?_⟩⟩
  dsimp only
  rw [dif_pos (hT x hx), ← Module.End.mul_eq_comp]
  exact gen_mul (gen1_rep Lt A _ _ _ _ (isSupportedOnPPlaces_pPart (isSupportedOnPlaces_mul (hS x hx) (isSupportedOnPlaces_inv ht)))) hZ

lemma doubleCosetOperator_comm (hcc : 1 ≤ cc) {w w' : RamanujanSelberg.Pl D.K} (hne : w ≠ w') {t t' : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces (· = w) t)
    (ht' : IsSupportedOnPlaces (· = w') t') {Z Z' : MaW D c Lt A →ₗ[A] MaW D c Lt A} (hZ : Gen1 Lt A (· = w) Z)
    (hZ' : Gen1 Lt A (· = w') Z')
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) ⟶ FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε)}
    (h : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) t Z ψ)
    (h' : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) (twistedWeightModuleRep D c Lt A n cc ε) t' Z' ψ') : ψ ≫ ψ' = ψ' ≫ ψ := by
  obtain ⟨Rs, a, h1, hS⟩ := expand Lt A ε hcc ht hZ h
  obtain ⟨Rs', b, h2, hS'⟩ := expand Lt A ε hcc ht' hZ' h'
  have hd : Disj (D := D) (· = w) (· = w') := fun u hu hu' => hne (hu.symm.trans hu')
  exact comm_of ψ ψ' Rs Rs' a b h1 h2 fun x hx y hy =>
    ⟨mul_comm_of_isSupportedOnPlaces_disjoint hd (hS x hx).1 (hS' y hy).1, gen_comm hd (hS x hx).2 (hS' y hy).2⟩
end ops

section wr
variable {B : Base} {D : Datum B} {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} {W : LowestWeightDataChoice D (lamOf χ)}
  {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ} {εA : FiniteAdelicGL₁₁ D → f0.rangeˣ} {cc c' : ℕ} {R : Type} [CommRing R] [Algebra c.O R]
  {φR : f0.range →+* R}

lemma restr_twistedLatticeRep (hc : cc ≤ c')
    (H : TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1))
    (hval : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p)) :
    Restr (twistedLatticeRep W εA R φR c') (twistedLatticeRep W εA R φR (c' + 1)) := by
  intro u
  have h1 := ArtinGaloisProofs.TwistedActionLargeLevel.act_lam W hc H hval R φR
  have h2 := ArtinGaloisProofs.TwistedActionLargeLevel.act_lam W (Nat.le_succ_of_le hc) H hval R φR
  unfold twistedLatticeRep twistedWeightModuleRep twRep
  rw [dif_pos ⟨h2.2.1, h2.2.2⟩, dif_pos ⟨h1.2.1, h1.2.2⟩]
  rfl

lemma comm_twistedLatticeRep (h : ArtinGaloisProofs.NebentypusWeightOperators.IsNebentypusCompatible χ f0 εA cc) (hc : cc ≤ c') (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    (hπ : π ≠ 0) (t : FiniteAdelicGL₁₁ D) (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D 0 c') (twistedLatticeRep W εA R φR c') t (weightDiagonalAction W R w π) := by
  intro u hu v
  unfold weightDiagonalAction
  split_ifs with hp
  swap
  · simp
  have hd := ArtinGaloisProofs.UOperatorCommutation.blockDet_localComponent_conj_diagonal hπ ht (u : FiniteAdelicGL₁₁ D)
  have hε : εA (t * u * t⁻¹) = εA u :=
    ArtinGaloisProofs.NebentypusWeightOperators.eps_congr h (ArtinGaloisProofs.TwistedActionLargeLevel.levelSubgroup_anti₂ 0 hc hu) (ArtinGaloisProofs.TwistedActionLargeLevel.levelSubgroup_anti₂ 0 hc u.2)
      (ArtinGaloisProofs.NebentypusWeightOperators.algebraicWeight_congr _ _ fun w' k _ => hd w' k) (ArtinGaloisProofs.NebentypusWeightOperators.nebentypusInvUnit_congr _ _ hd)
  have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
    ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩)
      (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
  exact ArtinGaloisProofs.TwistedOperatorsExist.tw_comm _ _ (fun u : LevelSubgroup D 0 c' => pPart D u.1)
    (fun u => Units.map φR.toMonoidHom (εA u)) u ⟨_, hu⟩ _ _ (congrArg _ hε)
    (by show pPart D (t * u * t⁻¹) = _; rw [hz]; exact ArtinGaloisProofs.UOperatorCommutation.pPart_conj _ _) v

lemma gen1_zWR (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    Gen1 (WeylModuleLattice (CoeffIntegerSubring c) W) R (· = w) (weightDiagonalAction W R w π) := by
  unfold weightDiagonalAction
  split_ifs with hp
  · have hz : Classical.epsilon (IsUniformiserDiagonalElement ⟨w, hp⟩ π) = pPart D t :=
      ArtinGaloisProofs.UOperatorCommutation.isZ_unique (Classical.epsilon_spec ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht⟩)
        (ArtinGaloisProofs.UOperatorCommutation.isZ_pPart hp ht)
    exact ⟨1, _, _, by rw [hz]; exact isSupportedOnPPlaces_pPart ht.2, (one_smul _ _).symm⟩
  · exact gen1_zero _ _ _

lemma heckeOps_twistedLattice_comm {k : ℕ} (hk : 1 ≤ k) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    {ψT : PlaceOutsideLevel D 0 → Fin D.N → (FuR D (LevelSubgroup D 0 k) (twistedLatticeRep W εA R φR k) ⟶ FuR D (LevelSubgroup D 0 k) (twistedLatticeRep W εA R φR k))}
    {ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} →
      (FuR D (LevelSubgroup D 0 k) (twistedLatticeRep W εA R φR k) ⟶ FuR D (LevelSubgroup D 0 k) (twistedLatticeRep W εA R φR k))}
    (hψ : IsHeckeOpsTwistedLattice W εA R φR k πU ψT ψU) :
    (∀ a b, ψU a ≫ ψU b = ψU b ≫ ψU a) ∧ ∀ w i a, ψT w i ≫ ψU a = ψU a ≫ ψT w i := by
  have hU := fun a : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} =>
    isLocAt_diagonal_loc a.1 (ArtinGaloisProofs.UOperatorCommutation.zd a.1 (πU a)) (ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hψ.2 a).1))
  refine ⟨fun a b => ?_, fun w i a => ?_⟩
  · by_cases hab : a = b
    · rw [hab]
    · exact doubleCosetOperator_comm _ _ _ hk (fun h => hab (Subtype.ext h)) (hU a).2 (hU b).2
        (gen1_zWR _ _ (hU a)) (gen1_zWR _ _ (hU b)) ((hψ.2 a).2 _ (hU a)) ((hψ.2 b).2 _ (hU b))
  · obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w.1
    have he : ∀ j : Fin D.N, (if j.val < i.val + 1 then π else 1) ≠ 0 := fun j => by
      split_ifs
      · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
      · exact one_ne_zero
    have ht := isLocAt_diagonal_loc w.1 _ he
    exact doubleCosetOperator_comm _ _ _ hk (w := w.1) (w' := a.1) (fun h => ArtinGaloisProofs.LevelInclusion.notP_of_G w.2 (h ▸ a.2)) ht.2 (hU a).2
      (gen1_id _ _ _) (gen1_zWR _ _ (hU a)) (hψ.1 w i π hπ _ ht) ((hψ.2 a).2 _ (hU a))

end wr

section cm
variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {Ug : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R Ug M} {α : Type*}

theorem map_fold (ψ : α → (FuR D Ug ρ ⟶ FuR D Ug ρ)) (l : List α) :
    (groupCohomology.cochainsFunctor R (GL (Fin D.N) D.K)).map (l.foldr (fun w g => ψ w ≫ g) (𝟙 _)) =
      l.foldr (fun w g => cochainMapOfHom D (ψ w) ≫ g) (𝟙 _) := by
  induction l with
  | nil => exact CategoryTheory.Functor.map_id _ _
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [Functor.map_comp, ih]
    rfl
end cm

end ArtinGaloisProofs.LevelInclusionWeight
