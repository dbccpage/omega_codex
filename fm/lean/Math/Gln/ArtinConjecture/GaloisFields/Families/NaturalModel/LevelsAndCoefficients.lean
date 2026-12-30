import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FreeResolution
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.CongruenceBound
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.DoubleCosetDecomposition
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NaturalModelLevels
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem reps {H G : Type} [Group H] [Group G] (i : H →* G) (U : Subgroup G) {r : ℕ} (g : Fin r → G)
    (hg : ∀ x, ∃ j γ, ∃ u ∈ U, x = i γ * g j * u) :
    ∃ (r' : ℕ) (g' : Fin r' → G), (∀ x, ∃ j γ, ∃ u ∈ U, x = i γ * g' j * u) ∧
      ∀ a b γ, ∀ u ∈ U, g' b = i γ * g' a * u → a = b := by
  let s : Setoid (Fin r) := ⟨fun a b => ∃ γ, ∃ u ∈ U, g b = i γ * g a * u,
    fun a => ⟨1, 1, one_mem U, by simp⟩,
    fun {a b} ⟨γ, u, hu, h⟩ => ⟨γ⁻¹, u⁻¹, inv_mem hu, by rw [h, map_inv]; group⟩,
    fun {a b d} ⟨γ, u, hu, h⟩ ⟨γ', u', hu', h'⟩ => ⟨γ' * γ, u * u', mul_mem hu hu', by
      rw [h', h, map_mul]; group⟩⟩
  let E := Fintype.equivFin (Quotient s)
  refine ⟨_, fun a => g (E.symm a).out, fun x => ?_, fun a b γ u hu h => ?_⟩
  · obtain ⟨j, γ, u, hu, hx⟩ := hg x
    obtain ⟨γ', u', hu', h'⟩ := Quotient.mk_out (s := s) j
    refine ⟨E (Quotient.mk s j), γ * γ', u' * u, mul_mem hu' hu, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hx, h', map_mul]; group
  · apply E.symm.injective
    rw [← Quotient.out_eq (E.symm a), ← Quotient.out_eq (E.symm b)]
    exact Quotient.sound ⟨γ, u, hu, h⟩

def smulHom {U A : Type} [Monoid U] [CommRing A] {d : ℕ} (a : U →* Aˣ) (G : U →* Matrix (Fin d) (Fin d) A) :
    U →* Matrix (Fin d) (Fin d) A where
  toFun u := (a u : A) • G u
  map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
  map_mul' u v := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

theorem linMat {O N : Type} [CommRing O] [AddCommGroup N] [Module O N] [Module.Free O N] [Module.Finite O N]
    {A : Type} [CommRing A] (ι : O →+* A) {U : Type} [Monoid U] (T : U →* Module.End O N) (εA : U →* Aˣ) :
    ∃ (d : ℕ) (M : U →* Matrix (Fin d) (Fin d) A), ∀ (R : Type) [CommRing R] [Algebra O R] (φ : A →+* R),
      (∀ o, φ (ι o) = algebraMap O R o) → ∀ ε : U → Rˣ, (∀ u, Units.map φ.toMonoidHom (εA u) = ε u) →
      ∃ e : TensorProduct O R N ≃ₗ[R] (Fin d → R), ∀ u x,
        e ((ε u : R) • LinearMap.baseChange R (T u) x) = ((M u).map φ) *ᵥ (e x) := by
  let b := (Module.Free.chooseBasis O N).reindex (Fintype.equivFin _)
  let G := ((ι.mapMatrix (m := Fin _)).toMonoidHom.comp
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom).comp T
  refine ⟨_, smulHom εA G, fun R _ _ φ hφ ε hε => ⟨(Algebra.TensorProduct.basis R b).equivFun, fun u x => ?_⟩⟩
  have hM : (smulHom εA G u).map φ = (ε u : R) • (LinearMap.toMatrix b b (T u)).map (algebraMap O R) := by
    ext a a'
    simp [smulHom, G, hφ, ← hε, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  rw [hM, Matrix.smul_mulVec, map_smul, ← LinearMap.toMatrix_baseChange]
  congr 1
  exact (LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis R b) (Algebra.TensorProduct.basis R b)
    (LinearMap.baseChange R (T u)) x).symm

set_option maxHeartbeats 800000 in
theorem twMat {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W))
    [Module.Free O Lt] [Module.Finite O Lt] {A : Type} [CommRing A] (ι : O →+* A) {U : Type} [Monoid U]
    (act : U →* PadicGeneralLinearProduct D) (hp : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) (εA : U →* Aˣ) :
    ∃ (d : ℕ) (M : U →* Matrix (Fin d) (Fin d) A), ∀ (R : Type) [CommRing R] [Algebra O R] (φ : A →+* R),
      (∀ o, φ (ι o) = algebraMap O R o) → ∀ ε : U → Rˣ, (∀ u, Units.map φ.toMonoidHom (εA u) = ε u) →
      ∃ e : TensorProduct O R Lt ≃ₗ[R] (Fin d → R), ∀ u x,
        e (twRep Lt R act ε u x) = ((M u).map φ) *ᵥ (e x) := by
  let T : U →* Module.End O Lt :=
    { toFun := fun u => ((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict (hp u)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun u v => LinearMap.ext fun x => Subtype.ext (by
        show WeylModulePadicRepresentation W (act (u * v)) (x : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (act u) (WeylModulePadicRepresentation W (act v) x)
        rw [map_mul, map_mul]; rfl) }
  obtain ⟨d, M, hM⟩ := linMat (O := O) (N := Lt) ι T εA
  refine ⟨d, M, fun R _ _ φ hφ ε hε => ?_⟩
  obtain ⟨e, he⟩ := hM R φ hφ ε hε
  refine ⟨e, fun u x => ?_⟩
  have hH : TwIsAct Lt R act ε := ArtinGaloisProofs.TwistedLevelAction.twIsAct_of Lt R act ε hp (map_one act) (map_mul act)
    (by rw [← hε, map_one, map_one]) (fun u v => by rw [← hε, ← hε, ← hε, map_mul, map_mul])
  have key : twRep Lt R act ε u = (ε u : R) • LinearMap.baseChange R (T u) := by
    unfold twRep
    rw [dif_pos ⟨hH.2.1, hH.2.2⟩]
    show twAct Lt R act ε u = _
    unfold twAct
    rw [dif_pos (hp u)]
    rfl
  rw [key, LinearMap.smul_apply]
  exact he u x

theorem main : NaturalModelLevelsCoefficients := by
  unfold NaturalModelLevelsCoefficients
  intro _ _ _ _ B D c W0 C hyp226 _ _ n χ f φ hfin _ _ _ _ hev hle hunit I _ _ _ _
  have hloc : IsLocalRing (chS f).range := by
    have hiff : ∀ a : (chS f).range, a ∈ nonunits _ ↔ ‖(a : Ql B.p)‖ < 1 := fun a => by
      refine ⟨fun ha => lt_of_le_of_ne (hle a) fun h => ha (hunit a h), fun ha hu => ?_⟩
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have h1 : ‖(a : Ql B.p)‖ * ‖(v : Ql B.p)‖ = 1 := by
        rw [← norm_mul, ← Subring.coe_mul, hv, Subring.coe_one, norm_one]
      have := mul_le_of_le_one_right (norm_nonneg (a : Ql B.p)) (hle v)
      linarith
    refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
    rw [hiff] at ha hb ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (a : Ql B.p) b) (max_lt ha hb)
  refine ⟨hloc, ?_⟩
  obtain ⟨c0, hc0⟩ := ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_hom hfin hev.1
  refine ⟨c0, fun cc hcc => ?_⟩
  obtain ⟨hcc1, hm⟩ := hc0 cc hcc
  obtain ⟨w, hw, htf⟩ := hyp226
  refine ⟨hcc1, levelHasTorsionFreeFactor_holds D n cc w hw htf, ?_⟩
  obtain ⟨r0, g0, hg0⟩ := double_coset_decomposition_holds B D (LevelSubgroup D n cc) (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.1 (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.2
  obtain ⟨r, g, hg, hdis⟩ := reps (iK D) (LevelSubgroup D n cc) g0 hg0
  let εA : LevelSubgroup D n cc →* ((chS f).range)ˣ :=
    MonoidHom.mk' (fun u => Units.map (chS f).rangeRestrict.toMonoidHom (inverseNebentypusUnit D c n u.1)) fun u v =>
      Units.ext (Subtype.ext (by
        have h := congrArg Units.val (hm u.1 u.2 v.1 v.2)
        exact h))
  let act : LevelSubgroup D n cc →* PadicGeneralLinearProduct D :=
    MonoidHom.mk' (fun u => pPart D u.1) fun u v => by funext w; simp [pPart]
  have := (descendedLatticeFreeSpanning_holds D c W0).1
  have := (descendedLatticeFreeSpanning_holds D c W0).2.1
  have hp : ∀ u, ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (act u) x ∈ DescendedBasicLattice c W0 := fun u x hx =>
    descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds hcc1 u.2) x hx
  obtain ⟨d, M, hM⟩ := twMat (DescendedBasicLattice c W0) ((chS f).rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c n))) act hp εA
  refine ⟨r, g, d, hg, hdis, fun i => ⟨M.comp (stabMap D _ (g i)), fun R _ _ φR hφ ε hε => ?_⟩⟩
  obtain ⟨e, he⟩ := hM R φR hφ (fun u => ε u.1) fun u => hε u.1
  exact ⟨e, fun γ x => he (stabMap D _ (g i) γ) x⟩

end ArtinGaloisProofs.NaturalModelLevels

theorem ArtinGalois.Fam.fMNatM_holds : ArtinGalois.Fam.NaturalModelLevelsCoefficients := ArtinGaloisProofs.NaturalModelLevels.main
