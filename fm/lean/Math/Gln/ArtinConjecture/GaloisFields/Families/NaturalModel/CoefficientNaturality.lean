import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Shapiro
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.LevelsAndCoefficients
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NaturalModelCoefficientNaturality
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem natTw {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W))
    [Module.Free O Lt] [Module.Finite O Lt] {A : Type} [CommRing A] [Algebra O A] {U : Type} [Monoid U]
    (act : U →* PadicGeneralLinearProduct D) (hp : ∀ u, ∀ x ∈ Lt, WeylModulePadicRepresentation W (act u) x ∈ Lt) (εA : U →* Aˣ) :
    ∃ (d : ℕ) (M : U →* Matrix (Fin d) (Fin d) A) (eA : TensorProduct O A Lt ≃ₗ[A] (Fin d → A)),
      (∀ u x, eA (twRep Lt A act εA u x) = M u *ᵥ eA x) ∧
      ∀ (R : Type) [CommRing R] [Algebra O R] (φ : A →+* R),
        (∀ o, φ (algebraMap O A o) = algebraMap O R o) → ∀ ε : U → Rˣ, (∀ u, Units.map φ.toMonoidHom (εA u) = ε u) →
        ∃ e : TensorProduct O R Lt ≃ₗ[R] (Fin d → R), (∀ u x, e (twRep Lt R act ε u x) = (M u).map φ *ᵥ e x) ∧
          ∀ (β : A →ₗ[O] R), (∀ a, β a = φ a) → ∀ x, e (β.rTensor Lt x) = fun k => φ (eA x k) := by
  let b := (Module.Free.chooseBasis O Lt).reindex (Fintype.equivFin _)
  let T : U →* Module.End O Lt :=
    { toFun := fun u => ((WeylModulePadicRepresentation W (act u)).restrictScalars O).restrict (hp u)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
      map_mul' := fun u v => LinearMap.ext fun x => Subtype.ext (by
        show WeylModulePadicRepresentation W (act (u * v)) (x : AmbientWeightTensorSpace W) = WeylModulePadicRepresentation W (act u) (WeylModulePadicRepresentation W (act v) x)
        rw [map_mul, map_mul]; rfl) }
  let G := (((algebraMap O A).mapMatrix (m := Fin _)).toMonoidHom.comp
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom).comp T
  have gen : ∀ (R : Type) [CommRing R] [Algebra O R] (φ : A →+* R),
      (∀ o, φ (algebraMap O A o) = algebraMap O R o) → ∀ ε : U → Rˣ, (∀ u, Units.map φ.toMonoidHom (εA u) = ε u) →
      ∀ u x, (Algebra.TensorProduct.basis R b).equivFun (twRep Lt R act ε u x) =
        (ArtinGaloisProofs.NaturalModelLevels.smulHom εA G u).map φ *ᵥ (Algebra.TensorProduct.basis R b).equivFun x := by
    intro R _ _ φ hφ ε hε u x
    have hH : TwIsAct Lt R act ε := ArtinGaloisProofs.TwistedLevelAction.twIsAct_of Lt R act ε hp (map_one act) (map_mul act)
      (by rw [← hε, map_one, map_one]) (fun u v => by rw [← hε, ← hε, ← hε, map_mul, map_mul])
    have key : twRep Lt R act ε u = (ε u : R) • LinearMap.baseChange R (T u) := by
      unfold twRep
      rw [dif_pos ⟨hH.2.1, hH.2.2⟩]
      show twAct Lt R act ε u = _
      unfold twAct
      rw [dif_pos (hp u)]
      rfl
    have hM : (ArtinGaloisProofs.NaturalModelLevels.smulHom εA G u).map φ =
        (ε u : R) • (LinearMap.toMatrix b b (T u)).map (algebraMap O R) := by
      ext a a'
      simp [ArtinGaloisProofs.NaturalModelLevels.smulHom, G, hφ, ← hε, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
    rw [key, LinearMap.smul_apply, hM, Matrix.smul_mulVec, map_smul, ← LinearMap.toMatrix_baseChange]
    congr 1
    exact (LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis R b) (Algebra.TensorProduct.basis R b)
      (LinearMap.baseChange R (T u)) x).symm
  refine ⟨_, ArtinGaloisProofs.NaturalModelLevels.smulHom εA G, (Algebra.TensorProduct.basis A b).equivFun,
    fun u x => gen A (RingHom.id A) (fun _ => rfl) εA (fun u => Units.ext rfl) u x,
    fun R _ _ φ hφ ε hε => ⟨(Algebra.TensorProduct.basis R b).equivFun, gen R φ hφ ε hε, fun β hβ x => ?_⟩⟩
  induction x using TensorProduct.induction_on with
  | zero => funext k; simp
  | tmul a v =>
    funext k
    simp [Module.Basis.equivFun_apply, Algebra.smul_def, hβ, hφ, mul_comm]
  | add x y hx hy => funext k; simp [map_add, hx, hy]

set_option maxHeartbeats 800000 in
theorem main : NaturalModelLevelsFunctorial := by
  unfold NaturalModelLevelsFunctorial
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
  letI := imageRingAlgebra f
  obtain ⟨r0, g0, hg0⟩ := double_coset_decomposition_holds B D (LevelSubgroup D n cc) (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.1 (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.2
  obtain ⟨r, g, hg, hdis⟩ := ArtinGaloisProofs.NaturalModelLevels.reps (iK D) (LevelSubgroup D n cc) g0 hg0
  let εA : LevelSubgroup D n cc →* ((chS f).range)ˣ :=
    MonoidHom.mk' (fun u => epsA f u.1) fun u v =>
      Units.ext (Subtype.ext (by
        have h := congrArg Units.val (hm u.1 u.2 v.1 v.2)
        exact h))
  let act : LevelSubgroup D n cc →* PadicGeneralLinearProduct D :=
    MonoidHom.mk' (fun u => pPart D u.1) fun u v => by funext w; simp [pPart]
  have := (descendedLatticeFreeSpanning_holds D c W0).1
  have := (descendedLatticeFreeSpanning_holds D c W0).2.1
  have hp : ∀ u, ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (act u) x ∈ DescendedBasicLattice c W0 := fun u x hx =>
    descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds hcc1 u.2) x hx
  obtain ⟨d, M, eA, hA, hM⟩ := natTw (A := (chS f).range) (DescendedBasicLattice c W0) act hp εA
  refine ⟨r, g, d, hg, hdis, fun i => M.comp (stabMap D _ (g i)), eA,
    fun i γ x => hA (stabMap D _ (g i) γ) x, fun R _ _ φR hφ ε hε => ?_⟩
  obtain ⟨e, he, hn⟩ := hM R φR hφ (fun u => ε u.1) fun u => hε u.1
  have hb : ∀ x, e (coefficientChangeMap₂ W0 f φR hφ x) = fun k => φR (eA x k) :=
    fun x => hn (bcO f φR hφ) (fun _ => rfl) x
  refine ⟨fun s x => e.injective ?_, fun u x => e.injective ?_, e, fun i γ x => he (stabMap D _ (g i) γ) x, hb⟩
  · rw [hb, map_smul, map_smul, hb]
    funext k
    simp
  · rw [hb]
    refine Eq.trans ?_ (he u (coefficientChangeMap₂ W0 f φR hφ x)).symm
    rw [hb]
    funext k
    refine (congrArg (fun v : Fin d → (chS f).range => φR (v k)) (hA u x)).trans ?_
    exact RingHom.map_mulVec φR (M u) (eA x) k

end ArtinGaloisProofs.NaturalModelCoefficientNaturality

theorem ArtinGalois.Fam.naturalModelLevelsFunctorial_holds : ArtinGalois.Fam.NaturalModelLevelsFunctorial := by
  unfold ArtinGalois.Fam.NaturalModelLevelsFunctorial
  exact ArtinGaloisProofs.NaturalModelCoefficientNaturality.main
