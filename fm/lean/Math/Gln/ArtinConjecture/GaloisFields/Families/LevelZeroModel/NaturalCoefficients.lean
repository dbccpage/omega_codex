import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.OperatorBaseChange
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Shapiro
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.LevelsAndCoefficients
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.Main
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.GroupCohomologyNaturality
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolution
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalTwistLevels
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
theorem main {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hyp226 : D.Neat)
    (hle : ∀ a : f.range, ‖(a : Ql B.p)‖ ≤ 1) (hunit : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (hneb : ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      invNebentypusAtWeightPoint f (u * v) = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v) :
    NaturalLevelCoefficients W0 n f := by
  unfold NaturalLevelCoefficients
  have hloc : IsLocalRing f.range := by
    have hiff : ∀ a : f.range, a ∈ nonunits _ ↔ ‖(a : Ql B.p)‖ < 1 := fun a => by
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
  obtain ⟨c0, hc0⟩ := hneb
  refine ⟨c0, fun cc hcc => ?_⟩
  obtain ⟨hcc1, hm⟩ := hc0 cc hcc
  obtain ⟨w, hw, htf⟩ := hyp226
  refine ⟨hcc1, levelHasTorsionFreeFactor_holds D n cc w hw htf, ?_⟩
  letI := algG f
  obtain ⟨r0, g0, hg0⟩ := double_coset_decomposition_holds B D (LevelSubgroup D n cc) (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.1 (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).2.2
  obtain ⟨r, g, hg, hdis⟩ := ArtinGaloisProofs.NaturalModelLevels.reps (iK D) (LevelSubgroup D n cc) g0 hg0
  let εA : LevelSubgroup D n cc →* (f.range)ˣ :=
    MonoidHom.mk' (fun u => nebentypusUnitOverRange f u.1) fun u v =>
      Units.ext (Subtype.ext (by
        have h := congrArg Units.val (hm u.1 u.2 v.1 v.2)
        exact h))
  let act : LevelSubgroup D n cc →* PadicGeneralLinearProduct D :=
    MonoidHom.mk' (fun u => pPart D u.1) fun u v => by funext w; simp [pPart]
  have := (descendedLatticeFreeSpanning_holds D c W0).1
  have := (descendedLatticeFreeSpanning_holds D c W0).2.1
  have hp : ∀ u, ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (act u) x ∈ DescendedBasicLattice c W0 := fun u x hx =>
    descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds hcc1 u.2) x hx
  obtain ⟨d, M, eA, hA, hM⟩ := natTw (A := f.range) (DescendedBasicLattice c W0) act hp εA
  refine ⟨r, g, d, hg, hdis, fun i => M.comp (stabMap D _ (g i)), eA,
    fun i γ x => hA (stabMap D _ (g i) γ) x, fun R _ _ φR hφ ε hε => ?_⟩
  obtain ⟨e, he, hn⟩ := hM R φR hφ (fun u => ε u.1) fun u => hε u.1
  have hb : ∀ x, e (coeffChangeModule W0 f φR hφ x) = fun k => φR (eA x k) :=
    fun x => hn (coeffRingLinearMap f φR hφ) (fun _ => rfl) x
  refine ⟨fun s x => e.injective ?_, fun u x => e.injective ?_, e, fun i γ x => he (stabMap D _ (g i) γ) x, hb⟩
  · rw [hb, map_smul, map_smul, hb]
    funext k
    simp
  · rw [hb]
    refine Eq.trans ?_ (he u (coeffChangeModule W0 f φR hφ x)).symm
    rw [hb]
    funext k
    refine (congrArg (fun v : Fin d → f.range => φR (v k)) (hA u x)).trans ?_
    exact RingHom.map_mulVec φR (M u) (eA x) k

end ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalTwistLevels

set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalHomotopyEquivalence
open ArtinGalois.Fam
open DworkFamily.St (Ql)

def piMap {R : Type} [CommRing R] {r : ℕ} {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (h : ∀ i, K i ⟶ L i) :
    PiCochainComplex K ⟶ PiCochainComplex L where
  f q := ModuleCat.ofHom (LinearMap.pi fun i => ((h i).f q).hom ∘ₗ LinearMap.proj i)
  comm' p q _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    show ((L i).d p q).hom (((h i).f p).hom (y i)) = ((h i).f q).hom (((K i).d p q).hom (y i))
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      (h i).comm]

theorem piMap_apply {R : Type} [CommRing R] {r : ℕ} {K L : Fin r → CochainComplex (ModuleCat R) ℕ}
    (h : ∀ i, K i ⟶ L i) (q : ℕ) (y : (PiCochainComplex K).X q) (i : Fin r) :
    ((piMap h).f q).hom y i = ((h i).f q).hom (y i) := rfl

def piIso {R : Type} [CommRing R] {r : ℕ} {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (h : ∀ i, K i ≅ L i) :
    PiCochainComplex K ≅ PiCochainComplex L where
  hom := piMap fun i => (h i).hom
  inv := piMap fun i => (h i).inv
  hom_inv_id := by
    refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    show ((h i).inv.f q).hom (((h i).hom.f q).hom (y i)) = y i
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    show ((h i).hom.f q).hom (((h i).inv.f q).hom (y i)) = y i
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
    rfl

def cochIso {R M N Γ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ρ : Representation R Γ M) (τ : Representation R Γ N) (e : M ≃ₗ[R] N) (he : ∀ γ x, e (ρ γ x) = τ γ (e x)) :
    groupCohomology.inhomogeneousCochains (Rep.of ρ) ≅ groupCohomology.inhomogeneousCochains (Rep.of τ) :=
  (groupCohomology.cochainsFunctor R Γ).mapIso
    (Rep.mkIso (Representation.Equiv.mk e (fun γ => LinearMap.ext fun x => he γ x)))

theorem cochIso_hom {R M N Γ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (ρ : Representation R Γ M) (τ : Representation R Γ N) (e : M ≃ₗ[R] N)
    (he : ∀ γ x, e (ρ γ x) = τ γ (e x)) (q : ℕ) (x : (Fin q → Γ) → M) (σ : Fin q → Γ) :
    (((cochIso ρ τ e he).hom.f q).hom x σ : N) = e (x σ) := rfl

theorem cochIso_inv {R M N Γ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (ρ : Representation R Γ M) (τ : Representation R Γ N) (e : M ≃ₗ[R] N)
    (he : ∀ γ x, e (ρ γ x) = τ γ (e x)) (q : ℕ) (x : (Fin q → Γ) → N) (σ : Fin q → Γ) :
    (((cochIso ρ τ e he).inv.f q).hom x σ : M) = e.symm (x σ) := rfl

end ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalHomotopyEquivalence

set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalHomotopyEquivalence
open ArtinGalois.Fam
open DworkFamily.St (Ql)

def homotopyEquivOfIsoTrans {R : Type} [CommRing R] {Z P Q K : CochainComplex (ModuleCat R) ℕ} (a1 : Z ⟶ P) (b1 : P ⟶ Z)
    (h1 : Nonempty (Homotopy (a1 ≫ b1) (𝟙 _)) ∧ Nonempty (Homotopy (b1 ≫ a1) (𝟙 _))) (T : Q ≅ P)
    (a2 : Q ⟶ K) (b2 : K ⟶ Q)
    (h2 : Nonempty (Homotopy (a2 ≫ b2) (𝟙 _)) ∧ Nonempty (Homotopy (b2 ≫ a2) (𝟙 _))) : HomotopyEquiv Z K :=
  (HomotopyEquiv.mk a1 b1 h1.1.some h1.2.some).trans
    ((HomotopyEquiv.ofIso T.symm).trans (HomotopyEquiv.mk a2 b2 h2.1.some h2.2.some))

theorem homotopyEquivOfIsoTrans_hom {R : Type} [CommRing R] {Z P Q K : CochainComplex (ModuleCat R) ℕ} (a1 : Z ⟶ P) (b1 : P ⟶ Z)
    (h1 : Nonempty (Homotopy (a1 ≫ b1) (𝟙 _)) ∧ Nonempty (Homotopy (b1 ≫ a1) (𝟙 _))) (T : Q ≅ P)
    (a2 : Q ⟶ K) (b2 : K ⟶ Q)
    (h2 : Nonempty (Homotopy (a2 ≫ b2) (𝟙 _)) ∧ Nonempty (Homotopy (b2 ≫ a2) (𝟙 _))) (q : ℕ) (x : Z.X q) :
    ((homotopyEquivOfIsoTrans a1 b1 h1 T a2 b2 h2).hom.f q).hom x = (a2.f q).hom ((T.inv.f q).hom ((a1.f q).hom x)) := rfl

theorem homotopyEquivOfIsoTrans_inv {R : Type} [CommRing R] {Z P Q K : CochainComplex (ModuleCat R) ℕ} (a1 : Z ⟶ P) (b1 : P ⟶ Z)
    (h1 : Nonempty (Homotopy (a1 ≫ b1) (𝟙 _)) ∧ Nonempty (Homotopy (b1 ≫ a1) (𝟙 _))) (T : Q ≅ P)
    (a2 : Q ⟶ K) (b2 : K ⟶ Q)
    (h2 : Nonempty (Homotopy (a2 ≫ b2) (𝟙 _)) ∧ Nonempty (Homotopy (b2 ≫ a2) (𝟙 _))) (q : ℕ) (y : K.X q) :
    ((homotopyEquivOfIsoTrans a1 b1 h1 T a2 b2 h2).inv.f q).hom y = (b1.f q).hom ((T.hom.f q).hom ((b2.f q).hom y)) := rfl

set_option maxHeartbeats 800000 in
theorem naturalModelEquivalence_of_invNebentypus_mul {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hyp226 : D.Neat)
    (hle : ∀ a : f.range, ‖(a : Ql B.p)‖ ≤ 1) (hunit : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (hneb : ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      invNebentypusAtWeightPoint f (u * v) = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v) :
    NaturalModelEquivalence W0 n f := by
  have hSh := ArtinGalois.Fam.naturalShapiro_holds
  have hH := ArtinGalois.Fam.fMNatHN_holds
  have hFP := ArtinGalois.Fam.levelStabiliserTypeFPInfinity_holds
  unfold NaturalModelEquivalence
  intro πU _
  obtain ⟨hloc, c1, hc1⟩ := ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalTwistLevels.main W0 f hyp226 hle hunit hneb
  refine ⟨c1, fun cc hcc => ?_⟩
  obtain ⟨hc, hTF, hrest⟩ := hc1 cc hcc
  let _ := algG f
  obtain ⟨r, g, d, hcov, hdis, ρA, eA, heA, hR⟩ := hrest
  have hF := fun i : Fin r => hFP B D n cc (g i) hc hTF
  choose Fr nn hcd using hF
  have := hloc
  obtain ⟨rkZ, dZ, hdd, hb, a1, b1, hh1, na1, nb1⟩ :=
    hH r (fun i => arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) Fr nn hcd f.range d ρA
  obtain ⟨a2, b2, hh2, n2⟩ := hSh B D (LevelSubgroup D n cc) r g hcov hdis
  let EA := homotopyEquivOfIsoTrans (a1 _ (RingHom.id f.range)) (b1 _ (RingHom.id f.range)) (hh1 _ _)
    (piIso fun i => cochIso _ _ eA (heA i)) (a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f)))
    (b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))) (hh2 _ _ _)
  refine ⟨rkZ, dZ, hdd, hb, EA.hom, EA.inv, ⟨EA.homotopyHomInvId⟩, ⟨EA.homotopyInvHomId⟩, ?_⟩
  intro R _ _ φR hφ ε hε
  obtain ⟨hsm, heq, e, he, hen⟩ := hR R φR hφ ε hε
  let ER := homotopyEquivOfIsoTrans (a1 R φR) (b1 R φR) (hh1 _ _)
    (piIso fun i => cochIso _ _ e (he i)) (a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)) (hh2 _ _ _)
  refine ⟨ER.hom, ER.inv, ⟨ER.homotopyHomInvId⟩, ⟨ER.homotopyInvHomId⟩, ?_⟩
  have hN2 := n2 f.range R _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))
    (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) φR (AddMonoidHom.mk' (coeffChangeModule W0 f φR hφ) (fun x y => by unfold coeffChangeModule; exact map_add _ x y)) hsm heq
  have hinv : ∀ y : Fin d → f.range, e.symm (fun k => φR (y k)) = coeffChangeModule W0 f φR hφ (eA.symm y) := by
    intro y
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hen, LinearEquiv.apply_symm_apply]
  intro ΨA ΨR hΨ q v
  change (ER.inv.f q).hom ((ΨR.f q).hom ((ER.hom.f q).hom (fun k => φR (v k)))) =
    fun k => φR ((EA.inv.f q).hom ((ΨA.f q).hom ((EA.hom.f q).hom v)) k)
  have e1 : (ER.hom.f q).hom (fun k => φR (v k)) = ((a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).f q).hom
      (((piIso fun i => cochIso _ _ e (he i)).inv.f q).hom (((a1 R φR).f q).hom (fun k => φR (v k)))) := rfl
  have e2 : (EA.hom.f q).hom v = ((a2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))).f q).hom
      (((piIso fun i => cochIso _ _ eA (heA i)).inv.f q).hom (((a1 _ (RingHom.id f.range)).f q).hom v)) := rfl
  have e3 : ∀ y, (ER.inv.f q).hom y = ((b1 R φR).f q).hom (((piIso fun i => cochIso _ _ e (he i)).hom.f q).hom
      (((b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).f q).hom y)) := fun _ => rfl
  have e4 : ∀ y, (EA.inv.f q).hom y = ((b1 _ (RingHom.id f.range)).f q).hom
      (((piIso fun i => cochIso _ _ eA (heA i)).hom.f q).hom
      (((b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) f.range n cc (nebentypusUnitOverRange f))).f q).hom y)) := fun _ => rfl
  rw [e1, e2, e3, e4]
  have hw := hN2.1 q
    (((piIso fun i => cochIso _ _ eA (heA i)).inv.f q).hom (((a1 _ (RingHom.id f.range)).f q).hom v))
    (((piIso fun i => cochIso _ _ e (he i)).inv.f q).hom (((a1 R φR).f q).hom (fun k => φR (v k))))
    (fun i σ => by
      show e.symm (((a1 R φR).f q).hom (fun k => φR (v k)) i σ) =
        coeffChangeModule W0 f φR hφ (eA.symm (((a1 _ (RingHom.id f.range)).f q).hom v i σ))
      rw [na1]
      exact hinv _)
  have hz := hΨ q _ _ (fun σ z => hw σ z)
  have hb2 := hN2.2 q _ _ (fun σ z => hz σ z)
  refine Eq.trans ?_ (nb1 R φR q _)
  congr 1
  funext i σ
  show e (((b2 _ _ (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)).f q).hom _ i σ) = _
  rw [hb2 i σ]
  exact hen _

end ArtinGaloisProofs.FiniteModelCoefficientChange.NaturalHomotopyEquivalence
