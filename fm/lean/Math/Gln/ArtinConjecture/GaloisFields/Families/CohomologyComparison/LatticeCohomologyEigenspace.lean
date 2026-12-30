import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.TranslationAveraging
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticeCohomologyEigenspace
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}

theorem latticeBaseChangeMap_tmul (a : Ql B.p) (v : DescendedBasicLattice c W0) :
    latticeBaseChangeMap W0 (a ⊗ₜ[c.O] v) = a • (v : AmbientWeightTensorSpace (WFb W0)) := by
  simp [latticeBaseChangeMap]

theorem latticeBaseChangeMap_action (h : TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1))
    (u : LevelSubgroup D n cc) (y : LatticeScalarExtension W0) :
    latticeBaseChangeMap W0 (twistedLevelRepAtPoint₂ W0 f cc u y) = (invNebentypusAtPoint f u.1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (latticeBaseChangeMap W0 y) := by
  have e : twistedLevelRepAtPoint₂ W0 f cc u = twAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1) u := by
    unfold twistedLevelRepAtPoint₂ twRep
    rw [dif_pos h.2]
    rfl
  rw [e, twAct, dif_pos (h.1 u), LinearMap.smul_apply, map_smul]
  congr 1
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [latticeBaseChangeMap_tmul]; rfl
  | add x y hx hy => simp [map_add, hx, hy]

theorem mem_range_latticeBaseChangeMap (z : AmbientWeightTensorSpace (WFb W0)) : (∃ y, latticeBaseChangeMap (c := c) W0 y = z) ↔ z ∈ WeylModuleTensorSpan (WFb W0) := by
  rw [← ((ArtinGalois.Fam.descendedLatticeFreeSpanningAllBases_holds B) D c W0).2.2]
  constructor
  · rintro ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [latticeBaseChangeMap_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span v.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · intro hz
    have hle : Submodule.span (Ql B.p) (DescendedBasicLattice c W0 : Set (AmbientWeightTensorSpace (WFb W0))) ≤ LinearMap.range (latticeBaseChangeMap (c := c) W0) :=
      Submodule.span_le.2 fun x hx => ⟨(1 : Ql B.p) ⊗ₜ[c.O] (⟨x, hx⟩ : DescendedBasicLattice c W0), by rw [latticeBaseChangeMap_tmul, one_smul]⟩
    exact hle hz

theorem pPart_mul (a b : FiniteAdelicGL₁₁ D) : pPart D (a * b) = pPart D a * pPart D b := by funext w; simp [pPart]

theorem pPart_one : pPart D (1 : FiniteAdelicGL₁₁ D) = 1 := by funext w; simp [pPart]

theorem weightRep_pPart_mul_apply (a b : FiniteAdelicGL₁₁ D) (x : AmbientWeightTensorSpace (WFb W0)) :
    WeylModulePadicRepresentation (WFb W0) (pPart D (a * b)) x = WeylModulePadicRepresentation (WFb W0) (pPart D a) (WeylModulePadicRepresentation (WFb W0) (pPart D b) x) := by
  rw [pPart_mul, map_mul]
  rfl

theorem weightRep_pPart_inv_cancel (a : FiniteAdelicGL₁₁ D) (x : AmbientWeightTensorSpace (WFb W0)) :
    WeylModulePadicRepresentation (WFb W0) (pPart D a) (WeylModulePadicRepresentation (WFb W0) (pPart D a⁻¹) x) = x := by
  rw [← weightRep_pPart_mul_apply, mul_inv_cancel, pPart_one, map_one]
  rfl

theorem latticeBaseChangeMap_injective (h : TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1))
    (hinj : ∀ x : Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc), (∀ g, latticeBaseChangeMap W0 (x.1 g) = 0) → x = 0) :
    Function.Injective (latticeBaseChangeMap (c := c) W0) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  let F : FiniteAdelicGL₁₁ D → LatticeScalarExtension W0 := fun g => if hg : g ∈ LevelSubgroup D n cc then twistedLevelRepAtPoint₂ W0 f cc ⟨g, hg⟩⁻¹ m else 0
  have hF : F ∈ Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) := by
    intro u g
    show F (g * u) = twistedLevelRepAtPoint₂ W0 f cc u⁻¹ (F g)
    by_cases hg : g ∈ LevelSubgroup D n cc
    · have hgu : g * (u : FiniteAdelicGL₁₁ D) ∈ LevelSubgroup D n cc := mul_mem hg u.2
      simp only [F, dif_pos hg, dif_pos hgu]
      rw [show (⟨g * (u : FiniteAdelicGL₁₁ D), hgu⟩ : LevelSubgroup D n cc)⁻¹ = u⁻¹ * (⟨g, hg⟩ : LevelSubgroup D n cc)⁻¹ from
        Subtype.ext (mul_inv_rev _ _), map_mul]
      rfl
    · have hgu : g * (u : FiniteAdelicGL₁₁ D) ∉ LevelSubgroup D n cc := fun h' => hg ((mul_mem_cancel_right u.2).1 h')
      simp only [F, dif_neg hg, dif_neg hgu, map_zero]
  have h0 := hinj ⟨F, hF⟩ fun g => by
    show latticeBaseChangeMap W0 (F g) = 0
    by_cases hg : g ∈ LevelSubgroup D n cc
    · simp only [F, dif_pos hg]
      rw [latticeBaseChangeMap_action h, hm, map_zero, smul_zero]
    · simp only [F, dif_neg hg, map_zero]
  have h1 := congrFun (congrArg Subtype.val h0) (1 : FiniteAdelicGL₁₁ D)
  simp only [F, dif_pos (one_mem (LevelSubgroup D n cc))] at h1
  rw [show (⟨1, one_mem _⟩ : LevelSubgroup D n cc)⁻¹ = 1 from Subtype.ext inv_one, map_one] at h1
  exact h1

theorem range_invNebentypusAtPoint {χ : Arith D} (hfin : IsOfFinOrder χ.μ) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))) :
    (Set.range (invNebentypusAtPoint (D := D) f)).Finite := by
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hfinR : {z : (Ql B.p)ˣ | z ^ m = 1}.Finite := by
    have : NeZero m := ⟨by omega⟩
    have h : Finite (rootsOfUnity m (Ql B.p)) := inferInstance
    exact Set.finite_coe_iff.1 h
  haveI : Finite (DiamondGroupModPow D n) := by unfold DiamondGroupModPow; infer_instance
  refine ((hfinR.prod (Set.finite_range (ArtinGaloisProofs.NebentypusLocalLevels.auxiliaryNebentypusAtPoint f))).image fun p => p.1 * p.2).subset ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨(χ.μ (normDetCharacter D u)⁻¹, ArtinGaloisProofs.NebentypusLocalLevels.auxiliaryNebentypusAtPoint f (logLowerBlockDet D n u)⁻¹), ⟨?_, ⟨_, rfl⟩⟩, (ArtinGaloisProofs.ProductLevelExistence.invNebentypusAtPoint_eq hE u).symm⟩
  show χ.μ (normDetCharacter D u)⁻¹ ^ m = 1
  rw [← MonoidHom.pow_apply, hpow]
  rfl

theorem fin_quot {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hP : IsProd D U' Uw) (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hR : (Set.range (invNebentypusAtPoint (D := D) f)).Finite)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v) :
    Finite (LevelSubgroup D n cc ⧸ U'.subgroupOf (LevelSubgroup D n cc)) := by
  have hset := (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1
  let bad : Set (RamanujanSelberg.Pl D.K) := {w | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w} ∪ {w | ¬ Uw w = RamanujanSelberg.KO w D.N}
  have hbad : bad.Finite := (ArtinGaloisProofs.LevelSubgroupCompactOpen.bad_finite n).union (Filter.eventually_cofinite.1 hP.2)
  have hloc : ∀ x ∈ LevelSubgroup D n cc, ∀ w, ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w x) ∈ LevelSubgroup D n cc := by
    intro x hx w
    rw [← SetLike.mem_coe, hset] at hx ⊢
    intro u
    by_cases hu : u = w
    · subst hu
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]
      exact hx u
    · have h1 := (ArtinGaloisProofs.LevelSubgroupCompactOpen.Mon D n cc).one_mem u
      rw [map_one] at h1
      rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hu]
      exact h1
  have := hR.to_subtype
  have := hbad.to_subtype
  let T : LevelSubgroup D n cc ⧸ U'.subgroupOf (LevelSubgroup D n cc) → (bad → Set.range (invNebentypusAtPoint (D := D) f)) :=
    fun q w => ⟨_, ArtinGaloisProofs.DoubleCosetLeftReps.loc w.1 D.N (atW D w.1 (Quotient.out q : LevelSubgroup D n cc).1), rfl⟩
  refine Finite.of_injective T fun p q hpq => ?_
  rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' q, QuotientGroup.eq]
  set a : LevelSubgroup D n cc := Quotient.out p
  set b : LevelSubgroup D n cc := Quotient.out q
  rw [Subgroup.mem_subgroupOf]
  refine (hP.1 _).2 fun w => ⟨atW D w ((a⁻¹ * b : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D), ?_, rfl⟩
  have hx : (((a⁻¹ * b : LevelSubgroup D n cc) : FiniteAdelicGL₁₁ D)) ∈ LevelSubgroupConditions D n cc := hset ▸ (a⁻¹ * b).2
  by_cases hw : w ∈ bad
  · rw [← SetLike.mem_coe, hUw]
    refine ⟨hx w, fun x h => ?_⟩
    rw [(ArtinGaloisProofs.NebentypusLocalLevels.isLocAt_iff w _ x).1 h, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, map_mul, map_inv,
      hm _ (inv_mem (hloc _ a.2 w)) _ (hloc _ b.2 w)]
    have e : invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w a.1)) = invNebentypusAtPoint f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w b.1)) :=
      congrArg Subtype.val (congrFun hpq ⟨w, hw⟩)
    rw [← e, ← hm _ (inv_mem (hloc _ a.2 w)) _ (hloc _ a.2 w), inv_mul_cancel, ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm]
  · simp only [bad, Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hw
    rw [hw.2, ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]
    exact (hx w).2.2.2 hw.1

end ArtinGaloisProofs.LatticeCohomologyEigenspace

theorem ArtinGalois.Fam.cohomologyEigenspaceAtPoint_holds : ArtinGalois.Fam.CohomologyEigenspaceAtPoint := by
  unfold ArtinGalois.Fam.CohomologyEigenspaceAtPoint
  intro B D c W0 n χ f hyp cc U' Uw hlev Mp _ _ σp k _ Φ hPhi hinj i
  obtain ⟨_, _, hfin, _, _, hE⟩ := hyp
  obtain ⟨hP, hUw, hle, hn, htw⟩ := hlev
  let ε : ArtinGalois.Fam.FiniteAdelicGL₁₁ D → DworkFamily.St.Ql B.p := fun u => (((ArtinGalois.Fam.invNebentypusAtPoint f u)⁻¹ : (DworkFamily.St.Ql B.p)ˣ) : DworkFamily.St.Ql B.p)
  have hjinj := ArtinGaloisProofs.LatticeCohomologyEigenspace.latticeBaseChangeMap_injective htw fun x hx => hinj (by
    rw [map_zero]
    refine Subtype.ext (funext fun g => k.injective (Subtype.ext ?_))
    rw [hPhi x g, hx g, map_zero]
    show (0 : ArtinGalois.Fam.AmbientWeightTensorSpace (ArtinGalois.Fam.WFb W0)) = ((k (0 : Mp) : ArtinGalois.Fam.WeylModuleTensorSpan _) : ArtinGalois.Fam.AmbientWeightTensorSpace _)
    rw [map_zero, Submodule.coe_zero])
  refine ArtinGaloisProofs.LatticeCohomologyEigenspace.main Φ hinj hle hn ε (fun u => Units.ne_zero _) (fun F => ⟨?_, fun hF => ?_⟩) (fun hm => ?_) i
  · rintro ⟨x, rfl⟩ u hu g
    refine k.injective (Subtype.ext ?_)
    rw [map_smul, Submodule.coe_smul, hPhi x (g * u), hPhi x g, ArtinGaloisProofs.LatticeCohomologyEigenspace.weightRep_pPart_mul_apply, ← map_smul]
    congr 1
    have e : (x.1 : ArtinGalois.Fam.FiniteAdelicGL₁₁ D → _) g = ArtinGalois.Fam.twistedLevelRepAtPoint₂ W0 f cc ⟨u, hu⟩ (x.1 (g * u)) := by
      have h : x.1 (g * u) = ArtinGalois.Fam.twistedLevelRepAtPoint₂ W0 f cc (⟨u, hu⟩ : ArtinGalois.Fam.LevelSubgroup D n cc)⁻¹ (x.1 g) := x.2 ⟨u, hu⟩ g
      rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [e, ArtinGaloisProofs.LatticeCohomologyEigenspace.latticeBaseChangeMap_action htw, smul_smul]
    simp [ε]
  · have hy : ∀ g : ArtinGalois.Fam.FiniteAdelicGL₁₁ D, ∃ y, ArtinGalois.Fam.latticeBaseChangeMap (c := c) W0 y =
        ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) (ArtinGalois.Fam.pPart D g⁻¹) ((k (F.1 g) : ArtinGalois.Fam.WeylModuleTensorSpan _) : ArtinGalois.Fam.AmbientWeightTensorSpace _) := fun g =>
      (ArtinGaloisProofs.LatticeCohomologyEigenspace.mem_range_latticeBaseChangeMap _).2 (ArtinGaloisProofs.CoefficientRepMembership.coefficient_rep_mem_subspace _ _ _ (k (F.1 g)).2)
    choose y hy' using hy
    refine ⟨⟨y, fun u g => ?_⟩, Subtype.ext (funext fun g => k.injective (Subtype.ext ?_))⟩
    · show y (g * u) = ArtinGalois.Fam.twistedLevelRepAtPoint₂ W0 f cc u⁻¹ (y g)
      have e : ArtinGalois.Fam.twistedLevelRepAtPoint₂ W0 f cc u (y (g * u)) = y g := hjinj (by
        rw [ArtinGaloisProofs.LatticeCohomologyEigenspace.latticeBaseChangeMap_action htw, hy', hy', hF u.1 u.2 g, map_smul, Submodule.coe_smul, map_smul, map_smul,
          smul_smul, mul_inv_rev, ArtinGaloisProofs.LatticeCohomologyEigenspace.weightRep_pPart_mul_apply, ArtinGaloisProofs.LatticeCohomologyEigenspace.weightRep_pPart_inv_cancel]
        simp [ε])
      rw [← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    · rw [hPhi _ g]
      show ArtinGalois.Fam.WeylModulePadicRepresentation _ _ (ArtinGalois.Fam.latticeBaseChangeMap W0 (y g)) = _
      rw [hy', ArtinGaloisProofs.LatticeCohomologyEigenspace.weightRep_pPart_inv_cancel]
  · refine ArtinGaloisProofs.LatticeCohomologyEigenspace.fin_quot hP hUw (ArtinGaloisProofs.LatticeCohomologyEigenspace.range_invNebentypusAtPoint hfin hE) fun u hu v hv => ?_
    apply inv_injective
    apply Units.ext
    rw [mul_inv, Units.val_mul]
    exact hm u hu v hv
