import Gln.ArtinConjecture.GaloisFields.Families.Patching.PointCharacters
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.LevelEvaluation
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PatchedPointEigenvalue

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {n : ℕ}

theorem OW_le_Obr (c : Coef J) : WittExtendedSubring (CoefficientSubring c) ≤ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof J c.Ep) := by
  apply sup_le
  · rintro x ⟨y, hy, rfl⟩
    exact Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl ⟨y, hy, rfl⟩))
  · refine Subring.topologicalClosure_minimal _ ?_ (Subring.isClosed_topologicalClosure _)
    refine (Subring.closure_le.2 ?_).trans (Subring.le_topologicalClosure _)
    rintro z ⟨m, hm, hz⟩
    exact Subring.subset_closure (Or.inr ⟨m, ((Nat.Prime.coprime_iff_not_dvd J.fp.out).2 hm).symm, hz⟩)

theorem weightAlgebraInclusion_algebraMap (a : c.O) : ArtinGalois.Fam.inW D c (algebraMap c.O (ArtinGalois.Fam.WeightIwasawaAlgebra D c) a) = algebraMap c.O (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) a := by
  simp [ArtinGalois.Fam.inW, ArtinGalois.Fam.iwasawaAlgebraMap]

def brS (D : Datum J) (c : Coef J) (n : ℕ) : LevelWeightDiamondAlgebra D c n →+* ArtinGalois.Fam.Sbr D c n := ArtinGaloisProofs.F8_blocks.brH c n

theorem brS_apply (s : LevelWeightDiamondAlgebra D c n) : brS D c n s = ArtinGalois.Fam.toBreveLevelRing D c n s := (ArtinGaloisProofs.F8_blocks.toCompletedUnramified_eq_hom c n s).symm

theorem algebraMap_eq_monoidAlgebra_single_one (z : ArtinGalois.Fam.WeightIwasawaAlgebra D c) : algebraMap (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) z = (MonoidAlgebra.single 1 z : MonoidAlgebra (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (ArtinGalois.Fam.DiamondGroupModPow D n)) := rfl

theorem levelMap_algebraMap_eq_iwasawaMapToLevel (z : ArtinGalois.Fam.WeightIwasawaAlgebra D c) : brS D c n (algebraMap (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) z) =
    ArtinGaloisProofs.F8_blocks.iwasawaMapToLevel c D n (ArtinGalois.Fam.inW D c z) := by
  rw [algebraMap_eq_monoidAlgebra_single_one]
  exact (ArtinGaloisProofs.F8_blocks.liftNCRingHom_single₂ ((ArtinGaloisProofs.F8_blocks.iwasawaMapToLevel c D n).comp (ArtinGalois.Fam.inW D c)) (ArtinGaloisProofs.F8_blocks.ofD c n)
    (fun _ _ => Commute.all _ _) 1 z).trans (by rw [map_one, mul_one]; rfl)

theorem toBr_algebraMap (a : c.O) : ArtinGalois.Fam.toBreveLevelRing D c n (algebraMap c.O (LevelWeightDiamondAlgebra D c n) a) =
    algebraMap c.Br (ArtinGalois.Fam.Sbr D c n) (ArtinGalois.Fam.integersToCompletedUnramified c a) := by
  rw [← brS_apply]
  have h : algebraMap c.O (LevelWeightDiamondAlgebra D c n) a = algebraMap (ArtinGalois.Fam.WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (ArtinGalois.Fam.WeightIwasawaAlgebra D c) a) := rfl
  rw [h, levelMap_algebraMap_eq_iwasawaMapToLevel]
  exact (congrArg _ (weightAlgebraInclusion_algebraMap a)).trans (ArtinGaloisProofs.F8_blocks.iwasawaMapToLevel_algebraMap c n a)

theorem aFree_le : aFree D c n n ≤ RingHom.ker (brS D c n) := by
  unfold ArtinGalois.Fam.aFree
  rw [Ideal.span_le]
  rintro x (⟨g, rfl⟩ | ⟨d, rfl⟩)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    rw [levelMap_algebraMap_eq_iwasawaMapToLevel]
    have h1 : ArtinGalois.Fam.inW D c (ArtinSoluble.Iwasawa.of c.O (g ^ (J.p ^ n))) = ArtinSoluble.Iwasawa.of c.O ((g, 1) ^ (J.p ^ n)) := by
      have e : ((g, (1 : ArtinGalois.Fam.Dg D)) ^ (J.p ^ n)) = MonoidHom.inl _ _ (g ^ (J.p ^ n)) := by ext <;> simp
      rw [e]
      simp only [ArtinGalois.Fam.inW, ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.comp_apply, ArtinSoluble.Iwasawa.mapCoeff_of, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, ArtinSoluble.Iwasawa.push_of]
      rfl
    have h2 : (QuotientGroup.mk ((g, (1 : ArtinGalois.Fam.Dg D)) ^ (J.p ^ n)) : ArtinGalois.Fam.WeightDiamondModPow D n) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨(g, 1), rfl⟩
    rw [h1, ArtinGaloisProofs.F8_blocks.iwasawaMapToLevel_of]
    exact (congrArg (ArtinSoluble.Iwasawa.of c.Br) h2).trans (map_one _)
  · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero, ArtinGalois.FamilyLevelPatching.dn_pow]
    exact map_one _

def psi {R : Type} [CommRing R] (e : LevelWeightDiamondAlgebra D c n →+* R) (hs : Function.Surjective e)
    (hk : RingHom.ker e = aFree D c n n) : R →+* ArtinGalois.Fam.Sbr D c n :=
  (Ideal.Quotient.lift (RingHom.ker e) (brS D c n) (fun a ha => by rw [hk] at ha; exact RingHom.mem_ker.1 (aFree_le ha))).comp
    (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom

theorem psi_e {R : Type} [CommRing R] (e : LevelWeightDiamondAlgebra D c n →+* R) (hs : Function.Surjective e)
    (hk : RingHom.ker e = aFree D c n n) (s : LevelWeightDiamondAlgebra D c n) : psi e hs hk (e s) = ArtinGalois.Fam.toBreveLevelRing D c n s := by
  have h : (RingHom.quotientKerEquivOfSurjective hs).symm (e s) = Ideal.Quotient.mk _ s := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [psi, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h]
  rw [Ideal.Quotient.lift_mk, brS_apply]

abbrev jA (D : Datum J) (c : Coef J) (n : ℕ) : ArtinGalois.Fam.Sbr D c n →+* ArtinSoluble.Iwasawa ℂ_[J.p] (ArtinGalois.Fam.WeightDiamondModPow D n) :=
  ArtinSoluble.Iwasawa.mapCoeff (ArtinGalois.Fam.WeightDiamondModPow D n) (ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof J c.Ep)).subtype

theorem coefficientMap_injective₃ : Function.Injective (jA D c n) := by
  intro x y h
  apply ArtinSoluble.Iwasawa.ext
  intro U
  have := congrArg (ArtinSoluble.Iwasawa.proj U) h
  simp only [jA, ArtinSoluble.Iwasawa.proj_mapCoeff] at this
  apply MonoidAlgebra.ext
  ext m
  have h2 := congrArg (fun z => (MonoidAlgebra.coeff z) m) this
  simp only [MonoidAlgebra.coeff_mapRingHom] at h2
  exact h2

theorem jA_algebraMap (b : c.Br) : jA D c n (algebraMap c.Br _ b) = algebraMap ℂ_[J.p] _ (b : ℂ_[J.p]) := by
  simp [jA]

section lev
variable {B : Base J.p} {W0 : BasicWeightData D} {C : Cx D c (RamifiedHeckeFunction D c W0)} {Λ : WeightsAndLatticeBasis B c W0} {star : Bool}
  {Mx S T : Set QPlace} {le : D.K.fixingSubgroup ≤ B.E} {odd : Odd D.N}
  {m : B.IsModulus star D.K.fixingSubgroup S T} {o : IsO (CoefficientSubring c)}
  (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o))

def ChainMapCoordinateMatrix (ψ : Lv.R →+* ArtinGalois.Fam.Sbr D c n) (ee : Lv.GradedEndomorphismCoordinates ℂ_[J.p]) (hee : ∀ i a a' β, ee i a a' β ∈ WittExtendedSubring (CoefficientSubring c)) (i : ℕ) :
    Matrix (Fin (C.loci.rk n i)) (Fin (C.loci.rk n i)) (ArtinGalois.Fam.Sbr D c n) :=
  Matrix.of fun a a' => ∑ β, algebraMap c.Br (ArtinGalois.Fam.Sbr D c n) ⟨ee i a a' β, OW_le_Obr c (hee i a a' β)⟩ * ψ (Lv.b β)

theorem Umat_map_eq_push (ψ : Lv.R →+* ArtinGalois.Fam.Sbr D c n) (ee : Lv.GradedEndomorphismCoordinates ℂ_[J.p]) (hee : ∀ i a a' β, ee i a a' β ∈ WittExtendedSubring (CoefficientSubring c))
    {A : Type} [CommRing A] [Algebra ℂ_[J.p] A] (g : ArtinGalois.Fam.Sbr D c n →+* A)
    (hg : ∀ b : c.Br, g (algebraMap c.Br _ b) = algebraMap ℂ_[J.p] A (b : ℂ_[J.p])) (i : ℕ) :
    (ChainMapCoordinateMatrix Lv ψ ee hee i).map g = Lv.push ee (g.comp ψ) i := by
  ext a a'
  simp only [ChainMapCoordinateMatrix, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hg, Lev.push, RingHom.comp_apply,
    Algebra.smul_def]
  rfl

theorem pt_of (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e) {A : Type} [CommRing A] [Algebra ℂ_[J.p] A]
    (g : ArtinGalois.Fam.Sbr D c n →+* A) (hg : ∀ b : c.Br, g (algebraMap c.Br _ b) = algebraMap ℂ_[J.p] A (b : ℂ_[J.p])) :
    Lv.IsCoefficientAlgebraMap (RingHom.id ℂ_[J.p]) (g.comp (psi e hLe.1 hLe.2.1)) := by
  intro ob
  obtain ⟨a, ha, hao⟩ := Subring.mem_map.1 ob.2
  have h1 := hLe.2.2.1 ⟨a, ha⟩ ob hao.symm
  rw [RingHom.comp_apply, ← h1, psi_e, toBr_algebraMap, hg]
  congr 1

theorem dBr_map (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e) {A : Type} [CommRing A]
    (g : ArtinGalois.Fam.Sbr D c n →+* A) (i : ℕ) :
    (ArtinGalois.Fam.extendedDifferential C.loci n i).map g = (Lv.C.d i).map (g.comp (psi e hLe.1 hLe.2.1)) := by
  rw [hLe.2.2.2.1 i]
  ext a b
  show g (ArtinGalois.Fam.toBreveLevelRing D c n (C.d n i a b)) = (g.comp (psi e hLe.1 hLe.2.1)) (e (C.d n i a b))
  rw [RingHom.comp_apply, psi_e]

theorem dBr_mul_Umat_eq_Umat_succ_mul_dBr (e : LevelWeightDiamondAlgebra D c n →+* Lv.R) (hLe : ArtinGalois.FamilyLevelPatching.LevelConclusions C Lv e) (ee : Lv.GradedEndomorphismCoordinates ℂ_[J.p])
    (hee : ∀ i a a' β, ee i a a' β ∈ WittExtendedSubring (CoefficientSubring c)) (hch : Lv.Chain (RingHom.id _) ee) (i : ℕ) :
    ArtinGalois.Fam.extendedDifferential C.loci n i * ChainMapCoordinateMatrix Lv (psi e hLe.1 hLe.2.1) ee hee i =
      ChainMapCoordinateMatrix Lv (psi e hLe.1 hLe.2.1) ee hee (i + 1) * ArtinGalois.Fam.extendedDifferential C.loci n i := by
  apply Matrix.map_injective (coefficientMap_injective₃ (D := D) (c := c) (n := n))
  have h := hch _ ((jA D c n).comp (psi e hLe.1 hLe.2.1)) (pt_of Lv e hLe (jA D c n) jA_algebraMap) i
  simp only [Matrix.map_mul, dBr_map Lv e hLe, Umat_map_eq_push Lv _ ee hee (jA D c n) jA_algebraMap]
  exact h
end lev

end ArtinGaloisProofs.PatchedPointEigenvalue
