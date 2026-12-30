import Gln.ArtinConjecture.GaloisFields.Families.CuspidalPoints.ProductLevelIsLevel
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.IntegralHeckeFunctions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorFactorIrreducibility
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open ArtinGalois ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.LocalLevelHeckeOperator

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem mem_prod {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    (hP : IsProd D U' Uw) (g : FiniteAdelicGL₁₁ D) : g ∈ U' ↔ ∀ w, atW D w g ∈ Uw w := by
  rw [hP.1 g]
  refine forall_congr' fun w => ⟨fun ⟨h, hh, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  rwa [show atW D w g = h from Units.ext e.symm]

variable {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}

theorem localLevel_le (hP : IsProd D U' Uw) (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hS : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ g, g ∈ Ucg (D := D) w → g ∈ UpLoc f cc w) {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LocalLevelProductSet D) :
    u ∈ U' := by
  refine (mem_prod hP u).2 fun w => ?_
  by_cases h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w
  · rw [← SetLike.mem_coe, hUw]
    exact hS w h _ ((hu w).1 h)
  · rw [(hu w).2 h]
    exact one_mem _

theorem hop (hP : IsProd D U' Uw) (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hS : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ g, g ∈ Ucg (D := D) w → g ∈ UpLoc f cc w)
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (t : FiniteAdelicGL₁₁ D) (ht : ∀ w', w' ≠ w → atW D w' t = 1)
    {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M)
    (hh : RamifiedHeckeFunction D c W0) (a : c.O) (ha : a ≠ 0)
    (hhh : ∀ g, hh.h g = if ∃ u ∈ TameLocalLevelSubgroup D, ∃ u' ∈ TameLocalLevelSubgroup D, g = u * t * u' then a else 0)
    (φ ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (hφ : IsDoubleCosetHeckeOperator₃ D U' σ t φ)
    (hψ : ∀ F, ψ.hom F = B.iC (a : Ql B.p) • φ.hom F) :
    IsHeckeElementOperator D U' σ (fun x : c.O => B.iC (x : Ql B.p)) hh ψ := by
  intro Rs hR hU F g
  have sup : ∀ x, hh.h x ≠ 0 ↔ ∃ u ∈ TameLocalLevelSubgroup D, ∃ u' ∈ TameLocalLevelSubgroup D, x = u * t * u' := by
    intro x; rw [hhh]; split <;> simp_all
  have hle : ∀ u ∈ LocalLevelProductSet D, u ∈ U' := fun u hu => localLevel_le hP hUw hS hu
  have himg : MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U') = (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U')) '' ↑Rs := by
    ext q
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      have hvw : atW D w v ∈ Ucg (D := D) w := by
        have h1 := (mem_prod hP v).1 hv w
        rw [← SetLike.mem_coe, hUw] at h1
        exact h1.1.1 hw
      have hu : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w v) ∈ LocalLevelProductSet D := fun w' => by
        constructor
        · intro h'
          by_cases e : w' = w
          · subst e; rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact hvw
          · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne e]; exact one_mem_congruenceSubgroup
        · intro h'
          exact ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne (fun (e : w' = w) => h' (by rw [e]; exact hw)) _
      obtain ⟨x, ⟨hx, hxu⟩, -⟩ := hU (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w v) * t)
        ((sup _).2 ⟨_, hu, 1, one_mem _, (mul_one _).symm⟩)
      refine ⟨x, hx, ?_⟩
      refine (QuotientGroup.eq.2 (hle _ hxu)).trans (QuotientGroup.eq.2 ((mem_prod hP _).2 fun w' => ?_))
      show atW D w' ((ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w v) * t)⁻¹ * (v * t)) ∈ Uw w'
      by_cases e : w' = w
      · subst e
        simp only [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, inv_mul_cancel, one_mem]
      · simp only [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne e, ht w' e, one_mul, inv_one, mul_one]
        exact (mem_prod hP v).1 hv w'
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, u', hu', rfl⟩ := (sup x).1 (hR x hx)
      refine ⟨⟨u, hle u hu⟩, ?_⟩
      show ((u * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = _
      exact (QuotientGroup.mk_mul_of_mem (u * t) (hle u' hu')).symm
  have hinj : Set.InjOn (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U')) ↑Rs := by
    intro x hx y hy e
    have hm := (mem_prod hP _).1 (QuotientGroup.eq.1 e)
    have hxy : x⁻¹ * y ∈ LocalLevelProductSet D := fun w' => by
      refine ⟨fun h' => ?_, fun h' => ?_⟩
      · have h1 := hm w'
        rw [← SetLike.mem_coe, hUw] at h1
        exact h1.1.1 h'
      · rw [map_mul, map_inv, hh.supp x (hR x hx) w' h', hh.supp y (hR y hy) w' h', inv_one, one_mul]
    obtain ⟨z, -, hz⟩ := hU y (hR y hy)
    exact (hz x ⟨hx, hxy⟩).trans (hz y ⟨hy, by rw [inv_mul_cancel]; exact (TameLocalLevelSubgroup D).one_mem⟩).symm
  rw [hψ]
  show B.iC (a : Ql B.p) • ((φ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U') : FiniteAdelicGL₁₁ D → M) g = _
  rw [hφ F g, himg, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U' x
  have : hh.h x = a := by rw [hhh, if_pos ((sup x).1 (hR x hx))]
  rw [this]
  erw [hk]
  rw [← mul_assoc, F.2 k k.2 (g * x)]

theorem hlin {K L : CochainComplex (ModuleCat ℂ) ℕ} (g : K ⟶ L) (r : ℂ) (i : ℕ) :
    HomologicalComplex.homologyMap (r • g) i = r • HomologicalComplex.homologyMap g i := by
  have e : (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) i).map (r • g) =
      r • (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) i).map g := by
    ext <;> rfl
  unfold HomologicalComplex.homologyMap
  rw [e]
  exact ShortComplex.homologyMap_smul _ _

theorem cohomologyEnd_smul {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin D.N) D.K) M) (r : ℂ)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)) (i : ℕ) :
    CohomologyEndomorphism₂ D U' σ (r • φ) i = r • CohomologyEndomorphism₂ D U' σ φ i := by
  have key : (groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map (r • φ) =
      r • (groupCohomology.functor ℂ (GL (Fin D.N) D.K) i).map φ := by
    have h : (groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map (r • φ) =
        r • (groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map φ := by
      ext j x; rfl
    show HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map (r • φ)) i =
      r • HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map φ) i
    rw [h]
    exact hlin _ r i
  exact congrArg ModuleCat.Hom.hom key

end ArtinGaloisProofs.TensorFactorIrreducibility
