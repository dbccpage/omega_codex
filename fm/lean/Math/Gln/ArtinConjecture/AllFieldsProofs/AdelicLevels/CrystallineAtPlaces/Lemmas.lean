import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalComponentUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.SatakeReciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalCrystallineSign
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount ArtinAllFieldsProofs.EligibleFormCount.Count
open scoped Pointwise Classical

theorem automorphyLiftingData_holds : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence :=
  ⟨ArtinSoluble.X.d8.X2_holds.1, ArtinGalois.TopN3.nLocEx2_holds ArtinSoluble.X.d8.X2_holds ArtinSoluble.X.d8.Lent2_holds,
    ArtinGalois.TopN2.localComponentsUniqueOf_holds ArtinSoluble.X.d8.X2_holds, ArtinGalois.TopN3.nSatRec2_holds ArtinSoluble.X.d8.X2_holds ArtinSoluble.X.d8.Lent2_holds,
    ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds⟩

theorem belAtt : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility := ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfDictionary_holds automorphyLiftingData_holds

variable {p : ℕ} [Fact p.Prime]

theorem crys_frob {F : DworkFamily.St.Fld} [NumberField F] (ι : PadicAlgCl p ≃+* ℂ) (f : RamanujanSelberg.Form F) {n : ℕ} (h : f.n = n)
    (r : DworkFamily.St.Rep p n) (P : Ideal DworkFamily.St.Zb) (j : DworkFamily.St.Qb →+* DworkFamily.St.Ql p) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ)
    (hb : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r)) (hP : P.IsMaximal) (hp : (p : DworkFamily.St.Zb) ∈ P) (hj : DworkFamily.St.Ind j P)
    (hv : v.asIdeal = P.under (𝓞 F)) (ha : RamanujanSelberg.Sat v f.φ a) :
    DworkFamily.St.IsCrystallineRep (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j r) ∧
      ∃ rW, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j r) rW 0 ∧
        ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j F P, ∀ m : ℕ, PadicHodge.Deg γ 0 m → RamanujanSelberg.q v = (p : ℝ) ^ m →
          (rW γ).charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom := by
  subst h
  obtain ⟨hc, rW, hw, hd⟩ := (belAtt p F ι f r P v a hb hP hv
    ⟨f.φ, Submodule.subset_span ⟨hb.1, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, ha⟩).2 j hp hj
  refine ⟨hc, rW, hw, fun γ hγ m hm hq => hd γ hγ m hm ?_⟩
  have e : (Ideal.absNorm v.asIdeal : ℝ) = ((p ^ m : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact hq
  rw [DworkFamily.St.qN, ← hv]
  exact (Nat.cast_inj.1 e).symm

variable {C : Const p} {k : DworkFamily.St.Fld} [NumberField k]

theorem mem_inducedPlace_iff_norm_lt_one (C : Const p) (g : 𝔾 p) (x : AlgebraicIntegers₃) :
    x ∈ ((toAbsoluteGalois p g)⁻¹ • C.B.v₀).ideal ↔ ‖C.B.j (toAbsoluteGalois p g (x : Qb))‖ < 1 := by
  rw [QPlace.smul_ideal, Ideal.mem_inv_pointwise_smul_iff, C.B.mem_v₀]
  rfl

theorem sgn_eq_of_same_place (le : ∀ g ∈ LimitField.ofField p k, C.sgn g = 1) {g g₁ : 𝔾 p} {v : RamanujanSelberg.Pl k}
    (h : IsPlaceInducedBy C k g v) (h₁ : IsPlaceInducedBy C k g₁ v) : C.sgn g = C.sgn g₁ := by
  have u (a : 𝔾 p) (ha : IsPlaceInducedBy C k a v) : ArtinGalois.Z.Under k ((toAbsoluteGalois p a)⁻¹ • C.B.v₀) v :=
    Ideal.ext fun x => (ha x).trans (mem_inducedPlace_iff_norm_lt_one C a (algebraMap (𝓞 k) AlgebraicIntegers₃ x)).symm
  obtain ⟨σ, hσ, e⟩ := ArtinSoluble.L.Op.CentralCharacterReciprocity.exists_smul (u g₁ h₁) (u g h)
  have hD : toAbsoluteGalois p g * σ * (toAbsoluteGalois p g₁)⁻¹ ∈ C.B.v₀.D := by
    rw [QPlace.mem_D, mul_smul, mul_smul, e, smul_inv_smul]
  rw [C.B.v₀_eq, Z.Base.mem_D_inducedPlace] at hD
  obtain ⟨s, hs⟩ := hD
  have hd : toAbsoluteGalois p (C.B.dec₀ s) = C.B.toZ.loc 1 s := by rw [C.B.dec₀_eq, C.B.toZ.dec_apply, toAbsGaloisRat_ofAbsGaloisRat]
  have hm : (C.B.dec₀ s * g₁)⁻¹ * g ∈ LimitField.ofField p k := by
    show toAbsoluteGalois p ((C.B.dec₀ s * g₁)⁻¹ * g) ∈ k.fixingSubgroup
    rw [map_mul, map_inv, map_mul, hd, hs, inv_mul_cancel_right, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem hσ
  have h1 : C.sgn (C.B.dec₀ s) = 1 := C.B.dec_one (s := s) ▸ C.sgn_dec 1 s
  have := le _ hm
  rwa [map_mul, map_inv, map_mul, h1, one_mul, inv_mul_eq_one, eq_comm] at this

theorem coe_conj [IsCMField k] (a : k) : ((IsCMField.complexConj k a : k) : Qb) = Qb.conj a :=
  Qb.toC.injective ((IsCMField.complexEmbedding_complexConj k (Qb.toC.comp (algebraMap k Qb)) a).trans (Qb.toComplex_conj _).symm)

theorem isPlaceOf_mul_complexConjugation [IsCMField k] {g : 𝔾 p} {v' v : RamanujanSelberg.Pl k} (c : UnitaryTraceFormula.IsConjugatePlace v' v) (h : IsPlaceInducedBy C k g v) :
    IsPlaceInducedBy C k (g * complexConjugation p) v' := fun x => by
  refine ((c x (RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv x) rfl).trans (h _)).trans ?_
  rw [map_mul, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]
  show ‖C.B.j (toAbsoluteGalois p g ((IsCMField.complexConj k (x : k) : k) : Qb))‖ < 1 ↔ _
  rw [coe_conj]
  rfl

theorem notMem_S [IsCMField k] (le : ∀ g ∈ LimitField.ofField p k, C.sgn g = 1) (real : C.sgn (complexConjugation p) = 1)
    {Tw : ArtinGalois.FieldTowers.Tower2 k} {g₁ g : 𝔾 p} (sf : Tw.Sf = ∅)
    (sd : ∀ v, v ∈ Tw.Sd ↔ IsPlaceInducedBy C k g₁ v ∨ ∃ v', IsPlaceInducedBy C k g₁ v' ∧ UnitaryTraceFormula.IsConjugatePlace v' v)
    (h₁ : C.sgn g₁ = 1) {v : RamanujanSelberg.Pl k} (hg : C.sgn g ≠ 1) (h : IsPlaceInducedBy C k g v) : v ∉ Tw.S := by
  rw [ArtinGalois.FieldTowers.Tower.S, sf, Finset.union_empty, sd]
  rintro (a | ⟨v', a, c⟩)
  · exact hg ((sgn_eq_of_same_place le h a).trans h₁)
  · have := (sgn_eq_of_same_place le (isPlaceOf_mul_complexConjugation c h) a).trans h₁
    rw [map_mul, real, mul_one] at this
    exact hg this

end ArtinAllFieldsProofs.LocalCrystallineSign
