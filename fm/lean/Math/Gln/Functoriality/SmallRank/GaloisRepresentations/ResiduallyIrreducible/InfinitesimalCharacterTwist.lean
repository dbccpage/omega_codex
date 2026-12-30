import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DescentFromCMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp Hecke)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄)
open AutomorphyLifting.E (IsAttachedHalfExponent)
open AutomorphyLifting.E.HalfExponentBaseChange (tF isAttachedHalfExponent_iff)
noncomputable section
namespace TotallyRealModularity.InfinitesimalCharacterTwist₂.FiniteOrderTwistInfinitesimalChar
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F]

def unitsToComplexUnits (ι : Ql l ≃+* ℂ) : (Ol l)ˣ →* ℂˣ := Units.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))).toMonoidHom
def complexGaloisCharacter (ι : Ql l ≃+* ℂ) {θ : G → (Ol l)ˣ} (h : IsHom (Gal F) θ) : Gal F →* ℂˣ :=
  MonoidHom.mk' (fun g => unitsToComplexUnits ι (θ g)) fun a b => by
    show unitsToComplexUnits ι (θ (a * b)) = _
    rw [h a a.2 b b.2, map_mul]

theorem resRC_twist_sign (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (e : Bool) :
    AutomorphicRepresentationsGL.restrictRealParameterToComplex (SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) φ {(.inl (e, 0), 0)}) = AutomorphicRepresentationsGL.restrictRealParameterToComplex φ := by
  show ((φ.bind fun a => ({(.inl (e, 0), 0)} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind fun b =>
    (WeilDeligneTheory.locR.ten a.1 b.1).map fun c => (c, a.2 + b.2)).bind _) = _
  simp only [Multiset.singleton_bind, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
  refine Multiset.bind_assoc.trans (Multiset.bind_congr fun a _ => ?_)
  rcases a with ⟨a | a, x⟩ <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]

theorem sign_ex {χ : Gal F →* ℂˣ} {η : Hecke F} (hc : Continuous χ) (sq : ∀ c : Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj (c : G) → χ c ^ 2 = 1)
    (a : AutomorphicRepresentationsGL.IsArt χ η) (v : AutomorphicRepresentationsGL.RP F) : ∃ e : Bool, ∀ y : ℝˣ,
      (η.χ (AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
        AutomorphicRepresentationsGL.chR e.toNat (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) y := by
  obtain ⟨c, φ, hcv, -, hz⟩ := AutomorphicRepresentationsGL.conj_ex' F v
  have e0 : ∀ y : ℝˣ, AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.jR v (Matrix.GeneralLinearGroup.scalar (Fin 1) y)) = ((Pi.mulSingle v y, 1), 1) := fun y =>
    Prod.ext (Prod.ext (by
      ext x
      by_cases h : x = v
      · subst h; simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR]
      · simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR, Pi.mulSingle_eq_of_ne h]) (by funext x; simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR])) (by simp [AutomorphicRepresentationsGL.adelicDet, AutomorphicRepresentationsGL.jR])
  have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → η.χ ((Pi.mulSingle v y, 1), 1) = 1 := fun y p => by
    rw [a]
    exact ((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F hc).1 v y).1 p
  have neg : ∀ y : ℝˣ, (y : ℝ) < 0 → η.χ ((Pi.mulSingle v y, 1), 1) = χ c := fun y n => by
    rw [a]
    exact ((WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr F hc).1 v y).2 n c hcv
  have s2 : ((χ c : ℂˣ) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, sq c ⟨φ, hz⟩, Units.val_one]
  have v0 : ∀ y : ℝˣ, (y : ℝ) ≠ 0 := fun y => y.ne_zero
  have s3 : ((χ c : ℂˣ) : ℂ) * ((χ c : ℂˣ) : ℂ) = 1 := by rw [← pow_two]; exact s2
  rcases mul_self_eq_one_iff.1 s3 with h | h
  · refine ⟨false, fun y => ?_⟩
    rw [e0]
    rcases lt_or_gt_of_ne (v0 y) with n | p
    · rw [neg y n, h]
      simp [AutomorphicRepresentationsGL.chR]
    · rw [pos y p]
      simp [AutomorphicRepresentationsGL.chR]
  · refine ⟨true, fun y => ?_⟩
    rw [e0]
    rcases lt_or_gt_of_ne (v0 y) with n | p
    · rw [neg y n, h]
      simp [AutomorphicRepresentationsGL.chR, sign_neg n]
    · rw [pos y p]
      simp [AutomorphicRepresentationsGL.chR, sign_pos p]

theorem inf_sign [IsTotallyReal F] {χ : Gal F →* ℂˣ} {η : Hecke F} (hc : Continuous χ)
    (sq : ∀ c : Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj (c : G) → χ c ^ 2 = 1) (a : AutomorphicRepresentationsGL.IsArt χ η) (π : Cusp F (Fin 2)) (τ : F →+* ℂ) :
    (π.tw η).inf τ = π.inf τ := by
  rw [Cusp.inf, Cusp.inf, dif_pos (IsTotallyReal.isReal _), dif_pos (IsTotallyReal.isReal _)]
  obtain ⟨e, he⟩ := sign_ex hc sq a ⟨_, IsTotallyReal.isReal (InfinitePlace.mk τ)⟩
  rw [((LocalCoefficients.locInf F 2 π).1 _).2.2.2.1 η e 0 0 he, resRC_twist_sign]

theorem twist_back : ResiduallyIrreducible.FiniteOrderUntwisting := by
  intro l w _ B _ ι h R θ π tB rep fz sq m
  have := tB.2
  obtain ⟨hθ, N, fN, hN⟩ := fz
  have hθ' : IsHom (Gal B) fun g => (θ g)⁻¹ := fun a ha b hb => by
    show (θ (a * b))⁻¹ = (θ a)⁻¹ * (θ b)⁻¹
    rw [hθ a ha b hb, mul_inv]
  have tr : ∀ g : Gal B, (g : G) ∈ Gal N → complexGaloisCharacter ι hθ' g = 1 := fun g hg => by
    show unitsToComplexUnits ι (θ g)⁻¹ = 1
    rw [hN g ⟨g.2, hg⟩, inv_one, map_one]
  obtain ⟨η, uη, hc, ar⟩ := LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h (L := N) (complexGaloisCharacter ι hθ') tr
  have sqχ : ∀ c : Gal B, PolarisedDeformation.GreenbergWilesCohomology.Conj (c : G) → complexGaloisCharacter ι hθ' c ^ 2 = 1 := fun c hc' => by
    show unitsToComplexUnits ι (θ c)⁻¹ ^ 2 = 1
    rw [← map_pow, inv_pow, sq c hc', inv_one, map_one]
  obtain ⟨uπ, ap, at'⟩ := m
  obtain ⟨r, -, f⟩ := isAttachedHalfExponent_iff.1 at'
  have rQ := AutomorphicRepresentationsGL.isRep_genericFibre r
  have F1 := DescentFromCMFields.hasFr_twist_regularWeight fN ι tr ar rQ f
  have F2 : AutomorphicRepresentationsGL.HasFr B ι (gen R) (tF (π.tw η) w) :=
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps 2 l B ι _ _ inferInstance (AutomorphicRepresentationsGL.characterTwist_spec fN ι tr rQ).1 F1).1 _ ⟨1, fun g hg => Units.ext ?_⟩
  · refine ⟨π.tw η, BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ uη uπ, fun φ => ?_, isAttachedHalfExponent_iff.2 ⟨rep, PolarisedDeformation.ka.sph_AE _, F2⟩⟩
    rw [inf_sign hc sqχ ar]
    exact ap φ
  · have e2 : ι.symm ((complexGaloisCharacter ι hθ' ⟨g, hg⟩ : ℂˣ) : ℂ) = algebraMap (Ol l) (Ql l) (((θ g)⁻¹ : (Ol l)ˣ) : Ol l) := by
      show ι.symm (ι (algebraMap (Ol l) (Ql l) (((θ g)⁻¹ : (Ol l)ˣ) : Ol l))) = _
      simp
    rw [show (1 * AutomorphicRepresentationsGL.twF ι (gen (TensorProductLifting.tw R θ)) (complexGaloisCharacter ι hθ') g * 1⁻¹) = AutomorphicRepresentationsGL.twF ι (gen (TensorProductLifting.tw R θ)) (complexGaloisCharacter ι hθ') g by simp,
      AutomorphicRepresentationsGL.characterTwist_val ι _ _ hg, e2]
    show ((R g).val).map (algebraMap (Ol l) (Ql l)) = _ • ((TensorProductLifting.tw R θ g).val).map (algebraMap (Ol l) (Ql l))
    rw [Crystallinity.CrystallineTwistLimits.val_tw]
    ext i j
    simp [Matrix.map_apply]
end TotallyRealModularity.InfinitesimalCharacterTwist₂.FiniteOrderTwistInfinitesimalChar
end
end
section
namespace TotallyRealModularity
theorem twBack : ResiduallyIrreducible.FiniteOrderUntwisting := InfinitesimalCharacterTwist₂.FiniteOrderTwistInfinitesimalChar.twist_back
end TotallyRealModularity
end
