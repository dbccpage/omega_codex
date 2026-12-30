import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.HodgeBundleAmple
section
open NumberField IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity.EndomorphismReduction
variable (N : Fld) [NumberField N] (P : Ideal Zb) [P.IsMaximal]

theorem P_ne_bot : P ≠ ⊥ := by
  refine Ring.ne_bot_of_isMaximal_of_not_isField ‹_› fun h => ?_
  have hz : Function.Injective (algebraMap ℤ Zb) := RingHom.injective_int _
  exact Int.not_isField ((Algebra.IsIntegral.isField_iff_isField hz).2 h)

def wP : HeightOneSpectrum (𝓞 N) where
  asIdeal := P.comap (algebraMap (𝓞 N) Zb)
  isPrime := inferInstance
  ne_bot := by
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (P_ne_bot P)
    exact Ideal.comap_ne_bot_of_integral_mem h0 hx (Algebra.IsIntegral.isIntegral x)

def ovP : UnitarySimilitudeShimura.Over N (wP N P) := ⟨P, inferInstance, rfl⟩

def tO : UnitarySimilitudeShimura.LocalizedIntegers (wP N P) →+* UnitarySimilitudeShimura.ClosureValuationRing P := (ovP N P).toO

instance : IsLocalHom (tO N P) := Localization.isLocalHom_localRingHom (wP N P).asIdeal P (algebraMap (𝓞 N) Zb) rfl

theorem toQ_inj : Function.Injective (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) := UnitaryShimuraModels.GenericFibreUniqueness.toQ_inj P

theorem localization_toAlgClosure_comp_eq : (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).comp (tO N P) = (algebraMap N Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)) :=
  UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂ (ovP N P)

theorem localizationToField_injective (w : HeightOneSpectrum (𝓞 N)) : Function.Injective (UnitarySimilitudeShimura.LocalizedIntegers.toK w) := by
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  have := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  exact IsFractionRing.injective (UnitarySimilitudeShimura.LocalizedIntegers w) N

theorem mem_range (a : UnitarySimilitudeShimura.ClosureValuationRing P) (x : N) (h : UnitarySimilitudeShimura.ClosureValuationRing.toQ P a = algebraMap N Qb x) :
    x ∈ (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)).range := by
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra (wP N P)
  have := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac (wP N P)
  rcases ValuationRing.isInteger_or_isInteger (UnitarySimilitudeShimura.LocalizedIntegers (wP N P)) x with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact ⟨b, hb⟩
  by_cases hx : x = 0
  · exact hx ▸ zero_mem _
  have hu : IsUnit b := by
    by_contra hnu
    have h1 : UnitarySimilitudeShimura.ClosureValuationRing.toQ P (a * tO N P b) = 1 := by
      have := RingHom.congr_fun (localization_toAlgClosure_comp_eq N P) b
      simp only [RingHom.comp_apply] at this
      rw [map_mul, this, h, ← map_mul]
      change algebraMap N Qb (x * algebraMap _ N b) = 1
      rw [hb, mul_inv_cancel₀ hx, map_one]
    have h2 : a * tO N P b = 1 := toQ_inj P (h1.trans (map_one _).symm)
    exact hnu (isUnit_of_map_unit (tO N P) b (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h2)))
  obtain ⟨c, rfl⟩ := hu
  refine ⟨(c⁻¹ : (UnitarySimilitudeShimura.LocalizedIntegers (wP N P))ˣ), ?_⟩
  change algebraMap _ N _ = x
  rw [map_units_inv, hb, inv_inv]

theorem exists_lift {R : Type} [CommRing R] (i : R →+* N) (ψ : R →+* UnitarySimilitudeShimura.ClosureValuationRing P)
    (h : (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).comp ψ = (algebraMap N Qb).comp i) :
    ∃ ρ : R →+* UnitarySimilitudeShimura.LocalizedIntegers (wP N P), (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)).comp ρ = i ∧ (tO N P).comp ρ = ψ := by
  have hm : ∀ r, i r ∈ (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)).range := fun r => mem_range N P (ψ r) _ (RingHom.congr_fun h r)
  let e := RingEquiv.ofBijective (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)).rangeRestrict
    ⟨fun a b hab => localizationToField_injective N _ (congrArg Subtype.val hab), (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)).rangeRestrict_surjective⟩
  let ρ : R →+* UnitarySimilitudeShimura.LocalizedIntegers (wP N P) := e.symm.toRingHom.comp (i.codRestrict _ hm)
  have h1 : (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P)).comp ρ = i := RingHom.ext fun r => by
    have := e.apply_symm_apply (i.codRestrict _ hm r)
    exact congrArg Subtype.val this
  refine ⟨ρ, h1, RingHom.ext fun r => toQ_inj P ?_⟩
  have := RingHom.congr_fun (localization_toAlgClosure_comp_eq N P) (ρ r)
  simp only [RingHom.comp_apply] at this ⊢
  rw [this, ← RingHom.comp_apply (UnitarySimilitudeShimura.LocalizedIntegers.toK _), h1]
  exact (RingHom.congr_fun h r).symm
end AbelianSurfaceModularity.EndomorphismReduction
end
end
section
open CategoryTheory Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open GoodReductionJacobian.RelativeGroupLaw
set_option linter.style.haveILetI false
noncomputable section
namespace AbelianSurfaceModularity
namespace EndomorphismReduction
variable {R : Type} [CommRing R] {g : ℕ} (A : AV R g) {K : Type} [Field K] [Algebra R K]

def sec (x : A.Pt K) : Spec (CommRingCat.of K) ⟶ baseChangeScheme (AV.sp R K) A.f :=
  pullback.lift (AlgPoints.toPoint x).1 (𝟙 _) (by rw [(AlgPoints.toPoint x).2, Category.id_comp])

theorem sec_fst (x : A.Pt K) : sec A x ≫ pullback.fst _ _ = (AlgPoints.toPoint x).1 := pullback.lift_fst _ _ _
theorem sec_snd (x : A.Pt K) : sec A x ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _

theorem dom_inj {S T : Type} [CommRing S] [IsDomain S] [CommRing T] (φ : S →+* T) (h : Function.Injective φ) :
    IsDominant (UnitarySimilitudeShimura.spectrumMap₂ φ) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 h]; exact bot_le)⟩

theorem hom_unique (R : Subalgebra ℤ ℚ) {F : Type} [Field F] [CharZero F] (i j : R →+* F) : i = j := by
  refine RingHom.ext fun r => ?_
  have h : ((r : ℚ).den : R) * r = ((r : ℚ).num : R) :=
    Subtype.ext (by push_cast; rw [mul_comm]; exact Rat.mul_den_eq_num _)
  have hi := congrArg i h
  have hj := congrArg j h
  rw [map_mul, map_natCast, map_intCast] at hi hj
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (r : ℚ).den_nz) (hi.trans hj.symm)

theorem specMap_comp_specMap₉ {S T U : Type} [CommRing S] [CommRing T] [CommRing U] (φ : S →+* T) (ψ : T →+* U) :
    UnitarySimilitudeShimura.spectrumMap₂ ψ ≫ UnitarySimilitudeShimura.spectrumMap₂ φ = UnitarySimilitudeShimura.spectrumMap₂ (ψ.comp φ) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

end EndomorphismReduction
open EndomorphismReduction

theorem erd (hO : T.DefinedOverNumberFields) (hB : T.AbelianBaseChangeBasics) : T.EndomorphismsReduce := by
  intro g R A φ ⟨β, hβ, hInd⟩
  obtain ⟨N, iRN, iT, hfin, β₀, hπ⟩ := (hO g R A).2 β
  have hRN : (algebraMap N Qb).comp (algebraMap R N) = algebraMap R Qb := hom_unique R _ _
  have hi : AV.sp N Qb ≫ AV.sp R N = AV.sp R Qb := (specMap_comp_specMap₉ _ _).trans (congrArg UnitarySimilitudeShimura.spectrumMap₂ hRN)
  let π := cm (f := A.f) (AV.sp R N) (AV.sp R Qb) (AV.sp N Qb) hi
  have hc : β.1 ≫ π = π ≫ β₀.1 := hπ π (cm_fst _ _ _ _) (cm_snd _ _ _ _)
  have hφ : ∀ x, (AlgPoints.toPoint (φ x)).1 = sec A x ≫ π ≫ β₀.1 ≫ pullback.fst _ _ := by
    intro x
    have h1 := hInd x (sec A x) (sec_snd A x) (sec_fst A x)
    rw [← h1, ← reassoc_of% hc, cm_fst]
  refine ⟨⟨N, hfin, fun s hs => ?_⟩, ?_⟩
  · have hN : (s : Qb →+* Qb).comp (algebraMap N Qb) = algebraMap N Qb :=
      RingHom.ext fun n => (IntermediateField.mem_fixingSubgroup_iff N s).1 hs n n.2
    have hact : ∀ y, (AlgPoints.toPoint (A.act s y)).1 = UnitarySimilitudeShimura.spectrumMap₂ (s : Qb →+* Qb) ≫ (AlgPoints.toPoint y).1 :=
      fun y => rfl
    have hsec : ∀ x, UnitarySimilitudeShimura.spectrumMap₂ (s : Qb →+* Qb) ≫ sec A x ≫ π = sec A (A.act s x) ≫ π := by
      intro x
      apply pullback.hom_ext
      · simp only [Category.assoc, π, cm_fst]
        rw [sec_fst, sec_fst, hact]
      · simp only [Category.assoc, π, cm_snd]
        rw [reassoc_of% sec_snd, reassoc_of% sec_snd, specMap_comp_specMap₉, hN]
    refine LinearMap.ext fun x => AlgPoints.toPoint_injective (Subtype.ext ?_)
    change (AlgPoints.toPoint (A.act s (φ x))).1 = (AlgPoints.toPoint (φ (A.act s x))).1
    rw [hact, hφ, hφ]
    simpa only [Category.assoc] using congrArg (· ≫ β₀.1 ≫ pullback.fst A.f (AV.sp R N)) (hsec x)
  intro P _ _ r ⟨ψ, hQ, hk, hy⟩
  have hNF : NumberField N := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have hdN : IsDominant (AV.sp N Qb) := dom_inj _ (algebraMap N Qb).injective
  have hβ₀ : IsHomE (A.BaseChangedGroupLaw N) β₀ := hom_descend A.L A.ab (AV.sp R N) (AV.sp R Qb) (AV.sp N Qb) hi β hβ β₀ hc
  obtain ⟨ρ, h1, h2⟩ := exists_lift N P (algebraMap R N) ψ
    (by rw [hQ]; exact hRN.symm)
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra (wP N P)
  have := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac (wP N P)
  let a := UnitarySimilitudeShimura.spectrumMap₂ ρ
  have hab : Spec.map (CommRingCat.ofHom (algebraMap (UnitarySimilitudeShimura.LocalizedIntegers (wP N P)) N)) ≫ a = AV.sp R N :=
    (specMap_comp_specMap₉ ρ (UnitarySimilitudeShimura.LocalizedIntegers.toK (wP N P))).trans (congrArg UnitarySimilitudeShimura.spectrumMap₂ h1)
  obtain ⟨γ, hγ, hj⟩ := hom_extend A.L A.ab a (AV.sp R N) hab β₀ hβ₀
  let τ := (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp (tO N P)
  have hak : UnitarySimilitudeShimura.spectrumMap₂ τ ≫ a = AV.sp R (UnitarySimilitudeShimura.primeResidueField P) := by
    have h3 : τ.comp ρ = algebraMap R (UnitarySimilitudeShimura.primeResidueField P) := by
      rw [← hk, ← h2]
      rfl
    rw [specMap_comp_specMap₉, h3]
  let βk := bcE a (AV.sp R (UnitarySimilitudeShimura.primeResidueField P)) (UnitarySimilitudeShimura.spectrumMap₂ τ) hak γ
  have hk' : IsHomE (A.BaseChangedGroupLaw (UnitarySimilitudeShimura.primeResidueField P)) βk := isHom_baseChangeEnd A.L a _ _ hak γ hγ
  obtain ⟨-, -, -, -, -, -, -, hind, -⟩ := hB R g A (UnitarySimilitudeShimura.primeResidueField P)
  obtain ⟨ψk, hψk⟩ := hind βk hk'
  refine ⟨ψk, ⟨βk, hk', hψk⟩, fun x => ?_⟩
  obtain ⟨y, hyf, hyQ, hyk⟩ := hy x
  obtain ⟨y', hyf', hyQ', hyk'⟩ := hy (φ x)
  have hψa : UnitarySimilitudeShimura.spectrumMap₂ (tO N P) ≫ a = UnitarySimilitudeShimura.spectrumMap₂ ψ := (specMap_comp_specMap₉ _ _).trans (congrArg UnitarySimilitudeShimura.spectrumMap₂ h2)
  let Y : UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.ClosureValuationRing P) ⟶ pullback A.f a := pullback.lift y (UnitarySimilitudeShimura.spectrumMap₂ (tO N P)) (by rw [hyf, hψa])
  have hYf : Y ≫ pullback.fst _ _ = y := pullback.lift_fst _ _ _
  have hYs : Y ≫ pullback.snd _ _ = UnitarySimilitudeShimura.spectrumMap₂ (tO N P) := pullback.lift_snd _ _ _
  have hsep := A.ab.proper
  have hdQ : IsDominant (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P)) := dom_inj _ (toQ_inj P)
  let j := cm (f := A.f) a (AV.sp R N) _ hab
  have hY1 : UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P) ≫ Y = sec A x ≫ π ≫ j := by
    apply pullback.hom_ext
    · simp only [Category.assoc, π, j, cm_fst]
      rw [hYf, hyQ, sec_fst]
    · simp only [Category.assoc, π, j, cm_snd, cm_snd_assoc]
      rw [hYs, reassoc_of% sec_snd, specMap_comp_specMap₉, localization_toAlgClosure_comp_eq]
      exact (specMap_comp_specMap₉ _ _).symm
  have hYy : Y ≫ γ.1 ≫ pullback.fst _ _ = y' := by
    refine ext_of_isDominant_of_isSeparated A.f ?_ (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P)) ?_
    · rw [hyf', Category.assoc, Category.assoc, pullback.condition, reassoc_of% γ.2, reassoc_of% hYs, hψa]
    · rw [hyQ', ← Category.assoc, hY1, hφ]
      simp only [Category.assoc]
      rw [reassoc_of% hj]
      simp only [cm_fst]
  let ck := cm (f := A.f) a (AV.sp R (UnitarySimilitudeShimura.primeResidueField P)) (UnitarySimilitudeShimura.spectrumMap₂ τ) hak
  have hY2 : UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)) ≫ Y = sec A (r x) ≫ ck := by
    apply pullback.hom_ext
    · simp only [Category.assoc, ck, cm_fst]
      rw [hYf, hyk, sec_fst]
    · simp only [Category.assoc, ck, cm_snd]
      rw [hYs, reassoc_of% sec_snd, specMap_comp_specMap₉]
  refine AlgPoints.toPoint_injective (Subtype.ext ?_)
  rw [← hyk', ← hYy, ← hψk (r x) (sec A (r x)) (sec_snd A _) (sec_fst A _), ← Category.assoc, hY2]
  have h9 := baseChangeEnd_comp_comparison a (AV.sp R (UnitarySimilitudeShimura.primeResidueField P)) (UnitarySimilitudeShimura.spectrumMap₂ τ) hak γ
  simp only [Category.assoc]
  rw [reassoc_of% h9.symm]
  simp only [cm_fst]
  rfl
end AbelianSurfaceModularity
end
end
