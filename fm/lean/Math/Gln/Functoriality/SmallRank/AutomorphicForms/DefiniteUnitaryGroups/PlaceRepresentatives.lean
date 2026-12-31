import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ProgressionWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory
open scoped Pointwise
open LocalHarmonicAnalysis.LinkedSegments (cl Cl)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
set_option backward.isDefEq.respectTransparency false

namespace TameTaylorWilesSystems.UnitaryDatumConstruction₂
theorem placesAndPrimesCM_holds : FieldConditionImpliesCM := fun K _ h => let ⟨c, _⟩ := PolarisedDeformation.fd_cm K h; ⟨c⟩

variable {K : Fld} [NumberField K]
theorem liesOver_iff_exists (w : Pl K) (P : Ideal Zb) : Ov w P ↔ ∃ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v = w :=
  ⟨fun h => ⟨h.1, HeightOneSpectrum.ext h.2⟩, fun ⟨hP, e⟩ => ⟨hP, e ▸ rfl⟩⟩
theorem liesOver_conjPlace_smul [IsCMField K] {w : Pl K} {P : Ideal Zb} (h : Ov w P) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp K))
    (hk : s ∉ Gal K) : Ov (AutomorphicTensorProduct.cv w) (s • P) := by
  have := h.1
  have e : placeUnderMaximalIdeal₃ K P = w := HeightOneSpectrum.ext h.2
  refine ⟨WeilDeligneTheory.max_smul s h.1, ?_⟩
  rw [← e, AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place K P (PolarisedDeformation.kb.maximalReal_eq_maximalReal K ▸ hs) hk]; rfl
def UTv {n : ℕ} (π π' : AutomorphicRepresentationsGL.Cusp K (Fin n)) (v : Pl K) : Prop :=
  ∃ χ : BaseChangeAndInduction.Chr (ptV K v), (∀ u : (ptV K v).Kˣ, Valued.v (u : (ptV K v).K) = 1 → χ u = 1) ∧
    AutomorphicTensorProduct.localComponentClass π v = BaseChangeAndInduction.tw χ (AutomorphicTensorProduct.localComponentClass π' v)
theorem unramifiedTwist_iff_at_place {n : ℕ} (π π' : AutomorphicRepresentationsGL.Cusp K (Fin n)) {w : Pl K} {P : Ideal Zb} (h : Ov w P) :
    PolarisedDeformation.IsUnramifiedTwistAt π π' P ↔ UTv π π' w := by
  obtain ⟨hP, rfl⟩ := (liesOver_iff_exists w P).1 h
  constructor
  · rintro ⟨_, z, e⟩
    exact ⟨BaseChangeAndInduction.nu (PolarisedDeformation.pt K P hP) z, fun u hu => (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff (x := PolarisedDeformation.pt K P hP)).1 ⟨z, rfl⟩ u (F.mem_completionUnits_iff_valued.2 hu), e⟩
  · rintro ⟨χ, h1, e⟩
    obtain ⟨z, hz⟩ := (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff (x := PolarisedDeformation.pt K P hP) (φ := χ)).2 fun u hu => h1 u (F.mem_completionUnits_iff_valued.1 hu)
    subst hz
    exact ⟨hP, z, e⟩

theorem dict : PlacePrimeDictionary := fun K _ _ h => by
  obtain ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s K
  rw [PolarisedDeformation.kb.maximalReal_eq_maximalReal K] at hs
  refine ⟨let ⟨_, u⟩ := PolarisedDeformation.fd_cm K h; UnitarySimilitudeShimura.unr_of u, liesOver_iff_exists, fun w => ?_, fun w w' P P' o o' => ⟨?_, ?_⟩,
    fun w P o => ?_, fun p w P o => by rw [← o.2, nat_mem_under], fun n π π' P hP => ?_,
    fun n π P hP => ⟨fun ⟨_, c⟩ => ⟨?_, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ _, c.sc⟩, fun c => ⟨hP, n, _, c, rfl⟩⟩⟩
  · exact let ⟨P, a, b⟩ := exists_over K w; ⟨P, a, b⟩
  · rintro ⟨g, hg, rfl⟩
    by_cases h' : g ∈ Gal K
    · exact .inl (HeightOneSpectrum.ext (by rw [← o.2, ← o'.2]; exact (Same.under ⟨g, h', rfl⟩).symm))
    · exact .inr (by
        rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]; exact HeightOneSpectrum.ext (o'.2.symm.trans (liesOver_conjPlace_smul o hg h').2))
  · have := o.1; have := o'.1
    rintro (rfl | rfl)
    · obtain ⟨g, hg, e⟩ := trans_primes K P P' (o.2.trans o'.2.symm)
      exact ⟨g, Gal_anti h.1.le hg, e⟩
    · have o2 := liesOver_conjPlace_smul o hs hk
      have := o2.1
      obtain ⟨g, hg, e⟩ := trans_primes K (s • P) P' (by rw [o2.2, o'.2, UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply])
      exact ⟨g * s, mul_mem (Gal_anti h.1.le hg) hs, by rw [mul_smul, e]⟩
  · obtain ⟨hP, rfl⟩ := (liesOver_iff_exists w P).1 o
    rw [PolarisedDeformation.ke.spl_iff K P hP, ← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]; rfl
  · rw [unramifiedTwist_iff_at_place π π' ((liesOver_iff_exists _ P).2 ⟨hP, rfl⟩)]
    refine exists_congr fun χ => and_congr_right fun _ => ?_
    rw [AutomorphicTensorProduct.localComponentClass, AutomorphicTensorProduct.localComponentClass, BaseChangeAndInduction.tw_cl]
    exact ⟨fun e => let ⟨e, h⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e; AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso e _)) h,
      LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso⟩
  · exact c.pos.trans_eq ((LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := PolarisedDeformation.pt K P hP) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _)).trans (Fintype.card_fin n))

theorem pull_tw {x y : Pt} (e : y.K ≃+* x.K) (χ : BaseChangeAndInduction.Chr x) {n : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)) :
    BaseChangeAndInduction.pull e.toRingHom (BaseChangeAndInduction.tw χ (cl ρ)) =
      BaseChangeAndInduction.tw (χ.comp (Units.map e.toRingHom.toMonoidHom)) (BaseChangeAndInduction.pull e.toRingHom (cl ρ)) := by
  rw [BaseChangeAndInduction.tw_cl, BaseChangeAndInduction.CuspFormLocalComponents₂.pull_cl, BaseChangeAndInduction.CuspFormLocalComponents₂.pull_cl, BaseChangeAndInduction.tw_cl]
  refine LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso ⟨LinearEquiv.refl ℂ _, fun g y => ?_⟩
  change (χ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map e.toRingHom g)) : ℂ) • ρ.π _ y =
    (χ (Units.map e.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det g)) : ℂ) • ρ.π _ y
  congr 3
  ext
  simp [RingHom.map_det]

theorem uTc : UTc := fun K _ n π π' P h ⟨_, c, e⟩ ⟨_, c', e'⟩ u g hg => by
  obtain ⟨hP, -⟩ := id u
  have o := (liesOver_iff_exists (K := K) _ P).2 ⟨hP, rfl⟩
  have u' := (unramifiedTwist_iff_at_place π π' o).1 u
  by_cases h' : g ∈ Gal K
  · exact (unramifiedTwist_iff_at_place π π' ⟨WeilDeligneTheory.max_smul g hP, (Same.under ⟨g, h', rfl⟩).symm.trans o.2⟩).2 u'
  refine (unramifiedTwist_iff_at_place π π' (liesOver_conjPlace_smul o hg h')).2 ?_
  generalize (PolarisedDeformation.pt K P hP).v = v at u'
  obtain ⟨χ, h1, h2⟩ := u'
  obtain ⟨⟨f, hf⟩, h3⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_galoisConj π (IsCMField.complexConj K).toRingEquiv v
  have h4 := h3 _ f hf
  have h5 := (BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_galoisConj π' (IsCMField.complexConj K).toRingEquiv v).2 _ f hf
  rw [e, BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_dual, h2, pull_tw] at h4
  rw [e', BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_dual] at h5
  refine ⟨(χ.comp (Units.map f.toRingHom.toMonoidHom))⁻¹, fun a ha => ?_, ?_⟩
  · exact inv_eq_one.2 (h1 (Units.map f.toRingHom.toMonoidHom a) ((BaseChangeAndInduction.valuation_isSplitCompletionIso hf a.val).trans ha))
  · have := congrArg mirrorClass h4
    rw [LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass, ← h5, BaseChangeAndInduction.classDual_twist, LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass] at this
    exact this
end TameTaylorWilesSystems.UnitaryDatumConstruction₂
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.A2
noncomputable section
variable {K : Fld} [NumberField K]

structure IsStableSplitPrimeSet (K : Fld) (W : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ W, P.IsMaximal
  spl : ∀ P ∈ W, PolarisedDeformation.Spl K P
  fin : ∃ B : Finset ℕ, ∀ P ∈ W, ¬ Off B P
  inv : ∀ P ∈ W, ∀ g ∈ Gal (PolarisedDeformation.kp K), g • P ∈ W

theorem IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing {l : ℕ} [Fact l.Prime] {D : Set (Ideal Zb)} (h : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) : IsStableSplitPrimeSet K D :=
  ⟨h.max, h.spl, h.fin, h.inv⟩

theorem same_trans {F : Fld} {P P' P'' : Ideal Zb} (h : Same F P P') (h' : Same F P' P'') : Same F P P'' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  exact ⟨g' * g, mul_mem hg' hg, (mul_smul _ _ _).symm⟩

theorem IsStableSplitPrimeSet.mem_of_same {W : Set (Ideal Zb)} (h : IsStableSplitPrimeSet K W) {P P' : Ideal Zb} (hP : P ∈ W)
    (hs : Same (PolarisedDeformation.kp K) P P') : P' ∈ W := by
  obtain ⟨g, hg, rfl⟩ := hs
  exact h.inv P hP g hg

theorem finiteDimensional_maximalRealSubfield (K : Fld) [NumberField K] : FiniteDimensional ℚ (PolarisedDeformation.kp K) :=
  FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : PolarisedDeformation.kp K ≤ K)).toLinearMap
    (RingHom.injective _)

theorem exists_reps (hFl : PolarisedDeformation.K.Fl) {W : Set (Ideal Zb)} (hW : IsStableSplitPrimeSet K W) :
    ∃ T : Finset (Ideal Zb), PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T ∧ (∀ P ∈ T, P ∈ W) ∧
      ∀ P ∈ W, ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P := by
  obtain ⟨B, hB⟩ := hW.fin
  obtain ⟨T, -, h1, h2, h3⟩ := hFl.2.2.1 W (PolarisedDeformation.kp K) B ∅ (finiteDimensional_maximalRealSubfield K)
    (fun P hP => ⟨hW.max P hP, hB P hP⟩) ⟨by simp, by simp⟩ (by simp)
  exact ⟨T, h1, h2, h3⟩

structure PlaceRepresentativeProperties (K : Fld) [NumberField K] (D W : Set (Ideal Zb)) (T : Finset (Ideal Zb)) (Q : Finset (Pl K)) :
    Prop where
  mem : ∀ w ∈ Q, ∀ P, Ov w P → P ∈ W
  cov : ∀ P ∈ W, ∃ w ∈ Q, ∃ P', Ov w P' ∧ Same (PolarisedDeformation.kp K) P' P
  gd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T w
  apart : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w'
  out : ∀ (w : Pl K) (P : Ideal Zb), Ov w P → P ∉ D → P ∉ W → PolarisedDeformation.Spl K P →
    Gd (PolarisedDeformation.kp K) T w ∧ ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w'
  back : ∀ (w : Pl K) (P : Ideal Zb), Ov w P → Gd (PolarisedDeformation.kp K) T w → (∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w') →
    P ∉ D ∧ P ∉ W

theorem exists_placeRepresentatives (hfd : PolarisedDeformation.Fd K) (hFl : PolarisedDeformation.K.Fl) {D W : Set (Ideal Zb)} {T : Finset (Ideal Zb)}
    (hD : IsStableSplitPrimeSet K D) (hW : IsStableSplitPrimeSet K W) (hdj : Disjoint D W) (hTD : ∀ P ∈ T, P ∈ D)
    (hTc : ∀ P ∈ D, ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P) : ∃ Q : Finset (Pl K), PlaceRepresentativeProperties K D W T Q := by
  obtain ⟨c⟩ := UnitaryDatumConstruction₂.placesAndPrimesCM_holds K hfd
  obtain ⟨-, -, hex, hsame, hspl, -⟩ := UnitaryDatumConstruction₂.dict K hfd
  obtain ⟨R, hR, hRW, hRc⟩ := exists_reps hFl hW
  let Q : Finset (Pl K) := R.attach.image fun P => (PolarisedDeformation.pt K P.1 (hR.1 P.1 P.2)).v
  have hQ : ∀ w ∈ Q, ∃ P ∈ R, Ov w P := fun w hw => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨P.1, P.2, UnitaryFormTowers.liesOver_place₂ _⟩
  have same_of : ∀ {w : Pl K} {P P'}, Ov w P → Ov w P' → Same (PolarisedDeformation.kp K) P P' := fun o o' =>
    (hsame _ _ _ _ o o').2 (.inl rfl)
  have hmem : ∀ w ∈ Q, ∀ P, Ov w P → P ∈ W := fun w hw P o => by
    obtain ⟨P₀, h0, o0⟩ := hQ w hw
    exact hW.mem_of_same (hRW _ h0) (same_of o0 o)
  have hout : ∀ {P P'}, P ∉ D → Same (PolarisedDeformation.kp K) P P' → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P' := fun hP hs P'' h'' h3 =>
    hP (hD.mem_of_same (hTD _ h'') (same_trans h3 (UnitaryFormTowers.same_symm hs)))
  have hdisj : ∀ {P}, P ∈ W → P ∉ D := fun h h' => Set.disjoint_left.1 hdj h' h
  have hap : ∀ {w : Pl K} {P}, Ov w P → P ∉ W → ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w' :=
    fun {w P} o hP w' hw' P1 P2 o1 o2 h => hP (hW.mem_of_same (hmem w' hw' P2 o2)
      (UnitaryFormTowers.same_symm (same_trans (same_of o o1) h)))
  refine ⟨Q, hmem, fun P hP => ?_, fun w hw P o => ?_, fun w hw w' hw' hne P P' o o' h => ?_,
    fun w P o hD' hW' hs => ⟨fun P' o' => ?_, hap o hW'⟩, fun w P o hg ha => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hRc P hP
    simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨P₀, h0, hs⟩ := this
    exact ⟨_, Finset.mem_image.2 ⟨⟨P₀, h0⟩, Finset.mem_attach _ _, rfl⟩, P₀, UnitaryFormTowers.liesOver_place₂ _, hs⟩
  · exact ⟨hout (hdisj (hmem w hw P o)) ⟨1, one_mem _, (one_smul _ _).symm⟩, hW.spl P (hmem w hw P o)⟩
  · obtain ⟨P₀, h0, o0⟩ := hQ w hw
    obtain ⟨P₁, h1, o1⟩ := hQ w' hw'
    have e : P₀ = P₁ := hR.2 _ h0 _ h1 (same_trans (same_of o0 o) (same_trans h (same_of o' o1)))
    subst e
    exact hne (IsDedekindDomain.HeightOneSpectrum.ext (o0.2.symm.trans o1.2))
  · refine ⟨hout hD' (same_of o o'), ?_⟩
    have h1 : PolarisedDeformation.Spl K P' := (hspl w P' o').2 ((hspl w P o).1 hs)
    exact h1
  · exact hTc P h (hg P o).1
  · obtain ⟨w', hw', P', o', hs⟩ := (show ∃ w ∈ Q, ∃ P', Ov w P' ∧ Same (PolarisedDeformation.kp K) P' P from by
      have := hRc P h
      simp only [PolarisedDeformation.GreenbergWilesCohomology.Out, not_forall, not_not] at this
      obtain ⟨P₀, h0, hs⟩ := this
      exact ⟨_, Finset.mem_image.2 ⟨⟨P₀, h0⟩, Finset.mem_attach _ _, rfl⟩, P₀, UnitaryFormTowers.liesOver_place₂ _, hs⟩)
    exact ha w' hw' P P' o o' (UnitaryFormTowers.same_symm hs)
end
end TameTaylorWilesSystems.A2
end
