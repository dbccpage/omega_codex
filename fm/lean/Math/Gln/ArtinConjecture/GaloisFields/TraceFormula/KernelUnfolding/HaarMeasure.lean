import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.RationalCentre
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.WeilFormulaCutoff
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

theorem finite_compact_inter_rationalPoints {k : Fld} [NumberField k] [IsCMField k] (N : ℕ) {C : Set (RamanujanSelberg.G k N)} (hC : IsCompact C) :
    (C ∩ (RationalGeneralLinear k N : Set (RamanujanSelberg.G k N))).Finite := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k N
  have hrat := (RamanujanSelberg.isoB k N e he).1
  refine ((AutomorphicRepresentationsGL.rat_finite (hC.image e.continuous)).image (GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).subset ?_
  rintro x ⟨hxC, γ, rfl⟩
  exact ⟨γ, ⟨_, hxC, hrat γ⟩, rfl⟩

theorem haar_right_F {F : Type} [Field F] [NumberField F] {N : ℕ} (ν : Measure (RamanujanSelberg.G F N)) [ν.IsHaarMeasure] :
    ν.IsMulRightInvariant := by
  obtain ⟨e, -⟩ := RamanujanSelberg.exists_adelicModelComparison F N
  let e' : RamanujanSelberg.G F N ≃ₜ* RankinSelbergTheory.G F N := e
  have := ContinuousMulEquiv.isHaarMeasure_map ν e'
  have hR := RankinSelbergTheory.L2.haar_right (ν.map e')
  refine ⟨fun h => ?_⟩
  have key : (ν.map e').map (· * e' h) = ν.map e' := hR.map_mul_right_eq_self (e' h)
  have m1 : Measurable e' := e'.continuous.measurable
  have m2 : Measurable e'.symm := e'.symm.continuous.measurable
  have m3 : Measurable (· * e' h) := measurable_mul_const (e' h)
  have := congrArg (Measure.map e'.symm) key
  rw [Measure.map_map m2 m3, Measure.map_map (m2.comp m3) m1, Measure.map_map m2 m1] at this
  have f1 : (⇑e'.symm ∘ (· * e' h)) ∘ ⇑e' = (· * h) := by
    funext x; simp [← map_mul]
  have f2 : ⇑e'.symm ∘ ⇑e' = id := by funext x; simp
  rw [f1, f2, Measure.map_id] at this
  exact this

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_biinvariant_measure_fundamentalDomain (hFix : ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) :
    ∃ (μF : Measure (RamanujanSelberg.G k N)) (DF : Set (RamanujanSelberg.G k N)), μF ≠ 0 ∧ IsFiniteMeasureOnCompacts μF ∧
      μF ((ConjugationFixedSubgroup g N : Set (RamanujanSelberg.G k N))ᶜ) = 0 ∧
      (∀ h ∈ ConjugationFixedSubgroup g N, μF.map (fun x => h * x) = μF ∧ μF.map (fun x => x * h) = μF) ∧
      IsFundamentalDomain (↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N)) DF μF := by
  obtain ⟨ι, hιc, hιr, -, -⟩ := hFix k g N
  let ν : Measure (RamanujanSelberg.G (maximalRealSubfield k) N) := Measure.haar
  have hR := haar_right_F ν
  have hme : MeasurableEmbedding ι := hιc.measurableEmbedding
  have hinj : Function.Injective ι := hιc.injective
  have hrange : ∀ x, ι x ∈ ConjugationFixedSubgroup g N := fun x => (hιr (ι x)).2 ⟨x, rfl⟩
  have hGF : ∀ y ∈ ConjugationFixedSubgroup g N, ∃ x, ι x = y := fun y hy => (hιr y).1 hy
  let Γ : Subgroup (RamanujanSelberg.G (maximalRealSubfield k) N) := (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N).comap ι
  have : Countable Γ := by
    have hi : Function.Injective (fun x : Γ => (⟨ι x.1, x.2.1⟩ : RationalGeneralLinear k N)) := by
      intro a b hab; exact Subtype.ext (hinj (congrArg Subtype.val hab))
    exact hi.countable
  have : DiscreteTopology Γ := by
    have := SymplecticTransfer.disc_of_inter (X := RamanujanSelberg.G (maximalRealSubfield k) N) (S := (Γ : Set _)) fun C hC =>
      ((finite_compact_inter_rationalPoints N (hC.image hιc.continuous)).preimage hinj.injOn).subset fun x hx => ⟨⟨x, hx.1, rfl⟩, hx.2.1⟩
    exact this
  obtain ⟨D', hD'm, hD'⟩ := RankinSelbergTheory.L2.exists_fd Γ
  have hfd := hD' ν
  have himg : ∀ S, ν.map ι (ι '' S) = ν S := fun S => by
    rw [hme.map_apply, Set.preimage_image_eq _ hinj]
  refine ⟨ν.map ι, ι '' D', ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := himg Set.univ
    rw [h0, Measure.coe_zero, Pi.zero_apply] at this
    exact (NeZero.ne ν) (Measure.measure_univ_eq_zero.1 this.symm)
  · refine ⟨fun K hK => ?_⟩
    rw [hme.map_apply]
    exact (hιc.isCompact_preimage hK).measure_lt_top
  · rw [hme.map_apply]
    have : ι ⁻¹' (ConjugationFixedSubgroup g N : Set (RamanujanSelberg.G k N))ᶜ = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hrange x
    rw [this, measure_empty]
  · intro h hh
    obtain ⟨h', rfl⟩ := hGF h hh
    constructor
    · rw [Measure.map_map (measurable_const_mul _) hme.measurable]
      have : (fun x => ι h' * x) ∘ ι = ι ∘ (fun x => h' * x) := by funext x; simp [map_mul]
      rw [this, ← Measure.map_map hme.measurable (measurable_const_mul _), map_mul_left_eq_self]
    · rw [Measure.map_map (measurable_mul_const _) hme.measurable]
      have : (fun x => x * ι h') ∘ ι = ι ∘ (fun x => x * h') := by funext x; simp [map_mul]
      rw [this, ← Measure.map_map hme.measurable (measurable_mul_const _), map_mul_right_eq_self]
  · refine ⟨(hme.measurableSet_image.2 hD'm).nullMeasurableSet, ?_, ?_⟩
    · rw [hme.ae_map_iff]
      filter_upwards [hfd.ae_covers] with y hy
      obtain ⟨γ', hγ'⟩ := hy
      refine ⟨⟨ι γ'.1, γ'.2⟩, ⟨γ'.1 * y, hγ', ?_⟩⟩
      show ι (γ'.1 * y) = ι γ'.1 * ι y
      rw [map_mul]
    · intro γ₁ γ₂ hne
      obtain ⟨a, ha⟩ := hGF γ₁.1 γ₁.2.2
      obtain ⟨b, hb⟩ := hGF γ₂.1 γ₂.2.2
      let a' : Γ := ⟨a, Subgroup.mem_comap.2 (by rw [ha]; exact γ₁.2)⟩
      let b' : Γ := ⟨b, Subgroup.mem_comap.2 (by rw [hb]; exact γ₂.2)⟩
      have hab : a' ≠ b' := by
        intro h; apply hne; apply Subtype.ext
        rw [← ha, ← hb]; exact congrArg (fun x : Γ => ι x.1) h
      have e1 : γ₁ • (ι '' D') = ι '' (a' • D') := by
        ext x; simp only [Set.mem_smul_set, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨a * y, ⟨y, hy, rfl⟩, by rw [map_mul, ha]; rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨ι y, ⟨y, hy, rfl⟩, by show (γ₁ : RamanujanSelberg.G k N) * ι y = ι (a * y); rw [map_mul, ha]⟩
      have e2 : γ₂ • (ι '' D') = ι '' (b' • D') := by
        ext x; simp only [Set.mem_smul_set, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨b * y, ⟨y, hy, rfl⟩, by rw [map_mul, hb]; rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨ι y, ⟨y, hy, rfl⟩, by show (γ₂ : RamanujanSelberg.G k N) * ι y = ι (b * y); rw [map_mul, hb]⟩
      show (ν.map ι) (γ₁ • (ι '' D') ∩ γ₂ • (ι '' D')) = 0
      rw [e1, e2, ← Set.image_inter hinj, himg]
      exact hfd.aedisjoint hab
end ArtinGaloisProofs.MeanTestUnfolding
