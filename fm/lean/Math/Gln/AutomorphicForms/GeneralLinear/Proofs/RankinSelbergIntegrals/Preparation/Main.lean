import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.SmallModulus

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergPreparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → MirabolicExpansion.St_co1 →
    MirabolicExpansion.St_base → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → SmoothVectors₃.St_smooth → ExtensionEmbeddingPropertiesHold → ExistsPreparedData := by
  intro hq1 hup hpl hbas hchar hcusp hco1 hbase hrt hsp hsmooth _ k k' _ _ _ _ _ _ _ X f S A c D t hc hD hpar hB
  obtain ⟨η, hη, descentField1, hsat⟩ := (hchar k').1 f
  obtain ⟨S', hS'⟩ := (hup k k').1 S
  have hovS : placesOver₉ k' (S : Set (Pl k)) = (S' : Set (Pl k')) := Set.ext fun w => (hS' w).symm
  rw [hovS] at hB ⊢
  obtain ⟨C, hC⟩ := f.cusp.bdd
  let φ0 : AdelicBoundedContinuous k' f.n := BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont C hC
  have hφ0 : ⇑φ0 = f.φ := rfl
  have hsat' : ∀ w ∉ (S' : Set (Pl k')), Sat w f.φ (A w) := fun w hw => hpar w fun h => hw ((hS' w).2 h)
  have hprod : ∀ w ∉ (S' : Set (Pl k')), (A w).prod ≠ 0 := by
    intro w hw h
    have := ((hsat w (A w)) (hsat' w hw)).2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hcard : ∀ w ∉ (S' : Set (Pl k')), (A w).card = f.n := fun w hw => (hsat' w hw).1
  have hin0 : In η (S' : Set (Pl k')) A φ0 := ⟨(hcusp k' f.n f.φ).1 f.cusp, descentField1, hsat'⟩
  have hne : φ0 ≠ 0 := by
    intro h
    apply f.cusp.ne
    rw [← hφ0, h]
    rfl
  obtain ⟨g, hgAt, hg⟩ := (hbase k' f.n c D (S' : Set (Pl k')) hc hD).2 η A t φ0 hin0 hprod hne hB
  have hin1 : In η (S' : Set (Pl k')) A (RightTranslationOperator₂ g φ0) :=
    ((hsp k' f.n η (S' : Set (Pl k')) (S' : Set (Pl k')) A 1 hcard).2 φ0).1 g hgAt hin0
  have hrt1 : ⇑(RightTranslationOperator₂ g φ0) = fun x => φ0 (x * g) := funext fun x => (hrt k' f.n).app g x φ0
  have hco : co c 0 (RightTranslationOperator₂ g φ0) (dg t) ≠ 0 := by
    rw [hrt1, (hco1 k' f.n c).rt 0 φ0 g (dg t)]
    exact hg
  obtain ⟨M', φ', hMd', hin', hlev', hsm', hco'⟩ := hsmooth k' f.n c η S' A (RightTranslationOperator₂ g φ0) (dg t) hin1 hco
  obtain ⟨M, hMd, hle⟩ := small (hbas k) (hbas k') (hq1 k).1 (hq1 k').1 (fun v => (hpl k 0 v).1) X.toExt S S' hS' M' hMd'
  exact ⟨η, M, φ', ⟨hη, hovS ▸ hin', hsm', hMd, lev_mono hlev' hle⟩, hco', hprod⟩
