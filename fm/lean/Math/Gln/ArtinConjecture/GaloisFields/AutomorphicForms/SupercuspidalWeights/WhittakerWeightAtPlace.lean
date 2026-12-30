import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.WeightAtPlace
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.WhittakerWeightAtPlace
open ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGaloisProofs.PureDataAtPlaces

theorem testData_pure {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants}
    {g : ArtinGalois.SliceCentralCharacter.GlobalChoices k} {κ : ℕ} {O : ℝ} (S : ArtinGalois.SliceCentralCharacter.Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw) :
    ∃ f, ArtinGalois.AutomorphicHeckeAnalysis.L8.IsUniformPureDatum T Tw n gc g i f (S.Φf i 0) (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi := by
  obtain ⟨-, x, hx⟩ := hW
  have hE : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := ⟨x, hx⟩
  have hoff : ArtinGalois.SliceCentralCharacter.IsSupportedOffS T Tw n gc 0 := by intro p hp; simp at hp
  have hD : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D := by
    have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = hE.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0; rw [dif_pos hE]
    have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hE.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hE]
    rw [h1, h2]
    obtain ⟨D, hD, -⟩ := hE.choose_spec.2.2.2.2.2.2 i 0 hoff
    exact ⟨D, hD⟩
  have hDs : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW; rw [dif_pos hD]; exact hD.choose_spec
  obtain ⟨f, -, -, hP, -⟩ := hDs
  exact ⟨f, hP⟩

theorem place (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hSL : ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc) (hST : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) (hSch : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.SchurS)
    {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants}
    {g : ArtinGalois.SliceCentralCharacter.GlobalChoices k} {κ : ℕ} {O : ℝ} (S : ArtinGalois.SliceCentralCharacter.Sys T Tw n gc g κ O) (hN : Tw.N = 2 * n + 1)
    (i : ArtinGalois.PW.Fam Tw)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (f : _)
    (hP : ArtinGalois.AutomorphicHeckeAnalysis.L8.IsUniformPureDatum T Tw n gc g i f (S.Φf i 0) Φs Φi)
    (τ : ArtinGalois.PW.Mem Tw i) (v : (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).S) (h : (ArtinGalois.PW.places k).split v.1)
    {Φb : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v.1 h).x.K → ℂ}
    (E : ArtinGalois.EllipticWhittakerLocal.SplitWhittakerFamily (g.Qs v.1 h) (2 * n) Φb) (o : E.Ω) (hΦ : Φb = (g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o))
    (bv : ℝ) (hbv : (g.Qs v.1 h).Bv Φb (E.τ₁ o) (E.τ₂ o) bv) (hd : (E.τ₁ o).IsDual (E.τ₂ o))
    (hpin : Pin g v.1 h i (E.τ₁ o)) :
    wtS g v.1 h (Φs v.1 h) τ = (bv : ℂ) := by
  have hvW : v.1 ∈ (ArtinGalois.AsaiFamilyMasses.W0 T Tw n gc).S := v.2
  obtain ⟨ω, Ed, -, -, hdd, hif⟩ := hP.2.2.1 v.1 h
  split_ifs at hif with hc
  swap
  · exact (hc hvW).elim
  have hne : Nonempty Ed.Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := Ed.prob.measure_univ
    rw [Set.univ_eq_empty_iff.2 hne, MeasureTheory.measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨od⟩ := hne
  obtain ⟨-, hΦd, hpd⟩ := hif od
  have hvS : v.1.1 ∈ Tw.S := by
    have h2 := hvW
    simp only [ArtinGalois.AsaiFamilyMasses.W0, ArtinGalois.PW.world, ArtinGalois.PW.PlacesOfRealSubfield] at h2
    classical
    exact (Finset.mem_subtype).1 h2
  obtain ⟨b₀, hb₀⟩ := core hT hSL hST hSch g hN τ v.1 h hvS (Ed.τ₁ od) (Ed.τ₂ od) hpd (hdd od)
  obtain ⟨φ₀, hφ₀c, hm₀⟩ := exists_memberForm hN τ
  have hl₀b := hpin τ.1 τ.2.1 φ₀ hφ₀c hm₀
  have hbB : (bv : ℂ) = b₀ := by
    have hbv2 := Eq.mp (congrArg (fun X => (g.Qs v.1 h).Bv X (E.τ₁ o) (E.τ₂ o) (bv : ℂ)) hΦ) hbv
    exact (hb₀ (E.τ₁ o) (E.τ₂ o) φ₀ ⟨hφ₀c, hm₀⟩ hl₀b hd (E.W₁ o) (E.wh o).1 (E.W₂ o) (E.wh o).2
      (E.one o).1 (E.one o).2).2 _ hbv2
  have hl₀d := hpd τ.1 τ.2.1 φ₀ hφ₀c hm₀
  unfold wtS
  split_ifs with hex
  · obtain ⟨φ, σ₁, σ₂, hmφ, hl, hd', hbv'⟩ := hex.choose_spec
    obtain ⟨hφc, hmφ'⟩ := hmφ
    have i1 : σ₁.Iso (Ed.τ₁ od) := loc_iso hT ⟨2 * n + 1, Nat.succ_pos _, φ, hφc⟩ _ hl (hpd τ.1 τ.2.1 φ hφc hmφ')
    have i2 : σ₂.Iso (Ed.τ₂ od) := iso_symm (dual_uniq hT (hdd od) (iso_dual i1 hd'))
    have hbv2 : (g.Qs v.1 h).Bv ((g.Qs v.1 h).SplitTestFunctionOfWhittaker (Ed.W₁ od) (Ed.W₂ od)) σ₁ σ₂ hex.choose :=
      Eq.mp (congrArg (fun X => (g.Qs v.1 h).Bv X σ₁ σ₂ hex.choose) hΦd) hbv'
    have hw1 : Ed.W₁ od ∈ σ₁.Wh (g.Qs v.1 h).D.ψ := by rw [whittakerModel_eq_of_iso₂ i1]; exact (Ed.wh od).1
    have hw2 : Ed.W₂ od ∈ σ₂.Wh (g.Qs v.1 h).D.ψ⁻¹ := by rw [whittakerModel_eq_of_iso₂ i2]; exact (Ed.wh od).2
    rw [(hb₀ σ₁ σ₂ φ ⟨hφc, hmφ'⟩ hl hd' _ hw1 _ hw2 (Ed.one od).1 (Ed.one od).2).2 _ hbv2, hbB]
  · exfalso
    apply hex
    refine ⟨b₀, φ₀, Ed.τ₁ od, Ed.τ₂ od, ⟨hφ₀c, hm₀⟩, hl₀d, hdd od, ?_⟩
    refine Eq.mpr (congrArg (fun X => (g.Qs v.1 h).Bv X (Ed.τ₁ od) (Ed.τ₂ od) (b₀ : ℂ)) hΦd) ?_
    exact (hb₀ _ _ φ₀ ⟨hφ₀c, hm₀⟩ hl₀d (hdd od) _ (Ed.wh od).1 _ (Ed.wh od).2 (Ed.one od).1 (Ed.one od).2).1

end ArtinGaloisProofs.WhittakerWeightAtPlace
