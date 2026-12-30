import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.Factorization
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace ArtinGaloisProofs.InertIntegrandFactorisation

theorem ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.hIntSplitI_holds : ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HIntSplitI := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace.HIntSplitI
  intro k _ _ k' L K _ _ hS T gc g n O κ Tw S r hr v h D D' hD hD' hDD
  have hw0 : (g.Qi v h).w = v.1 := (g.hi v h).1
  have hne : ∀ u : (places k).V, u ≠ v → u.1 ≠ (g.Qi v h).w := fun u hu e => hu (Subtype.ext (e.trans hw0))
  refine ⟨GfI S r v h D, ?_, ?_, fun a b => ⟨main_eq S hr v h D hD a b, ?_⟩⟩
  · intro a b b' hb1 hb2
    have h1 : ∀ p, AdelesAgreeOffPlace (g.Qi v h).w (b.1 p).1 (b'.1 p).1 := fun p => adelesAgreeOffPlace_of_agreeAwayFromPlace g v h (hb1 p)
    have h2 : ∀ p, AdelesAgreeOffPlace (g.Qi v h).w (b.2 p) (b'.2 p) := fun p => adelesAgreeOffPlace_of_agreeAwayFromPlace g v h (hb2 p)
    have hX : GroupAgreeOffPlace (g.Qi v h).w (IntegrandEvaluationPoint g (2 * n + 1) r a b) (IntegrandEvaluationPoint g (2 * n + 1) r a b') :=
      GroupAgreeOffPlace.act g (conj_inert g v h) _ ((GroupAgreeOffPlace.refl _).mul (groupAgreeOffPlace_adelicUnipotent g b b' h1 h2))
    have hP : (∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b)) =
        ∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b') :=
      finprod_congr fun u => finprod_congr fun hu => fac_congr D u (hX.2 u.1 (hne u hu))
    unfold GfI
    rw [Φa_congr S hX.1, rest_eq g b b' h1 h2, hP]
  · intro w hw y a
    rw [Tv_eq_singleton_of_not_split g v h, Finset.mem_singleton] at hw
    subst hw
    funext b
    have hr' : r ≤ 2 * n + 1 := by omega
    have ha : GroupAgreeOffPlace (g.Qi v h).w (a * RamanujanSelberg.finitePlaceEmbedding (g.Qi v h).w y) a := by
      have := (GroupAgreeOffPlace.refl a).mul (groupAgreeOffPlace_finiteEmbedding_one (w0 := (g.Qi v h).w) y)
      rwa [mul_one] at this
    have hX : GroupAgreeOffPlace (g.Qi v h).w (IntegrandEvaluationPoint g (2 * n + 1) r (a * RamanujanSelberg.finitePlaceEmbedding (g.Qi v h).w y) b) (IntegrandEvaluationPoint g (2 * n + 1) r a b) :=
      GroupAgreeOffPlace.act g (conj_inert g v h) _ ((groupAgreeOffPlace_adelicCorner hr' ha).mul (GroupAgreeOffPlace.refl _))
    have hP : (∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r (a * RamanujanSelberg.finitePlaceEmbedding (g.Qi v h).w y) b)) =
        ∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b) :=
      finprod_congr fun u => finprod_congr fun hu => fac_congr D u (hX.2 u.1 (hne u hu))
    unfold GfI
    rw [Φa_congr S hX.1, hP]
  · have hP : (∏ᶠ (u) (_ : u ≠ v), fac D' u (IntegrandEvaluationPoint g (2 * n + 1) r a b)) =
        ∏ᶠ (u) (_ : u ≠ v), fac D u (IntegrandEvaluationPoint g (2 * n + 1) r a b) :=
      finprod_congr fun u => finprod_congr fun hu => (fac_At (hDD u hu) _).symm
    rw [main_eq S hr v h D' hD' a b]
    unfold GfI
    rw [hP]
