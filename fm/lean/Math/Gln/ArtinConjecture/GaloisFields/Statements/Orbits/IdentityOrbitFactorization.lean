import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Fg
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8

variable {k : Fld} [NumberField k] [IsCMField k]

def singleTerm₂ (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : RamanujanSelberg.Ad k :=
  (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w y)

def iInf (r : InfinitePlace k → ℝ) : RamanujanSelberg.Ad k :=
  (fun w => (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm
    (Complex.I * r w), 0)

abbrev Tr (N : ℕ) : Type := QL.InertMiddleCoordinates N 0

def uM (g : GlobalChoices k) (N : ℕ) (b : Tr N → AntiInvariantAdeles g.c) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j then (b ⟨(i, j), h, Nat.zero_le _, by simp⟩).1 else 0)

def uI (N : ℕ) (r : Tr N → InfinitePlace k → ℝ) : RamanujanSelberg.G k N :=
  GlobalChoices.un (of fun i j => if i = j then 1 else if h : i < j then iInf (r ⟨(i, j), h, Nat.zero_le _, by simp⟩) else 0)

def ArchimedeanIdentityIntegral (g : GlobalChoices k) (N : ℕ) (Φa : RamanujanSelberg.G k N → ℂ) : ℂ :=
  ∫ r : Tr N → InfinitePlace k → ℝ, Φa (g.act 1 (uI N r)) * ((g.Z N).χ (uI N r))⁻¹

def LocalWhittakerValueAtOne (g : GlobalChoices k) (n : ℕ) (D : FiniteLocalData g n) (v : (places k).V) : ℂ :=
  if h : (places k).split v then (g.Qs v h).SplitWhittakerOfTestFunction (D.Φs v h) 1 1 else (g.Qi v h).InertWhittakerOfTestFunction (D.Φi v h) 1

def loc (g : GlobalChoices k) (n : ℕ) (D : FiniteLocalData g n) (v : (places k).V) (s : RamanujanSelberg.G k (2 * n + 1)) : ℂ :=
  if h : (places k).split v then D.Φs v h (cpt (g.Qs v h).w s).val else D.Φi v h (cpt (g.Qi v h).w s).val

def TestAt (g : GlobalChoices k) (n : ℕ) (D : FiniteLocalData g n) (v : (places k).V) : Prop :=
  (∀ h, ∃ ω, (g.Qs v h).Test ω (D.Φs v h)) ∧ ∀ h, ∃ ω, (g.Qi v h).Test ω (D.Φi v h)

def StdAt (g : GlobalChoices k) (n : ℕ) (D : FiniteLocalData g n) (v : (places k).V) : Prop :=
  ∀ s, g.InAdelicSymmetricSpace s → (cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → loc g n D v s = 1) ∧ (loc g n D v s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ,
    z.val * g.c z.val = 1 ∧ cpt v.1 (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO v.1 _ ∧
      cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s) ∈ RamanujanSelberg.KO (conjOf v.1) _)

def ArchOnly {N : ℕ} (Φa : RamanujanSelberg.G k N → ℂ) : Prop := ∀ s s', (∀ w, cI w s = cI w s') → Φa s = Φa s'

def FactGen : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ),
  ∃ (cg : ℂ) (c : (places k).V → ℂ) (T₀ : Finset (places k).V), cg ≠ 0 ∧ (∀ v, c v ≠ 0) ∧
    (∀ (D : FiniteLocalData g n) v, v ∉ T₀ → TestAt g n D v → StdAt g n D v → c v * LocalWhittakerValueAtOne g n D v = 1) ∧
    ∀ (Φa Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (D : FiniteLocalData g n) (T : Finset (places k).V), T₀ ⊆ T → ArchOnly Φa →
      (∀ s, g.InAdelicSymmetricSpace s → Φ s = Φa s * D.Φ s) → (∀ v ∈ T, TestAt g n D v) → (∀ v ∉ T, StdAt g n D v) →
      g.H (2 * n + 1) 0 Φ ab 1 = cg * ArchimedeanIdentityIntegral g (2 * n + 1) Φa * ∏ v ∈ T, c v * LocalWhittakerValueAtOne g n D v

def complexPlaceAddChar₂ (g : GlobalChoices k) (w : InfinitePlace k) : AddChar ℂ Circle :=
  g.ψ.compAddMonoidHom ((AddMonoidHom.inl (InfiniteAdeleRing k) _).comp
    ((AddMonoidHom.single (fun v : InfinitePlace k => v.Completion) w).comp
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex w)).symm.toAddEquiv.toAddMonoidHom))

def ArchFac : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ)
  (Φa : RamanujanSelberg.G k N → ℂ) (x : ℂ) (Φw : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ),
  (∀ s, Φa s = x * ∏ w, Φw w (cI w s)) → ArchimedeanIdentityIntegral g N Φa = x * ∏ w, WPhiInf (complexPlaceAddChar₂ g w) (Φw w)

def RankZeroKernelUnipotentIntegral : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ),
  g.H N 0 Φ ab 1 = ∫ b : Tr N → AntiInvariantAdeles g.c, Φ (g.act 1 (uM g N b)) * ((g.Z N).χ (uM g N b))⁻¹ ∂Measure.pi fun _ => g.μm

def ConjLoc : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k),
  (∀ y : InfiniteAdeleRing k, g.c (y, 0) = (fun w =>
    (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm
      ((starRingEnd ℂ) (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex w) (y w))), 0)) ∧
  (∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) ∧
  (∀ w : RamanujanSelberg.Pl k, ∃ τ : (conjOf w).adicCompletion k →+* w.adicCompletion k, Continuous τ ∧ (∀ y, ‖τ y‖ = ‖y‖) ∧
    (∀ a : k, τ (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) ∧
    ∀ x : RamanujanSelberg.Ad k, (g.c x).2 w = τ (x.2 (conjOf w))) ∧
  (∀ v h (x : RamanujanSelberg.Ad k), (g.c x).2 (g.Qi v h).w = (g.Qi v h).σ (x.2 (g.Qi v h).w)) ∧
  ∀ x, g.ψ (g.c x) = (g.ψ x)⁻¹

def IsIntegralAbovePlace (v : (places k).V) (x : RamanujanSelberg.Ad k) : Prop := ‖x.2 v.1‖ ≤ 1 ∧ ‖x.2 (conjOf v.1)‖ ≤ 1

def componentAbovePlace (v : (places k).V) (x : RamanujanSelberg.Ad k) : RamanujanSelberg.Ad k :=
  if conjOf v.1 = v.1 then singleTerm₂ v.1 (x.2 v.1) else singleTerm₂ v.1 (x.2 v.1) + singleTerm₂ (conjOf v.1) (x.2 (conjOf v.1))

def LocalComponentIntegral (g : GlobalChoices k) (ι : Type) [Fintype ι] (v : (places k).V) (F : (ι → RamanujanSelberg.Ad k) → ℂ) : ℂ :=
  if h : (places k).split v then
    ∫ y : ι → (g.Qs v h).x.K, F (fun a => singleTerm₂ (g.Qs v h).w (y a) - g.c (singleTerm₂ (g.Qs v h).w (y a)))
      ∂Measure.pi fun _ => (g.Qs v h).D.dx
  else
    ∫ b : ι → (g.Qi v h).y.K, F (fun a => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a)))
      ∂Measure.pi fun _ => (g.Qi v h).Dy.dx

def AntiInvariantAdelicFubini : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (ι : Type) [Fintype ι],
  ∃ (C : ℂ) (c : (places k).V → ℂ) (T₀ : Finset (places k).V), C ≠ 0 ∧ (∀ v, c v ≠ 0) ∧
    (∀ v ∉ T₀, c v * LocalComponentIntegral g ι v (fun x => if ∀ a, IsIntegralAbovePlace v (x a) then 1 else 0) = 1) ∧
    ∀ (T : Finset (places k).V) (f : (ι → AntiInvariantAdeles g.c) → ℂ) (fI : (ι → RamanujanSelberg.Ad k) → ℂ)
      (fv : (places k).V → (ι → RamanujanSelberg.Ad k) → ℂ), T₀ ⊆ T →
      (∀ v ∈ T, ∀ h : (places k).split v, Measurable fun y : ι → (g.Qs v h).x.K =>
        fv v (fun a => singleTerm₂ (g.Qs v h).w (y a) - g.c (singleTerm₂ (g.Qs v h).w (y a)))) →
      (∀ v ∈ T, ∀ h : ¬ (places k).split v, Measurable fun b : ι → (g.Qi v h).y.K =>
        fv v (fun a => singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a)))) →
      (∀ b : ι → AntiInvariantAdeles g.c, f b = if ∀ v ∉ T, ∀ a, IsIntegralAbovePlace v (b a).1 then
        fI (fun a => ((b a).1.1, 0)) * ∏ v ∈ T, fv v (fun a => componentAbovePlace v (b a).1) else 0) →
      ∫ b, f b ∂Measure.pi (fun _ => g.μm) =
        C * (∫ r : ι → InfinitePlace k → ℝ, fI (fun a => iInf (r a))) * ∏ v ∈ T, c v * LocalComponentIntegral g ι v (fv v)

def cay {K : Type} [Field K] {N : ℕ} (y : QL.Tri N → K) : QL.Tri N → K :=
  fun p => ((QL.uT0 (-y))⁻¹ * QL.uT0 y) p.1.1 p.1.2

def Cayley : Prop := ∀ (x : LocalCorrespondence.LF) (N : ℕ) (μ : Measure x.K), μ.IsAddHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ F : (QL.Tri N → x.K) → ℂ, ∫ y, F (cay y) ∂Measure.pi (fun _ => μ) = c * ∫ b, F b ∂Measure.pi fun _ => μ

def Supp : Prop := ∀ (x : LocalCorrespondence.LF) (N : ℕ) (y : QL.Tri N → x.K) (z : x.K), ‖(2 : x.K)‖ = 1 →
  (∀ i j, ‖(z • ((QL.uT0 y)⁻¹ * QL.uT0 (-y))) i j‖ ≤ 1) → (∀ i j, ‖(z • ((QL.uT0 y)⁻¹ * QL.uT0 (-y)))⁻¹ i j‖ ≤ 1) →
  ∀ p, ‖y p‖ ≤ 1

end ArtinGalois.AutomorphicHeckeAnalysis.Fg
