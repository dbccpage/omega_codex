import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSlices
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Defs
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGalois.SliceCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : Fld} [NumberField k] [IsCMField k]
instance instMeasurableSpaceAdSubtypeQbMemFld : MeasurableSpace (RamanujanSelberg.Ad k) := borel _
def AntiInvariantAdeles (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) : AddSubgroup (RamanujanSelberg.Ad k) := AddSubgroup.closure {x | c x = -x}
def kA (k : Fld) [NumberField k] : AddSubgroup (RamanujanSelberg.Ad k) := (algebraMap k (RamanujanSelberg.Ad k)).toAddMonoidHom.range
variable (k) in
structure GlobalChoices where
  c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k
  hc : IsConj c
  G : Glob (maximalRealSubfield k) k
  hG : ∀ a, G.c.σ a = IsCMField.complexConj k a
  Z : ∀ r, Fix k r
  ψ : AddChar (RamanujanSelberg.Ad k) Circle
  hψ : (∀ r, (Z r).ψ = ψ) ∧ ∀ x, c x = x → ψ x = 1
  μ : Measure (RamanujanSelberg.Ad k)
  hμ : μ.IsAddHaarMeasure ∧ ∃ D, IsAddFundamentalDomain (kA k) D μ ∧ μ D = 1
  μm : Measure (AntiInvariantAdeles c)
  hμm : μm.IsAddHaarMeasure ∧ ∃ D, IsAddFundamentalDomain ((kA k).addSubgroupOf (AntiInvariantAdeles c)) D μm ∧ μm D = 1
  Qs : ∀ v : (places k).V, (places k).split v → QS G
  Qi : ∀ v : (places k).V, ¬ (places k).split v → QL G
  hs : ∀ v h, (Qs v h).w = v.1 ∧ IsCompactMeasureNormalized (Qs v h).D ∧ IsCompactMeasureNormalized (Qs v h).Dy ∧ ∀ y, (Qs v h).D.ψ y =
    ψ (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) (Qs v h).w y)
  hi : ∀ v h, (Qi v h).w = v.1 ∧ IsCompactMeasureNormalized (Qi v h).Dx ∧ IsCompactMeasureNormalized (Qi v h).Dy ∧ ∀ y, (Qi v h).Dx.ψ y =
    ψ (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) (Qi v h).w y)
namespace GlobalChoices
variable (g : GlobalChoices k) {N : ℕ}
def bar (x : RamanujanSelberg.G k N) : RamanujanSelberg.G k N := GeneralLinearGroup.map g.c.toRingHom x
def InAdelicSymmetricSpace (s : RamanujanSelberg.G k N) : Prop := s * g.bar s = 1
def act (s x : RamanujanSelberg.G k N) : RamanujanSelberg.G k N := x⁻¹ * s * g.bar x
def RationalSymmetricSpaceModCenter (N : ℕ) : Type := Quot fun s s' : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} =>
  ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1
def θ (Φ : RamanujanSelberg.G k N → ℂ) (x : RamanujanSelberg.G k N) : ℂ := ∑' s : g.RationalSymmetricSpaceModCenter N, Φ (g.act s.out.1.1 x)
def un (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : RamanujanSelberg.G k N := if h : IsUnit M then h.unit else 1
def H (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (ab : RamanujanSelberg.G k r → ℝ) (a : RamanujanSelberg.G k r) : ℂ := (ab a : ℂ) ^ (((N : ℂ) - r - 1) / 2) *
  ∫ b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k),
    let u : RamanujanSelberg.G k N := un (of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0)
    Φ (g.act (un ((blockSwapMatrix N r).map (algebraMap k _)))
      (un (of fun i j => if h : i.val < r ∧ j.val < r then a.val ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0) * u)) *
      ((g.Z N).χ u)⁻¹ ∂((Measure.pi fun _ => g.μm).prod (Measure.pi fun _ => g.μ))
end GlobalChoices
variable {N r : ℕ}
def cI (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) ℂ :=
  s.val.map fun a => ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w) (a.1 w)
def localAbsDet (a : RamanujanSelberg.G k r) (w : RamanujanSelberg.Pl k) : ℝ := ‖(cpt w a).val.det‖
def ab (a : RamanujanSelberg.G k r) : ℝ := (∏ᶠ w, localAbsDet a w) * ∏ w, ‖(cI w a).det‖ ^ 2
abbrev ValuationSlice (k : Fld) [NumberField k] [IsCMField k] : Type := (places k).V →₀ ℤ
def avF (a : RamanujanSelberg.G k r) (v : (places k).V) : ℝ := if (places k).split v then localAbsDet a v.1 * localAbsDet a (conjOf v.1) else localAbsDet a v.1
def ValuationSlice.Q (t : ValuationSlice k) : ℝ := t.prod fun v m => (RamanujanSelberg.q v.1) ^ m
def slice (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (t : ValuationSlice k) (a : RamanujanSelberg.G k r) : ℂ :=
  if ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v) then g.H N r Φ ab a * (ab a : ℂ) ^ (M : ℂ) else 0
def GeometricRankTerm (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) : ℂ := (g.Z r).WhittakerCoefficientAt ((g.Z r).P (g.H N r Φ ab)) 1
structure Size (g : GlobalChoices k) (Φ : RamanujanSelberg.G k N → ℂ) (B : ℝ) (L : ℕ) (y : ℕ → ℝ) : Prop where
  pos : 0 < L
  sup : ∀ s, g.InAdelicSymmetricSpace s → ‖Φ s‖ ≤ B
  lev : ∀ s, g.InAdelicSymmetricSpace s → Lev L fun x => Φ (g.act s x)
  supp : ∀ s, g.InAdelicSymmetricSpace s → Φ s ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧ ∀ w i j,
    Valued.v ((L : w.adicCompletion k) * (cpt w (RamanujanSelberg.blockScalarDiagonal N z * s)).val i j) ≤ 1
  minor : ∀ s, g.InAdelicSymmetricSpace s → Φ s ≠ 0 → ∀ (r : ℕ) (h : r ≤ N), 1 ≤ r → 2 * r < N → (∀ w, ArtinGalois.KA.lowMinor (cpt w s).val r h ≠ 0) →
    ∀ T : Finset (RamanujanSelberg.Pl k), (∀ w ∈ T, conjOf w ∈ T) → (∀ w, (L : 𝓞 k) ∈ w.asIdeal → w ∈ T) →
      ∏ w ∈ T, ‖ArtinGalois.KA.lowMinor (cpt w s).val r h‖ ≤ y r
def Arch (l : (k →+* ℂ) → Multiset ℤ) (κ : ℕ) (Φa : RamanujanSelberg.G k N → ℂ) : Prop :=
  ∃ (x : ℂ) (Φ v : InfinitePlace k → Matrix (Fin N) (Fin N) ℂ → ℂ), (∀ s, Φa s = x * ∏ w, Φ w (cI w s)) ∧ ∀ w,
    (∃ m : Fin N → ℤ, StrictMono m ∧ Finset.univ.val.map m = l w.embedding ∧ IsInPrincipalSeries m (v w)) ∧ IsUnitaryGroupFinite (v w) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v w) {a | IsUnit a.det} ∧
    (∃ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ ∧ μ.IsMulRightInvariant ∧ ∀ a, IsUnit a.det →
      Φ w (a⁻¹ * a.map star) = ∫ o, v w ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * a) ∂μ) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map star = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ w ((1 + Y)⁻¹ * s * (1 + Y).map star)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))
def IsUnramifiedWithPowerSums {x : LocalCorrespondence.LF} (σ : LocalCorrespondence.Irr x N) (p : ℕ → ℂ) : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → (r x N σ).Unr ∧
  ∀ (w : x.W) (m : ℕ), LocalCorrespondence.LF.deg w = -m → 0 < m → (r x N σ).tr w = p m
variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
def Pure (i : ArtinGalois.PW.Fam Tw) (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ) (Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  let W := W0 T Tw n gc
  ∃ (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ),
    (∀ s, g.InAdelicSymmetricSpace s → Φ s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) ∧
    (∀ᶠ v in cofinite, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) = 1) ∧
    (∀ v h, ∃ (ω : _) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
      if v ∈ W.S then (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
          Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o))
      else ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) ∧
    ∀ v h, ∃ (ω : _) (E : EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (Φi v h)), (g.Qi v h).Test ω (Φi v h) ∧
      ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace
structure Sys (κ : ℕ) (O : ℝ) where
  Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ
  Φf : ArtinGalois.PW.Fam Tw → ((places k).P →₀ ℕ) → RamanujanSelberg.G k (2 * n + 1) → ℂ
  arch : Arch Tw.l κ Φa
  pure : ∀ i μ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) → ∃ f, (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => (W0 T Tw n gc).x i p x) μ) ∧
    (∀ᶠ v in cofinite, f v = 1) ∧ Pure T Tw n gc g i f (Φf i μ)
  size : ∃ C : ℝ, ∀ i μ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) → ∃ Lv : ℕ, (Lv : ℝ) ≤ C * (Tw.X i.1 * len μ) ^ O ∧
    Size g (Φf i μ) (C * (Tw.X i.1 * len μ) ^ O) Lv fun r => C * len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))
  levelBound₂ : ∀ R : ℕ, ∃ C : ℝ, ∀ i, ∀ r ≤ R, r ≤ n → ∃ Lv : ℕ, 0 < Lv ∧ (Lv : ℝ) ≤ C * Tw.T i.1 ^ (Module.finrank ℚ k * r) ∧ ∀ s (u : RamanujanSelberg.G k r), g.InAdelicSymmetricSpace s →
    (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
    (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (Lv : v.adicCompletion k)) →
    Φf i 0 (g.act s (GlobalChoices.un (of fun a b => if h : a.val < r ∧ b.val < r then u.val ⟨a, h.1⟩ ⟨b, h.2⟩ else if a = b then 1 else 0))) = Φf i 0 s
  hk : ∃ t : RamanujanSelberg.G k (2 * n + 1), (∀ w ∈ Tw.S, cpt w t = 1) ∧ (∀ a b, (t.val a b).1 = if a = b then 1 else 0) ∧ ∀ i,
    (∀ s, g.InAdelicSymmetricSpace s → ∀ w ∉ Tw.S, ∀ x ∈ RamanujanSelberg.KO w _, Φf i 0 (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹)) = Φf i 0 s) ∧
    ∀ μ, (∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S) → ∃ (J : ℕ) (c : Fin J → ℂ)
      (l : Fin J → List (Σ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k))), (∀ j, ∀ p ∈ l j, p.1 ∉ Tw.S) ∧
      (∀ a : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ, (∀ w b, a w b ≠ 0) → ∑ j, c j * ((l j).map fun p => sphericalHeckeEigenvalue₂ p.1 (a p.1) p.2).prod =
        mono (fun p => (∑ b, a (wOf p) b ^ deg p - mu p) / (Real.sqrt (deg p) : ℂ)) μ) ∧
      ∀ s, g.InAdelicSymmetricSpace s → Φf i μ s =
        ∑ j, c j * (l j).foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (fun x => Φf i 0 (g.act s (x * t⁻¹))) t
  norm : ∀ i, g.H (2 * n + 1) 0 (Φa * Φf i 0) ab 1 = 1
variable {T Tw n gc g} {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O)
def Sys.Φ (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) : RamanujanSelberg.G k (2 * n + 1) → ℂ := S.Φa * S.Φf i μ
def IsSupportedOffS (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (μ : (places k).P →₀ ℕ) : Prop :=
  ∀ p ∈ μ.support, pl p ∉ (W0 T Tw n gc).S
def mon (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ) :
    (W0 T Tw n gc).K → ℂ := fun x => mono (fun p => (W0 T Tw n gc).x i p x) μ
def Sys.HasSpectralMasses (G : GeometricSideData Tw n) : Prop := ∀ i,
  ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 = ∑ᶠ τ : Mem Tw i, G.m i τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2
def lift {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (F : (Fin m → ℝ) → ℂ) (x : ArtinGalois.Pair.Dat k) : ℂ :=
  ∑ᶠ t ∈ {t : Fin m → ℝ | ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j},
    (Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) * F t
def IsLam (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (M : ℝ) (Λ : ConfigurationMeasure k) : Prop :=
  ∃ (Sg : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    (∀ t, (g.Z r).Unr (Sg t) ∧ (g.Z r).InPoincareClosure (Sg t) ((g.Z r).P (slice g N r Φ M t)) ∧
      (g.Z r).IsWhittakerSpectralMeasure (Sg t) ((g.Z r).P (slice g N r Φ M t)) (ν t) (d t)) ∧ ∑' t, ν t Set.univ < ⊤ ∧
    ∀ (m : ℕ) (π : Fin m → Form k), ∑ a, (π a).out.1.n = r → ∀ F : (Fin m → ℝ) → ℂ, Measurable F → (∃ B, ∀ t, ‖F t‖ ≤ B) →
      HasSum (fun t => ∫ x, lift (Sg t) π F x * d t x ∂ν t) (∫ t, F t * Λ.d π t ∂Λ.ν π)
def ForallGlobalChoices (P : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ), Prop) : Prop :=
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ g n O, 1 ≤ n → P k k' L K hS T gc g n O
def GlEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → Nonempty (GlobalChoices k)
def SysEx : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) n, 1 ≤ n → ∃ (O : ℝ) (κ₀ : ℕ), ∀ (κ : ℕ) (Tw : Tower2 k),
  Tw.N = 2 * n + 1 → κ₀ ≤ κ → κ ≤ Tw.Gap → Nonempty (Sys T Tw n gc g κ O)
def SpectralSideExpansion : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ∃ m : ∀ i, Mem Tw i → ℂ, ∀ i μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
    ∑ᶠ τ : Mem Tw i, m i τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2
def OrbitDecomposition₄ : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
    (∫ x, mon T Tw n gc i μ x ∂(W0 T Tw n gc).μK) + ∑ r ∈ Finset.Icc 1 n, GeometricRankTerm g _ r (S.Φ i μ)
def SliceN : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n j : ℕ), BaseField k → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n,
    (∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 → (y r)⁻¹ ≤ t.Q ∧ ∃ (L' : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)), 0 < L' ∧ (L' : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O' ∧
      (g.Z r).Unr Sg ∧ (g.Z r).InPoincareClosure Sg ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧ Lev L' ((g.Z r).P (slice g _ r (Φa * Φf) M t)) ∧
      (g.Z r).Sob j (C * B * (Lv * max 1 t.Q) ^ O' * t.Q ^ (-M)) ((g.Z r).P (slice g _ r (Φa * Φf) M t))) ∧
    (∀ x ≥ (1 : ℝ), {t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.Finite ∧
      ({t : ValuationSlice k | slice g _ r (Φa * Φf) M t ≠ 0 ∧ t.Q ≤ x}.ncard : ℝ) ≤ C * (Lv * x) ^ O') ∧
    HasSum (fun t : ValuationSlice k => (g.Z r).WhittakerCoefficientAt ((g.Z r).P (slice g _ r (Φa * Φf) M t)) 1) (GeometricRankTerm g _ r (Φa * Φf))
def LamN : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ → ∃ C : ℝ, ∀ i μ, IsSupportedOffS T Tw n gc μ → ∀ r ∈ Finset.Icc 1 n,
    ∃ Λ : ConfigurationMeasure k, IsLam g _ r (S.Φ i μ) M Λ ∧
      HasSum (fun c : Cf (base T) r => ((c.1.val.factorial : ℂ))⁻¹ * ∫ t, Λ.d c.2.1 t ∂Λ.ν c.2.1) (GeometricRankTerm g _ r (S.Φ i μ)) ∧
      ∑' c : Cf (base T) r, Λ.ν c.2.1 Set.univ ≤
        ENNReal.ofReal (C * (Tw.X i.1 * len μ) ^ O' * (len μ * Tw.T i.1 ^ (-(r * (2 * n + 1 - r) : ℝ))) ^ M)
def L4N : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ n O, R ≤ n → ∃ O' M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ → ∃ K₁ : ℝ, ∀ i,
    ∀ r ∈ Finset.Icc 1 R, ∀ Λ : ConfigurationMeasure k, IsLam g _ r (S.Φ i 0) M Λ →
      ∑' c : Cf (base T) r, ∫⁻ t, ENNReal.ofReal (Cc c.2.1 t ^ (η * M) * ‖Λ.d c.2.1 t‖) ∂Λ.ν c.2.1 ≤
        ENNReal.ofReal (K₁ * Tw.X i.1 ^ (O' - r * M) * Tw.T i.1 ^ (C * M))
def L7N : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (g : GlobalChoices k) (R : ℕ), ∃ n₀, ∀ n ≥ n₀, ∀ O, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁,
  ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (S : Sys T Tw n gc g κ O) M, M₀ < M → M < 2 * M₀ →
    ∀ r ∈ Finset.Icc 1 R, ∀ i i' μ μ' (Λ Λ' : ConfigurationMeasure k), IsSupportedOffS T Tw n gc μ → IsSupportedOffS T Tw n gc μ' → IsLam g _ r (S.Φ i μ) M Λ →
      IsLam g _ r (S.Φ i' μ') M Λ' → ∀ (c : Cf (base T) r) (F : (Fin c.1 → ℝ) → ℂ), Continuous F → HasCompactSupport F →
      ∫ t, F t * ((∏ a, eps Tw i' (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i' (mon T Tw n gc i' μ') c.2.1 (line M t)) *
          Λ.d c.2.1 t ∂Λ.ν c.2.1 =
        ∫ t, F t * ((∏ a, eps Tw i (c.2.1 a) (line M t a)) * ContinuedMean (W0 T Tw n gc) (th R) i (mon T Tw n gc i μ) c.2.1 (line M t)) *
          Λ'.d c.2.1 t ∂Λ'.ν c.2.1
def MassEstimate : Prop := ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) (G : GeometricSideData Tw n), S.HasSpectralMasses G → Mass T gc G
def Coef : Prop := ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ n, ∃ O C : ℝ, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ i,
  ∃ s : ((W0 T Tw n gc).K → ℂ) →ₗ[ℂ] (((places k).P →₀ ℕ) →₀ ℂ), ∀ l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l,
    (∀ μ ∈ (s f).support, IsSupportedOffS T Tw n gc μ ∧ (len μ : ℝ) ≤ l) ∧ f = (s f).sum (fun μ c => c • mon T Tw n gc i μ) ∧
    (s f).sum (fun _ c => ‖c‖) ≤ C * l ^ O * (W0 T Tw n gc).integralLpNorm 2 f
def GeometricSideAssembly₂ : Prop := Coef → GlEx → SysEx → SpectralSideExpansion → OrbitDecomposition₄ → LamN → L4N → L7N → MassEstimate → L6 → L6H → FamilyFunctionalEquation₃ → Geo
end ArtinGalois.SliceCentralCharacter
