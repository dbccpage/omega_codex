import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.SliceClasses
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalCancellation.SplitAndInert
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceClassKernel
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section defs
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
def MirabolicInvariantSplit {G : Glob F k} (Q : QS G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) : Prop :=
  ∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
    (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
    (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
    Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂
def SplitLevelCompatible₂ {G : Glob F k} (Q : QS G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ) : Prop :=
  ∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
    (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
    (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
    (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
      E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
      ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)
def MirabolicInvariantInert {G : Glob F k} (Q : QL G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) : Prop :=
  ∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
    Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁
def InertLevelCompatible₂ {G : Glob F k} (Q : QL G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : ArtinGalois.EllipticWhittakerLocal.Fam Q m Φ) : Prop :=
  ∀ o (g₀ p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧
      (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = Q.ul (m + 1) p'.val) →
    E.W o (g₀ * p) = E.W o g₀ ∧ ∀ s, Φ (Q.act s p.val) = Φ s
end defs

section pkg
variable {k : Fld} [NumberField k] [IsCMField k]
def SplitLocalIdentityData (g : GlobalChoices k) (n r' : ℕ) (M : ℝ) (v : (places k).V) (h : (places k).split v) (D D' : FiniteLocalData g n) (St : RamanujanSelberg.RealIsobaricSum k)
    (L L' : ℂ) : Prop :=
  ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1))
    (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1)) (ω₁ ω₂ : (g.Qs v h).x.Kˣ →* ℂˣ)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K)) (N : ℕ) (cf : Fin N → ℂ)
    (W₁ W₂ : Fin N → (g.Qs v h).x.G (r' + 1) → ℂ) (Li Li' : Fin N → ℂ)
    (ω ω' : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)) (E' : SplitWhittakerFamily (g.Qs v h) (2 * n) (D'.Φs v h)),
    LocalCorrespondence.IsLocalLanglandsData a ε rr ∧ IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) ∧
    IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
    σ₁.Generic ∧ σ₂.Generic ∧ HasExponentsBelowHalf σ₁ ∧ HasExponentsBelowHalf σ₂ ∧ σ₁.IsCentralCharacter ω₁ ∧ σ₂.IsCentralCharacter ω₂ ∧
    V ∈ 𝓝 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    MirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D.Φs v h) ∧ MirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D'.Φs v h) ∧
    (g.Qs v h).Test ω (D.Φs v h) ∧ IsUniformSplitFamily E ∧ SplitLevelCompatible₂ (g.Qs v h) (2 * n) r' V (D.Φs v h) E ∧ IsUnitaryCharacter₂ ω ∧
    (g.Qs v h).Test ω' (D'.Φs v h) ∧ IsUniformSplitFamily E' ∧ SplitLevelCompatible₂ (g.Qs v h) (2 * n) r' V (D'.Φs v h) E' ∧ IsUnitaryCharacter₂ ω' ∧
    (∀ i, W₁ i ∈ σ₁.Wh (g.Qs v h).D.ψ⁻¹ ∧ W₂ i ∈ σ₂.Wh (g.Qs v h).D.ψ ∧
      SpecialD (g.Qs v h).D V (W₁ i) ∧ SpecialD (g.Qs v h).D V (W₂ i) ∧
      HasSum (fun t : ℤ => (g.Qs v h).slice (2 * n + 1) (r' + 1) (D.Φs v h) t (W₁ i) (W₂ i) M) (Li i) ∧
      HasSum (fun t : ℤ => (g.Qs v h).slice (2 * n + 1) (r' + 1) (D'.Φs v h) t (W₁ i) (W₂ i) M) (Li' i)) ∧
    L = ∑ i, cf i * Li i ∧ L' = ∑ i, cf i * Li' i

def InertLocalIdentityData (g : GlobalChoices k) (n r' : ℕ) (M : ℝ) (v : (places k).V) (h : ¬ (places k).split v) (D D' : FiniteLocalData g n)
    (St : RamanujanSelberg.RealIsobaricSum k) (L L' : ℂ) : Prop :=
  ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (ωP : (g.Qi v h).x.Kˣ →* ℂˣ)
    (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K)) (N : ℕ) (cf : Fin N → ℂ)
    (W' : Fin N → (g.Qi v h).x.G (r' + 1) → ℂ) (Li Li' : Fin N → ℂ)
    (ω ω' : (g.Qi v h).x.Kˣ →* ℂˣ) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h))
    (E' : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D'.Φi v h)),
    LocalCorrespondence.IsLocalLanglandsData a ε rr ∧ (g.Qi v h).Lam ε lam ∧ lam ≠ 0 ∧ IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') ∧
    σ'.Generic ∧ HasExponentsBelowHalf σ' ∧ σ'.IsCentralCharacter ωP ∧ V ∈ 𝓝 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    MirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D.Φi v h) ∧ MirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D'.Φi v h) ∧
    (g.Qi v h).Test ω (D.Φi v h) ∧ IsUniformInertFamily E ∧ InertLevelCompatible₂ (g.Qi v h) (2 * n) r' V (D.Φi v h) E ∧ IsUnitaryCharacter₂ ω ∧
    (g.Qi v h).Test ω' (D'.Φi v h) ∧ IsUniformInertFamily E' ∧ InertLevelCompatible₂ (g.Qi v h) (2 * n) r' V (D'.Φi v h) E' ∧ IsUnitaryCharacter₂ ω' ∧
    (∀ i, W' i ∈ σ'.Wh (g.Qi v h).Dx.ψ⁻¹ ∧ SpecialD (g.Qi v h).Dx V (W' i) ∧
      HasSum (fun t : ℤ => (g.Qi v h).slice (2 * n + 1) (r' + 1) (D.Φi v h) t (W' i) M) (Li i) ∧
      HasSum (fun t : ℤ => (g.Qi v h).slice (2 * n + 1) (r' + 1) (D'.Φi v h) t (W' i) M) (Li' i)) ∧
    L = ∑ i, cf i * Li i ∧ L' = ∑ i, cf i * Li' i
end pkg

def SliceClassGlobalKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
    (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (n : ℕ) (O : ℝ) (κ : ℕ) (Tw : Tower2 k)
    (S : Sys T Tw n gc g κ O) (M : ℝ) (r' : ℕ) : Prop :=
  ∀ (P : Finset (places k).V) v (D D' : FiniteLocalData g n), v ∈ P → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ w ≠ v, D.AgreeAtPlace₂ D' w) →
    ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D → ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.Bdd v D' → ∀ c : Cf (base T) (r' + 1),
    ∀ (Sg Sg' : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν ν' : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (d d' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
    HasSummableSliceSpectralData g (r' + 1) (S.Φa * D.Φ) M P Sg ν d → HasSummableSliceSpectralData g (r' + 1) (S.Φa * D'.Φ) M P Sg' ν' d' →
    ∃ (Sg₀ : ValuationSlice k → Finset (RamanujanSelberg.Pl k)) (ν₀ : ValuationSlice k → Measure (ArtinGalois.Pair.Dat k)) (κ₀ LD LD' : ValuationSlice k → ArtinGalois.Pair.Dat k → ℂ),
      SliceSum T P v c Sg ν d Sg₀ ν₀ (fun u x => κ₀ u x * LD u x) ∧
      SliceSum T P v c Sg' ν' d' Sg₀ ν₀ (fun u x => κ₀ u x * LD' u x) ∧
      ∀ u, ∀ᵐ x ∂ν₀ u, ∃ St : RamanujanSelberg.RealIsobaricSum k, IsDatumOfIsobaricSum (Sg₀ u) (r' + 1) St x ∧
        (∀ h : (places k).split v, SplitLocalIdentityData g n r' M v h D D' St (LD u x) (LD' u x)) ∧
        (∀ h : ¬ (places k).split v, InertLocalIdentityData g n r' M v h D D' St (LD u x) (LD' u x))

section lem
variable {k : Fld} [NumberField k] [IsCMField k]

theorem lift_cross {m : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (π : Fin m → Form k) (x : ArtinGalois.Pair.Dat k)
    (a b G : (Fin m → ℝ) → ℂ) (L L' : ℂ)
    (h : ∀ t : Fin m → ℝ, (∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (π a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * Complex.I * j)) * ArtinGalois.Pair.ps (roots (π a).out.1 v) j) → a t * L = b t * L') :
    lift Sg π (fun t => G t * a t) x * L = lift Sg π (fun t => G t * b t) x * L' := by
  unfold lift
  rw [finsum_mem_mul, finsum_mem_mul]
  refine finsum_mem_congr rfl fun t ht => ?_
  linear_combination ((Nat.card {e : Equiv.Perm (Fin m) // π ∘ e = π ∧ t ∘ e = t} : ℂ) * G t) * h t ht

theorem isPt_of {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS}
    {r : ℕ} {c : Cf (base T) r} {t : Fin c.1 → ℝ} {St : RamanujanSelberg.RealIsobaricSum k} {Sg : Finset (RamanujanSelberg.Pl k)} {x : ArtinGalois.Pair.Dat k}
    (hX : IsDatumOfIsobaricSum Sg r St x)
    (ht : ∀ v ∉ Sg, (∀ a, ArtinGalois.Aut.Unr v (c.2.1 a).out.1.φ) ∧ ∀ j, 0 < j → x v j =
      ∑ a, ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (-(t a * Complex.I * j)) * ArtinGalois.Pair.ps (roots (c.2.1 a).out.1 v) j) :
    IsPt c t St := by
  refine ⟨hX.1, hX.2.1, ?_⟩
  have hcof : ∀ᶠ w in Filter.cofinite, w ∉ Sg := Sg.finite_toSet.compl_mem_cofinite
  filter_upwards [hcof] with w hw
  obtain ⟨b, hb, hx⟩ := hX.2.2.2 w hw
  refine ⟨(ht w hw).1, b, hb, fun j hj => ?_⟩
  rw [← hx j]
  exact (ht w hw).2 j hj
end lem


theorem crossIdentity_of_globalKernel {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
    {Tw : Tower2 k} {S : Sys T Tw n gc g κ O} {M : ℝ} {r' : ℕ} (hB : ArtinGalois.BaseChangeLemmaOfInputs.LocalWhittakerBounds₂) (hW : ArtinGalois.AutomorphicHeckeAnalysis.BoundedLocalFactor.PerPlaceLocalIdentityUnitary)
    (hr : 2 * (r' + 1) < 2 * n + 1) (hK : SliceClassGlobalKernel T gc g n O κ Tw S M r') : SliceClassCrossIdentity T gc g n O κ Tw S M (r' + 1) := by
  intro P v D D' hv hD hD' hA hb hb' hM hM' c Sg Sg' ν ν' d d' hok hok'
  obtain ⟨Sg₀, ν₀, κ₀, LD, LD', hs, hs', hloc⟩ := hK P v D D' hv hD hD' hA hb hb' c Sg Sg' ν ν' d d' hok hok'
  refine ⟨Sg₀, ν₀, fun u x => κ₀ u x * LD u x, fun u x => κ₀ u x * LD' u x, hs, hs', fun u => ?_⟩
  filter_upwards [hloc u] with x hx
  obtain ⟨St, hX, hSp, hIn⟩ := hx
  intro G
  apply lift_cross
  intro t ht
  have hpt : IsPt c t St := isPt_of hX ht
  suffices key : MvC T g n (r' + 1) M v D' c t * LD u x = MvC T g n (r' + 1) M v D c t * LD' u x by
    linear_combination κ₀ u x * key
  have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
  by_cases h : (places k).split v
  · obtain ⟨a, ε, rr, σ₁, σ₂, σb, ω₁, ω₂, V, Nn, cf, W₁, W₂, Li, Li', ω, ω', E, E', hL, hP1, hP2, hTr, hg1, hg2, hx1,
      hx2, hc1, hc2, hV, hVc, hVm, hH, hH', hT, hU, hlev, hu, hT', hU', hlev', hu', hWs, hLD, hLD'⟩ := hSp h
    have e1 : MvC T g n (r' + 1) M v D c t = Classical.choose ((hM c t).1 h) := by
      unfold MvC; rw [dif_pos h, dif_pos ((hM c t).1 h)]
    have e2 : MvC T g n (r' + 1) M v D' c t = Classical.choose ((hM' c t).1 h) := by
      unfold MvC; rw [dif_pos h, dif_pos ((hM' c t).1 h)]
    have sp1 := Classical.choose_spec ((hM c t).1 h) St hpt a ε rr hL σ₁ σb σ₂ hP1 hP2 hTr ω E hT hU
    have sp2 := Classical.choose_spec ((hM' c t).1 h) St hpt a ε rr hL σ₁ σb σ₂ hP1 hP2 hTr ω' E' hT' hU'
    obtain ⟨-, hNK, hNKy, -⟩ := g.hs v h
    obtain ⟨cc, M₀, hA55⟩ := (hW _ _ g.G (2 * n) r' hodd hr).2 (g.Qs v h) a ε rr hL hNK hNKy
    obtain ⟨pa, pb, hγ⟩ := hB.l5s _ _ g.G (g.Qs v h) r' σ₁ σ₂ hg1 hg2
    have hci : ∀ i, Li i * Classical.choose ((hM' c t).1 h) = Li' i * Classical.choose ((hM c t).1 h) := by
      intro i
      obtain ⟨hW1, hW2, hsp1, hsp2, hJ, hJ'⟩ := hWs i
      have h1 := hA55 ω (D.Φs v h) E hT hU hu σ₁ σ₂ ω₁ ω₂ hg1 hg2 hx1 hx2 hc1 hc2 V hV hVc hVm hH pa pb hγ hlev
        (W₁ i) hW1 (W₂ i) hW2 hsp1 hsp2
      have h2 := hA55 ω' (D'.Φs v h) E' hT' hU' hu' σ₁ σ₂ ω₁ ω₂ hg1 hg2 hx1 hx2 hc1 hc2 V hV hVc hVm hH' pa pb hγ hlev'
        (W₁ i) hW1 (W₂ i) hW2 hsp1 hsp2
      have hc := cross_split (g.Qs v h) hγ.1 h1 h2 hJ.summable hJ'.summable sp1 sp2
      rw [hJ.tsum_eq, hJ'.tsum_eq] at hc
      exact hc
    rw [e1, e2, hLD, hLD', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination cf i * hci i
  · obtain ⟨a, ε, rr, lam, σ', ωP, V, Nn, cf, W', Li, Li', ω, ω', E, E', hL, hlam, hlam0, hP, hg, hx, hc, hV, hVc,
      hVm, hH, hH', hT, hU, hlev, hu, hT', hU', hlev', hu', hWs, hLD, hLD'⟩ := hIn h
    have e1 : MvC T g n (r' + 1) M v D c t = Classical.choose ((hM c t).2 h) := by
      unfold MvC; rw [dif_neg h, dif_pos ((hM c t).2 h)]
    have e2 : MvC T g n (r' + 1) M v D' c t = Classical.choose ((hM' c t).2 h) := by
      unfold MvC; rw [dif_neg h, dif_pos ((hM' c t).2 h)]
    have sp1 := Classical.choose_spec ((hM c t).2 h) St hpt a ε rr hL σ' hP ω E hT hU
    have sp2 := Classical.choose_spec ((hM' c t).2 h) St hpt a ε rr hL σ' hP ω' E' hT' hU'
    obtain ⟨-, hNK, hNKy, -⟩ := g.hi v h
    obtain ⟨cc, j, M₀, hA55⟩ := (hW _ _ g.G (2 * n) r' hodd hr).1 (g.Qi v h) a ε rr lam hL hlam hNK hNKy
    obtain ⟨pa, pb, hγ⟩ := hB.l5 _ _ g.G (g.Qi v h) r' σ' hg
    have hci : ∀ i, Li i * Classical.choose ((hM' c t).2 h) = Li' i * Classical.choose ((hM c t).2 h) := by
      intro i
      obtain ⟨hWm, hsp, hJ, hJ'⟩ := hWs i
      have h1 := hA55 ω (D.Φi v h) E hT hU hu σ' ωP hg hx hc pa pb hγ V hV hVc hVm hH hlev (W' i) hWm hsp
      have h2 := hA55 ω' (D'.Φi v h) E' hT' hU' hu' σ' ωP hg hx hc pa pb hγ V hV hVc hVm hH' hlev' (W' i) hWm hsp
      have hc' := cross_inert (g.Qi v h) hlam0 hγ.1 h1 h2 hJ.summable hJ'.summable sp1 sp2
      rw [hJ.tsum_eq, hJ'.tsum_eq] at hc'
      exact hc'
    rw [e1, e2, hLD, hLD', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination cf i * hci i

theorem pre7_big (B₁ B₂ : B7)
    (h : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
      (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k) (R n : ℕ) (O : ℝ) (κ : ℕ)
      (Tw : Tower2 k) (S : Sys T Tw n gc g κ O) (M : ℝ) (r : ℕ), R < n → r ∈ Finset.Icc 1 R →
      B₁ k k' L K hS T gc g R n O κ Tw S M r → B₂ k k' L K hS T gc g R n O κ Tw S M r) (H : ForLargeUniformSystems B₁) : ForLargeUniformSystems B₂ := by
  intro k _ _ k' L K _ _ hS T gc hb g R
  obtain ⟨n₀, h₁⟩ := H k k' L K hS T gc hb g R
  refine ⟨max n₀ (R + 1), fun n hn O => ?_⟩
  obtain ⟨M₁, h₁⟩ := h₁ n (le_of_max_le_left hn) O
  refine ⟨M₁, fun M₀ hM => ?_⟩
  obtain ⟨κ₀, h₁⟩ := h₁ M₀ hM
  exact ⟨κ₀, fun κ hκ Tw hTw S M hU hM1 hM2 r hr => h k k' L K hS T gc g R n O κ Tw S M r
    (by have := le_of_max_le_right hn; omega) hr (h₁ κ hκ Tw hTw S M hU hM1 hM2 r hr)⟩


end ArtinGaloisProofs.SliceClassKernel
