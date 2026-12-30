import Gln.Functoriality.SmallRank.Statements.CMFields.ConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.CuspidalZetaIntegrals
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev G (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
def ul {v : Pl K} (g : GLv (Fin (n + 1)) v) : GLv (Fin n) v := toGL (g.val.submatrix Fin.castSucc Fin.castSucc)
def TypeCongruenceSet {v : Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (r : ℕ) : Set (GLv (Fin (n + 1)) v) := {g | (∃ a ∈ t.J,
  a.val = g.val.submatrix Fin.castSucc Fin.castSucc) ∧ (∀ i : Fin n, ‖g.val i.castSucc (Fin.last n)‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r ∧
    ‖g.val (Fin.last n) i.castSucc‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r) ∧ ‖g.val (Fin.last n) (Fin.last n) - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r}
structure RamifiedLocalData {v : Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (ω : (Fv K v)ˣ →* ℂˣ) (f : ℤ) where
  r : ℕ
  r_pos : 0 < r
  K' : Subgroup (GLv (Fin (n + 1)) v)
  hK : (K' : Set _) = TypeCongruenceSet t r
  op : IsOpen (K' : Set (GLv (Fin (n + 1)) v))
  small : ∀ a : GLv (Fin n) v, (∀ i j, ‖(a.val - 1) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r) → a ∈ t.J ∧ t.χ a = 1
  cen : ∀ e : (Fv K v)ˣ, ‖e.val - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ r → ω e = 1
  w : Bool → GLv (Fin (n + 1)) v → ℂ
  wh : ∀ b u, SymplecticTransfer.UniT u → ∀ g, w b (u * g) = LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (SymplecticTransfer.supA u.val) * w b g
  rk : ∀ b, ∀ k ∈ K', ∀ g, w b (g * k) = (t.χ (ul k))⁻¹ * w b g
  sm : ∀ b, SymplecticTransfer.FSmooth (w b)
  sup : ∀ b, ∃ y, ∀ g, ‖w b g‖ ≤ 1 ∧ (w b g ≠ 0 → ∃ u, ∃ k ∈ K', SymplecticTransfer.UniT u ∧ g = u * y * k)
  sup1 : ∃ x : GLv (Fin n) v, w true (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ x) ≠ 0 ∧ ∀ g, w true g ≠ 0 → ∃ u, ∃ k ∈ K', SymplecticTransfer.UniT u ∧
    g = u * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ x * k
  fe : ∀ (ρ : Rp (GLv (Fin n) v)) l, ρ.Good → t.In ρ l → ∀ W' ∈ Wh ρ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹, ∀ s : ℂ,
    PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (tilde (w false)) (tilde W') (1 - s) =
      (l * (SymplecticTransfer.qv v : ℂ) ^ (1 / 2 - s)) ^ f * PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (w true) W' s
  van : ∀ ρ : Rp (GLv (Fin n) v), ρ.Good → (¬ ∃ l, t.In ρ l) → ∀ W' ∈ Wh ρ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v)⁻¹, ∀ s : ℂ,
    PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (w true) W' s = 0 ∧ PsiJ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) 0 (tilde (w false)) (tilde W') s = 0
def rtF (t : RankinSelbergTheory.GF K (n + 1)) (i : Fin n) : FiniteAdeles₄ K := t.val i.castSucc i.castSucc * (t⁻¹).val i.succ i.succ
def af (x : FiniteAdeles₄ K) : ℝ := ∏ᶠ v, ‖ev v x‖
structure IsGaugeBounded (b : Bool) (W : G K (n + 1) → ℂ) : Prop where
  cont : Continuous W
  wh : ∀ u : G K (n + 1), SymplecticTransfer.UniT (jG u) → ∀ g, W (u * g) = χb K b (SymplecticTransfer.supA (jG u).val) * W g
  lev : ∃ U : Subgroup (RankinSelbergTheory.GF K (n + 1)), IsOpen (U : Set (RankinSelbergTheory.GF K (n + 1))) ∧ Fix U W
  bd : ∃ A : ℕ, ∀ Ω : Set (RankinSelbergTheory.GF K (n + 1)), IsCompact Ω → ∃ L : ℕ, 0 < L ∧ ∀ M : ℕ, ∃ (C : ℝ) (B : ℕ),
    ∀ t g : G K (n + 1), TotallyRealFunctoriality.IsDiagonalAtInfinity t.1 → t.2.val.IsDiag → g.2 ∈ Ω → W (t * g) ≠ 0 →
      (∀ i, (L : FiniteAdeles₄ K) * rtF t.2 i ∈ IntegralFiniteAdeles₃ K) ∧ ‖W (t * g)‖ * TotallyRealFunctoriality.gau A M t.1 * (∏ i, af (rtF t.2 i)) ^ A ≤ C * hI g ^ B
abbrev RationalUnipotentQuotient (K : Type) [Field K] (n : ℕ) := Quotient (QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K))
def ser (W : G K (n + 1) → ℂ) (g : G K (n + 1)) : ℂ := ∑' q : RationalUnipotentQuotient K n, W (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g)
def dualWhittaker₃ (W : G K n → ℂ) (g : G K n) : ℂ := W (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT g)
def AllK (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → P K n
def ExistsRamifiedLocalData : Prop := SimpleTraceFormula.SimpleSupercuspidalProperties → AllK fun K _ _ n => 2 ≤ n → ∀ (v : Pl K) (t : SimpleTraceFormula.SimpleSupercuspidalType v n)
  (ω : (Fv K v)ˣ →* ℂˣ) f, Continuous ω → Nonempty (RamifiedLocalData t ω f)
def Conv : Prop := AllK fun K _ _ n => ∀ b (W : G K (n + 1) → ℂ), IsGaugeBounded b W →
  LocallyUniformAbsConv (fun (q : RationalUnipotentQuotient K n) g => W (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g)) ∧ Continuous (ser W) ∧ HasLocallyUniformModerateGrowth (ser W)
def Unfolding₂ : Prop := AllK fun K _ _ n => ∀ b (W : G K (n + 1) → ℂ), IsGaugeBounded b W → ∀ (μ : Measure (G K n)) D DN, μ.IsHaarMeasure →
  IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain 0 μ DN → ∃ x₀ : ℝ, (∀ σ > x₀, IntegrableOn (fun h => ‖W (em n.le_succ h)‖ * ad h ^ (σ - 1 / 2)) DN μ) ∧
  ∀ φ, Au φ → (∃ B, ∀ h, ‖φ h‖ ≤ B) → ∀ s : ℂ, x₀ < s.re →
    IntegrableOn (fun h => ser W (em n.le_succ h) * φ h * (ad h : ℂ) ^ (s - 1 / 2)) D μ ∧
    ∫ h in D, ser W (em n.le_succ h) * φ h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ =
      ∫ h in DN, W (em n.le_succ h) * PartialWhittakerCoefficient (χb K !b) 1 φ h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ
def MellinInversion : Prop := ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (a b : X → ℂ) (d : X → ℝ) (I : ℂ → ℂ) (x₀ : ℝ),
  Measurable d → (∀ x, 0 < d x) → Differentiable ℂ I → RankinSelbergTheory.Poly I →
  (∀ s : ℂ, x₀ < s.re → Integrable (fun x => a x * (d x : ℂ) ^ (s - 1 / 2)) μ ∧ I s = ∫ x, a x * (d x : ℂ) ^ (s - 1 / 2) ∂μ) →
  (∀ s : ℂ, s.re < -x₀ → Integrable (fun x => b x * (d x : ℂ) ^ (s - 1 / 2)) μ ∧ I s = ∫ x, b x * (d x : ℂ) ^ (s - 1 / 2) ∂μ) →
  ∀ θ : ℝ → ℂ, Continuous θ → HasCompactSupport θ → Integrable (fun x => (a x - b x) * θ (Real.log (d x))) μ ∧
    ∫ x, (a x - b x) * θ (Real.log (d x)) ∂μ = 0
def Spec : Prop := AllK fun K _ _ n => ∀ (f : G K n → ℂ) (v : Pl K) (t : SimpleTraceFormula.SimpleSupercuspidalType v n) (μ : Measure (G K n)) D,
  μ.IsHaarMeasure → IsRationalFundamentalDomain n μ D → Au f → HasLocallyUniformModerateGrowth f → (∃ U : Subgroup (RankinSelbergTheory.GF K n), IsOpen (U : Set (RankinSelbergTheory.GF K n)) ∧ Fix U f) →
  (∀ j ∈ t.J, ∀ h, f (h * finitePlaceEmbeddingGL v j) = (t.χ j)⁻¹ * f h) →
  (∀ π : Cusp K (Fin n), Cen π.1 0 → ∃ 𝒮 : Set (G K n → ℂ), (∃ φ ∈ 𝒮, φ ≠ 0) ∧ ∀ φ ∈ 𝒮, φ ∈ π.1 ∧ IsSmoothBoundedCuspidal φ ∧ (∀ g, SymplecticTransfer.rt g φ ∈ 𝒮) ∧
    ∀ θ : ℝ → ℂ, Continuous θ → HasCompactSupport θ → IntegrableOn (fun h => f h * φ h * θ (Real.log (ad h))) D μ ∧
      ∫ h in D, f h * φ h * θ (Real.log (ad h)) ∂μ = 0) → f = 0
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
structure Dat (k : Fld) [NumberField k] (n : ℕ) where
  S : Finset (AutomorphicTensorProduct.Pl k)
  t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n
  φ : CD S (n + 1)
  ω : Hecke k
  𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)
  x₀ : ℝ
  hn : 2 ≤ n
  ne : S.Nonempty
  uh : UH ω
  loc : ∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v
  fam : TotallyRealFunctoriality.WhittakerFamily ω 𝒲
  nice : TotallyRealFunctoriality.IsNiceForAllTwists t φ 𝒲 x₀
variable {k : Fld} [NumberField k] {n : ℕ}
def Dat.f (D : Dat k n) : AutomorphicTensorProduct.Pl k → ℤ := D.nice.choose_spec.choose
abbrev Dat.L (D : Dat k n) := ∀ u : AutomorphicTensorProduct.Pl k, RamifiedLocalData (D.t u) (lch D.ω u) (D.f u)
def rho {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S (n + 1)) (v : AutomorphicTensorProduct.Pl k) : Rp (GLv (Fin (n + 1)) v) := Classical.epsilon
  fun ρ : Rp (GLv (Fin (n + 1)) v) => ρ.Good ∧ Generic ρ (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) ρ) = (φ.D v).bind supp
def LocalWhittakerSpaces {S : Finset (AutomorphicTensorProduct.Pl k)} (φ : CD S (n + 1)) : LocalFunctionSpaces S (n + 1) := fun v => Submodule.span ℂ (Wh (rho φ v.1) (ψv v.1))
def GlobalWhittakerProduct₂ {D : Dat k n} (L : D.L) (b : Bool) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  W g.1 * ξ g.2 * ∏ u ∈ D.S, (L u).w b (cp u g.2)
def InRamifiedLevel {D : Dat k n} (L : D.L) (g : G k (n + 1)) : Prop := ∀ u ∈ D.S, cp u g.2 ∈ (L u).K'
def ForallConverseData₂ (P : ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), D.L → Prop) : Prop :=
  In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n) (L : D.L), P k n D L
def LocalWhittakerFamilyProperties : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), LocFam (LocalWhittakerSpaces D.φ) ∧ ∀ v (hv : v ∉ D.S),
  (rho D.φ v).Good ∧ Generic (rho D.φ v) (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho D.φ v)) = (D.φ.D v).bind supp ∧
    IsLocalCentralCharacter (rho D.φ v) (lch D.ω v) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
def ClassE : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), Concl (LocalWhittakerSpaces D.φ) →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ D.S, isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def WhittakerGaugeBounds₃ : Prop := ForallConverseData₂ fun _ _ _ D L => ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ b, IsGaugeBounded true (GlobalWhittakerProduct₂ L b W ξ) ∧ IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerProduct₂ L b W ξ))
def Eul : Prop := ForallConverseData₂ fun k _ n D L => ∃ C : ℂ, ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
  ∀ π : Cusp k (Fin n), π.Unitary → ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ ξ, Pure (LocalWhittakerSpaces D.φ) ξ →
    ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct₂ L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerProduct₂ L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ
def UV : Prop := ForallConverseData₂ fun _ _ _ D L => ∃ C : ℂ, ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InRamifiedLevel L g →
  ser (GlobalWhittakerProduct₂ L true W ξ) g = C * ser (dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ)) (iT g)
def Aut : Prop := ForallConverseData₂ fun _ _ _ D _ => ∃ Ψ, AutFam (LocalWhittakerSpaces D.φ) Ψ
def GaugeBoundsOfLocalFamilies₂ : Prop := LocalWhittakerFamilyProperties → WhittakerGaugeBounds₃
def UnfoldingOfConvergence₂ : Prop := Conv → Unfolding₂
def EulerProductOfUnfolding : Prop := SimpleTraceFormula.SimpleSupercuspidalProperties → LocalWhittakerFamilyProperties → WhittakerGaugeBounds₃ → Unfolding₂ → Eul
def SeriesAgreementOfEulerProduct : Prop := LocalWhittakerFamilyProperties → WhittakerGaugeBounds₃ → Conv → Unfolding₂ → MellinInversion → Spec → Eul → UV
def AutomorphyOfSeriesAgreement : Prop := LocalWhittakerFamilyProperties → WhittakerGaugeBounds₃ → Conv → UV → Aut
end UnitaryConverseTheorem.Cp
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
section gp
variable {G : Type} [Group G] (N K : Subgroup G) (a b : G → ℂ) (y : G)
def dc (g : G) : ℂ := open Classical in
  if h : ∃ u ∈ N, ∃ k ∈ K, g = u * y * k then a h.choose * b h.choose_spec.2.choose else 0
structure DoubleCosetCharacterData : Prop where
  am : ∀ u ∈ N, ∀ u' ∈ N, a (u * u') = a u * a u'
  bm : ∀ k ∈ K, ∀ k' ∈ K, b (k * k') = b k * b k'
  cp : ∀ u ∈ N, ∀ k ∈ K, y⁻¹ * u * y = k → a u = b k
variable {N K a b y}
theorem DoubleCosetCharacterData.val (h : DoubleCosetCharacterData N K a b y) {u k} (hu : u ∈ N) (hk : k ∈ K) : dc N K a b y (u * y * k) = a u * b k := by
  have e : ∃ u' ∈ N, ∃ k' ∈ K, u * y * k = u' * y * k' := ⟨u, hu, k, hk, rfl⟩
  rw [dc, dif_pos e]
  refine (fun u' (h1 : u' ∈ N) k' (h2 : k' ∈ K) (h3 : u * y * k = u' * y * k') => ?_ : ∀ u', u' ∈ N → ∀ k', k' ∈ K →
    u * y * k = u' * y * k' → a u' * b k' = a u * b k) _ e.choose_spec.1 _ e.choose_spec.2.choose_spec.1
      e.choose_spec.2.choose_spec.2
  have hw : u'⁻¹ * u ∈ N := mul_mem (inv_mem h1) hu
  have hκ : k' * k⁻¹ ∈ K := mul_mem h2 (inv_mem hk)
  have c := h.cp _ hw _ hκ (by
    have : (u'⁻¹ * u) * y = y * (k' * k⁻¹) := by
      calc (u'⁻¹ * u) * y = u'⁻¹ * (u * y * k) * k⁻¹ := by group
        _ = y * (k' * k⁻¹) := by rw [h3]; group
    rw [mul_assoc, this]; group)
  have a1 := h.am _ h1 _ hw
  have b1 := h.bm _ hκ _ hk
  rw [mul_inv_cancel_left] at a1
  rw [inv_mul_cancel_right] at b1
  rw [a1, b1, c]; ring
theorem exists_doubleCoset_decomposition_of_ne_zero {g} (h : dc N K a b y g ≠ 0) : ∃ u ∈ N, ∃ k ∈ K, g = u * y * k := by
  by_contra e
  exact h (by rw [dc, dif_neg e])
theorem DoubleCosetCharacterData.left (h : DoubleCosetCharacterData N K a b y) {u} (hu : u ∈ N) (g) : dc N K a b y (u * g) = a u * dc N K a b y g := by
  by_cases e : ∃ u' ∈ N, ∃ k ∈ K, g = u' * y * k
  · obtain ⟨u', h1, k, h2, rfl⟩ := e
    rw [show u * (u' * y * k) = (u * u') * y * k by group, h.val (mul_mem hu h1) h2, h.val h1 h2, h.am _ hu _ h1, mul_assoc]
  · have e' : ¬ ∃ u' ∈ N, ∃ k ∈ K, u * g = u' * y * k := fun ⟨u', h1, k, h2, p⟩ =>
      e ⟨u⁻¹ * u', mul_mem (inv_mem hu) h1, k, h2, by
        calc g = u⁻¹ * (u * g) := by group
          _ = _ := by rw [p]; group⟩
    rw [dc, dc, dif_neg e, dif_neg e', mul_zero]
theorem DoubleCosetCharacterData.right (h : DoubleCosetCharacterData N K a b y) {k} (hk : k ∈ K) (g) : dc N K a b y (g * k) = dc N K a b y g * b k := by
  by_cases e : ∃ u' ∈ N, ∃ k ∈ K, g = u' * y * k
  · obtain ⟨u', h1, k', h2, rfl⟩ := e
    rw [mul_assoc (u' * y), h.val h1 (mul_mem h2 hk), h.val h1 h2, h.bm _ h2 _ hk, mul_assoc]
  · have e' : ¬ ∃ u' ∈ N, ∃ k' ∈ K, g * k = u' * y * k' := fun ⟨u', h1, k', h2, p⟩ =>
      e ⟨u', h1, k' * k⁻¹, mul_mem h2 (inv_mem hk), by rw [← mul_assoc, ← p]; group⟩
    rw [dc, dc, dif_neg e, dif_neg e', zero_mul]
end gp
section blk
variable {A : Type} [CommRing A] {n : ℕ}
abbrev sub (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) : Matrix (Fin n) (Fin n) A := M.submatrix Fin.castSucc Fin.castSucc
theorem emb_cc (a : GL (Fin n) A) (i j : Fin n) : (emb n.le_succ a).val i.castSucc j.castSucc = a.val i j := by
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_pos (by simp)]; rfl
theorem emb_cl (a : GL (Fin n) A) (i : Fin n) : (emb n.le_succ a).val i.castSucc (Fin.last n) = 0 := by
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega)]
theorem emb_lc (a : GL (Fin n) A) (i : Fin n) : (emb n.le_succ a).val (Fin.last n) i.castSucc = 0 := by
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega)]
theorem embedding_last_last (a : GL (Fin n) A) : (emb n.le_succ a).val (Fin.last n) (Fin.last n) = 1 := by
  rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp), one_apply_eq]
theorem mul_blk {ι : Type} (X : Matrix ι (Fin (n + 1)) A) (Y : Matrix (Fin (n + 1)) ι A) (a b) :
    (X * Y) a b = ∑ l : Fin n, X a l.castSucc * Y l.castSucc b + X a (Fin.last n) * Y (Fin.last n) b := by
  rw [mul_apply, Fin.sum_univ_castSucc]
theorem emb_mul_blk (a : GL (Fin n) A) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i : Fin n) (b) :
    ((emb n.le_succ a).val * M) i.castSucc b = ∑ l : Fin n, a.val i l * M l.castSucc b := by
  rw [mul_blk, emb_cl, zero_mul, add_zero]; exact Finset.sum_congr rfl fun l _ => by rw [emb_cc]
theorem emb_mul_last (a : GL (Fin n) A) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (b) :
    ((emb n.le_succ a).val * M) (Fin.last n) b = M (Fin.last n) b := by
  rw [mul_blk, embedding_last_last, one_mul]; simp [emb_lc]
theorem mul_emb_blk (a : GL (Fin n) A) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i) (j : Fin n) :
    (M * (emb n.le_succ a).val) i j.castSucc = ∑ l : Fin n, M i l.castSucc * a.val l j := by
  rw [mul_blk, emb_lc, mul_zero, add_zero]; exact Finset.sum_congr rfl fun l _ => by rw [emb_cc]
theorem mul_emb_last (a : GL (Fin n) A) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (i) :
    (M * (emb n.le_succ a).val) i (Fin.last n) = M i (Fin.last n) := by
  rw [mul_blk, embedding_last_last, mul_one]; simp [emb_cl]
theorem sub_emb_mul (a : GL (Fin n) A) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) :
    sub ((emb n.le_succ a).val * M) = a.val * sub M := Matrix.ext fun i j => by
  show ((emb n.le_succ a).val * M) i.castSucc j.castSucc = _
  rw [emb_mul_blk, mul_apply]; rfl
theorem sub_emb (a : GL (Fin n) A) : sub (emb n.le_succ a).val = a.val := Matrix.ext fun i j => emb_cc a i j
end blk
section K
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} (t : SimpleTraceFormula.SimpleSupercuspidalType v n)
theorem emb_integralGLSubgroup {a : GLv (Fin n) v} (h : a ∈ IntegralGLSubgroup v (Fin n)) : emb n.le_succ a ∈ IntegralGLSubgroup v (Fin (n + 1)) :=
  LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_K n.le_succ h
def TypeCongruenceLevel (r : ℕ) : Subgroup (GLv (Fin (n + 1)) v) where
  carrier := {g | ∃ a ∈ t.J, ∃ γ ∈ PrincipalCongruenceSubgroupGL v (Fin (n + 1)) r, g = emb n.le_succ a * γ}
  mul_mem' := by
    rintro _ _ ⟨a, ha, γ, hγ, rfl⟩ ⟨b, hb, δ, hδ, rfl⟩
    refine ⟨a * b, mul_mem ha hb, (emb n.le_succ b)⁻¹ * γ * emb n.le_succ b * δ, mul_mem ?_ hδ, ?_⟩
    · have := principalCongruenceSubgroupGL_conj (inv_mem (emb_integralGLSubgroup (t.le hb))) hγ
      rwa [inv_inv] at this
    · rw [map_mul]; group
  one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, γ, hγ, rfl⟩
    refine ⟨a⁻¹, inv_mem ha, emb n.le_succ a * γ⁻¹ * (emb n.le_succ a)⁻¹,
      principalCongruenceSubgroupGL_conj (emb_integralGLSubgroup (t.le ha)) (inv_mem hγ), ?_⟩
    rw [map_inv]; group
def IsSmallLevelForType (r : ℕ) : Prop := ∀ a : GLv (Fin n) v, Cong v r a.val → a ∈ t.J ∧ t.χ a = 1
variable {t} {r : ℕ}
theorem IsSmallLevelForType.upperLeftBlock_mul_mem_and_char_eq (hs : IsSmallLevelForType t r) (hr : 0 < r) {a γ} (ha : a ∈ t.J) (hγ : γ ∈ PrincipalCongruenceSubgroupGL v (Fin (n + 1)) r) :
    ul (emb n.le_succ a * γ) ∈ t.J ∧ (ul (emb n.le_succ a * γ)).val = sub (emb n.le_succ a * γ).val ∧
      t.χ (ul (emb n.le_succ a * γ)) = t.χ a := by
  obtain ⟨c, hc, hcv⟩ := Cong.exists_gl (v := v) hr (g := sub γ.val) fun i j => by
    have := hγ.1 i.castSucc j.castSucc
    simpa [Matrix.sub_apply, one_apply] using this
  have e : ul (emb n.le_succ a * γ) = a * c := toGL_eq (by
    rw [Units.val_mul, Units.val_mul, hcv]; exact (sub_emb_mul a γ.val).symm)
  obtain ⟨h1, h2⟩ := hs c hc.1
  rw [e]
  exact ⟨mul_mem ha h1, by
    rw [Units.val_mul, Units.val_mul, hcv]; exact (sub_emb_mul a γ.val).symm, by rw [t.mul _ ha _ h1, h2, mul_one]⟩
theorem Cong.blk {γ : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fv K v)} (h : Cong v r γ) :
    (∀ i : Fin n, ‖γ i.castSucc (Fin.last n)‖ ≤ (qv v)⁻¹ ^ r ∧ ‖γ (Fin.last n) i.castSucc‖ ≤ (qv v)⁻¹ ^ r) ∧
      ‖γ (Fin.last n) (Fin.last n) - 1‖ ≤ (qv v)⁻¹ ^ r := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · have := h i.castSucc (Fin.last n)
    rwa [Matrix.sub_apply, one_apply_ne (by simp [Fin.ext_iff]; omega), sub_zero] at this
  · have := h (Fin.last n) i.castSucc
    rwa [Matrix.sub_apply, one_apply_ne (by simp [Fin.ext_iff]; omega), sub_zero] at this
  · have := h (Fin.last n) (Fin.last n)
    rwa [Matrix.sub_apply, one_apply_eq] at this
theorem col_le {a : GLv (Fin n) v} (ha : a ∈ IntegralGLSubgroup v (Fin n)) {x : Fin n → Fv K v} {ε : ℝ} (h0 : 0 ≤ ε) (h : ∀ l, ‖x l‖ ≤ ε) (i) :
    ‖∑ l, a.val i l * x l‖ ≤ ε :=
  norm_sum_le_of_le_local _ _ h0 fun l _ => by
    rw [norm_mul]
    exact (mul_le_mul ((mem_integralGLSubgroup.1 ha).1 i l) (h l) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem IsSmallLevelForType.mem (hs : IsSmallLevelForType t r) (hr : 0 < r) {g} : g ∈ TypeCongruenceLevel t r ↔ g ∈ TypeCongruenceSet t r := by
  have e0 : (0 : ℝ) ≤ (qv v)⁻¹ ^ r := by have := residueCard_pos₃ v; positivity
  constructor
  · rintro ⟨a, ha, γ, hγ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hs.upperLeftBlock_mul_mem_and_char_eq hr ha hγ
    obtain ⟨c1, c2⟩ := Cong.blk hγ.1
    refine ⟨⟨_, h1, h2⟩, fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [Units.val_mul, emb_mul_blk]
      exact col_le (t.le ha) e0 (fun l => (c1 l).1) i
    · rw [Units.val_mul, emb_mul_last]; exact (c1 i).2
    · rw [Units.val_mul, emb_mul_last]; exact c2
  · rintro ⟨⟨a, ha, hav⟩, hb, he⟩
    refine ⟨a, ha, (emb n.le_succ a)⁻¹ * g, (mem_principalCongruenceSubgroupGL_pos hr).2 fun i j => ?_, by group⟩
    have ai := t.le (inv_mem ha)
    rw [← map_inv, Units.val_mul, Matrix.sub_apply]
    induction i using Fin.lastCases with
    | last =>
      rw [emb_mul_last]
      induction j using Fin.lastCases with
      | last => rw [one_apply_eq]; exact he
      | cast j => rw [one_apply_ne (by simp [Fin.ext_iff]; omega), sub_zero]; exact (hb j).2
    | cast i =>
      rw [emb_mul_blk]
      induction j using Fin.lastCases with
      | last =>
        rw [one_apply_ne (by simp [Fin.ext_iff]; omega), sub_zero]
        exact col_le ai e0 (fun l => (hb l).1) i
      | cast j =>
        have : ∑ l, (a⁻¹).val i l * g.val l.castSucc j.castSucc = (1 : Matrix _ _ (Fv K v)) i j := by
          have e := congrArg (fun M : GLv (Fin n) v => M.val i j) (inv_mul_cancel a)
          simp only [Units.val_mul, mul_apply, hav, Units.val_one] at e
          exact e
        rw [this, show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Fv K v)) i.castSucc j.castSucc = (1 : Matrix _ _ (Fv K v)) i j by
          simp [one_apply], sub_self, norm_zero]; exact e0
theorem IsSmallLevelForType.upperLeftBlock_mem_of_typeCongruenceLevel (hs : IsSmallLevelForType t r) (hr : 0 < r) {k} (hk : k ∈ TypeCongruenceLevel t r) : ul k ∈ t.J ∧ (ul k).val = sub k.val := by
  obtain ⟨a, ha, γ, hγ, rfl⟩ := hk
  exact ⟨(hs.upperLeftBlock_mul_mem_and_char_eq hr ha hγ).1, (hs.upperLeftBlock_mul_mem_and_char_eq hr ha hγ).2.1⟩
theorem IsSmallLevelForType.mulχ (hs : IsSmallLevelForType t r) (hr : 0 < r) {k k'} (hk : k ∈ TypeCongruenceLevel t r) (hk' : k' ∈ TypeCongruenceLevel t r) :
    t.χ (ul (k * k')) = t.χ (ul k) * t.χ (ul k') := by
  obtain ⟨a, ha, γ, hγ, rfl⟩ := hk
  obtain ⟨b, hb, δ, hδ, rfl⟩ := hk'
  have c : (emb n.le_succ b)⁻¹ * γ * emb n.le_succ b * δ ∈ PrincipalCongruenceSubgroupGL v (Fin (n + 1)) r := mul_mem (by
    have := principalCongruenceSubgroupGL_conj (inv_mem (emb_integralGLSubgroup (t.le hb))) hγ
    rwa [inv_inv] at this) hδ
  rw [show emb n.le_succ a * γ * (emb n.le_succ b * δ) =
    emb n.le_succ (a * b) * ((emb n.le_succ b)⁻¹ * γ * emb n.le_succ b * δ) by rw [map_mul]; group,
    (hs.upperLeftBlock_mul_mem_and_char_eq hr (mul_mem ha hb) c).2.2, (hs.upperLeftBlock_mul_mem_and_char_eq hr ha hγ).2.2, (hs.upperLeftBlock_mul_mem_and_char_eq hr hb hδ).2.2, t.mul _ ha _ hb]
theorem upperLeftBlock_embedding_eq_self (a : GLv (Fin n) v) : ul (emb n.le_succ a) = a := toGL_eq (sub_emb a).symm
theorem embedding_mem_typeCongruenceLevel {a} (ha : a ∈ t.J) : emb n.le_succ a ∈ TypeCongruenceLevel t r := ⟨a, ha, 1, one_mem _, by simp⟩
theorem principalCongruence_le_KS : PrincipalCongruenceSubgroupGL v (Fin (n + 1)) r ≤ TypeCongruenceLevel t r := fun γ h => ⟨1, one_mem _, γ, h, by simp⟩
end K
end UnitaryConverseTheorem.Cp.RamifiedWhittakerFunctions
end
end
