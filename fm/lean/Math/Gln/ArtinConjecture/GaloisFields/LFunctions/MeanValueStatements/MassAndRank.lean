import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGalois.A6
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def rkL (cf : List (Ptc B)) : ℕ := (cf.map fun ξ => B.rank ξ.1).sum
def Mass : Prop := ∀ c : Consts, ∃ C' : ℝ, ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c → W.EventuallyWithUniformConstant fun i K =>
  ∀ σ, W.ι i ≤ σ → σ ≤ 2 * c.y → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ) (r : ℕ),
    (∀ cf, (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = σ ∧ |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b ∧ (rkL cf < r → Φ cf = 0)) →
    ‖W.nu c i σ Φ‖ ≤ K * W.T i ^ C' * W.X i ^ (-(r : ℝ) * σ) * b
def ShortFunctionEstimate : Prop := ∀ (c : Consts) (e : ℝ), ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ K₀ : ℝ,
  W.EventuallyWithUniformConstant fun i K => ∀ f ∈ W.Len i (K₀ * W.T i ^ e), ‖W.E i f - W.E₀ i f‖ ≤ K * W.X i ^ (-c.y / 2) * W.nrm i 2 f

def Tame (nB : ℕ) (a : B.P → ℂ) : Prop := ∃ (m : ℕ) (s : Fin m → ℂ) (d : Fin m → B.P → ℂ) (u : Fin m → ℂ) (J : Fin m → Set ℝ),
  m ≤ nB ∧ (∀ k, (s k = 1 ∨ s k = -1) ∧ 0 ≤ (u k).re ∧ (J k).OrdConnected ∧
    (d k = W.φ ∨ d k = st W.φ ∨ ∃ π, W.Pool c i π ∧ d k = W.dat π)) ∧
  a = fun p => ∑ k, if (nm p : ℝ) ∈ J k then s k * sh (d k) (u k) p else 0
def TameDataBound : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ nB : ℕ,
  (∃ K, ∀ i a, Tame W c i nB a → ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ)) ∧
  (∀ δ > (0 : ℝ), W.EventuallyWithUniformConstant fun i _ => ∀ a, Tame W c i nB a → Summable (fun p => ‖sh a (W.ι i / 2 : ℝ) p‖ ^ 2) ∧
    nsq (sh a (W.ι i / 2 : ℝ)) ≤ δ * W.𝓛 i ∧ nsq (part 0 (W.X i ^ c.A) a) ≤ δ * W.𝓛 i) ∧
  W.EventuallyUpToEpsilonPower fun i K => ∀ a a', Tame W c i nB a → Tame W c i nB a' → ∀ z : ℂ, W.ι i ≤ z.re → ‖D (sh a z) a'‖ ≤ K

def Couple (π π' : B.Form) (z : ℂ) : Prop := π ≠ π' ∧ W.Pool c i π ∧ W.Pool c i π' ∧ W.DD π π' z = 0 ∧
  -W.𝓛 i ^ (-5 : ℝ) ≤ z.re ∧ |z.im| ≤ 7 * W.H c i
def Choice (M : Set B.Form) : Prop := (∀ π π' z, Couple W c i π π' z → (π ∈ M ↔ π' ∉ M)) ∧
  ∀ π' ∈ M, ∃ π z, Couple W c i π π' z
abbrev Kind (B : Base) := B.Form ⊕ (B.Form × B.Form × ℂ)
abbrev KindPoint (B : Base) := Kind B × ℂ
def IsAdmissibleKind (M : Set B.Form) : Kind B → Prop
  | .inl π => W.Pool c i π
  | .inr (π, π', z) => Couple W c i π π' z ∧ π' ∈ M
def kindPointMembers : KindPoint B → List (Ptc B)
  | (.inl π, s) => [(π, s)]
  | (.inr (π, π', z), s) => [(π, s), (π', s - z)]
def kindRank : Kind B → ℕ | .inl π => B.rank π | .inr (π, π', _) => B.rank π + B.rank π'
def rho : Kind B → ℝ | .inl π => W.Res π | .inr (_, _, z) => -z.re
def wt : KindPoint B → ℂ
  | (.inl π, s) => W.ω i π s * W.χ c i s
  | (.inr (π, π', z), s) => W.ω i π s * W.χ c i s * (W.ω i π' (s - z) * W.χ c i (s - z)) *
      W.DL (B.star π) π' (-s - (s - z)) * W.DL π (B.star π') (s + (s - z)) * (W.DL π' π (-z))⁻¹ * (deriv (W.DD π π') z)⁻¹
def pt (M : Set B.Form) (κ : Kind B) (t : ℝ) : KindPoint B :=
  (κ, ((W.ι i + (match κ with | .inl π => if π ∈ M then W.𝓛 i ^ (-4 : ℝ) else 0 | .inr _ => 0) : ℝ) : ℂ) + t * I)
def rng : Kind B → Set ℝ
  | .inl _ => Set.Icc (-3 * W.H c i) (3 * W.H c i)
  | .inr (_, _, z) => {t | |t| ≤ 3 * W.H c i ∧ |t - z.im| ≤ 3 * W.H c i}
def OnC (M : Set B.Form) (ξ : KindPoint B) : Prop := IsAdmissibleKind W c i M ξ.1 ∧ ∃ t ∈ rng W c i ξ.1, ξ = pt W i M ξ.1 t
def pfG (α : ℂ) (ξ ξ₁ : KindPoint B) : ℂ := ((kindPointMembers ξ).map fun a => ((kindPointMembers ξ₁).map fun b => W.pf α a b).prod).prod
def nu' (M : Set B.Form) (Φ : List (KindPoint B) → ℂ) : ℂ :=
  ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹ *
    ∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
      ∫ t in Set.univ.pi fun a => rng W c i (κ a),
        (∏ a, ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1) *
        (∏ a, wt W c i (pt W i M (κ a) (t a))) * Φ (List.ofFn fun a => pt W i M (κ a) (t a))
def Strip (cf : List (Ptc B)) : Prop := ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ W.ι i / 2 < ξ.2.re ∧ ξ.2.re < 2 * W.ι i
def Keep : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → (W.EventuallyWithUniformConstant fun i _ => ∃ M, Choice W c i M) ∧
  ∀ m : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
    (∀ l l', l.Perm l' → Φ l = Φ l') → (∀ cf, Strip W c i cf → rkL cf ≤ c.R → ‖Φ cf‖ ≤ b) →
    (∀ l π, Strip W c i l → W.Pool c i π → B.rank π + rkL l ≤ c.R →
      DifferentiableOn ℂ (fun s => Φ ((π, s) :: l)) {s | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i}) →
    ‖W.nu c i (W.ι i) Φ - nu' W c i M (fun l => Φ (l.flatMap kindPointMembers))‖ ≤ K * W.X i ^ (-(m : ℝ)) * b
def im (M : Set B.Form) (h : KindPoint B → ℝ) : ℝ≥0∞ :=
  ∑' κ : {κ // IsAdmissibleKind W c i M κ}, ∫⁻ t in rng W c i κ.1, ENNReal.ofReal (h (pt W i M κ.1 t) / rho W κ.1)
def hv (l : List (Ptc B)) : B.P → ℂ := (l.map fun a => sh (W.dat a.1) a.2).sum
def hmL (ξ : KindPoint B) : List (Ptc B) := (kindPointMembers ξ).map fun a => (B.star a.1, -a.2)
def cjL (l : List (Ptc B)) : List (Ptc B) := l.map fun a => (B.star a.1, conj a.2)
def Halves (ξ : KindPoint B) : Set (List (Ptc B)) := {kindPointMembers ξ, hmL ξ, cjL (kindPointMembers ξ), cjL (hmL ξ)}
def ContinuedListDirichletProduct (l l' : List (Ptc B)) (z : ℂ) : ℂ :=
  (l.map fun a => (l'.map fun b => W.DL a.1 (B.star b.1) (z + a.2 + b.2)).prod).prod
def ContourWeightEstimate : Prop := ∀ c : Consts, ∃ C' : ℝ, ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c →
  (W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M → (∀ κ, IsAdmissibleKind W c i M κ → W.T i ^ (-C') ≤ K * rho W κ) ∧
    im W c i M (fun _ => 1) ≤ ENNReal.ofReal (K * W.T i ^ C')) ∧
  W.EventuallyUpToEpsilonPower fun i K => ∀ M, Choice W c i M → ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ K / rho W ξ.1 ∧ ∀ ξ₁, OnC W c i M ξ₁ →
    ‖ContinuedListDirichletProduct W (hmL ξ) (hmL ξ₁) 0‖ ≤ K ∧ ‖ContinuedListDirichletProduct W (kindPointMembers ξ) (kindPointMembers ξ₁) 0‖ ≤ K ∧ ‖(ContinuedListDirichletProduct W (kindPointMembers ξ) (hmL ξ₁) 0)⁻¹‖ ≤ K
def ContourDecomposition : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → W.EventuallyUpToEpsilonPower fun i K => ∀ M, Choice W c i M →
  ∀ ξ, OnC W c i M ξ → ∃ F : Finset (Kind B), F.card ≤ 8 ∧ ∀ ξ₁, OnC W c i M ξ₁ → ∀ l ∈ Halves ξ, ∀ l' ∈ Halves ξ₁,
    ∃ (G : ℂ → ℂ) (z₀ r : ℂ) (Z : Finset ℂ), AnalyticOnNhd ℂ G {z | -c.ϑ / 2 ≤ z.re} ∧ |z₀.re| ≤ 3 * W.ι i ∧
      ‖r‖ ≤ K * rho W ξ₁.1 ∧ (ξ₁.1 ∉ F → r = 0) ∧
      ∀ z : ℂ, -c.ϑ / 2 ≤ z.re → z ∉ Z → ContinuedListDirichletProduct W l l' z = G z + r / (z - z₀)

def ev (g : (B.P →₀ ℕ) →₀ ℂ) (a : B.P → ℂ) : ℂ := g.sum fun μ x => x * mono a μ / (Real.sqrt (fact μ) : ℂ)
def gsq (g : (B.P →₀ ℕ) →₀ ℂ) : ℝ := g.sum fun _ x => ‖x‖ ^ 2
def Long (e₁ : ℝ) (g : (B.P →₀ ℕ) →₀ ℂ) : Prop := ∀ μ ∈ g.support, W.T i ^ e₁ ≤ len μ ∧ (len μ : ℝ) ≤ W.X i ^ c.A
def LongDataEstimate : Prop := ∀ c : Consts, ∃ e₀ : ℝ, ∀ e₁ ≥ e₀, ∀ (B : Base) (W : TowerWithFamilies B), W.Ax c → W.EventuallyUpToEpsilonPower fun i K =>
  ∀ M, Choice W c i M → ∀ g, Long W c i e₁ g → ∀ s : ℂ, s = 1 ∨ s = -1 → ∀ half : KindPoint B → List (Ptc B),
    half = kindPointMembers ∨ half = hmL → im W c i M (fun ξ => ‖ev g (s • hv W (half ξ))‖ ^ 2) ≤ ENNReal.ofReal (K * gsq g)

def lengthTruncatedExponential (l : B.P → ℂ) (Y : ℝ) : ℂ := ∑ᶠ μ : B.P →₀ ℕ, (η₀ (Real.log (len μ / Y)) : ℂ) * mono l μ / fact μ
def pw (a a₁ : B.P → ℂ) : B.P → ℂ := fun p => a p * a₁ (bar p)
def numReg (a a₁ : B.P → ℂ) (Y : ℝ) : ℂ := lengthTruncatedExponential (pw a a₁) Y
def denReg (a a₁ : B.P → ℂ) (Y : ℝ) : ℂ := lengthTruncatedExponential (-pw a a₁) Y * (2 - lengthTruncatedExponential (-pw a a₁) Y * lengthTruncatedExponential (pw a a₁) Y)
def regularPairFactor (Y : ℝ) (α : ℂ) (ξ ξ₁ : KindPoint B) : ℂ :=
  numReg (sh (hv W (hmL ξ)) α) (hv W (hmL ξ₁)) Y * numReg (sh (hv W (kindPointMembers ξ)) α) (hv W (kindPointMembers ξ₁)) Y *
  denReg (sh (hv W (kindPointMembers ξ)) α) (hv W (hmL ξ₁)) Y * denReg (sh (hv W (hmL ξ)) α) (hv W (kindPointMembers ξ₁)) Y
def eT (l : B.P → ℂ) (Y : ℝ) (t : ℂ) : ℂ := ∑ᶠ (μ : B.P →₀ ℕ) (_ : (len μ : ℝ) ≤ Y), mono (t • l) μ / fact μ
def gT (l : B.P → ℂ) (Y : ℝ) (t : ℂ) : ℂ := (∑' p, l p) * eT l Y t - deriv (eT l Y) t
def sReg (l : B.P → ℂ) (Y : ℝ) : ℂ := eT l Y 1 + ∫ t in (0 : ℝ)..1, eT l Y (1 - t) * gT l Y t
def chG (ξ : KindPoint B) : B.P → ℂ := W.J (kindPointMembers ξ)
def src (a : B.P → ℂ) (α : ℂ) (ξ : KindPoint B) : ℂ := D (sh a α) (chG W ξ)
def srcReg (Y : ℝ) (a : B.P → ℂ) (α : ℂ) (ξ : KindPoint B) : ℂ :=
  sReg (pw (sh a α) (hv W (hmL ξ))) Y * sReg (-pw (sh a α) (hv W (kindPointMembers ξ))) Y
def Shift (α : ℂ) : Prop := α = 0 ∨ (3 * W.ι i ≤ α.re ∧ α.re ≤ 9 * W.ι i)
def Source (nB : ℕ) (e₁ : ℝ) (a : B.P → ℂ) : Prop := Tame W c i nB a ∧ ∀ p, W.T i ^ e₁ < nm p → a p = 0
def Bdd (ξ : KindPoint B) : Prop := ∀ a ∈ kindPointMembers ξ, W.Pool c i a.1 ∧ |a.2.re| ≤ 1
def FactorApproximationEstimate : Prop := ∀ c : Consts, ∃ C' e₀ : ℝ, ∀ e₁ ≥ e₀, ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ,
  (W.EventuallyWithUniformConstant fun i K => ∀ (α : ℂ) ξ, |α.re| ≤ 1 → Bdd W c i ξ →
    (∀ ξ₁, Bdd W c i ξ₁ → ‖regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖ ≤ K * (W.T i ^ e₁) ^ C') ∧
    ∀ a, Source W c i nB e₁ a → ‖srcReg W (W.T i ^ e₁) a α ξ‖ ≤ K * (W.T i ^ e₁) ^ C') ∧
  W.EventuallyUpToEpsilonPower fun i K => ∀ M, Choice W c i M → ∀ α, Shift W i α →
    (∀ ξ, OnC W c i M ξ → (∀ ξ₁, OnC W c i M ξ₁ → ‖pfG W α ξ ξ₁‖ ≤ K ∧ ‖regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖ ≤ K) ∧
      im W c i M (fun ξ₁ => ‖pfG W α ξ ξ₁ - regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖) ≤ ENNReal.ofReal (K * (1 + ‖α‖) ^ C') ∧
      im W c i M (fun ξ₁ => ‖pfG W α ξ₁ ξ - regularPairFactor W (W.T i ^ e₁) α ξ₁ ξ‖) ≤ ENNReal.ofReal (K * (1 + ‖α‖) ^ C')) ∧
    ∀ a, Source W c i nB e₁ a → (∀ ξ, OnC W c i M ξ → ‖src W a α ξ‖ ≤ K ∧ ‖srcReg W (W.T i ^ e₁) a α ξ‖ ≤ K) ∧
      im W c i M (fun ξ => ‖src W a α ξ - srcReg W (W.T i ^ e₁) a α ξ‖) ≤ ENNReal.ofReal (K * (1 + ‖α‖) ^ C')
def Fac (P : ∀ (B : Base) (_ : Consts) (W : TowerWithFamilies B) (_ : W.Fam) (_ _ _ : ℝ) (_ : ℕ) (_ : Set B.Form) (_ : ℂ), Prop) : Prop :=
  ∀ c : Consts, ∃ C' e₀ : ℝ, ∀ e₁ ≥ e₀, ∃ N₀ : ℕ, ∀ (B : Base) (W : TowerWithFamilies B), N₀ ≤ W.N → W.Ax c → ∀ nB : ℕ,
    W.EventuallyUpToEpsilonPower fun i K => ∀ M, Choice W c i M → ∀ α, Shift W i α → P B c W i K C' e₁ nB M α
def IsHalf (h : KindPoint B → List (Ptc B)) : Prop := h = kindPointMembers ∨ h = hmL
def NumeratorFactorEstimate : Prop := Fac fun _ c W i K C' e₁ _ M α => ∀ h h₁, IsHalf h → IsHalf h₁ → ∀ ξ, OnC W c i M ξ →
  (∀ ξ₁, OnC W c i M ξ₁ → ‖numReg (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁)) (W.T i ^ e₁)‖ ≤ K ∧
    ‖lengthTruncatedExponential (-pw (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁))) (W.T i ^ e₁)‖ ≤ K) ∧
  im W c i M (fun ξ₁ => min 1 ‖ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α - numReg (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁)) (W.T i ^ e₁)‖) ≤
    ENNReal.ofReal (K * (1 + ‖α‖) ^ C')
def DenominatorFactorEstimate : Prop := Fac fun _ c W i K C' e₁ _ M α => ∀ h h₁, (h = kindPointMembers ∧ h₁ = hmL) ∨ (h = hmL ∧ h₁ = kindPointMembers) → ∀ ξ, OnC W c i M ξ →
  (∀ ξ₁, OnC W c i M ξ₁ → ‖(ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α)⁻¹‖ ≤ K ∧ ‖denReg (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁)) (W.T i ^ e₁)‖ ≤ K) ∧
  im W c i M (fun ξ₁ => ‖(ContinuedListDirichletProduct W (h ξ) (h₁ ξ₁) α)⁻¹ - denReg (sh (hv W (h ξ)) α) (hv W (h₁ ξ₁)) (W.T i ^ e₁)‖) ≤
    ENNReal.ofReal (K * (1 + ‖α‖) ^ C')
def SourceFactorEstimate : Prop := Fac fun _ c W i K _ e₁ nB M α => ∀ h, IsHalf h → ∀ s : ℂ, s = 1 ∨ s = -1 → ∀ a, Source W c i nB e₁ a →
  (∀ ξ, OnC W c i M ξ → ‖D (s • sh a α) (hv W (h ξ))‖ ≤ K ∧ ‖sReg (s • pw (sh a α) (hv W (h ξ))) (W.T i ^ e₁)‖ ≤ K) ∧
  im W c i M (fun ξ => ‖D (s • sh a α) (hv W (h ξ)) - sReg (s • pw (sh a α) (hv W (h ξ))) (W.T i ^ e₁)‖) ≤ ENNReal.ofReal K

def VShift : Prop := ∀ (G : ℂ → ℂ) (a b : ℝ) (z₀ r : ℂ) (w : ℝ → ℝ), a < z₀.re → z₀.re < b →
  AnalyticOnNhd ℂ G {z | a ≤ z.re ∧ z.re ≤ b} → Integrable w → Tendsto w (cocompact ℝ) (nhds 0) →
  (∀ z : ℂ, a ≤ z.re → z.re ≤ b → (1 ≤ |z.im - z₀.im| ∨ z.re = a ∨ z.re = b) → ‖G z / (z - z₀)‖ ≤ w z.im) → G z₀ = r →
  ∫ t : ℝ, G (b + t * I) / (b + t * I - z₀) = (∫ t : ℝ, G (a + t * I) / (a + t * I - z₀)) + 2 * Real.pi * r
def Schur : Prop := ∀ (Ξ J : Type) [MeasurableSpace Ξ] (m : Measure Ξ) [IsFiniteMeasure m] [Fintype J] (v : J → Ξ → ℂ)
  (w : J → ℝ) (κ : ℝ), (∀ j, Measurable (v j) ∧ (∃ b, ∀ ξ, ‖v j ξ‖ ≤ b) ∧ 0 ≤ w j) →
  (∀ ξ, ∫ ξ₁, ‖∑ j, (w j : ℂ) * v j ξ * conj (v j ξ₁)‖ ∂m ≤ κ) → 0 ≤ κ →
  ∀ g : J → ℂ, (∀ j, g j ≠ 0 → 1 ≤ w j) → ∫ ξ, ‖∑ j, g j * v j ξ‖ ^ 2 ∂m ≤ κ * ∑ j, ‖g j‖ ^ 2
def Symm : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.A4 c → ∀ π π', B.rank π ≤ c.R → B.rank π' ≤ c.R →
  ∀ z : ℂ, -c.ϑ ≤ z.re → W.DD π' π (conj z) = conj (W.DD π π' z) ∧ W.DD (B.star π) (B.star π') z = W.DD π' π z
end ArtinGalois.A6
