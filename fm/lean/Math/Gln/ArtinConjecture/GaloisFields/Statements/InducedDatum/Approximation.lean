import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.PrimeRankDefs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.InducedDatumApproximation
open ArtinGalois.Aut ArtinGalois.Pair

section exports
variable (k : Type) {K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
def InducedPairContinuation (B : RamanujanSelberg.Form K) : Prop :=
  (∃ G, Cont (ind k (cuspFormDatum B)) (ind k (cuspFormDatum B)) G) ∧
  (∀ π : RamanujanSelberg.Form k, Sph π.φ → ∃ G, Cont (ind k (cuspFormDatum B)) (cuspFormDatum π) G) ∧
  ((∀ (π : RamanujanSelberg.Form k) G (t : ℝ), Sph π.φ → Cont (ind k (cuspFormDatum B)) (cuspFormDatum π) G → 0 ≤ meromorphicOrderAt G (t * I)) →
    ∀ G, Cont (ind k (cuspFormDatum B)) (ind k (cuspFormDatum B)) G → 0 ≤ meromorphicOrderAt G 0)
def IntegralPairings (B : RamanujanSelberg.Form K) : Prop := (∃ n : ℤ, Pair (ind k (cuspFormDatum B)) (ind k (cuspFormDatum B)) n) ∧
  ∀ π : RamanujanSelberg.Form k, Sph π.φ → ∃ n : ℤ, Pair (ind k (cuspFormDatum B)) (cuspFormDatum π) n
def InducedEqOfPairZero (B : RamanujanSelberg.Form K) : Prop := ∀ S : RamanujanSelberg.RealIsobaricSum k, IsSum S →
  Pair (ind k (cuspFormDatum B) - isobaricSumDatum S) (ind k (cuspFormDatum B) - isobaricSumDatum S) 0 → EqAtAlmostAllPlaces (ind k (cuspFormDatum B)) (isobaricSumDatum S)
def ExistsPositivePairConstituent (B : RamanujanSelberg.Form K) : Prop := ∃ (π : RamanujanSelberg.Form k) (n : ℤ), Sph π.φ ∧ 1 ≤ n ∧ Pair (ind k (cuspFormDatum B)) (cuspFormDatum π) n
variable (K) in
def PP : Prop := ∀ B : RamanujanSelberg.Form K, Sph B.φ → IntegralPairings k B ∧ InducedEqOfPairZero k B ∧ ExistsPositivePairConstituent k B
end exports

def Landau : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : Dat F) (G : ℂ → ℂ), Conv a → Cont a a G →
  meromorphicOrderAt G 0 = 0 → ∃ β : ℝ, 0 < β ∧ Summable fun p => ‖term a a (-(8 * β : ℝ)) p‖
def Orders : Prop := ∀ (F : Type) [Field F] [NumberField F] (a a' : Dat F) (G : ℂ → ℂ), Conv a → Conv a' → Cont a a' G →
  ∃ n : ℤ, meromorphicOrderAt G 0 = (-n : ℤ) ∧ Pair a a' n

section moments
open DworkFamily.St ArtinGalois.FieldTowers
variable {k : Fld} [NumberField k] [IsCMField k]
def co (Tw : Tower k) (Δ : Dat k) (t t' : Tw.Dat) (w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}) (m : ℕ) : ℂ :=
  Δ w.1 m * (ps (t w) m - ps (t' w) m) / ((m : ℂ) * ((RamanujanSelberg.q w.1 ^ ((m : ℝ) / 2) : ℝ) : ℂ))
def hd (Tw : Tower k) (Δ : Dat k) (Y : ℝ) (t t' : Tw.Dat) (u : ℂ) : ℂ :=
  ∑ᶠ p ∈ {p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y},
    co Tw Δ t t' p.1 p.2 * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (-(p.2 * u))
def coN (Tw : Tower k) (Δ : Dat k) (t t' : Tw.Dat) (M : ℝ) : ℂ :=
  ∑ᶠ p ∈ {p : {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ | 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = M}, co Tw Δ t t' p.1 p.2
abbrev PS (Tw : Tower k) : Type := {w : RamanujanSelberg.Pl k // w ∉ Tw.S} × ℕ
def mu (w : RamanujanSelberg.Pl k) (m : ℕ) : ℂ := if UnitaryTraceFormula.IsConjugatePlace w w ∧ Odd m then 1 else 0
def hp (Tw : Tower k) (Δ : Dat k) (Y₀ Y : ℝ) (t : Tw.Dat) (u : ℂ) : ℂ :=
  ∑ᶠ p ∈ {p : PS Tw | 0 < p.2 ∧ Y₀ < RamanujanSelberg.q p.1.1 ^ p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Y},
    Δ p.1.1 p.2 * (ps (t p.1) p.2 - mu p.1.1 p.2) / ((p.2 : ℂ) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ (p.2 * (1 / 2 + u)))
end moments
def Vol {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (Tw : FieldTowers.Tower2 k) (e : ℕ) : ℝ :=
  Tw.T e ^ (((Tw.N * (Tw.N + 1) : ℕ) : ℝ) / 4)
def High : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], FieldTowers.BaseField' k →
  ∀ (Δ : Dat k) (ϑ β : ℝ) (A : ℕ), 0 < β → 8 * β ≤ ϑ → Bd ϑ Δ → (Summable fun p => ‖term Δ Δ (-(8 * β : ℝ)) p‖) → 1 ≤ A →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ g₀ : ℕ, ∀ Tw : FieldTowers.Tower2 k, Tw.N = N → g₀ ≤ Tw.Gap → ∀ η : ℝ, 0 < η → ∃ e₀ : ℕ, ∀ e ≥ e₀,
    ∀ 𝒢 : Finset Tw.Dat, (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e → ∀ u : ℂ, u.re = -β →
      ∑ t ∈ 𝒢, ‖hp Tw.toTower Δ (Tw.T e ^ (1 / 4 : ℝ)) (Tw.X e ^ ((A : ℝ) / 2)) t u‖ ^ 2 ≤ η * Vol Tw e
def Low : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], FieldTowers.BaseField' k → ∀ Tw : FieldTowers.Tower2 k, 3 ≤ Tw.N →
  ∃ (C : ℝ) (M : PS Tw.toTower → ℂ) (e₀ : ℕ), ∀ e ≥ e₀, ∀ 𝒢 : Finset Tw.Dat, (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e →
    ∀ (s : Finset (PS Tw.toTower)) (b : PS Tw.toTower → ℂ), (∀ p ∈ s, 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 ≤ Tw.T e ^ (1 / 4 : ℝ)) →
    ∑ t ∈ 𝒢, ‖∑ p ∈ s, b p * (ps (t p.1) p.2 - M p)‖ ^ 2 ≤
      C * Vol Tw e * ∑ᶠ w : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}, (∑ p ∈ s with p.1 = w, ‖b p‖) ^ 2
def Dom : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], FieldTowers.BaseField' k → ∀ Tw : FieldTowers.Tower2 k, 3 ≤ Tw.N →
  ∀ (s : Finset (PS Tw.toTower)) (b : PS Tw.toTower → ℂ) (M δ : ℝ), (∀ p ∈ s, 0 < p.2 ∧ RamanujanSelberg.q p.1.1 ^ p.2 = M) →
  (∃ p ∈ s, b p ≠ 0) → 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ 𝒢 : Finset Tw.Dat, (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e →
    ∀ z : ℂ, (∀ t ∈ 𝒢, ‖∑ p ∈ s, b p * ps (t p.1) p.2 - z‖ ≤ c) → (𝒢.card : ℝ) ≤ δ * Vol Tw e
def Moments : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k], FieldTowers.BaseField' k →
  ∀ (Δ : Dat k) (ϑ β : ℝ) (A : ℕ), 0 < β → 8 * β ≤ ϑ → Bd ϑ Δ → (Summable fun p => ‖term Δ Δ (-(8 * β : ℝ)) p‖) → 1 ≤ A →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ g₀ : ℕ, ∀ Tw : FieldTowers.Tower2 k, Tw.N = N → g₀ ≤ Tw.Gap → ∀ δ : ℝ, 0 < δ →
  ∀ (w₀ : RamanujanSelberg.Pl k) (m₀ : ℕ), w₀ ∉ Tw.S → 0 < m₀ → Δ w₀ m₀ ≠ 0 →
  ∃ C c : ℝ, 0 < c ∧ ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ 𝒢 : Finset Tw.Dat, (𝒢 : Set Tw.Dat) ⊆ Tw.Floor e → δ * Vol Tw e ≤ 𝒢.card →
    ∃ t ∈ 𝒢, ∃ t' ∈ 𝒢, (∀ u : ℂ, -β / 2 ≤ u.re → ‖hd Tw.toTower Δ (Tw.X e ^ ((A : ℝ) / 2)) t t' u‖ ≤ C * (1 + ‖u‖)) ∧
      c ≤ ‖coN Tw.toTower Δ t t' (RamanujanSelberg.q w₀ ^ m₀)‖
def TemperedAtUnramifiedPlaces : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (Tw : FieldTowers.Tower2 k) (e : ℕ), ∀ t ∈ Tw.Floor e,
  ∀ w, ∀ z ∈ t w, ‖z‖ = 1
def Approx : Prop := ∀ β C' : ℝ, 0 < β → β ≤ 1 / 4 → 0 ≤ C' → ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ C : ℝ, 1 ≤ C → ∃ X₀ : ℝ, ∀ X ≥ X₀,
  ∀ L₁ L₂ h : ℂ → ℂ, Differentiable ℂ L₁ → Differentiable ℂ L₂ → Differentiable ℂ h →
  (∀ u ∈ Metric.closedBall (2 : ℂ) 3, ‖L₁ u‖ ≤ C * X ^ C' ∧ ‖L₂ u‖ ≤ C * X ^ C') → C⁻¹ ≤ ‖L₂ 2‖ →
  (∀ u : ℂ, -β / 2 ≤ u.re → ‖h u‖ ≤ C * (1 + ‖u‖)) →
  (∀ u : ℂ, u.re = 3 → |u.im| ≤ 2 → ‖L₁ u - exp (h u) * L₂ u‖ ≤ C / X ^ (A / 2)) →
  1 ≤ volume {t : ℝ | |t| ≤ 1 ∧ L₂ (t * I) ≠ 0 ∧ ‖L₁ (t * I) / L₂ (t * I) - exp (h (t * I))‖ ≤ X⁻¹}
def Limit : Prop := ∀ (β C : ℝ) (g : ℕ → ℂ → ℂ) (c : ℕ → ℕ → ℂ) (x x' ε : ℕ → ℝ), 0 < β →
  (∀ e, DifferentiableOn ℂ (g e) {u | -β / 2 < u.re}) → (∀ e (u : ℂ), -β / 2 < u.re → ‖g e u‖ ≤ C * (1 + ‖u‖)) →
  (∀ e, c e 0 = 0 ∧ c e 1 = 0 ∧ ∀ n, ‖c e n‖ ≤ C * n) →
  (∀ e (u : ℂ), 3 ≤ u.re → HasSum (fun n : ℕ => c e n * (n : ℂ) ^ (-u)) (g e u)) → Tendsto ε atTop (𝓝 0) →
  (∀ e, 1 ≤ volume {t : ℝ | |t| ≤ 1 ∧ ∃ j : ℤ, |(g e (t * I)).im + x e * t + x' e - j * Real.pi| ≤ ε e}) →
  ∀ n, Tendsto (fun e => c e n) atTop (𝓝 0)

def FinChar {K : Type} [Field K] [NumberField K] (χ : RamanujanSelberg.Form K) : Prop := χ.n = 1 ∧ Sph χ.φ ∧
  ∃ m : ℕ, 0 < m ∧ EqAtAlmostAllPlaces (cuspFormDatum χ ^ m) 1
def Tw : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ f χ : RamanujanSelberg.Form K, Sph f.φ → Sph χ.φ → χ.n = 1 → ∃ g : RamanujanSelberg.Form K, Sph g.φ ∧ g.n = f.n ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) ∧
  (∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ g : RamanujanSelberg.Form K, Sph g.φ ∧ g.n = f.n ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum f))) ∧
  ∃ o : RamanujanSelberg.Form K, FinChar o ∧ EqAtAlmostAllPlaces (cuspFormDatum o) 1
def Chars : Prop := AllExt fun k K _ _ _ _ _ => ∃ η : ℕ → RamanujanSelberg.Form K, (∀ i, FinChar (η i) ∧ EqAtAlmostAllPlaces (cuspFormDatum (η i) ^ 2) 1) ∧
  ∀ χ χ' : RamanujanSelberg.Form K, FinChar χ → FinChar χ' → ∃ i₀ : ℕ,
    (∀ i ≥ i₀, Pair (ind k (cuspFormDatum χ * cuspFormDatum (η i))) (ind k (cuspFormDatum χ * cuspFormDatum (η i))) 1) ∧
    ∀ r : ℕ → Dat k, (∀ i, r i = ind k (cuspFormDatum χ * cuspFormDatum (η i)) * star (ind k (cuspFormDatum χ' * cuspFormDatum (η i))) -
        ind k (cuspFormDatum χ * star (cuspFormDatum χ'))) →
      ∀ i ≥ i₀, ∀ j ≥ i₀, ∃ n : ℕ, Pair (r i) (r j) n ∧ n ≤ Module.finrank k K ^ 4 ∧ (i ≠ j → n = 0)
def CharInd : Prop := AllExt fun k K _ _ _ _ _ => WeakTensorProductExists k → PP k K → ∀ χ : RamanujanSelberg.Form K, FinChar χ → Auto (ind k (cuspFormDatum χ))
def Core : Prop := AllExt fun k K _ _ _ _ _ => WeakTensorProductExists k → PP k K → ∀ B : RamanujanSelberg.Form K, Sph B.φ → ∃ S : RamanujanSelberg.RealIsobaricSum k, WeakInd B S
def UnderH (P : ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], RamanujanSelberg.Form K → Prop) : Prop :=
  ∀ (k k' L K : DworkFamily.St.Fld) [NumberField k] [IsCMField k] [NumberField K] (hS : FieldTowers.Setting k k' L K),
  FieldTowers.BaseField' k → FieldTowers.H' k k' L K (hS.le1.trans hS.le2) →
    ∀ B : RamanujanSelberg.Form K, Sph B.φ → letI := ArtinGalois.alg (hS.le1.trans hS.le2); P k K B
def InducedContinuationUnderHyp : Prop := UnderH fun k _ _ _ _ _ _ B => InducedPairContinuation k B
def InducedEqOfPairZeroUnderHyp : Prop := UnderH fun k _ _ _ _ _ _ B => InducedEqOfPairZero k B
def PositiveConstituentUnderHyp : Prop := UnderH fun k _ _ _ _ _ _ B => IntegralPairings k B ∧ ExistsPositivePairConstituent k B
end ArtinGalois.InducedDatumApproximation
