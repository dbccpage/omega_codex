import Gln.Functoriality.SmallRank.Statements.Ramanujan.Temperedness
open NumberField IsDedekindDomain Filter Complex
open scoped Classical Topology
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def pairs (op : ℂ → ℂ → ℂ) (a b : Multiset ℂ) : Multiset ℂ := a.bind fun x => b.map (op x)
def exteriorSquareProducts (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard 2).map Multiset.prod
def exteriorSquareSums (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard 2).map Multiset.sum
def sym2 (a : Multiset ℂ) : Multiset ℂ := a.map (· ^ 2) + exteriorSquareProducts a
def symmetricSquareSums (a : Multiset ℂ) : Multiset ℂ := a.map (2 * ·) + exteriorSquareSums a
section
variable {F : Type} [Field F] [NumberField F]
def HasLift (f : Form F) (N : ℕ) (R R' : Multiset ℂ → Multiset ℂ → Prop) : Prop := ∃ S : RealIsobaricSum F, S.rank = N ∧ S.Unitary ∧
  (∀ v a, Sat v f.φ a → ∃ b, S.HasIsobaricSatakeParameters v b ∧ R a b) ∧ ∀ τ l, HasInfinitesimalCharacter τ f.φ l → ∃ m, S.HasIsobaricInfinitesimalCharacter τ m ∧ R' l m
def Euler (P : Pl F → ℂ → ℂ) (S : Finset (Pl F)) (x : ℝ) (L : ℂ → ℂ) : Prop := ∀ s : ℂ, x < s.re →
  HasProd (fun v : {v // v ∉ S} => (P v.1 ((q v.1 : ℂ) ^ (-s)))⁻¹) (L s)
def inverseEulerFactor (t : Multiset ℂ) (X : ℂ) : ℂ := (t.map (1 - · * X)).prod
end
def SymmetricSquareAdjointLiftsGL3 : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 3 →
  HasLift f 6 (fun a b => b = sym2 a) (fun l m => m = symmetricSquareSums l) ∧
  HasLift f 8 (fun a b => b + {1} = pairs (· / ·) a a) (fun l m => m + {0} = pairs (· - ·) l l) ∧
  HasLift f 15 (fun a b => b + a = pairs (· / ·) (sym2 a) a) (fun l m => m + l = pairs (· - ·) (symmetricSquareSums l) l) ∧
  HasLift f 15 (fun a b => b + a.map (·⁻¹) = pairs (· / ·) a (sym2 a)) (fun l m => m + l.map (-·) = pairs (· - ·) l (symmetricSquareSums l))
def asaiLocalFactor {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (ε : ℂ) (b : Pl K → Multiset ℂ)
    (v : Pl F) (X : ℂ) : ℂ :=
  if h : ∃ p : Pl K × Pl K, p.1 ≠ p.2 ∧ p.1.under (𝓞 F) = v ∧ p.2.under (𝓞 F) = v then
    inverseEulerFactor (pairs (· * ·) (b h.choose.1) (b h.choose.2)) X
  else ∏ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, inverseEulerFactor (b w) (ε * X) * inverseEulerFactor (exteriorSquareProducts (b w)) (X ^ 2)
def NoZero (L : ℂ → ℂ) : Prop := MeromorphicOn L Set.univ ∧ ∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt L s = 0 ∨
  (s.re = 1 ∧ meromorphicOrderAt L s = (-1 : ℤ))
def Share (L L' : ℂ → ℂ) (D : ℝ → Prop) : Prop := NoZero L ∧ NoZero L' ∧ ∀ t : ℝ,
  meromorphicOrderAt L (1 + t * I) + meromorphicOrderAt L' (1 + t * I) = if D t then ((-1 : ℤ) : WithTop ℤ) else 0
def AsaiPole : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsCMField F] [Field K] [NumberField K] [Algebra F K]
  (σ : K ≃ₐ[F] K), Module.finrank F K = 2 → σ ≠ 1 → ∀ (f : Form K) (b : Pl K → Multiset ℂ), (∀ᶠ w in cofinite, Sat w f.φ (b w)) →
  ∀ᶠ S : Finset (Pl F) in atTop, ∃ (L L' : ℂ → ℂ) (x : ℝ), Euler (asaiLocalFactor 1 b) S x L ∧ Euler (asaiLocalFactor (-1) b) S x L' ∧
    (∀ s : ℂ, s.re ≠ 1 → AnalyticAt ℂ L s ∧ AnalyticAt ℂ L' s) ∧
    Share L L' fun t => ∀ᶠ w : Pl K in cofinite, ∀ w' : Pl K,
      (∀ x, x ∈ w'.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* K) x ∈ w.asIdeal) →
      b w' = (b w).map fun z => (q w : ℂ) ^ (t * I) / z
def ExtSq : Prop := ∀ (F : Type) [Field F] [NumberField F] (f χ : Form F) (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 →
  (∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) → ∀ᶠ S : Finset (Pl F) in atTop, ∃ (L L' : ℂ → ℂ) (x t : ℝ),
    Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S x L ∧ Euler (fun v X => inverseEulerFactor (sym2 (a v)) (c v * X)) S x L' ∧
    MeromorphicOn L' Set.univ ∧ ∃ g, Differentiable ℂ g ∧ ∀ s : ℂ, s ≠ t * I → s ≠ 1 + t * I → g s = (s - t * I) * (s - 1 - t * I) * L s
def OrthogonalSymplecticDichotomy : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ (f χ : Form F) (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 →
  (∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} ∧ ∀ z ∈ a v, ‖z‖ = 1) → ∀ᶠ S : Finset (Pl F) in atTop, ∃ L L' : ℂ → ℂ,
    Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S 1 L ∧ Euler (fun v X => inverseEulerFactor (sym2 (a v)) (c v * X)) S 1 L' ∧
    Share L L' fun t => ∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map fun z => (q v : ℂ) ^ (t * I) / z
def FrobSchur : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ (f χ : Form F) (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 →
  (∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} ∧ ∀ z ∈ a v, ‖z‖ = 1) → ∃ ε : ℤ,
    Tendsto (fun s : ℝ => (∑' v, c v * ((a v).map (· ^ 2)).sum * (q v ^ (-s) : ℝ)) / (Real.log (s - 1)⁻¹ : ℝ)) (𝓝[>] 1) (𝓝 (ε : ℂ)) ∧
    ε ^ 2 = if ∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map (·⁻¹) then 1 else 0
end CyclicBaseChange
