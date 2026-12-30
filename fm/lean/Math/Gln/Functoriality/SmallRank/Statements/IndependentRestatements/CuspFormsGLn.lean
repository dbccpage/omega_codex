import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology RamanujanSelberg
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace CuspFormTheorems
variable {F : Type} [Field F] [NumberField F]

def Eig (f : Form F) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a
def Same (f g : Form F) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ a
def InfOf (f : Form F) (τ : F →+* ℂ) (l : Multiset ℂ) : Prop := ∃ g, Same f g ∧ HasInfinitesimalCharacter τ g.φ l
def Alg (f : Form F) : Prop := ∃ x : ℝ, ∀ τ, ∃ l, InfOf f τ l ∧ ∀ z ∈ l, ∃ m : ℤ, z + x = ((f.n : ℂ) - 1) / 2 + m
def Reg (f : Form F) : Prop := ∀ τ, ∃ l, InfOf f τ l ∧ l.Nodup
def SqInt (v : Pl F) (f : Form F) : Prop := ∃ g, Same f g ∧
  ∃ μ : Measure (G F g.n ⧸ RationalTimesCentre F g.n), IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G F g.n) _ μ ∧
    ∀ ν : Measure (GeneralLinearGroup.det : GL (Fin g.n) (v.adicCompletion F) →* (v.adicCompletion F)ˣ).ker,
      ν.IsHaarMeasure → MemLp (fun h => ∫ y, g.φ (y.out⁻¹ * finitePlaceEmbedding v h.1) * star (g.φ y.out⁻¹) ∂μ) 2 ν
def SelfDual (f χ : Form F) : Prop := χ.n = 1 ∧
  ∀ᶠ v in cofinite, ∃ a c, Sat v f.φ a ∧ Sat v χ.φ {c} ∧ a.map (·⁻¹) = a.map (c * ·)
def Dihedral (f : Form F) : Prop := ∃ η : Form F, η.n = 1 ∧ (∃ g h, η.φ g ≠ η.φ h) ∧
  ∀ᶠ v in cofinite, ∃ a c, Sat v f.φ a ∧ Sat v η.φ {c} ∧ a = a.map (c * ·)
def Density (A : Set (Pl F)) (d : ℝ) : Prop :=
  Tendsto (fun x : ℝ => ({v ∈ A | q v ≤ x}.ncard : ℝ) / ({v : Pl F | q v ≤ x}.ncard : ℝ)) atTop (𝓝 d)
def wedge2 (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard 2).map Multiset.prod
def sym2 (a : Multiset ℂ) : Multiset ℂ := wedge2 a + a.map (· ^ 2)
def sym2A (l : Multiset ℂ) : Multiset ℂ := (l.powersetCard 2).map Multiset.sum + l.map (2 * ·)
def ad (a : Multiset ℂ) : Multiset ℂ := (a.bind fun z => a.map (z / ·)).erase 1
def adA (l : Multiset ℂ) : Multiset ℂ := (l.bind fun z => l.map (z - ·)).erase 0
def sym3 (α β γ : ℂ) : Multiset ℂ :=
  {α^3, β^3, γ^3, α^2*β, α^2*γ, β^2*α, β^2*γ, γ^2*α, γ^2*β, α*β*γ}
def symmetricCubeSums (α β γ : ℂ) : Multiset ℂ :=
  {3*α, 3*β, 3*γ, 2*α+β, 2*α+γ, 2*β+α, 2*β+γ, 2*γ+α, 2*γ+β, α+β+γ}
def eul (a : Multiset ℂ) (X : ℂ) : ℂ := (a.map fun z => 1 - z * X).prod
def Cont (S : Finset (Pl F)) (E : Pl F → ℂ → ℂ) (L : ℂ → ℂ) : Prop := MeromorphicOn L Set.univ ∧
  ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → HasProd (fun v : {v : Pl F // v ∉ S} => (E v.1 ((q v.1 : ℂ) ^ (-s)))⁻¹) (L s)
def PoleAtOne (P : Prop) (L L' : ℂ → ℂ) : Prop :=
  (P → (meromorphicOrderAt L 1 = (-1 : ℤ) ∧ meromorphicOrderAt L' 1 = 0) ∨
    (meromorphicOrderAt L 1 = 0 ∧ meromorphicOrderAt L' 1 = (-1 : ℤ))) ∧
  (¬ P → meromorphicOrderAt L 1 = 0 ∧ meromorphicOrderAt L' 1 = 0)
variable (F) in
def IsTotallyRealOrCM₃ : Prop := IsTotallyReal F ∨ IsCMField F

section ext
variable (F) {K : Type} [Field K] [NumberField K] [Algebra F K]
variable {F} in
def AsaiFac (ε : ℂ) (f : Form K) (v : Pl F) (E : ℂ → ℂ) : Prop :=
  (∃ (w w' : Pl K) (a b : Multiset ℂ), w ≠ w' ∧ w.under (𝓞 F) = v ∧ w'.under (𝓞 F) = v ∧ Sat w f.φ a ∧ Sat w' f.φ b ∧
    E = eul (a.bind fun z => b.map (z * ·))) ∨
  (∃ (w : Pl K) (a : Multiset ℂ), w.under (𝓞 F) = v ∧ w.asIdeal.inertiaDeg (𝓞 F) = 2 ∧ Sat w f.φ a ∧
    E = fun X => eul a (ε * X) * eul (wedge2 a) (X ^ 2))
variable {F} in
def ConjDual (σ : K ≃ₐ[F] K) (f : Form K) : Prop := ∀ᶠ w : Pl K in cofinite, ∃ (w' : Pl K) (a : Multiset ℂ),
  (∀ x : 𝓞 K, x ∈ w'.asIdeal ↔ σ • x ∈ w.asIdeal) ∧ Sat w f.φ a ∧ Sat w' f.φ (a.map (·⁻¹))
end ext

def T1 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, Eig f → Alg f → f.Tempered
def T2 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, Eig f → (∃ v, SqInt v f) → f.Tempered
def T3 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, 2 ≤ f.n →
  ∀ v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ q v ^ (1 / 2 - 1 / (2 * ((f.n / 2 : ℕ) : ℝ)) : ℝ)
def T4 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, Eig f →
  ((∃ v, IsTemperedAtPlace (finitePlaceEmbedding v) f.φ) → f.Tempered) ∧
  ((∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) f.φ) ∨
    (∃ w hw, IsTemperedAtPlace (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) f.φ) →
    ∀ v a, Sat v f.φ a → ∀ z ∈ a, ‖z‖ ≤ q v ^ (1 / 4 : ℝ))
def T5 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, Eig f →
  f.n ≤ 6 ∨ (f.n = 7 ∧ ∃ χ, SelfDual f χ) → f.Tempered
def T6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  IsTotallyReal F → IsTotallyReal K → ∀ f : Form F, f.n.Prime → Eig f → Alg f → Reg f → ∃ g : Form K, g.n = f.n ∧
    (∀ (w : Pl K) a, Sat (w.under (𝓞 F)) f.φ a → Sat w g.φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∧
    ∀ (τ : K →+* ℂ) l, InfOf f (τ.comp (algebraMap F K)) l → HasInfinitesimalCharacter τ g.φ l
def T7 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  Tendsto (fun x : ℝ => ({v : Pl F | q v ≤ x}.ncard : ℝ) / (x / Real.log x)) atTop (𝓝 1)
def T8 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, f.n = 2 → Eig f → ¬ Dihedral f →
  (∃ τ s t, s ≠ t ∧ InfOf f τ {s, t}) →
  (∀ k : ℕ, ∃ g : Form F, g.n = k + 1 ∧
    (∀ v α β, Sat v f.φ {α, β} → Sat v g.φ ((Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j)) ∧
    ∀ τ s t, InfOf f τ {s, t} → HasInfinitesimalCharacter τ g.φ ((Multiset.range (k + 1)).map fun j : ℕ => (k - j : ℂ) * s + j * t)) ∧
  (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 → Density {v | ∃ α β, Sat v f.φ {α, β} ∧ ‖α + β‖ ∈ Set.Icc a b}
    (∫ t in a..b, √(4 - t ^ 2) / Real.pi)) ∧
  ((∀ z g, f.φ (blockScalarDiagonal f.n z * g) = f.φ g) → ∀ a b : ℝ, -2 ≤ a → a ≤ b → b ≤ 2 →
    Density {v | ∃ α β, Sat v f.φ {α, β} ∧ ∃ t ∈ Set.Icc a b, α + β = (t : ℝ)}
      (∫ t in a..b, √(4 - t ^ 2) / (2 * Real.pi)))
def T9 : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyRealOrCM₃ F → ∀ f : Form F, f.n = 3 → Eig f →
  (∃ S : RealIsobaricSum F, S.rank = 6 ∧ S.Unitary ∧ (∀ v a, Sat v f.φ a → S.HasIsobaricSatakeParameters v (sym2 a)) ∧
    ∀ τ l, InfOf f τ l → S.HasIsobaricInfinitesimalCharacter τ (sym2A l)) ∧
  (∃ S : RealIsobaricSum F, S.rank = 8 ∧ S.Unitary ∧ (∀ v a, Sat v f.φ a → S.HasIsobaricSatakeParameters v (ad a)) ∧
    ∀ τ l, InfOf f τ l → S.HasIsobaricInfinitesimalCharacter τ (adA l)) ∧
  ((∃ g : Form F, g.n = 8 ∧ ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (ad a)) →
    ∃ S : RealIsobaricSum F, S.rank = 10 ∧ (∀ v α β γ, Sat v f.φ {α, β, γ} → S.HasIsobaricSatakeParameters v (sym3 α β γ)) ∧
      ∀ τ α β γ, InfOf f τ {α, β, γ} → S.HasIsobaricInfinitesimalCharacter τ (symmetricCubeSums α β γ))
def FormCharacterTheorem : Prop := ∀ (F : Type) [Field F] [NumberField F] (f χ : Form F) (S : Finset (Pl F))
  (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 → (∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) →
  (∃ L, Cont S (fun v X => eul (wedge2 (a v)) (c v * X)) L) ∧ ∃ L, Cont S (fun v X => eul (sym2 (a v)) (c v * X)) L
def FormCharacterSignTheorem : Prop := ∀ (F : Type) [Field F] [NumberField F] (f χ : Form F) (S : Finset (Pl F))
  (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 → (∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) → f.IsTemperedAtAlmostAllPlaces →
  ∃ L L', Cont S (fun v X => eul (wedge2 (a v)) (c v * X)) L ∧ Cont S (fun v X => eul (sym2 (a v)) (c v * X)) L' ∧
    (∀ s : ℂ, 1 < s.re → meromorphicOrderAt L s = 0 ∧ meromorphicOrderAt L' s = 0) ∧
    PoleAtOne (SelfDual f χ) L L'
def QuadraticExtensionOfCMTheorem : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
  IsCMField F → Module.finrank F K = 2 → ∀ σ : K ≃ₐ[F] K, σ ≠ 1 → ∀ (f : Form K) (S : Finset (Pl F))
  (E E' : Pl F → ℂ → ℂ), (∀ v ∉ S, AsaiFac 1 f v (E v) ∧ AsaiFac (-1) f v (E' v)) →
  ∃ L L', Cont S E L ∧ Cont S E' L' ∧
    (∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt L s ≤ 0 ∧ meromorphicOrderAt L' s ≤ 0) ∧
    PoleAtOne (ConjDual σ f) L L'
end CuspFormTheorems
