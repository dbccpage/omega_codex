import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
noncomputable section
open Classical Matrix Filter IntermediateField
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l)
structure Pc where
  W : ValuationSubring (MarkedLineTower l a3)
  f : W →+* ℂ_[l]
  loc : IsLocalHom f
  cst : ∀ c, ∃ h : cM l a3 c ∈ W, f ⟨_, h⟩ = ι c
def Kq {ι : Qb →+* ℂ_[l]} (P P' : Pc ι) (π : TripodTowerAut l) (σ : Au l) : Prop :=
  (∀ z, π z ∈ P'.W ↔ z ∈ P.W) ∧ ∀ (z : P.W) (z' : P'.W), z'.1 = π z.1 → P'.f z' = σ (P.f z)
def IsPt (s : Au l → TripodTowerAut l) : Prop := ∃ P : Pc ι, ∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ
def Emb (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) (s : Au l → TripodTowerAut l) : Prop := (∀ c, j (cO c) = ι c) ∧ j xO ∈ k.1 ∧
  ∀ σ, IsIsometryFixingField k σ → ∀ z : MarkedLineTower l a3, j (s σ z) = σ (j z)
def H1 (U : Fam l 3) : Prop := ∀ x, ¬ Wall x → (sm x < 1 → HasPureHodgeTateWeight (fun σ => U σ x) 0) ∧ (2 < sm x → HasPureHodgeTateWeight (fun σ => U σ x) (-1))
def sw (x : PruferNode l 3) : PruferNode l 3 := ![-(x 0 + x 1 + x 2), x 1, x 2]
end D
def P0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) ψ p (θ : PruferGroup l) (f : PruferNode l 1 → ℂ_[l]), PeriodModuleDatum E ψ p → HasGrowthOrder E (fr θ) f →
  (∀ x, 1 ≤ fr (x 0) + fr θ → f x = 0) → ∃ g, HasGrowthOrder E 0 g ∧ ∀ x, f x = g x * p ![x 0, θ]
def RL : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) ψ p (θ : PruferGroup l) (f : PruferNode l 1 → ℂ_[l]) (β : Au l → PruferNode l 1 → ℂ_[l])
    (ρ : ℝ), PeriodModuleDatum E ψ p → HasGrowthOrder E (fr θ) f → (∀ x, 1 ≤ fr (x 0) + fr θ → f x = 0) → f 0 ≠ 0 → ρ < 1 →
    (∀ σ, IsIsometryFixingField k σ → Bd E 1 (β σ) ∧ ∀ x, ‖β σ x - 1‖ ≤ ρ ∧ β σ x * ψ σ ![x 0, θ] * σ (f x) = f x) →
  ∀ x, fr (x 0) + fr θ < 1 → f x ≠ 0
def EA : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) (k : FinitePadicSubfield l) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]), (∀ c, j (cO c) = ι c) → j xO ∈ k.1 →
  (∃ s, Emb ι k j s) ∧ ∀ s, Emb ι k j s → Sec ι k s ∧ ∀ σ, IsIsometryFixingField k σ → ∃ φ g, X.Adm φ g σ ∧
    (∀ y, φ (X.ρ ![y, 0, 0]) = X.ρ ![y, 0, 0]) ∧ (∀ z : MarkedLineTower l a3, g z = s σ z) ∧ ∀ c, j (g c) = σ (j c)
def PW : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) (k : FinitePadicSubfield l) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) P, (∀ c, j (cO c) = ι c) → j xO ∈ k.1 →
  Per X j ![0, 1, xO] ![1, -1, 1] P → ∀ x, x 2 = 0 → sm x < 1 → P x 1 1 ≠ 0
def PQ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) (k : FinitePadicSubfield l) (j : RatFuncAlgebraicClosure₄ →+* ℂ_[l]) P, (∀ c, j (cO c) = ι c) → j xO ∈ k.1 →
  Per X j ![0, 1, xO] ![1, -1, 1] P → ∀ x, sm x < 1 → P x 0 0 * P x 1 1 - P x 0 1 * P x 1 0 ≠ 0
def DM : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ X : F4 E e, ∃ B : NodeMatrixFamily l 3,
  (∀ i j, IsIwasawaFunction₂ E fun x => B x i j) ∧ (∃ u, IsIwasawaFunction₂ E u ∧ ‖u 0‖ = 1 ∧
    ∀ x, (B x).det = u x * (S E (x 0) * S E (x 1) * S E (x 2)) * S E (x 0 + x 1 + x 2)) ∧
  (∀ x, x 2 = 0 → B x = !![-(S E (x 0) * S E (x 1)), 0; 0, 0]) ∧
  (∀ x, x 0 + x 1 + x 2 = 0 → B x *ᵥ ![S E (x 2), S E (x 0)] = 0 ∧ ![S E (-x 2), S E (-x 0)] ᵥ* B x = 0) ∧
  ∀ φ g σ U, X.Adm φ g σ → X.Act φ σ U → ∀ x,
    chi σ • (U (-x) * (B x).map σ * (U x)ᵀ) = (dq E σ (x 0) * dq E σ (x 1) * dq E σ (x 2)) • B x
def HE : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → ∀ k j s, Emb ι k j s → H1 fun σ => U (s σ)
def SL : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (k : FinitePadicSubfield l) (U : Au l → Matrix n n ℂ_[l]) (Θ : Matrix n n ℂ_[l]),
  Coc k U → IsSen U Θ → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ U' Θ', Coc k U' → IsSen U' Θ' →
    (∀ σ, IsIsometryFixingField k σ → EntriesNormLe₁₆ (U' σ - U σ) δ) → EntriesNormLe₁₆ (Θ' - Θ) ε
def Lg : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (K L : Type) [Field K] [Countable K] [Field L] [Algebra K L] (i : K →+* ℂ_[l])
    (t : L) (W : ValuationSubring L), (∀ c, i c ∈ k.1) → FiniteDimensional K⟮t⟯ L → Transcendental K t →
    (∀ c, algebraMap K L c ∈ W) → (∀ z ∈ W, ∃ c, W.valuation (z - algebraMap K L c) < 1) →
  ∀ (J : Finset L), ∀ ε > (0 : ℝ), ∃ j : L →+* ℂ_[l], (∀ z, j z ∈ k.1) ∧ (∀ c, j (algebraMap K L c) = i c) ∧
    ∀ z ∈ J, W.valuation z < 1 → ‖j z‖ ≤ ε
def AP : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (P : Pc ι), Sec ι k s →
  (∀ σ, IsIsometryFixingField k σ → Kq P P (s σ) σ) → ∀ (J : Finset (MarkedLineTower l a3)), ∀ ε > (0 : ℝ), ∃ j s', Emb ι k j s' ∧
    (∀ σ, IsIsometryFixingField k σ → ∀ z ∈ J, s' σ z = s σ z) ∧ ∀ z : P.W, z.1 ∈ J → ‖j z.1 - P.f z‖ ≤ ε
def Dn : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Qb →+* ℂ_[l]), DenseRange ι ∧ (∀ k : FinitePadicSubfield l, ∃ c, k.1 = ℚ_[l]⟮ι c⟯) ∧
  ∀ (k : FinitePadicSubfield l) (g : Qb ≃+* Qb), (∀ c, ι c ∈ k.1 → g c = c) → ∃ σ, IsIsometryFixingField k σ ∧ ∀ c, σ (ι c) = ι (g c)
def HP : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → ∀ k,
  (∀ s, Sec ι k s → IsPt ι k s → H1 (fun σ => U (s σ)) ∧ H0 fun σ => U (s σ)) ∧ ∃ s, Sec ι k s ∧ IsPt ι k s
def Mv : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U →
  ∃ (m : TripodTowerAut l) (ρ : PruferNode l 2 → MarkedLineTower l a3), m (tM l a3) = (tM l a3)⁻¹ ∧ (∀ c, m (cM l a3 c) = cM l a3 c) ∧ Rts (q3 l) ρ ∧
    ∀ x, x 0 ≠ 0 → x 0 + x 1 + x 2 ≠ 0 → ∃ C : Matrix (Fin 2) (Fin 2) ℂ_[l], IsUnit C ∧ (∀ i j, IsAlgebraic ℚ_[l] (C i j)) ∧
      ∀ π σ κ, Iso σ → TripodAutLiesOver ι π σ → IsKummerCharacter₄ e ρ π κ →
        E.1 (κ ![x 2, 0]) • (U (m * π * m⁻¹) (sw x) * C.map σ) = C * U π x
def Mw : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (m : TripodTowerAut l) A B,
  m (tM l a3) = (tM l a3)⁻¹ → (∀ c, m (cM l a3 c) = cM l a3 c) → Sec ι k s → IsKummerValuationPair E e k s A B →
  Sec ι k (fun σ => m * s σ * m⁻¹) ∧ IsKummerValuationPair E e k (fun σ => m * s σ * m⁻¹) (-A) (B - A) ∧
    ∀ c ∈ Fpp l, ∃ c' ∈ Fpp l, ∀ z, c' (m z) = m (c z)
def HT2 : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) →
    (∀ x, x 2 = 0 → sm x < 1 → HasPureHodgeTateWeight (fun σ => U (s σ) x) 0) ∧
    ∀ s', Sec ι k s' → (∀ σ, IsIsometryFixingField k σ → ∃ c ∈ Fpp l, ∀ z, s' σ z = c (s σ z)) → H0 (fun σ => U (s' σ)) →
      ∀ x, ∃ Y : Matrix (Fin 2) (Fin 2) ℂ_[l], Y.det = 1 ∧ (∀ i j, IsAlgebraic ℚ_[l] (Y i j)) ∧
        ∀ σ, IsIsometryFixingField k σ → Y * U (s σ) x = U (s' σ) x * Y.map σ
end PadicSections.G.SectionDatumSenTheory
