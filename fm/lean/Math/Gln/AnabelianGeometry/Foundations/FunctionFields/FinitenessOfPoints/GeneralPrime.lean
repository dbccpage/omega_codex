import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.HomothetyRigidity
import Gln.AnabelianGeometry.Foundations.FunctionFields.FinitenessOfPoints.SurfaceGroupRankTwo
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.RigidFormStatement

noncomputable section

universe u

open Filter Topology Matrix

namespace PadicSections
namespace H

variable {A : Type} [AddCommGroup A]

def JacobianGaloisData.ZmP (D : JacobianGaloisData A) (p m : ℕ) : Set (TOm × TOm) :=
  {c | c ∈ testPts TOm ∧ ∃ a : ℕ, (m * p ^ a) • D.κ c = 0}

def HasGaloisHomothetyAtPrime (p : ℕ) (D : JacobianGaloisData A) : Prop := ∀ m : ℕ, 1 ≤ m → ∃ (d : ℤ) (σ : TOm ≃ₐ[ℚ] TOm),
  3 ≤ d ∧ ∀ z : A, (∃ a : ℕ, (m * p ^ a) • z = 0) → D.act σ z = d • z

def TScalP (p : ℕ) (D : JacobianGaloisData A) : Prop := ∀ L : IntermediateField ℚ TOm,
  FiniteDimensional ℚ L → ∃ t : ℕ, 1 ≤ t ∧ ∀ e : ℤ, ∃ σ, TFixes L σ ∧
    ∀ z : A, (∃ a : ℕ, p ^ a • z = 0) → D.act σ z = (1 + (p : ℤ) ^ t * e) • z

def LevelSetsFiniteAtPrime (p : ℕ) (D : JacobianGaloisData A) : Prop := ∀ m : ℕ, 1 ≤ m → (D.ZmP p m).Finite

def TCountP (p : ℕ) (D : JacobianGaloisData A) : Prop := ∀ L : IntermediateField ℚ TOm,
  FiniteDimensional ℚ L → (testPtsIn L).Infinite → ∃ m : ℕ, 1 ≤ m ∧
    ∀ N : ℕ, ∃ S : Finset (TOm × TOm), N ≤ S.card ∧ (↑S : Set (TOm × TOm)) ⊆ D.ZmP p m

def SameResidueOnCurve (p : ℕ) [Fact p.Prime] (j : TOm →+* PadicAlgCl p) (X : PadicAlgCl p × PadicAlgCl p)
    (r : TOm × TOm) : Prop :=
  (‖X.1 - j r.1‖ < 1 ∧ ‖X.2 - j r.2‖ < 1) ∨
  (1 < ‖X.1‖ ∧ 1 < ‖j r.1‖ ∧ ‖X.2 / X.1 ^ 4 - j (r.2 / r.1 ^ 4)‖ < 1)

def ResidueTorsionUniformBoundAtPrime (p : ℕ) [Fact p.Prime] (D : JacobianGaloisData A) : Prop :=
  ∀ (j : TOm →+* PadicAlgCl p) (R : Finset (TOm × TOm)),
  (↑R : Set (TOm × TOm)) ⊆ testPts TOm → ∃ m : ℕ, 1 ≤ m ∧ ∀ c ∈ testPts TOm,
    (∃ n : ℕ, 1 ≤ n ∧ n • D.κ c = 0) → (∃ r ∈ R, SameResidueOnCurve p j (j c.1, j c.2) r) →
      ∃ a : ℕ, (m * p ^ a) • D.κ c = 0

def TLimOfP (p : ℕ) [Fact p.Prime] (j : TOm →+* PadicAlgCl p) (X : PadicAlgCl p × PadicAlgCl p) :
    Prop :=
  ∃ L : IntermediateField ℚ TOm, FiniteDimensional ℚ L ∧ ∃ c : ℕ → TOm × TOm,
    Function.Injective c ∧ (∀ i, c i ∈ testPtsIn L) ∧
    Tendsto (fun i => (j (c i).1, j (c i).2)) atTop (𝓝 X)

def TLem1P (p : ℕ) [Fact p.Prime] (D : JacobianGaloisData A) : Prop :=
  ∀ (j : TOm →+* PadicAlgCl p) (X : PadicAlgCl p × PadicAlgCl p), TLimOfP p j X →
  ∃ c ∈ testPts TOm, (j c.1, j c.2) = X ∧ ∃ n : ℕ, 1 ≤ n ∧ n • D.κ c = 0

def TChain5P (p : ℕ) [Fact p.Prime] : Prop := ∀ L : IntermediateField ℚ TOm,
  FiniteDimensional ℚ L → (testPtsIn L).Infinite →
  ∃ (j : TOm →+* PadicAlgCl p) (R : Finset (TOm × TOm)),
    (↑R : Set (TOm × TOm)) ⊆ testPts TOm ∧
    ∀ N : ℕ, ∃ S : Finset (PadicAlgCl p × PadicAlgCl p), N ≤ S.card ∧
      ∀ X ∈ S, TLimOfP p j X ∧ ∃ r ∈ R, SameResidueOnCurve p j X r

def TSec3LinP (p : ℕ) [Fact p.Prime] : Prop := (∀ t : ZMod p, t ^ 2 ≠ -1) →
  ∀ (I : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p]), I * I = -1 →
  ∀ N : ℕ, 1 ≤ N → ∀ K : Submodule ℤ_[p] (Fin 3 × Bool → ℤ_[p]),
    (∀ k ∈ K, ((-1 + 2 • I) ^ N) *ᵥ k ∈ K) → K ≠ ⊥ →
    ∃ (x : Fin 3 × Bool → ℤ_[p]) (j : ℕ),
      LinearIndependent (ZMod p) (fun (k : Fin 2) i => PadicInt.toZMod (![x, I *ᵥ x] k i)) ∧
      ∀ u ∈ Submodule.span ℤ_[p] (Set.range ![x, I *ᵥ x]), (p : ℤ_[p]) ^ j • u ∈ K

def PadicLogarithmOddPrime (p : ℕ) [Fact p.Prime] : Prop := 3 ≤ p →
  ∀ (I : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p]), I * I = -1 →
  ∀ a b : ℤ_[p], (∃ a' : ℤ_[p], a = 1 + p * a') → (∃ b' : ℤ_[p], b = p * b') →
    ∃ α β : ℤ_[p], (β = 0 ↔ b = 0) ∧ (b = 0 → a ≠ 1 → α ≠ 0) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ M,
        (a • (1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℤ_[p]) + b • I) ^ (p ^ k) =
          1 + (p : ℤ_[p]) ^ k • (α • 1 + β • I) + (p : ℤ_[p]) ^ (2 * k) • M

def RankTwoGroupHypotheses (p : ℕ) [Fact p.Prime] (g : ℕ) (F : Type) [Group F] [TopologicalSpace F]
    (x : Fin g × Bool → F) (Γ : Type) [Group Γ] (α : Γ →* MulAut F) : Prop :=
  ∃ (ab : F → (Fin g × Bool → ℤ_[p])) (ρ : Γ →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (e : Fin 2 → (Fin g × Bool → ℤ_[p])) (j : ℕ) (h : Fin 2 → Γ)
    (A : Fin 2 → Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]),
    Continuous ab ∧ (∀ a b, ab (a * b) = ab a + ab b) ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ γ f, ab (α γ f) = ρ γ *ᵥ ab f) ∧
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) ∧
    (∀ k, ∃ M, ρ (h k) = 1 + (p : ℤ_[p]) • M) ∧
    (∀ k n, 1 ≤ n → ∃ M, ρ (h k ^ p ^ n) = 1 + (p : ℤ_[p]) ^ n • A k + (p : ℤ_[p]) ^ (2 * n) • M) ∧
    (∃ a : ℤ_[p], a ≠ 0 ∧ A 0 = a • 1) ∧
    (∃ u ∈ Submodule.span ℤ_[p] (Set.range e),
      LinearIndependent ℤ_[p] ![A 0 *ᵥ u, A 1 *ᵥ u]) ∧
    (∀ u ∈ Submodule.span ℤ_[p] (Set.range e), ∃ γ : Γ, ∃ t : F, ab t = (p : ℤ_[p]) ^ j • u ∧
      ∀ f, (t * f * t⁻¹)⁻¹ * α γ f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F))

theorem rankTwoGroupHypotheses_concl (hG : ThmGPure) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (g : ℕ) (hg : 3 ≤ g)
    (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F)
    (hx : IsPresented p F x {surfaceWord g}) (Γ : Type) [Group Γ] (α : Γ →* MulAut F)
    (hα : ∀ γ, Continuous (α γ)) (hK : RankTwoGroupHypotheses p g F x Γ α) : B.PureGroupConclusion p F Γ α := by
  obtain ⟨ab, ρ, e, j, h, A, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hK
  exact hG p hp g hg F x hx Γ α hα ab h1 h2 h3 ρ h4 e h5 j h A h6 h7 h8 h9 h10

def TestCurveFundamentalGroupAtPrime (p : ℕ) [Fact p.Prime] (D : JacobianGaloisData A) : Prop :=
  ∀ (j : TOm →+* PadicAlgCl p) (L : IntermediateField ℚ TOm),
  FiniteDimensional ℚ L → ∀ (c : ℕ → TOm × TOm), Function.Injective c →
  (∀ i, c i ∈ testPtsIn L) → ∀ X : PadicAlgCl p × PadicAlgCl p,
  Tendsto (fun i => (j (c i).1, j (c i).2)) atTop (𝓝 X) →
  ∃ (S : Finset ℕ) (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F)
    (x : Fin 3 × Bool → F) (α : B.AbsGaloisGroup L →* MulAut F) (cc : ℕ → B.AbsGaloisGroup L → F),
    p ∈ S ∧ IsPresented p F x {surfaceWord 3} ∧ (∀ γ, Continuous (α γ)) ∧
    (∀ i, IsCocycle α (cc i)) ∧ B.UnrStage L S F α cc ∧ B.ContStage L F α cc ∧
    B.SpecStage L S F α cc (TOm × TOm) c ∧ B.KummerTwistedSectionsFinitelyManyPoints L F α cc ∧
    ∀ (c₀ : B.AbsGaloisGroup L → F) (α' : B.AbsGaloisGroup L →* MulAut F) (φ : ℕ → ℕ),
      IsCocycle α c₀ → B.IsConjugatedByCocycle α α' c₀ → StrictMono φ →
      (∀ U : Subgroup F, U.Normal → IsOpen (U : Set F) →
        ∃ i₀, ∀ i, i₀ ≤ i → ∀ γ, B.rel (cc (φ i)) c₀ γ ∈ U) →
      (∀ σ ∈ B.InertiaElementsOver₂ L {q | q ∉ S}, c₀ σ = 1 ∧ α' σ = 1) →
      RankTwoGroupHypotheses p 3 F x (B.AbsGaloisGroup L) α' ∨
        ∃ c' ∈ testPts TOm, (j c'.1, j c'.2) = X ∧ ∃ n : ℕ, 1 ≤ n ∧ n • D.κ c' = 0

def HomothetyOfFixedTorsionAtPrime (p : ℕ) : Prop := p.Prime → ∀ (A : Type) [AddCommGroup A] (D : JacobianGaloisData A),
  TorsionFixedOverNumberField D → TScalP p D → HasGaloisHomothetyAtPrime p D

def CountOfChainAndReductionAtPrime (p : ℕ) [Fact p.Prime] : Prop := ∀ (A : Type) [AddCommGroup A] (D : JacobianGaloisData A),
  TChain5P p → TLem1P p D → ResidueTorsionUniformBoundAtPrime p D → TCountP p D

theorem levelSetsFiniteAtPrime_of_homothety_rigidity (p : ℕ) (D : JacobianGaloisData A) (hE : TEquiv D) (hH : HasGaloisHomothetyAtPrime p D) (hR : HomothetyRigidityGeThree D) :
    LevelSetsFiniteAtPrime p D := by
  intro m hm
  obtain ⟨d, σ, hd, hσ⟩ := hH m hm
  refine (hR d hd).subset ?_
  rintro c ⟨hc, a, ha⟩
  refine ⟨hc, tAct σ c, tAct_mem σ c hc, ?_⟩
  rw [hE σ c hc]
  exact hσ _ ⟨a, ha⟩

theorem pointBound_of_levelSetsFiniteAtPrime_of_count (p : ℕ) (D : JacobianGaloisData A) (hZ : LevelSetsFiniteAtPrime p D) (hC : TCountP p D) : TestOm := by
  intro L hL
  by_contra hinf
  obtain ⟨m, hm, hN⟩ := hC L hL hinf
  obtain ⟨S, hS, hsub⟩ := hN ((hZ m hm).toFinset.card + 1)
  have : S.card ≤ (hZ m hm).toFinset.card :=
    Finset.card_le_card (fun x hx => (Set.Finite.mem_toFinset _).2 (hsub hx))
  omega

theorem limitPoint_torsion_of_fundamentalGroupAtPrime (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (D : JacobianGaloisData A) (hC : B.SectionsUnramifiedLimitRigid)
    (hG : ThmGPure) (hP : TestCurveFundamentalGroupAtPrime p D) : TLem1P p D := by
  intro j X hX
  obtain ⟨L, hL, c, hc, hcL, hT⟩ := hX
  obtain ⟨S, F, _, _, _, x, α, cc, hS, hx, hα, hcc, hU, hCo, hSp, hK, hrest⟩ :=
    hP j L hL c hc hcL X hT
  have : FiniteDimensional ℚ L := hL
  have : NumberField L := ⟨⟩
  obtain ⟨c₀, α', φ, h₀, hR, hφ, hconv, hun, hnot⟩ :=
    hC p hp 3 (by norm_num) L S hS F x hx α hα (TOm × TOm) c hc cc hcc hU hCo hSp hK
  rcases hrest c₀ α' φ h₀ hR hφ hconv hun with hK' | hfin
  · exfalso
    refine hnot (rankTwoGroupHypotheses_concl hG p hp 3 (by norm_num) F x hx _ α' ?_ hK')
    intro γ
    have hfun : ⇑(α' γ) = fun f => c₀ γ * α γ f * (c₀ γ)⁻¹ := funext (hR γ)
    rw [hfun]
    exact (continuous_const.mul (hα γ)).mul continuous_const
  · exact hfin

end H
end PadicSections

end
