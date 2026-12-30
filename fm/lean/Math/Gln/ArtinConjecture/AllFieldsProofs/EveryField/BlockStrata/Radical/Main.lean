import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Degree.Radical
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.UnipotentTrivial
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem homologyBound_mono {R Γ' I A : Type} [CommRing R] [AddCommGroup A] [Module R A] {Ψ : Sys R Γ' I A} {L L' : ℕ}
    (hle : L ≤ L') (h : HBound Ψ L) : HBound Ψ L' := by
  intro n hn x hx hdx
  exact h n (lt_of_le_of_lt (by exact_mod_cast hle) hn) x hx hdx

theorem unip_rad' (X : Side p K) (B : Blk N M K) (le : B.V ⊆ wild p K) {J J₀ : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J)
    (h₀ : IsCompactOpenSubgroupAt B.V J₀) (s : ℕ) : ∃ n > 0, ∃ e : ℕ,
    ∀ (R : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] S (δ : Fin N → (Af K)ˣ →* Rˣ), IsChar p S δ → S.ncard ≤ s →
    ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J₀ → W.ρ g = 1) →
    ∀ A₁ A, X.IsSupp S A₁ → X.IsSupp S A → B.Inv X A₁ → B.Inv X A → A₁ ⊆ A → OneKey S B A₁ A →
    ∀ (I₀ : Pos K) (k : ℕ), I₀ ∈ A \ A₁ → 0 < k → k < N → (∀ v, I₀ v ⊆ .range N ∧ (I₀ v).card = k) →
    ∀ u : Kˣ, IsSUnit (S \ B.V) (princ u) → ∀ z : par (EndAndLeviPositions.stp N K k), IsBlockScalarElement k (u ^ n) (z : GeneralLinearOver K N) →
    KillsBy (restrictToSubgroup (flatB X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k) (rad (EndAndLeviPositions.stp N K k)))
      (conjMap (flatB X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z)
      (chi S δ B I₀ u ^ n) e := by
  obtain ⟨m, hm, J₂, hJ₂, hred⟩ := unipotentOnCycles_reduce_to_trivial (p := p) B hJ h₀
  obtain ⟨L₁, hL₁⟩ := deg_rad' X B le hJ hJ₂ s
  obtain ⟨L₂, hL₂⟩ := deg_rad' X B le (isCompactOpenSubgroupAt_lvl B.V one_ne_zero) (isCompactOpenSubgroupAt_lvl B.V (Nat.factorial_ne_zero m)) s
  obtain ⟨n, hn, e, hU⟩ := unip_triv X B le (Nat.factorial_ne_zero m)
  refine ⟨n, hn, e * (max L₁ L₂ + 2) ^ 2, ?_⟩
  intro R _ _ _ S δ hS hs W hW hW₀ A₁ A hs₁ hs₂ hi₁ hi₂ hsub hkey I₀ k hI hk0 hkN hsh u hu z hz
  have hd : UnipotentRadicalHypotheses X B S A₁ A I₀ k := ⟨hs₁, hs₂, hi₁, hi₂, hsub, hkey, hI, hk0, hkN, hsh⟩
  refine hred X S δ A₁ A I₀ k u hS hd z ?_ ?_ ?_ W hW hW₀
  · intro W' hp htr
    exact homologyBound_mono (le_max_left _ _)
      (hL₁ R S δ hS hs W' hp htr A₁ A hs₁ hs₂ hi₁ hi₂ hsub hkey I₀ k hI hk0 hkN hsh)
  · intro W' hp htr
    exact homologyBound_mono (le_max_right _ _)
      (hL₂ R S δ hS hs W' hp htr A₁ A hs₁ hs₂ hi₁ hi₂ hsub hkey I₀ k hI hk0 hkN hsh)
  · intro W₀ _ _ hp
    exact hU R S δ hS W₀ hp A₁ A I₀ k hd u hu z hz

end ArtinAllFieldsProofs.StrataBlockAnnihilation
