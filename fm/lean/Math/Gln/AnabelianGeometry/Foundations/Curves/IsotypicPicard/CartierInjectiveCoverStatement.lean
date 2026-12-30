import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.ClassFunctionSymmetry
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.CharacterPartsStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CoverWithCartierInjective : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
    ∀ (Q : Type) [Group Q] [Fintype Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q)
      (ρQ : Q →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) (ρYQ : Q →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F)) (χQ : Q →* Ωˣ) (s : ℕ),
      IsFiniteQuotientData 𝓕 ρY ρZ χ q ρQ ρYQ χQ s →
    ∃ (C₀ : Cv k Ω) (j : C₀.F →ₐ[Ω] 𝓕.M.C.F) (Δ : CoordinateDerivation₂ C₀) (Δm : CoordinateDerivation₂ 𝓕.M.C), C₀.IsCurveModel ∧
      Cov C₀ 𝓕.M.C j ρYQ ∧ Δm.t₀ = j Δ.t₀ ∧
      ∀ a : ℕ, ¬ l ∣ a → ∀ u ∈ Δm.FormsWithBoundedPoles 0, IsCharacterEigenvector ρYQ (χQ ^ a) u → Δm.CartierOperator p u = 0 → u = 0

theorem ordinaryDifferentialExists_of (hRamanujanPartCartierDecomposition : RamanujanPartCartierDecomposition) (hZ1s : CoverWithCartierInjective) : OrdinaryDifferentialExists := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q _ _ q ρQ ρYQ χQ s hQd
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  obtain ⟨C₀, j, Δ, Δm, hC₀, hCov, hΔm, hinj⟩ := hZ1s p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp 𝓕 h𝓕
    ρY ρZ hPa Δ' χ hχN hχ1 hOr Q q ρQ ρYQ χQ s hQd
  obtain ⟨hq, hker, -, -, -, hs, ho⟩ := hQd
  obtain ⟨J', hJ'⟩ := hLv
  obtain ⟨a, ha⟩ := ((hOK.2.1).2 J').2.1
  have hSe : Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') = 𝒯.d.ker := by simp [Sab]
  have hkq : q.ker = N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := by
    ext g; rw [MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hcardQ : Fintype.card Q = l ^ a := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv]
    show q.ker.index = _
    rw [hkq, hSe, hJ']; exact ha
  have hcard : ¬ p ∣ Fintype.card Q := by
    rw [hcardQ]; intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)).symm
  refine ⟨Δm, fun g g' => ramanujanSum_mul_comm l s χQ g g', fun g => ramanujanSum_inv l s χQ g,
    fun g => ramanujanSum_conv_self l s χQ hs ho g, fun h hh hCa => ?_⟩
  obtain ⟨hMo, -⟩ := h𝓕
  obtain ⟨u, hsum, hu⟩ := hRamanujanPartCartierDecomposition p k Ω hp hU2 l hlp C₀ 𝓕.M.C hC₀ hMo.2.1.1 Δ Q hcard j ρYQ hCov Δm hΔm χQ s hs ho
    h hh hCa
  rw [hsum]
  apply Finset.sum_eq_zero
  intro b hb
  have hlb : ¬ l ∣ b := (Finset.mem_filter.mp hb).2
  obtain ⟨hu1, hu2, hu3⟩ := hu b hlb
  exact hinj b hlb (u b) hu1 hu2 hu3

end PadicSections.G.Mv
