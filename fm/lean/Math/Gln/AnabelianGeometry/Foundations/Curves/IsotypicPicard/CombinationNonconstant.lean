import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.CombinationKernel
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.EndomorphismMatrix
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PrimaryNonvanishingStatement
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.QuotientAction
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.InverseAutomorphismAction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem combinationComponentNonconstant_of (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hPv : PlaceDivisorSecondStatement) (hKth : Kth) (hKtd : Ktd) (hKtf : Ktf)
    (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hneg : ThetaPullbackAlongNeg) (hLv0 : TowerLevelProperty) (hBI : TateMapOnPicard) (hMX : MX)
    (hTowerPairFirstStep : TowerPairFirstStep) (hZ2a : RamanujanCombinationNonzeroOnPrimary) : CombinationComponentNonconstant := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q _ _ q ρQ ρYQ χQ s hQd u hu
  have hp : p.Prime := Fact.out
  obtain ⟨hq, hker, hρQ, hρYQ, hχQ, hs, ho⟩ := hQd
  obtain ⟨hMo, hJ, hT₀, hT, -, -, hPw, hPwK, -, hTl, -, hn, -, hZle, hZm, hMor, -, -, hlast⟩ := h𝓕
  have hC' : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hAuY : ∀ x, ρYQ x ∈ RationalAutomorphisms k 𝓕.M.C := fun x => by
    obtain ⟨g, rfl⟩ := hq x; rw [hρYQ]; exact hPa.2.2.1 g
  have hAuZ : ∀ x, ρQ x ∈ RationalAutomorphisms k 𝓕.Zm.C := fun x => by
    obtain ⟨g, rfl⟩ := hq x; rw [hρQ]; exact hPa.2.2.2.1 g
  have hpr : ∀ (t : Fin (𝓕.r + 1)) (x : Q) (V V' : 𝓕.Zm.C.CurvePlace₂) (X X₁ : 𝓕.T₀.M),
      𝓕.pr t (𝓕.π' V - 𝓕.π' V') = ZarhinThetaJacobians.cl 𝓕.T₀ X →
      (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka (ρYQ x)) (𝓕.i X : 𝓕.M.C.Dv) →
      𝓕.pr t (𝓕.π' (B.HPlace.push (ka (ρQ x)) V) - 𝓕.π' (B.HPlace.push (ka (ρQ x)) V')) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁ := by
    intro t x
    obtain ⟨g, rfl⟩ := hq x
    rw [hρYQ, hρQ]
    exact hPa.2.2.2.2.2.2 g t
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ (t : Fin (𝓕.r + 1)) (V : 𝓕.Zm.C.CurvePlace₂),
      ∑ x : Q, rm l s χQ x • u x (𝓕.pr t (𝓕.π' V - 𝓕.π' 𝓕.Zm.C.inf)) = 0 := by
    intro t V
    rw [hcon t V 𝓕.Zm.C.inf]
    simp
  choose Mt hMt using fun x : Q => exists_padicInt_matrix_of_addMonoidHom hMX 𝓕.ι₀ hTl.1 hTl.2.1 (u x)
  obtain ⟨-, -, hfxE', -, -⟩ := hLv0 p l K k hlp hfg 𝒯 hOK N hLv
  obtain ⟨σ, hσ⟩ := exists_quotient_levelAction 𝒯 hOK.2.1.1 N hDp.1 hfxE' q hq hker
  set s' : Q → B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' N) := fun x => kaA (σ x) with hs'
  have hRz : ∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), IsRestrictedAction 𝒯.ρ' (g : 𝒯.Pg) (fx k 𝒯.ρ' N) (s' (q g)) := fun g z => hσ g z
  have hγ : ∀ (y : Q) (x : fx k 𝒯.ρ' N), ρYQ y (𝓕.M.j x) = 𝓕.M.j ((s' y).σ x) := by
    intro y x
    obtain ⟨g, rfl⟩ := hq y
    rw [hρYQ]
    exact hPa.2.2.2.2.1 g x _ (hσ g x)
  obtain ⟨κ, hκr, -, hκex, hκeq⟩ := hBI p l k Ω hp hU2 _ 𝓕.M hMo 𝓕.T₀ 𝓕.Φ 𝓕.dd 𝓕.η 𝓕.i hJ hT₀ 𝓕.ζ 𝓕.ι₀ 𝓕.Ψ
    hTl hlp
  obtain ⟨φ, hφinj, hφ⟩ := hTowerPairFirstStep p l K k hlp hfg 𝒯 hOK N hLv
  have hkey : ∀ v : Fin (2 * 𝓕.M.C.g) → ℚ_[l],
      𝓕.n • ∑ x : Q, rm l s χQ x • B.Pic.push (s' x) (κ v) = 0 := by
    intro v
    obtain ⟨A, hA, hKA⟩ := fR4_z2k hAu0 hDe hInducedJacobianMapProperty hPv hKth hKtd hKtf hKta hKtb hKtc hneg hp hU2 hMo.2.1 hC' hJ
      hT₀ hPwK hMor ρYQ ρQ hAuY hAuZ u hu hpr (rm l s χQ) h0 𝓕.ι₀ 𝓕.c Mt hMt v
    set v₁ := ∑ x : Q, ((rm l s χQ x : ℤ) : ℚ_[l]) •
      Matrix.mulVec ((Mt x⁻¹).map (fun z : ℤ_[l] => (z : ℚ_[l]))) v with hv₁
    obtain ⟨X₁, D₁, hX₁, hiX₁, hκ₁⟩ := hκex v₁
    have hmem : (QuotientAddGroup.mk D₁ : B.Pic k (fx k 𝒯.ρ' N)) ∈
        AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l := by
      rw [← hκr]; exact ⟨v₁, hκ₁⟩
    have hKR : 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₁) (φ ⟨_, hmem⟩) := (hφ ⟨_, hmem⟩ _).mpr rfl
    have hKc0 : HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md 0) := by
      have : 𝓕.Zm.md 0 = 0 := Finsupp.mapDomain_zero
      rw [this]; exact hKA
    have h1 := hlast hZle v₁ A 0 X₁ D₁ (φ ⟨_, hmem⟩) hA hKc0 hX₁ hiX₁ hKR
    rw [QuotientAddGroup.mk_zero, map_zero] at h1
    have h2 : φ (𝓕.n • (⟨_, hmem⟩ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l)) = φ 0 := by
      rw [map_nsmul, map_zero]; exact h1.symm
    have h3 := congrArg Subtype.val (hφinj h2)
    have h4 : 𝓕.n • (QuotientAddGroup.mk D₁ : B.Pic k (fx k 𝒯.ρ' N)) = 0 := by simpa using h3
    have h5 : ∀ x : Q, κ (Matrix.mulVec ((Mt x).map (fun z : ℤ_[l] => (z : ℚ_[l]))) v) =
        B.Pic.push (s' x) (κ v) := by
      intro x
      obtain ⟨X, D, hX, hiX, hκv⟩ := hκex v
      have hY : ZarhinThetaJacobians.cl 𝓕.T₀ (DegreeZeroDivisorPushHom 𝓕.i (ka (ρYQ x)) X) =
          𝓕.ι₀ (Matrix.mulVec ((Mt x).map (fun z : ℤ_[l] => (z : ℚ_[l]))) v) := by
        rw [← hMt, ← hX, hu x X _ (degreeZeroDivisorPushHom_spec 𝓕.i _ X)]
      have hiY : (𝓕.i (DegreeZeroDivisorPushHom 𝓕.i (ka (ρYQ x)) X) : 𝓕.M.C.Dv) =
          𝓕.M.md (B.HDiv.push (s' x) D) := by
        rw [degreeZeroDivisorPushHom_spec, hiX, PadicSections.G.PlaceDivisorPush.div_push 𝓕.M hMo (s' x) (ρYQ x) (hγ x) D]
      rw [hκeq _ _ _ hY hiY, hκv]
      rfl
    have h6 : κ v₁ = ∑ x : Q, rm l s χQ x • B.Pic.push (s' x⁻¹) (κ v) := by
      rw [hv₁, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Int.cast_smul_eq_zsmul, map_zsmul, h5]
    have h7 : ∑ x : Q, rm l s χQ x • B.Pic.push (s' x⁻¹) (κ v) =
        ∑ x : Q, rm l s χQ x • B.Pic.push (s' x) (κ v) :=
      Fintype.sum_equiv (Equiv.inv Q) _ _ (fun x => by simp only [Equiv.inv_apply, ramanujanSum_inv])
    rw [← h7, ← h6, hκ₁]
    exact h4
  obtain ⟨y', hy', hne⟩ := hZ2a p l K k hlp hfg 𝒯 hOK Ω hU1 hU2 N hLv hDp χ hχN hχ1 Q q χQ s hq hker hχQ
    hs ho s' hRz 𝓕.n hn
  rw [← hκr] at hy'
  obtain ⟨v, rfl⟩ := hy'
  exact hne (hkey v)

end PadicSections.G.Mv
