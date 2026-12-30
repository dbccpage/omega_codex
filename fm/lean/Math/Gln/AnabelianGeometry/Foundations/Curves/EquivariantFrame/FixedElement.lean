import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.NonprincipalThetaDivisor
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.FixedElementStatement
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.PointAtInfinityRational

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem fixedElementOfNonconstant_of (hGv : GenericValuesStatement) (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hOp : AlgebraicBaseChangeAuxiliaryA) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hInducedJacobianMapProperty : InducedJacobianMapProperty)
    (hPv : PlaceDivisorSecondStatement) (hZ3r : FixedElementOfNonprincipal) : FixedElementOfNonconstant := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ hU1 hU2 N hLv hDp 𝓕 h𝓕 ρY ρZ hPa Δ' χ hχN hχ1 hOr
    Q _ _ q ρQ ρYQ χQ s hQd u hu Δ hOd t V V' hne
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  obtain ⟨hq, hker, hρQ, hρYQ, -, -, -⟩ := hQd
  obtain ⟨hMo, hJ, hT₀, hT, -, -, hPw, hPwK, -, -, -, -, -, -, hZm, hMor, -⟩ := h𝓕
  have hk : IsAlgClosedFiniteTrdeg (k0 k k Ω) := PadicSections.G.SectionZeroSetInvariance.cl_k0 hU2
  have hC' : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hinf := pointField_inf_le_baseField hPv hp hU2 𝓕.Zm.C hC'
  have hAuY : ∀ x, ρYQ x ∈ RationalAutomorphisms k 𝓕.M.C := fun x => by
    obtain ⟨g, rfl⟩ := hq x; rw [hρYQ]; exact hPa.2.2.1 g
  have hAuZ : ∀ x, ρQ x ∈ RationalAutomorphisms k 𝓕.Zm.C := fun x => by
    obtain ⟨g, rfl⟩ := hq x; rw [hρQ]; exact hPa.2.2.2.1 g
  have hpr : ∀ (x : Q) (V V' : 𝓕.Zm.C.CurvePlace₂) (X X₁ : 𝓕.T₀.M), 𝓕.pr t (𝓕.π' V - 𝓕.π' V') = ZarhinThetaJacobians.cl 𝓕.T₀ X →
      (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka (ρYQ x)) (𝓕.i X : 𝓕.M.C.Dv) →
      𝓕.pr t (𝓕.π' (B.HPlace.push (ka (ρQ x)) V) - 𝓕.π' (B.HPlace.push (ka (ρQ x)) V')) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁ := by
    intro x
    obtain ⟨g, rfl⟩ := hq x
    rw [hρYQ, hρQ]
    exact hPa.2.2.2.2.2.2 g t
  have hOd' := hOd
  obtain ⟨hε1, hε2, hε3, -⟩ := hOd'
  obtain ⟨J', hJ'⟩ := hLv
  obtain ⟨a, ha⟩ := ((hOK.2.1).2 J').2.1
  have hSe : Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T') = 𝒯.d.ker := by simp [Sab]
  have hkq : q.ker = N.subgroupOf (Sab 𝒯.d 𝒯.ρ' (∅ : Set 𝒯.T')) := by
    ext g; rw [MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
  have hidx : q.ker.index = l ^ a := by rw [hkq, hSe, hJ']; exact ha
  have hcardQ : Fintype.card Q = l ^ a := by
    rw [Fintype.card_eq_nat_card, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv]
    exact hidx
  have hcard : ¬ p ∣ Fintype.card Q := by
    rw [hcardQ]; intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)).symm
  have hPq := equivariant_morphism_of_class_action hAu0 hDe hInducedJacobianMapProperty hp hU2 hk hMo.2.1 hC' hinf hJ hT₀ hT hPwK hMor ρYQ ρQ hAuY u hu
    (rm l s χQ) hε1 hε3 t hpr ⟨V, V', hne⟩
  obtain ⟨a', e, D, hae, hKc, hD⟩ := exists_hasThetaPullbackDatum_not_mem_prin hGv hXt hJR hOp hp hU2 hMo.2.1 hZm.2.1 Δ hJ hT₀ ρYQ ρQ hcard hAuY
    (rm l s χQ) hOd _ hPq
  exact hZ3r p k Ω hp hU2 𝓕.M.C 𝓕.Zm.C hMo.2.1 hC' Δ' 𝓕.T₀ 𝓕.Φ 𝓕.dd 𝓕.η 𝓕.i hJ hT₀ _ 𝓕.T hT 𝓕.r 𝓕.ι 𝓕.pr
    hPw hPwK 𝓕.π' hMor Q ρYQ ρQ hcard hAuY hAuZ u hu (rm l s χQ) hε1 hε2 hε3 t hpr a' e D hae hKc hD

end PadicSections.G.Mv
