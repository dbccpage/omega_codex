import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PullbackClassDivisibility

theorem kcN (hKtc : Ktc) (hKtf : Ktf) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {a : T.M} {D : C.Dv} (hK : HasThetaPullbackDatum C T π a D) :
    ∀ n : ℕ, HasThetaPullbackDatum C T π (n • a) (n • D) := by
  intro n
  induction n with
  | zero =>
    simp only [zero_smul]
    exact hKtf p K k Ω hp hU C hC h T hT π hπ 0 (Or.inl T.Λ.zero_mem)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    obtain ⟨e₁, c₁, h₁⟩ := ih
    obtain ⟨e₂, c₂, h₂⟩ := hK
    obtain ⟨e'', he''⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ _ _ _ _ e₁ e₂ c₁ c₂ h₁ h₂
    exact ⟨e'', c₁ * c₂, he''⟩

theorem lift (hBI : TateMapOnPicard) (hB3 : B3') (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf)
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {K : Type} [Field K] {k : Type} [Field k]
    [Algebra K k] (hlp : l ≠ p) {𝒯 : T2 K k}
    {Ω : Type} [Field Ω] [Algebra k Ω] (hU' : IsUniversalDomain p k k Ω)
    {N : Subgroup 𝒯.Pg} {𝓕 : Fr 𝒯 Ω l N} (hok : 𝓕.IsValidLevelFrame p) (hle : 𝓕.Z ≤ fx k 𝒯.ρ N)
    (x' : B.Pic k (fx k 𝒯.ρ' N)) (hx' : x' ∈ AddCommGroup.primaryComponent _ l)
    (x : B.Pic k (fx k 𝒯.ρ N)) (hKR : 𝒯.IsKummerRelated l N x' x) :
    ∃ D₂ : B.HDiv k 𝓕.Z,
      pu (IntermediateField.inclusion hle) (QuotientAddGroup.mk D₂) = 𝓕.n • x := by
  have hp : p.Prime := Fact.out
  have hl : l.Prime := Fact.out
  obtain ⟨hMo, hJd, hT₀, hT, -, -, hPw, hPwK, -, hTl, hc0, hn0, -, -, hZm, hMor, -, -, hLast⟩ := id hok
  obtain ⟨κ, hκr, -, hκreal, -⟩ := hBI p l k Ω hp hU' _ 𝓕.M hMo 𝓕.T₀ 𝓕.Φ 𝓕.dd 𝓕.η 𝓕.i hJd hT₀
    𝓕.ζ 𝓕.ι₀ 𝓕.Ψ hTl hlp
  have hmem : x' ∈ κ.range := hκr ▸ hx'
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨X₀, D₀, hX₀, hiX₀, hκv⟩ := hκreal w
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (cv 𝓕.ι 𝓕.ι₀ 𝓕.c w)
  have hAt : ZarhinThetaJacobians.cl 𝓕.T A ∈ AddCommGroup.primaryComponent (ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T) l := by
    change QuotientAddGroup.mk A ∈ _
    rw [hA]
    refine AddSubgroup.sum_mem _ (fun i _ => ?_)
    obtain ⟨j, hj⟩ := (hTl.2.1 (𝓕.ι₀ (((𝓕.c i : ℚ_[l])) • w))).1 ⟨_, rfl⟩
    exact ⟨j, by rw [← map_nsmul, hj, map_zero]⟩
  obtain ⟨j, hj⟩ := hAt
  have hjA : l ^ j • A ∈ 𝓕.T.Λ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]; exact hj
  have hpl : ¬ p ∣ l ^ j := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨D', -, e', hKv'⟩ := hKta p k k Ω hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor A
  have hKc' : HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A D' := ⟨e', hKv'.1⟩
  obtain ⟨hdeg', hiff'⟩ := hKtb p k k Ω hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor A D' hKc'
  have hKj := kcN hKtc hKtf hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor hKc' (l ^ j)
  have hKz := hKtf p k k Ω hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor (l ^ j • A) (Or.inl hjA)
  have hPj : l ^ j • D' ∈ B.Prin Ω 𝓕.Zm.C.F := by
    have := ((hKtb p k k Ω hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor _ _ hKj).2 0).1 hKz
    simpa using this
  obtain ⟨D₂, hD₂⟩ := hB3 p k Ω hp hU' _ 𝓕.Zm hZm D' (l ^ j) (AddMonoidHom.mem_ker.2 hdeg') hPj hpl
  have hKc₂ : HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D₂) := (hiff' _).2 hD₂
  have hKR₀ : 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) x := by rw [← hκv, hw]; exact hKR
  exact ⟨D₂, hLast hle w A D₂ X₀ D₀ x hA hKc₂ hX₀ hiX₀ hKR₀⟩

theorem exists_primary_smul_eq (hBI : TateMapOnPicard) {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {K : Type} [Field K] {k : Type}
    [Field k] [Algebra K k] (hlp : l ≠ p) {𝒯 : T2 K k}
    {Ω : Type} [Field Ω] [Algebra k Ω] (hU' : IsUniversalDomain p k k Ω)
    {N : Subgroup 𝒯.Pg} {𝓕 : Fr 𝒯 Ω l N} (hok : 𝓕.IsValidLevelFrame p)
    (x' : B.Pic k (fx k 𝒯.ρ' N)) (hx' : x' ∈ AddCommGroup.primaryComponent _ l) :
    ∃ x'' ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l, 𝓕.n • x'' = x' := by
  have hp : p.Prime := Fact.out
  obtain ⟨hMo, hJd, hT₀, -, -, -, -, -, -, hTl, -, hn0, -⟩ := id hok
  obtain ⟨κ, hκr, -, -, -⟩ := hBI p l k Ω hp hU' _ 𝓕.M hMo 𝓕.T₀ 𝓕.Φ 𝓕.dd 𝓕.η 𝓕.i hJd hT₀
    𝓕.ζ 𝓕.ι₀ 𝓕.Ψ hTl hlp
  obtain ⟨w, hw⟩ : x' ∈ κ.range := hκr ▸ hx'
  have hn0' : (𝓕.n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 hn0
  refine ⟨κ ((𝓕.n : ℚ_[l])⁻¹ • w), hκr ▸ ⟨_, rfl⟩, ?_⟩
  rw [← map_nsmul, ← hw]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, mul_inv_cancel₀ hn0', one_smul]

end PullbackClassDivisibility

end PadicSections.G.Mv
