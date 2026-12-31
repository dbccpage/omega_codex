import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.PicardDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace AntiInvariantAutomorphism

def FNw : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (n : ℤ), n ≠ 0 → ∀ c : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T,
      (∀ V : 𝓕.Zm.C.CurvePlace₂, ∃ V' : 𝓕.Zm.C.CurvePlace₂, n • (𝓕.π' V + 𝓕.π' V') = c) →
    ∃ ω : 𝓕.Z ≃ₐ[k] 𝓕.Z,
      (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : 𝓕.Z, (z₁ : 𝒯.T) = 𝒯.ρ g z →
        ((ω z₁ : 𝓕.Z) : 𝒯.T) = 𝒯.ρ g (ω z : 𝓕.Z)) ∧
      ∀ (A : 𝓕.T.M) (D : B.HDiv k 𝓕.Z), HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) →
        B.Pic.push (kaA ω) (n • (QuotientAddGroup.mk D : B.Pic k 𝓕.Z)) =
          -(n • (QuotientAddGroup.mk D : B.Pic k 𝓕.Z))

theorem exists_primary_lift (hBI : TateMapOnPicard) (hB2 : B2) (hB3 : B3') (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf)
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {K : Type} [Field K] {k : Type} [Field k]
    [Algebra K k] (hlp : l ≠ p) {𝒯 : T2 K k}
    {Ω : Type} [Field Ω] [Algebra k Ω] (hU' : IsUniversalDomain p k k Ω)
    {N : Subgroup 𝒯.Pg} {𝓕 : Fr 𝒯 Ω l N} (hok : 𝓕.IsValidLevelFrame p) (hle : 𝓕.Z ≤ fx k 𝒯.ρ N)
    (x' : B.Pic k (fx k 𝒯.ρ' N)) (hx' : x' ∈ AddCommGroup.primaryComponent _ l)
    (x : B.Pic k (fx k 𝒯.ρ N)) (hKR : 𝒯.IsKummerRelated l N x' x) :
    ∃ (A : 𝓕.T.M) (D₂ : B.HDiv k 𝓕.Z), HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D₂) ∧
      (QuotientAddGroup.mk D₂ : B.Pic k 𝓕.Z) ∈ AddCommGroup.primaryComponent _ l ∧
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
  have hKj := PullbackClassDivisibility.kcN hKtc hKtf hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor hKc' (l ^ j)
  have hKz := hKtf p k k Ω hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor (l ^ j • A) (Or.inl hjA)
  have hPj : l ^ j • D' ∈ B.Prin Ω 𝓕.Zm.C.F := by
    have := ((hKtb p k k Ω hp hU' 𝓕.Zm.C hZm.2.1.1 _ 𝓕.T hT 𝓕.π' hMor _ _ hKj).2 0).1 hKz
    simpa using this
  obtain ⟨D₂, hD₂⟩ := hB3 p k Ω hp hU' _ 𝓕.Zm hZm D' (l ^ j) (AddMonoidHom.mem_ker.2 hdeg') hPj hpl
  have hKc₂ : HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D₂) := (hiff' _).2 hD₂
  have hKR₀ : 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) x := by rw [← hκv, hw]; exact hKR
  have hmd : 𝓕.Zm.md (l ^ j • D₂) ∈ B.Prin Ω 𝓕.Zm.C.F := by
    have e : 𝓕.Zm.md (l ^ j • D₂) = l ^ j • D' - l ^ j • (D' - 𝓕.Zm.md D₂) := by
      rw [smul_sub, sub_sub_cancel]
      exact (Finsupp.mapDomain.addMonoidHom 𝓕.Zm.e).map_nsmul (l ^ j) D₂
    rw [e]
    exact (B.Prin Ω 𝓕.Zm.C.F).sub_mem hPj ((B.Prin Ω 𝓕.Zm.C.F).nsmul_mem hD₂ _)
  have hpr : l ^ j • D₂ ∈ B.Prin k 𝓕.Z := hB2 p k Ω hp hU' _ 𝓕.Zm hZm _ hmd
  refine ⟨A, D₂, hKc₂, ⟨j, ?_⟩, hLast hle w A D₂ X₀ D₀ x hA hKc₂ hX₀ hiX₀ hKR₀⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  exact hpr

theorem antiInvariantAutomorphismExists_of (hBI : TateMapOnPicard) (hB2 : B2) (hB3 : B3') (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc)
    (hKtf : Ktf) (hw : FNw) : KernelFixerAndInvolution.AntiInvariantAutomorphismExists := by
  intro p l _ _ K _ _ k _ _ _ hlp hfg 𝒯 hOK Ω _ _ _ _ h1 h2 N hLv hDp 𝓕 h𝓕 hZ n hn c hc
  obtain ⟨ω, hωc, hωa⟩ := hw p l K k hlp hfg 𝒯 hOK Ω h1 h2 N hLv hDp 𝓕 h𝓕 n hn c hc
  have hn0 : 𝓕.n ≠ 0 := h𝓕.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨n * 𝓕.n, ω, mul_ne_zero hn (by exact_mod_cast hn0), hωc, ?_⟩
  intro x' x hKR
  obtain ⟨χ, hx', hx⟩ := hKR
  have hp' := PrimaryKummerClasses.kummerClass_mem_primaryComponent₂ l 𝒯.ρ' N χ x' hx'
  obtain ⟨A, D₂, hKc, hpr, hpu⟩ := exists_primary_lift hBI hB2 hB3 hKta hKtb hKtc hKtf hlp h2 h𝓕 hZ x' hp' x ⟨χ, hx', hx⟩
  refine ⟨n • QuotientAddGroup.mk D₂, AddSubgroup.zsmul_mem _ hpr n, ?_, hωa A D₂ hKc⟩
  rw [map_zsmul, hpu, mul_smul, natCast_zsmul]

end AntiInvariantAutomorphism

end PadicSections.G.Mv
