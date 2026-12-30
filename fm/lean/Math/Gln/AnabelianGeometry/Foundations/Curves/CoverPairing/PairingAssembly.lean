import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.PairingStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.IsotypicPartStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem proj_zero_cv_apply {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {l : ℕ} [Fact l.Prime]
    {T₀ T : ThetaVarietyData k Ω} {N : Type} [Fintype N] {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (hPw : Pw k T₀ T ι pr) (ι₀ : (N → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (c : Fin (r + 1) → ℤ_[l]) (hc0 : c 0 = 1)
    (v : N → ℚ_[l]) : pr 0 (cv ι ι₀ c v) = ι₀ v := by
  unfold cv
  rw [map_sum]
  simp only [hPw.2.1 0, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc0, PadicInt.coe_one, one_smul]

theorem coverPairingOnTwoCovers_of (hYK : CoverMapGenericPoints) (hKtb : Ktb) (hPullbackClassDependsOnClass : PullbackClassDependsOnClass) (hChP : NonzeroIsotypicCharacterExists) (hPowC : CharacterRootsArePowers)
    (hClsL : EigenfunctionDivisorClassMultiple) (hPrB : PrB) : CoverPairingOnTwoCovers := by
  intro p k Ω _ _ _ hp hU l _ hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn π' hMor πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs' G G' _ _ _ _ φ Cm Cm' j j'
    ρ ρ' χ s v X₀ P X hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hψ hP hCor Δm Δm' hΔm hΔm' hOd
    F₂ F₂' hF₂ hF₂' ks₂ ks₂' hks₂ hks₂' htr hinv htr' hinv' A₀ B₀ hne hPQ hpair E c'
  have hl' : l.Prime := Fact.out
  obtain ⟨ψ, a, ha, hψφ, hNV⟩ := hChP p k Ω hp hU l hl C C' Cm Cm' hC1 hC2 hCm hCm' Δ Δ' G G' φ hφ hG'
    j j' ρ ρ' hCov hCov' χ s hs ho Δm Δm' hΔm hΔm' A₀ B₀ hne hPQ
  obtain ⟨m, hm, hpow⟩ := hPowC l p hl' hp hl G' Ω hG' ψ E
  obtain ⟨v', Apt, D', X', hApt, hKcA, hKxD', hX', hKxX'⟩ := hψ (ψ ^ m)
  have hψ₁φ : (ψ ^ m).comp φ = χ ^ (a * m) := by
    ext g
    have h1 : ψ (φ g) = χ g ^ a := by simpa using DFunLike.congr_fun hψφ g
    simp only [MonoidHom.comp_apply, MonoidHom.pow_apply, pow_mul, h1]
  have hcls := hClsL p k Ω hp hU C Cm hC1.1 hCm.1 G j ρ hCov ((ψ ^ m).comp φ) χ (a * m) (i X' : C.Dv)
    (i X₀ : C.Dv) hψ₁φ hKxX' hKx
  have hΛ : X' - (a * m) • X₀ ∈ T₀.Λ := by
    rw [hJ.2.2.2.2.1]
    simpa [map_sub, map_nsmul] using hcls
  have hcl : ZarhinThetaJacobians.cl T₀ X' = (a * m) • ZarhinThetaJacobians.cl T₀ X₀ := by
    show (QuotientAddGroup.mk X' : T₀.M ⧸ T₀.Λ) = (a * m) • (QuotientAddGroup.mk X₀ : T₀.M ⧸ T₀.Λ)
    rw [← QuotientAddGroup.mk_nsmul]
    exact (QuotientAddGroup.eq_iff_sub_mem).mpr hΛ
  have hι : ι₀ (n • v' - (a * m) • v) = 0 := by
    rw [map_sub, ← hX', map_nsmul, ← hX₀, hcl, sub_self]
  have hint := (hTl.1 _).mp hι
  have hex : ∀ t, ∃ z : ℤ_[l], (z : ℚ_[l]) = (n • v' - (a * m) • v) t := fun t =>
    ⟨(⟨_, hint t⟩ : ℤ_[l]), rfl⟩
  choose w0 hw0 using hex
  let w : Fin (2 * C.g) → ℤ_[l] := fun t => (p : ℤ_[l]) ^ E * w0 t
  obtain ⟨A, B', hPr⟩ := hPrB p k Ω hp hU l hl C C' Cm Cm' hC1 hC2 hCm hCm' L F₁ Δ D ks hSL hFm hD hKs hJac
    F₁' Δ' ks' hFm' hKs' G G' φ hφ hG' j j' ρ ρ' hCov hCov' χ s hs ho Δm Δm' hΔm hΔm' hOd F₂ F₂' hF₂ hF₂'
    ks₂ ks₂' hks₂ hks₂' htr hinv htr' hinv' A₀ B₀ hPQ hpair ψ a ha hψφ hNV E c' (ψ ^ m) hpow
    (i X' : C.Dv) D' hKxX' hKxD'
  have hlp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq hl' hp).mp h)
  refine ⟨p ^ E * (a * m), (p : ℚ_[l]) ^ E • v', w, ?_, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hl').mp h with h | h
    · exact hlp (hl'.dvd_of_dvd_pow h)
    · rcases (Nat.Prime.dvd_mul hl').mp h with h | h
      · exact ha h
      · exact hm h
  · funext t
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hw0]
    simp only [Pi.sub_apply, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.mul_apply, Pi.natCast_apply]
    ring
  · intro x hx
    have hp0 : ((p : ℚ_[l]) ^ E) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [inv_smul_smul₀ hp0] at hx
    have hKc' : HasThetaPullbackDatum C' T π' x D' :=
      hPullbackClassDependsOnClass p k Ω hp hU C' hC2.1 _ T hT π' hMor Apt x D' hKcA (hx.trans hApt.symm)
    obtain ⟨hMorY, -, hY3⟩ := hYK p k Ω hp hU C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK n hn πY hπY
    obtain ⟨a₀, ha₀, hKcY, -⟩ := hY3 x
    have hcla : ZarhinThetaJacobians.cl T₀ a₀ = ι₀ v' := by
      rw [← ha₀, hx, proj_zero_cv_apply ι pr hPw ι₀ c hc0 v']
    have hΛ2 : n • a₀ - X' ∈ T₀.Λ := by
      apply (QuotientAddGroup.eq_iff_sub_mem).mp
      show (QuotientAddGroup.mk (n • a₀) : T₀.M ⧸ T₀.Λ) = QuotientAddGroup.mk X'
      rw [QuotientAddGroup.mk_nsmul]
      show n • ZarhinThetaJacobians.cl T₀ a₀ = ZarhinThetaJacobians.cl T₀ X'
      rw [hcla, hX', map_nsmul]
    have hPrin : n • (i a₀ : C.Dv) - (i X' : C.Dv) ∈ B.Prin Ω C.F := by
      have := (hJ.2.2.2.2.1 _).mp hΛ2
      simpa [map_sub, map_nsmul] using this
    have hKcY' : HasThetaPullbackDatum C T πY x (i X' : C.Dv) :=
      ((hKtb p k k Ω hp hU C hC1.1 _ T hT πY hMorY x _ hKcY).2 _).mpr hPrin
    exact ⟨i X', D', A, B', hKcY', hKc', hPr⟩

end PadicSections.G.Mv
