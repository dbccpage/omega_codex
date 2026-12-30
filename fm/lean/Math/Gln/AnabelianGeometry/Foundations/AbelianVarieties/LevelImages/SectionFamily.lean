import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.ScaledTranslates

noncomputable section

open Classical

namespace PadicSections.G.RepresentativesExistence

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem reps_exist (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : ¬ p ∣ n) :
    ∃ (N : ℕ) (b : Fin N → T.M), Reps k T n b := by
  have hC := c0_of p K k Ω hp hU
  obtain ⟨-, hfin, hfl⟩ := thetaFunctionSecondStatement_of c0_of p K k Ω hp hU h T hT n hn
  have : ∀ x : T.TorsionQuotient n, ∃ B : T.M, B ∈ T.TorsionPreimageSubgroup n ∧ T.IsFixedOverSubfield (k0 K k Ω) B ∧ B - ((Quotient.out x : T.TorsionPreimageSubgroup n) : T.M) ∈ T.Λ := by
    intro x
    obtain ⟨y, hy, hFx⟩ := hT.o6b _ hC.1 _ (hfl _ (Quotient.out x).2)
    refine ⟨(Quotient.out x : T.TorsionPreimageSubgroup n) + y, T.TorsionPreimageSubgroup n |>.add_mem (Quotient.out x).2 ?_, hFx, by simpa using hy⟩
    show n • y ∈ T.Λ
    exact T.Λ.nsmul_mem hy n
  choose B hBT hBF hBd using this
  let eqv := Finite.equivFin (T.TorsionQuotient n)
  refine ⟨Nat.card (T.TorsionQuotient n), fun j => B (eqv.symm j), ⟨fun j => ⟨hBT _, hBF _⟩, fun A hA => ?_⟩⟩
  refine ⟨eqv (QuotientAddGroup.mk ⟨A, hA⟩), ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hq : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk ⟨A, hA⟩ : T.TorsionQuotient n)) : T.TorsionQuotient n) =
      QuotientAddGroup.mk ⟨A, hA⟩ := Quotient.out_eq' _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
  have h2 := hBd (QuotientAddGroup.mk ⟨A, hA⟩ : T.TorsionQuotient n)
  have : A - B (QuotientAddGroup.mk ⟨A, hA⟩) =
      ((-(Quotient.out (QuotientAddGroup.mk ⟨A, hA⟩ : T.TorsionQuotient n)) + ⟨A, hA⟩ : T.TorsionPreimageSubgroup n) : T.M) -
        (B (QuotientAddGroup.mk ⟨A, hA⟩) - ((Quotient.out (QuotientAddGroup.mk ⟨A, hA⟩ : T.TorsionQuotient n) : T.TorsionPreimageSubgroup n) : T.M)) := by
    push_cast
    abel
  rw [this]
  exact T.Λ.sub_mem hq h2

theorem fam_of (hF1 : F1) (hCon : Con) (hVal : Val) : PadicSections.G.SectionFamilyStatement.Fam := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK l hl hlp
  obtain ⟨e, hle, he⟩ := Nat.exists_infinite_primes (p + l + 1)
  have hep : e ≠ p := by omega
  have hel : e ≠ l := by omega
  obtain ⟨D, C, hC, hcon⟩ := hCon p K k Ω hp hU h T hT l e hl hlp he hep hel
  have hpe : ¬ p ∣ e ^ 2 := by
    intro hd
    exact hep ((Nat.prime_dvd_prime_iff_eq hp he).1 (hp.dvd_of_dvd_pow hd)).symm
  obtain ⟨N, b, hb⟩ := reps_exist hp hU hT hpe
  obtain ⟨Θ, hΘ⟩ := hVal p K k Ω hp hU h T hT hK l e hl hlp he hep hel C hC N b hb
  refine ⟨N, D, e, C, Θ, he.ne_zero, fun m W hΛ hMi hm1 => ?_⟩
  obtain ⟨β, f, hSy, hNz⟩ := hF1 p K k Ω hp hU h T hT l m W hl hlp hm1 hMi
  obtain ⟨κ, hκ, hv⟩ := hΘ m W β f hm1 hΛ hMi hSy hNz
  obtain ⟨hBf, hpar, hrel, hdet⟩ := hcon N b hb m W β f hm1 hΛ hMi hSy κ hκ
  refine ⟨psi T (l ^ (2 * m)) e b κ f, (e ^ 2 * l ^ (2 * m)) • β, hBf, hpar, hrel, hdet, fun c hc => ?_⟩
  obtain ⟨j₀, hj₀⟩ := hBf.2.2.2 c
  exact ⟨j₀, hj₀, hv c hc j₀ hj₀⟩

end PadicSections.G.RepresentativesExistence
