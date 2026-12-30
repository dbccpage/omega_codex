import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.PowerIdentity

noncomputable section

open Classical

namespace PadicSections.G.ValuationBound

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.ValuesInBaseField PadicSections.G.IteratedTranslation PadicSections.G.ScalingConstants
  PadicSections.G.ValuationBoundOfPower PadicSections.G.PowerIdentity

theorem valueRatioValuationBound_of (hNm : NormalisedThetaValuesBounded) (hQq : Qq) (hS0a : S0a) (hS0c : S0c) : ValueRatioValuationBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb
  obtain ⟨S₀, hS₀k, hS₀⟩ := hNm p K k Ω hp hU h T hT
  refine ⟨(insert 0 S₀).image (· ^ (e ^ 2)), ?_, ?_⟩
  · intro x hx
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact pow_mem (zero_mem _) _
    · exact pow_mem (hS₀k hγ) _
  intro m W β f hL κ hκ hPK c hc j₀ hj₀ j
  have hin := valuesInBaseField_of_premise hS0a p K k Ω hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL κ hκ c hc
  obtain ⟨hm, -, -, hSy, hNzH⟩ := hL
  obtain ⟨nc, hnc, hcC⟩ := hC
  have hQ1 := (hQq p K k Ω hp hU h T hT).1
  obtain ⟨z₀, hz₀, hid₀⟩ := idx hp hU T hT hQ1 hS0c l e m hl he hlp hep hm W β f hSy hNzH (b j₀) c
    (hb.1 j₀).1 nc hnc (hcC c hc).1 (κ j₀) (hPK j₀)
  obtain ⟨z₁, hz₁, hid₁⟩ := idx hp hU T hT hQ1 hS0c l e m hl he hlp hep hm W β f hSy hNzH (b j) c
    (hb.1 j).1 nc hnc (hcC c hc).1 (κ j) (hPK j)
  set n := e ^ 2 * (nc * l ^ (2 * m + 1)) with hn
  set ν := l ^ (2 * m) with hνdef
  have hpn : ¬ p ∣ n := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h' | h'
    · exact hep ((Nat.prime_dvd_prime_iff_eq hp he).1 (hp.dvd_of_dvd_pow h')).symm
    · rcases (Nat.Prime.dvd_mul hp).1 h' with h'' | h''
      · exact hnc h''
      · exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h'')).symm
  have hn0 : n ≠ 0 := by
    rintro h'
    exact hpn (h' ▸ dvd_zero p)
  have hnc' : n • c = (e ^ 2 * l ^ (2 * m + 1)) • (nc • c) := by
    rw [smul_smul]
    congr 1
    simp only [hn]
    ring
  have hnβ : n • β = (e ^ 2 * nc) • ((l * ν) • β) := by
    rw [smul_smul]
    congr 1
    simp only [hn, hνdef]
    ring
  have hZΛ : n • (c + β) ∈ T.Λ := by
    rw [smul_add, hnc', hnβ]
    exact T.Λ.add_mem (T.Λ.nsmul_mem (hcC c hc).1 _) (T.Λ.nsmul_mem hSy.2.1 _)
  have hZf : T.IsFixedOverSubfield (k0 K k Ω) (n • (c + β)) :=
    galoisFixed_nsmul₃ T _ _ _ (galoisFixed_add₃ T _ c β (hcC c hc).2 hSy.1)
  have hCZ := thetaMultiplier_mem_base_of_galoisFixed hp hU T hT _ hZΛ hZf
  have hCZ0 := PadicSections.G.IteratedTranslation.thetaMultiplier_ne_zero₃ T (n • (c + β))
  have hcl := (c0_of p K k Ω hp hU).1
  have : IsAlgClosed (k0 K k Ω) := hcl.1
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨T.cx (n • (c + β)), hCZ⟩ : k0 K k Ω)
    (pow_pos (Nat.pos_of_ne_zero hn0) 2)
  have hr' : (r : Ω) ^ (n ^ 2) = T.cx (n • (c + β)) := by
    have := congrArg Subtype.val hr
    simpa using this
  set lam : Ω := (r : Ω) ^ (ν * e ^ 2) with hlam
  have hlamk : lam ∈ k0 K k Ω := pow_mem r.2 _
  have hr0 : (r : Ω) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero 2 hn0)] at hr'
    exact hCZ0 hr'.symm
  have hlam0 : lam ≠ 0 := pow_ne_zero _ hr0
  have hlampow : lam ^ (2 * n ^ 2) = T.cx (n • (c + β)) ^ (2 * ν * e ^ 2) := by
    rw [hlam, ← pow_mul, ← hr', ← pow_mul]
    ring_nf
  have bound : ∀ (i : Fin N) (z : Ω), IsSumOfNormalisedThetaValues p T z →
      psi T ν e b κ f i c ^ (2 * n ^ 2) = z ^ (2 * e ^ 2 * n ^ 2) * T.cx (n • (c + β)) ^ (2 * ν * e ^ 2) →
      ∀ w : ValuationSubring Ω, ∃ γ ∈ (insert 0 S₀).image (· ^ (e ^ 2)),
        w.valuation (psi T ν e b κ f i c / lam) ≤ w.valuation γ := by
    intro i z hz hid w
    obtain ⟨γ, hγ, hle⟩ := nz_bound T S₀ hS₀ z hz w
    refine ⟨γ ^ (e ^ 2), Finset.mem_image_of_mem _ hγ, ?_⟩
    apply val_le_of_pow w _ _ (2 * n ^ 2) (by positivity)
    have e1 : (psi T ν e b κ f i c / lam) ^ (2 * n ^ 2) = (z ^ (e ^ 2)) ^ (2 * n ^ 2) := by
      rw [div_pow, hid, hlampow, mul_div_assoc, div_self (pow_ne_zero _ hCZ0), mul_one, ← pow_mul]
      ring_nf
    have hle2 : w.valuation (z ^ (e ^ 2)) ≤ w.valuation (γ ^ (e ^ 2)) := by
      rw [map_pow, map_pow]
      exact pow_le_pow_left' hle _
    calc w.valuation (psi T ν e b κ f i c / lam) ^ (2 * n ^ 2)
        = w.valuation ((psi T ν e b κ f i c / lam) ^ (2 * n ^ 2)) := (map_pow _ _ _).symm
      _ = w.valuation ((z ^ (e ^ 2)) ^ (2 * n ^ 2)) := by rw [e1]
      _ = w.valuation (z ^ (e ^ 2)) ^ (2 * n ^ 2) := map_pow _ _ _
      _ ≤ w.valuation (γ ^ (e ^ 2)) ^ (2 * n ^ 2) := pow_le_pow_left' hle2 _
  refine ⟨psi T ν e b κ f j₀ c / lam, div_mem (hin j₀) hlamk, psi T ν e b κ f j c / lam,
    div_mem (hin j) hlamk, div_ne_zero hj₀ hlam0, by field_simp, fun w => ⟨?_, ?_⟩⟩
  · exact bound j₀ z₀ hz₀ hid₀ w
  · exact bound j z₁ hz₁ hid₁ w

end PadicSections.G.ValuationBound
