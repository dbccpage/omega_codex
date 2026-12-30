import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.ScaledTranslatePower
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.QuadraticMultiplier
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SeparableThetaValues.SeparableClosure
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalizedTheta.PeriodShift

noncomputable section

open Classical

namespace PadicSections.G.ValueRatiosSeparable

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.SingleLevelData PadicSections.G.DegreeBoundStatements PadicSections.G.ScaledTranslatePower
  PadicSections.G.IteratedTranslation

theorem valueRatiosSeparable_of (hSv : Sv) : ValueRatiosSeparable₂ := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hKf l e hl hlp he hep hel C hC N b hb m W β f hL κ hκ hP
    c hc j₀ hj₀ j
  have hQ := (thetaMultiplier_quadratic_and_normalisingRoot_affine p K k Ω hp hU h T hT).1
  have : IsAlgClosed Ω := hU.2.2.1
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨nC, hpnC, hCm⟩ := hC
  obtain ⟨hm, -, -, hSy, hNz⟩ := hL
  have hβ : (l * l ^ (2 * m)) • β ∈ T.Λ := hSy.2.1
  have hcn : nC • c ∈ T.Λ := (hCm c hc).1
  have hbE : ∀ i, (e ^ 2) • b i ∈ T.Λ := fun i => (hb.1 i).1
  have hpe : ¬ p ∣ e := fun hd => hep ((Nat.prime_dvd_prime_iff_eq hp he).1 hd).symm
  have hpl : ¬ p ∣ l := fun hd => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = nC * e ^ 2 * (l * l ^ (2 * m)) := ⟨_, rfl⟩
  have hpn : ¬ p ∣ n := by
    rw [hn]; intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · exact hpnC hd
      · exact hpe (hp.dvd_of_dvd_pow hd)
    · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · exact hpl hd
      · exact hpl (hp.dvd_of_dvd_pow hd)
  have hn0 : n ≠ 0 := fun h0 => hpn (h0 ▸ dvd_zero p)
  have hnb : ∀ i, n • b i ∈ T.Λ := fun i => by
    rw [hn, mul_comm nC, mul_assoc, mul_comm, mul_smul]; exact T.Λ.nsmul_mem (hbE i) _
  have hnw : n • (c + β) ∈ T.Λ := by
    rw [smul_add]; apply T.Λ.add_mem
    · rw [hn, mul_assoc, mul_comm, mul_smul]; exact T.Λ.nsmul_mem hcn _
    · rw [hn, mul_smul]; exact T.Λ.nsmul_mem hβ _
  have hnx : ∀ (x : ℕ) i, n • (c + x • b i + β) ∈ T.Λ := fun x i => by
    have ex : n • (c + x • b i + β) = n • (c + β) + x • (n • b i) := by
      rw [smul_add, smul_add, smul_add, smul_comm n x]; abel
    rw [ex]; exact T.Λ.add_mem hnw (T.Λ.nsmul_mem (hnb i) x)
  have hqex : ∀ (x : ℕ) i, ∃ q : Ω, q ^ (n ^ 2) = T.cx (n • (c + x • b i + β)) ∧
      IsNormalisingRoot p T (c + x • b i + β) q := by
    intro x i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (T.cx (n • (c + x • b i + β)))
      (Nat.pos_of_ne_zero (pow_ne_zero 2 hn0))
    exact ⟨z, hz, n, hpn, hnx x i, hz⟩
  have key : ∀ i, f (c + b i) ≠ 0 → ∃ s2 s3 B : Ω, IsSumOfNormalisedThetaValues p T s2 ∧ IsSumOfNormalisedThetaValues p T s3 ∧ s2 ≠ 0 ∧ s3 ≠ 0 ∧
      B ^ (n ^ 2) = T.cx (n • (c + β)) ^ (l ^ (2 * m) * (e ^ 2) ^ 2) ∧
      psi T (l ^ (2 * m)) e b κ f i c ^ (e ^ 2) = s2 ^ (e ^ 2 * (e ^ 2 + 1)) / s3 ^ (e ^ 2) * B := by
    intro i hfi
    obtain ⟨q2, hq2, hQ2⟩ := hqex 1 i
    obtain ⟨q3, hq3, hQ3⟩ := hqex (e ^ 2 + 1) i
    rw [one_nsmul] at hq2 hQ2
    obtain ⟨hf3, B, hB, hψ⟩ := psi_pow T hT hQ (l ^ (2 * m)) (e ^ 2) n (pow_ne_zero 2 he.ne_zero)
      (b i) c β f (κ i) (hbE i) (hnb i) hnw (hP i) hn0 q2 q3 hq2 hq3 hfi
    have hq2' := LatticeCharacterShift.q_ne hQ2
    have hq3' := LatticeCharacterShift.q_ne hQ3
    exact ⟨f (c + b i) / q2 ^ (l ^ (2 * m)), f (c + (e ^ 2 + 1) • b i) / q3 ^ (l ^ (2 * m)), B,
      hNz _ _ hQ2, hNz _ _ hQ3, div_ne_zero hfi (pow_ne_zero _ hq2'),
      div_ne_zero hf3 (pow_ne_zero _ hq3'), hB, hψ⟩
  have hψne : ∀ i, f (c + b i) = 0 → psi T (l ^ (2 * m)) e b κ f i c = 0 := by
    intro i h0; simp [psi, ThetaVarietyData.Tr, h0, he.ne_zero]
  by_cases hj : f (c + b j) = 0
  · rw [hψne j hj, zero_div]
    simpa using isSeparable_algebraMap (F := K) (K := Ω) 0
  have hj0 : f (c + b j₀) ≠ 0 := fun h0 => hj₀ (hψne j₀ h0)
  obtain ⟨s2, s3, B, hs2, hs3, hs2n, hs3n, hB, hψ⟩ := key j hj
  obtain ⟨s2', s3', B', hs2', hs3', hs2n', hs3n', hB', hψ'⟩ := key j₀ hj0
  have hs2c := hs2'
  obtain ⟨r, Y, q, hYq, hs⟩ := hs2c
  have hex : ∃ i, T.ϑ (Y i) ≠ 0 := by
    by_contra hc0; push Not at hc0; apply hs2n'; rw [hs]; simp [hc0]
  obtain ⟨i0, hi0⟩ := hex
  have hq0 := LatticeCharacterShift.q_ne (hYq i0)
  have hbase : T.ϑ (Y i0) / q i0 ≠ 0 := div_ne_zero hi0 hq0
  have hmem : ∀ z, IsSumOfNormalisedThetaValues p T z → z / (T.ϑ (Y i0) / q i0) ∈ separableClosure K Ω := by
    rintro z ⟨r', Y', q', hY', rfl⟩
    rw [Finset.sum_div]
    exact sum_mem (fun i _ => mem_separableClosure_iff.2
      (hSv p K k Ω hp hU h T hT _ _ _ _ (hY' i) (hYq i0) hi0))
  have hBB : B ^ (n ^ 2) = B' ^ (n ^ 2) := hB.trans hB'.symm
  have hB'0 : B' ^ (n ^ 2) ≠ 0 := by rw [hB']; exact pow_ne_zero _ (LatticeCharacterShift.thetaMultiplier_ne_zero₄ T _)
  have hid : (psi T (l ^ (2 * m)) e b κ f j c / psi T (l ^ (2 * m)) e b κ f j₀ c) ^ (e ^ 2 * n ^ 2) =
      (((s2 / (T.ϑ (Y i0) / q i0)) ^ (e ^ 2 * (e ^ 2 + 1)) / (s3 / (T.ϑ (Y i0) / q i0)) ^ (e ^ 2)) /
        ((s2' / (T.ϑ (Y i0) / q i0)) ^ (e ^ 2 * (e ^ 2 + 1)) /
          (s3' / (T.ϑ (Y i0) / q i0)) ^ (e ^ 2))) ^ (n ^ 2) := by
    rw [pow_mul, div_pow, hψ, hψ', div_pow, mul_pow, mul_pow, hBB, mul_div_mul_right _ _ hB'0,
      ← div_pow]
    congr 1
    simp only [div_pow]
    field_simp
  have hsep : IsSeparable K ((psi T (l ^ (2 * m)) e b κ f j c /
      psi T (l ^ (2 * m)) e b κ f j₀ c) ^ (e ^ 2 * n ^ 2)) := by
    rw [hid]
    apply mem_separableClosure_iff.1
    exact pow_mem (div_mem (div_mem (pow_mem (hmem _ hs2) _) (pow_mem (hmem _ hs3) _))
      (div_mem (pow_mem (hmem _ hs2') _) (pow_mem (hmem _ hs3') _))) _
  have hpm : ¬ p ∣ e ^ 2 * n ^ 2 := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact hpe (hp.dvd_of_dvd_pow hd)
    · exact hpn (hp.dvd_of_dvd_pow hd)
  exact SeparableClosureCriteria.sep_of_pow hpm hsep

end PadicSections.G.ValueRatiosSeparable
