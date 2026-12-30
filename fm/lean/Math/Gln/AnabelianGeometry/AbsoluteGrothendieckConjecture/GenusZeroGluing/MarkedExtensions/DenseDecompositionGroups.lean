import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FrobeniusPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.FrobeniusElementStatementKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.DensityOne

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm)
open NumberField IsDedekindDomain

theorem dense_decomposition_groups_of_frobeniusTheoremCyclic (l : ℕ) [Fact l.Prime] (h0 : AbsoluteGrothendieck.DegreeOnePrimeRigidity.ThinSetClosureProperties) (hT : AbsoluteGrothendieck.DegreeOnePrimeRigidity.TH_Cut) (hF : AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusStatement)
    (hK : dn_Key_Cut) : dn_Agr l := by
  intro k _ _ P D hP hD σ L _ _
  have : NumberField L := NumberField.of_module_finite k L
  obtain ⟨r, v, hr, hrS, hv, h⟩ := co_fin h0 hF (h0.2.1 _ _ (hT k P hP).1 (h0.1 {l} (Set.finite_singleton l)))
    (AlgEquiv.restrictNormalHom L σ)
  have hvP : v ∈ P := by_contra fun hn => hrS (Or.inl ⟨v, hn, hv⟩)
  refine ⟨v, hvP, fun hl => hrS (Or.inr ?_), ?_⟩
  · have h1 : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {(l : 𝓞 k)}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hl)
    rw [hv, Ideal.absNorm_span_natCast] at h1
    exact (Nat.prime_dvd_prime_iff_eq hr Fact.out).1 (hr.dvd_of_dvd_pow h1)
  · obtain ⟨K, _, _, w, Ω, _, _, ι, h1, h2, h3⟩ := hD v hvP
    obtain ⟨Q, q1, q2, δ, hδ, hf⟩ := hK k v K w Ω ι h1 h2 L
    have hf' : IsArithFrobAt (𝓞 k) (AlgEquiv.restrictNormalHom L δ) Q := fun a => by
      have e : (AlgEquiv.restrictNormalHom L δ) • a = galRestrict (𝓞 k) k L (𝓞 L) (AlgEquiv.restrictNormalHom L δ) a :=
        RingOfIntegers.ext (algebraMap_galRestrict_apply (𝓞 k) (AlgEquiv.restrictNormalHom L δ) a).symm
      have h4 := hf a
      show (AlgEquiv.restrictNormalHom L δ) • a - _ ∈ Q
      rw [e]; exact h4
    obtain ⟨τ, n, e⟩ := h Q _ q1 q2 hf'
    obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (Kb k) τ
    refine ⟨t, δ ^ n, h3 ▸ zpow_mem hδ n, fun z hz => ?_⟩
    have e2 : AlgEquiv.restrictNormalHom L (t * δ ^ n * t⁻¹ * σ⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, ← e, mul_inv_cancel]
    have e3 := AlgEquiv.restrictNormal_commutes (t * δ ^ n * t⁻¹ * σ⁻¹) L ⟨z, hz⟩
    have e4 : (t * δ ^ n * t⁻¹ * σ⁻¹).restrictNormal L = 1 := e2
    rw [e4] at e3
    exact e3.symm

end AbsoluteGrothendieck.GenusZeroProLGluing
