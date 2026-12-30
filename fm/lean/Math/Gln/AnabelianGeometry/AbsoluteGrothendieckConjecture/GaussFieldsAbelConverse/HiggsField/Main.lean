import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.Closed
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.Bound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.HiggsField.RootsOfUnityChange

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology

theorem et_eta (hK : KummerStatement) (hD : IntegralGeneratorDifferentBound) : EtaFormProperties := by
  intro p _ CC _ _ _ _ _ S ε r κ D hKd hDd
  refine ⟨fun P hP => ?_, fun P Q a b hP hQ => ?_, fun f rf κf hf hf0 hro hku => ?_,
    fun a P hP j => et_eta_twist hK hKd hDd a hP j⟩
  · obtain ⟨β, x', hβ, he⟩ := et_beta hKd hP
    have heq := et_eta_eq hK hKd hDd hP hβ he
    refine ⟨?_, ?_, ?_, ?_, fun j l => et_closed hK hKd hDd hP j l, ?_⟩
    · obtain ⟨f, hf⟩ := hK p CC S ε P hKd.1 hP
      exact ⟨f, hf, fun j => by rw [heq]; exact et_tendsto_beta hKd hDd hβ he hf j⟩
    · intro f hf j
      rw [heq]
      exact et_tendsto_beta hKd hDd hβ he hf j
    · intro j
      rw [heq]
      exact hβ j
    · exact ⟨x', fun σ => by rw [heq]; linear_combination he σ⟩
    · intro k hk j
      choose P' hP' using fun σ => (zmod_zero_iff k (P σ)).1 (hk σ)
      have hP'h : Hom S.FF P' := et_hom_div k hP hP'
      obtain ⟨β', y', hβ', he'⟩ := et_beta hKd hP'h
      have heP : ∀ σ : isometricAutFixing S.FF, S.zp (P σ) =
          ∑ j, (S.zp ((p : ℤ_[p]) ^ k) * β' j + S.zp 0 * β' j) * S.zp (κ j σ) +
            (σ.1 (S.zp ((p : ℤ_[p]) ^ k) * y' + S.zp 0 * y') -
              (S.zp ((p : ℤ_[p]) ^ k) * y' + S.zp 0 * y')) := by
        intro σ
        rw [← kummer_decomposition_linear_combination he' he' _ 0 σ, zero_mul, add_zero, hP' σ]
      have hmem : ∀ j, S.zp ((p : ℤ_[p]) ^ k) * β' j + S.zp 0 * β' j ∈ S.FF := fun j =>
        S.FF.add_mem (S.FF.mul_mem (zp_mem_FF S _) (hβ' j)) (S.FF.mul_mem (zp_mem_FF S _) (hβ' j))
      rw [et_eta_eq hK hKd hDd hP (β := fun j => S.zp ((p : ℤ_[p]) ^ k) * β' j + S.zp 0 * β' j)
        hmem heP]
      have hb := et_eta_bd hK hD hKd hDd hP'h j
      rw [et_eta_eq hK hKd hDd hP'h hβ' he'] at hb
      simp only [map_zero, zero_mul, add_zero, map_pow, map_natCast]
      rw [norm_mul, norm_prime_pow_eq_rpow_neg₂ S k]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      rw [Real.rpow_sub hp0, Real.rpow_neg hp0.le, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hb (inv_nonneg.2 (Real.rpow_nonneg hp0.le _))
  · refine ⟨et_hom_lin hP hQ a b, fun j => ?_⟩
    obtain ⟨β, x', hβ, he⟩ := et_beta hKd hP
    obtain ⟨γ, y', hγ, hg⟩ := et_beta hKd hQ
    have hm : ∀ j, S.zp a * β j + S.zp b * γ j ∈ S.FF := fun j =>
      S.FF.add_mem (S.FF.mul_mem (zp_mem_FF S _) (hβ j)) (S.FF.mul_mem (zp_mem_FF S _) (hγ j))
    rw [et_eta_eq hK hKd hDd (et_hom_lin hP hQ a b) (β := fun j => S.zp a * β j + S.zp b * γ j)
      hm (kummer_decomposition_linear_combination he hg a b), et_eta_eq hK hKd hDd hP hβ he, et_eta_eq hK hKd hDd hQ hγ hg]
  · have hH := et_hom_kummer S hKd.1 hf hf0 hro hku
    refine ⟨hH, fun j => ?_⟩
    obtain ⟨β, x', hβ, he⟩ := et_beta hKd hH
    have hA : Approx S ε κf (fun _ => f) :=
      ⟨fun _ => rf, fun _ => κf, fun _ => ⟨hf, hf0, hro, hku, fun _ => rfl⟩⟩
    rw [et_eta_eq hK hKd hDd hH hβ he]
    exact tendsto_nhds_unique (et_tendsto_beta hKd hDd hβ he hA j) tendsto_const_nhds

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
