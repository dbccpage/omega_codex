import Gln.Functoriality.SmallRank.LFunctions.Unfolding.GlobalUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AbstractUnfolding AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def SecFacts : Prop := ForAllAdelicCovers fun _ _ _ _ S0 n _ ψ _ _ _ M C l _ => StTheta ψ M C → ∀ ρ f, l.Cusp ρ →
  Sec C M ρ false f → (∀ k, prH C M k ∈ AdelicMaximalCompactSp S0 n → IsSmoothKFiniteGL (Psi f k)) ∧
    (∃ B, ∀ x, ‖f x‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (((n : ℝ) + 1) / 2)) ∧
    ∀ ΦR Φ, IsPureSchwartzTensor Φ → ∀ y, Continuous (T1 f ΦR Φ y)
theorem unfoldingObligation_of_sectionFacts (SF : SecFacts) : UnfoldingObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 ℒ M C l ε hn P I L hwb h35 _ hθ ⟨X1, hX1⟩
  have := m.haar
  have := m.q.1
  have J := P.1.meas
  obtain ⟨c1, hc1, H1⟩ := β_int P.1.bruhat J m.ν
  obtain ⟨c2, hc2, H2⟩ := haar_prod m.μ (haarAny _) (haarAny _)
  obtain ⟨c3, hc3⟩ := exists_iwasawa_constant P.1.adelicIwasawaIntegration₂
  obtain ⟨β, hβ⟩ := exists_isBruhatFunction P.1.bruhat (J.2.2.2.2.2.2.2.1 _ _ inferInstance)
  have hc1' : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc1.ne'
  refine ⟨(c1 : ℂ)⁻¹ * ((c2 : ℝ) * c3.toReal), mul_ne_zero (inv_ne_zero hc1') (mul_ne_zero
    (Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 hc2))
    (Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos hc3.1 hc3.2.1).ne')), ?_⟩
  intro σ 𝒲 ρ 𝒰 du Rp f FR fv φ WR W ΦR Φ hσ h𝒲 hρ h𝒰 hR hf hF hfv hp hφ hKφ _ hW hWφ hΦ
  obtain ⟨X2, hX2⟩ := fin_part P I L hwb h35 hσ h𝒲 hρ h𝒰 hfv hW hΦ hc3 hβ
  obtain ⟨ρ', hρ', hf'⟩ := sec_false hn hρ hf
  obtain ⟨hK, hB, hc⟩ := SF F S0 n κ ψ m σ0 ℒ M C l ε hn P I hθ ρ' f hρ' hf'
  refine ⟨max (max X1 X2) (n / 2), fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  obtain ⟨a1, a2, -, a3, a4⟩ := hX2 s hs.1.2
  refine ⟨a1, a2, ?_⟩
  have b1 := (hX1 ρ du ΦR FR hρ hF).1 s hs.1.1
  have e : ∀ g : GA F S0 n, ((βR S0 n g.1 : ℝ) : ℂ) * (β g.2 : ℂ) * (IwasawaHeightCpow s g * W1 l f ΦR Φ g) =
      semilocalThetaSectionProduct ψ C ΦR FR s g.1 * ((β g.2 : ℂ) * wF M Φ (flS M fv) s g.2) := fun g => by
    obtain ⟨x, h1, h2⟩ := w_split' hp hfv ΦR hΦ s g
    rw [sectionWhittakerValue_flatSection, h1, mul_left_comm, ← W1_eq hΦ (GenFn.gen hf.1) h1] at h2
    rw [IwasawaHeightCpow, h2, semilocalThetaSectionProduct]; ring
  have cβ : Continuous fun g : GA F S0 n => ((βR S0 n g.1 : ℝ) : ℂ) * (β g.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
      ((βR_spec P.1.bruhat J).1.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp (hβ.1.comp continuous_snd))
  have U := pairing_eisenstein_unfolding hn J I hθ hΦ hρ' hf' hK hB (hc ΦR Φ hΦ) (hσ.1.1.1 hφ)
    ((I.whR σ 𝒲 hσ h𝒲).2.2 φ hφ hKφ) hR hs.2 cβ.measurable hc1' (H1 β hβ)
    (by simp only [e]; rw [H2]; exact (b1.mul_prod a3).smul_measure_nnreal)
  have e2 : ∀ g : GA F S0 n, semilocalThetaSectionProduct ψ C ΦR FR s g.1 * ((β g.2 : ℂ) * wF M Φ (flS M fv) s g.2) * Wφ ψ m φ g =
      (WR g.1 * semilocalThetaSectionProduct ψ C ΦR FR s g.1) * ((β g.2 : ℂ) * wF M Φ (flS M fv) s g.2 * finprodLocalFunctions W g.2) := fun g => by
    rw [hWφ g.1 g.2, finprodLocalFunctions]; ring
  simp only [e, e2] at U
  rw [H2, integral_smul_nnreal_measure, integral_prod_mul (fun g => WR g * semilocalThetaSectionProduct ψ C ΦR FR s g)
    (fun g => (β g : ℂ) * wF M Φ (flS M fv) s g * finprodLocalFunctions W g), a4, NNReal.smul_def, Complex.real_smul] at U
  rw [(eq_inv_mul_iff_mul_eq₀ hc1').2 U, SemilocalZetaIntegral]; ring
end SymplecticTransfer.E6
end
end
section
namespace SymplecticTransfer
theorem E6.secFacts : E6.SecFacts := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I hθ _ _ hρ h =>
  ⟨fun _ hk => E4.kFinite_Psi_of_mem_maximalCompact h hk, E4.sec_bd I.bdd hρ h,
    fun ΦR Φ hΦ y => E4.continuous_mul_lift_of_genuine ((hθ ΦR Φ hΦ).2.1 y) h.1⟩
theorem unfoldingObligation_holds : SymplecticTransfer.UnfoldingObligation := E6.unfoldingObligation_of_sectionFacts E6.secFacts
end SymplecticTransfer
end
