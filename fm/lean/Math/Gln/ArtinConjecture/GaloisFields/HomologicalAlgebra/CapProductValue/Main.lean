import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CapProductValue.ShuffleEvaluation
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CapCoboundaryValue
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
open ArtinGalois.FundamentalChainEigenclass
open Matrix
open scoped Classical

theorem two_mul_card_cmType_eq_finrank {K : Type} [Field K] [NumberField K] (Φ : Finset (K →+* ℂ))
    (typ : ∀ σ, σ ∈ Φ ↔ (starRingEnd ℂ).comp σ ∉ Φ) : 2 * Φ.card = Module.finrank ℚ K := by
  let τ : (K →+* ℂ) → (K →+* ℂ) := fun σ => (starRingEnd ℂ).comp σ
  have hττ : ∀ σ, τ (τ σ) = σ := fun σ => by ext x; simp [τ]
  have hinj : Function.Injective τ := fun a b h => by rw [← hττ a, h, hττ]
  have himg : Φ.image τ = Φᶜ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_compl]
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact (typ σ).1 hσ
    · intro hx
      refine ⟨τ x, ?_, hττ x⟩
      exact (typ (τ x)).2 (by rw [show (starRingEnd ℂ).comp (τ x) = τ (τ x) from rfl, hττ]; exact hx)
  have h1 := Finset.card_add_card_compl Φ
  rw [← himg, Finset.card_image_of_injective _ hinj] at h1
  have h2 : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := by
    convert NumberField.Embeddings.card K ℂ
  omega

theorem top_eq {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N) :
    top K N = Fintype.card X.ι ∧ 0 < top K N := by
  have h := two_mul_card_cmType_eq_finrank X.Φ X.typ
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hN := X.pos
  have hc : Fintype.card X.ι = X.Φ.card * (N * N) := by simp [ArtinGalois.Z.Setup.ι, Fintype.card_prod]
  have h3 : Module.finrank ℚ K / 2 = X.Φ.card := by omega
  unfold top
  rw [hc, h3]
  refine ⟨by ring, ?_⟩
  have : 0 < X.Φ.card := by omega
  positivity

theorem unit_sq (u : ℤˣ) : (u : ℤ) * u = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem cap_smul {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] (m : ℤ) (f : Chain K N)
    (c : Ker K N ℂ δ δ) (η : AdelicCochain K N ℂ δ) : cap (m • f) c η = m • cap f c η := by
  funext s a
  unfold cap
  rw [integ_smul_chain, Pi.smul_apply, Pi.smul_apply, smul_comm]

end ArtinGaloisProofs.CapCoboundaryValue

namespace ArtinGalois.HeckeEigenStandardLevel
open ArtinSoluble.Z.K (cob)
open ArtinSoluble.L.Op
open ArtinGalois.Z
open ArtinGalois.FundamentalChainEigenclass
open ArtinGaloisProofs.CapCoboundaryValue
open scoped Classical

theorem valJ_holds : ArtinGalois.HeckeEigenStandardLevel.CapFundamentalChainValueOfLeibniz := by
  unfold ArtinGalois.HeckeEigenStandardLevel.CapFundamentalChainValueOfLeibniz
  intro _hEz hLabelledCap hComp hCapPoincareDuality hCyc1 hCyc2 hS1
  unfold ArtinGalois.HeckeEigenStandardLevel.CapFundamentalChainValue
  intro K _ _ N X₀ o₀ b₀ p₀ E _ _ e Φ
  obtain ⟨εpd, hpd⟩ := hCapPoincareDuality K N X₀ o₀
  obtain ⟨εc, hcmp⟩ := hComp K N X₀ p₀ E e Φ
  obtain ⟨ε2, h2⟩ := hCyc2 K N X₀ b₀ p₀
  obtain ⟨ε1, h1⟩ := hCyc1 hS1 K N X₀ b₀
  refine ⟨εpd * (-1) ^ (X₀.q + 1) * εc * ε2 * ε1, ?_⟩
  intro X o hfix ho hstd 𝒱 k eq hM hm 𝔣 h𝔣 c₀ ch L ε₀ hc0 hc1 hfund hsmall hL h𝔣eq φ htest hdet c β hcK hβK hcob
    hrel hsplit hβnil η ϑ hϑ _hηdeg hex ξ hξ D η' z' hD hη' hPD' hξz
  have hyp454 : IsNeat X.U := ⟨X.opn, X.cptU, X.neat⟩
  obtain ⟨htop, htpos⟩ := top_eq X
  have hcnil : c [] = 0 := hcK.deg [] (by simp; omega)
  have hT : X.q + X.q' + 1 = top K N := hm.trans htop.symm
  have hfix' : Fix X X₀ := hfix
  obtain ⟨hΦ, hq, hq', _, _⟩ := hfix
  have hTo : (X.ι ≃ Fin (X.q + X.q' + 1)) = (X₀.ι ≃ Fin (X₀.q + X₀.q' + 1)) := by
    simp only [ArtinGalois.Z.Setup.ι]; rw [hΦ, hq, hq']
  have hTb : (X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) = (X₀.ι ≃ Fin X₀.q ⊕ Fin X₀.q' ⊕ Unit) := by
    simp only [ArtinGalois.Z.Setup.ι]; rw [hΦ, hq, hq']
  let o' : X.ι ≃ Fin (X.q + X.q' + 1) := cast hTo.symm p₀
  have ho' : HEq o' p₀ := cast_heq _ _
  let b' : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit := cast hTb.symm b₀
  have hb' : HEq b' b₀ := cast_heq _ _
  have s1 : ξ (cap (𝔣 X.U) c η) = ξ (cap (𝔣 X.U) c (fun s a j => dRγ X ϑ s a (eq.symm j))) :=
    xi_cap (complexTwistedRep e 𝒱 k) X.U (top K N) (𝔣 X.U) (h𝔣.deg X.U) (fun C hC hinv => h𝔣.stokes X.U hyp454 _ C hC hinv)
      c hcK hcob hrel hcnil ξ hξ η _ hex
  obtain ⟨c₁, ch', w, b, _, _, hfund', _, hshort, hb, hF⟩ := hLabelledCap K N X o hm c₀ ch L ϑ hstd hc0 hc1 hfund hsmall hL hϑ
  have s2 : ξ (cap (labelSimplexChain X L ch) c (fun s a j => dRγ X ϑ s a (eq.symm j))) =
      evV X (CapProductFunctional X eq ξ c X.q) (chainLabels X L (X.cap hm ch' (X.straightSimplexDeRhamMap ϑ))) := by
    rw [functional_cap_eq_eval_capProductFunctional X eq (labelSimplexChain X L ch) c ξ ϑ, hF _ (capProductFunctional_invariant X e Φ k eq hM ξ c hcK X.q),
      eval_capProductFunctional_boundary X eq (complexTwistedRep e 𝒱 k) X.U ξ hξ c hcK hcob hcnil X.q w, eval_capProductFunctional_eq_zero_of_not_spans X eq ξ c hrel X.q b hb, add_zero, add_zero]
  have hPD := hpd X o hm hfix' ho D ϑ c₁ ch' hD hϑ hstd hshort hfund'
  set z := ((εpd : ℤ) • X.cap hm ch' (X.straightSimplexDeRhamMap ϑ) : X.SimplexChains X.q') with hzdef
  have hzcyc : X.Cycle false z := hPD.1
  have hsm : ∀ (n : ℤ) (y : X.SimplexChains X.q'), evV X (CapProductFunctional X eq ξ c X.q) (chainLabels X L (n • y)) =
      n • evV X (CapProductFunctional X eq ξ c X.q) (chainLabels X L y) := by
    intro n y
    rw [evV_labV_eq_sum, evV_labV_eq_sum, Finsupp.sum_smul_index' (fun _ => map_zero _), Finsupp.smul_sum]
    refine Finsupp.sum_congr (fun x _ => ?_)
    exact map_zsmul _ _ _
  have s4 : evV X (CapProductFunctional X eq ξ c X.q) (chainLabels X L (X.cap hm ch' (X.straightSimplexDeRhamMap ϑ))) =
      (εpd : ℤ) • evV X (CapProductFunctional X eq ξ c X.q) (chainLabels X L z) := by
    rw [hzdef, hsm, smul_smul, unit_sq, one_smul]
  have s5 : evV X (CapProductFunctional X eq ξ c X.q) (chainLabels X L z) = ξ (SlantCochainOfChain X eq L c X.q z) := by
    rw [evV_labV_eq_sum, SlantCochainOfChain, map_sum]; rfl
  have s6 := functional_slantCochainOfChain X eq L e Φ k hM hL c (theta e Φ 𝒱 k φ) β hcK hβK hcob hcnil hβnil X.q X.q' (top K N) hT hsplit
    z hzcyc ξ hξ z' hξz
  obtain ⟨⟨P, hP⟩, hpz⟩ := h2 X b' o' hfix' hb' ho'
  have s7 := hcmp X o' hfix' ho' 𝒱 k eq L P φ hM hstd hL hP htest hdet z' z hPD'.1 hzcyc
  have s8 := hpz P z' z φ hP hPD'.1 hzcyc htest
  have s9 := h1 X b' hfix' hb' D η' ϑ z' z φ hD hη' hϑ hPD' hPD htest
  rw [s1, h𝔣eq, cap_smul, map_zsmul, s2, s4, s5, s6, s7, s9, s8, hq]
  have he1 : ((ε1 : ℤ) : ℂ) * ((ε1 : ℤ) : ℂ) = 1 := by rw [← Int.cast_mul, unit_sq]; simp
  have he2 : ((ε2 : ℤ) : ℂ) * ((ε2 : ℤ) : ℂ) = 1 := by rw [← Int.cast_mul, unit_sq]; simp
  simp only [zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  linear_combination (-(((ε₀ : ℤ) : ℂ) * ((εpd : ℤ) : ℂ) * (-1) ^ (X₀.q + 1) * ((εc : ℤ) : ℂ) *
      X.shuffleCocycle o' P φ z' z)) * he1 +
    (-(((ε₀ : ℤ) : ℂ) * ((εpd : ℤ) : ℂ) * (-1) ^ (X₀.q + 1) * ((εc : ℤ) : ℂ) * X.shuffleCocycle o' P φ z' z) *
      ((ε1 : ℤ) : ℂ) * ((ε1 : ℤ) : ℂ)) * he2

end ArtinGalois.HeckeEigenStandardLevel
