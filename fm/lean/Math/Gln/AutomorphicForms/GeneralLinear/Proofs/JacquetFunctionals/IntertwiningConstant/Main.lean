import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.IntertwiningConstant.Cancellation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : InducedSpaceStability → ElementaryMatricesGenerateUnipotent → SimpleRootIntertwiningIntegral → St_big1 → SignedSimpleRootBruhat → OneVariableTateIntegralFormula → ExistsBumpNonzeroIntegral → BorelFunctionalIntertwiningMap → SimpleRootFunctionalBorelLaw → SimpleRootFunctionalBounded → ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.UnitsIntegralIsHaar → ArchimedeanWhittakerIntegrals.TriangularShearPreservesHaar → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → St_cst := by
  intro k1d el ell1 big1 brv t1e bmq ind1 bt ellc _ hu shr nh 𝕜 _ _ _ μ n c p q ρ hμ hc hpq hρ hlam L₀
  obtain ⟨e, ε, hε, H⟩ := t1e 𝕜 μ c ((L₀.getD p 0 - L₀.getD q 0).1) hμ hc
  refine ⟨e, ε, hε, fun L ℓ a hL h0 h1 hl ha => ?_⟩
  obtain ⟨β, hβ, b1, b2, hβ', b3⟩ := bmq 𝕜 μ c hμ.1 hc
  have hi : (L₀.getD p 0 - L₀.getD q 0).1 = (L.getD p 0 - L.getD q 0).1 := by rw [Prod.fst_sub, Prod.fst_sub, hL, hL]
  have := hμ.1
  generalize hχ : L.getD p 0 - L.getD q 0 = χ at *
  obtain ⟨H1, H2⟩ := H χ.2 β h0 h1 hβ
  rw [hi] at H1 H2
  simp only [Prod.mk.eta] at H1 H2
  have hlt : Fin.rev q < Fin.rev p := Fin.rev_lt_rev.2 (Fin.lt_def.2 (by omega))
  let i0 : IncreasingIndexPair n := ⟨(Fin.rev q, Fin.rev p), hlt⟩
  have hadj : i0.1.1.val + 1 = i0.1.2.val := by
    show (Fin.rev q).val + 1 = (Fin.rev p).val
    rw [Fin.val_rev, Fin.val_rev]; have := q.2; omega
  let β' : 𝕜 → ℂ := fun τ => deriv (fun r : ℝ => β (τ + (r : 𝕜) * star c)) 0
  let b : IncreasingIndexPair n → 𝕜 → ℂ := fun i => if i = i0 then β' else β
  have hb : ∀ i, IsSmoothCompactlySupported (b i) := fun i => by
    show IsSmoothCompactlySupported (if i = i0 then β' else β); split_ifs
    · exact hβ'
    · exact hβ
  have bi0 : b i0 = β' := if_pos rfl
  have bne : ∀ i, i ≠ i0 → b i = β := fun i h => if_neg h
  obtain ⟨f, hf, hfv⟩ := big1 𝕜 n L _ (bump_prod_comp_shearInverse i0 b hb)
  have hN := (nh 𝕜 μ hμ.1 n).1
  have hek : ∀ x, ek (-(c * sup 0 (nN (ShearMap₂ i0 x)))) = ∏ i, CoordinateAddChar₂ c i (x i) := fun x => by
    rw [sup_Sh hN i0 hadj, ek_neg_superdiagonal_sum_eq_prod_Ek]
  have E0 : ∀ z, CoordinateAddChar₂ c i0 z = ek (-(c * z)) := fun z => if_pos hadj
  obtain ⟨J1, V1⟩ := integrable_and_integral_eq_prod_of_comp_shearMap shr μ hμ.1 i0 (fun x => f (wl n * nN x) * ek (-(c * sup 0 (nN x)))) (fun i z => b i z * CoordinateAddChar₂ c i z)
    (fun i => integrable_bump_mul_continuous μ _ _ (hb i) (continuous_coordinateAddChar c i)) (fun x => by
      beta_reduce
      rw [hfv, shearInverse_shearMap, hek, Finset.prod_mul_distrib])
  have L1 := hlam.int L f hf J1
  have hF := (ind1 𝕜 n L (swL n p q L) ℓ (ctk ellc μ c p q ρ hμ hpq hρ L χ ℓ hl) (bt 𝕜 μ n c p q ρ hμ hpq hρ L ℓ (hχ ▸ hl)) f hf).1
  let g2 : IncreasingIndexPair n → 𝕜 → ℂ := fun i z => if i = i0 then iL 𝕜 χ * (Z1 μ (fun t => β' (t + z)) χ * ek (-(c * z))) else b i z * CoordinateAddChar₂ c i z
  have g20 : g2 i0 = fun z => iL 𝕜 χ * (Z1 μ (fun t => β' (t + z)) χ * ek (-(c * z))) := funext fun z => if_pos rfl
  have hfactorOfNeIndex : ∀ i, i ≠ i0 → g2 i = fun z => b i z * CoordinateAddChar₂ c i z := fun i h => funext fun z => if_neg h
  have hg2 : ∀ i, Integrable (g2 i) μ := fun i => by
    by_cases h : i = i0
    · subst h
      rw [g20]
      refine Integrable.const_mul ?_ _
      refine H1.mono (H1.aestronglyMeasurable.mul (continuous_addChar_rclike.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, norm_addChar_apply, mul_one]
    · rw [hfactorOfNeIndex i h]; exact integrable_bump_mul_continuous μ _ _ (hb i) (continuous_coordinateAddChar c i)
  obtain ⟨J2, V2⟩ := integrable_and_integral_eq_prod_of_comp_shearMap shr μ hμ.1 i0 (fun x => functionalRightTranslate ℓ f (wl n * nN x) * ek (-(c * sup 0 (nN x)))) g2 hg2 (fun x => by
      beta_reduce
      rw [mpF_val k1d ell1 brv hu μ c p q ρ hμ hpq hρ L (hχ ▸ h0) ℓ (hχ ▸ hl) f hf, hχ, hek, pe i0 (fun i => g2 i (x i)), pe i0 (fun i => CoordinateAddChar₂ c i (x i))]
      have e1 : (fun t : 𝕜ˣ => ch χ t * f (wl n * (ex (single (Fin.rev q) (Fin.rev p) t.val) * nN (ShearMap₂ i0 x)))) =
          fun t : 𝕜ˣ => (∏ i ∈ Finset.univ.erase i0, b i (x i)) * (β' (t.val + x i0) * ch χ t) := by
        funext t
        rw [key el hN i0 hadj x t.val, hfv, shearInverse_shearMap, pe i0, Function.update_self, bi0, add_comm (x i0)]
        rw [Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
        ring
      rw [e1, IU_const_mul₂]
      have e2 : ∏ i ∈ Finset.univ.erase i0, g2 i (x i) = ∏ i ∈ Finset.univ.erase i0, b i (x i) * CoordinateAddChar₂ c i (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [hfactorOfNeIndex i (Finset.ne_of_mem_erase hi)]
      rw [e2, Finset.prod_mul_distrib, g20, E0]
      show _ * (_ * Z1 μ (fun t => β' (t + x i0)) χ) * _ = _
      ring)
  have L2 := hlam.int (swL n p q L) _ hF J2
  have hfin := ha f hf
  unfold UnipotentIntegral₂ at L1 L2
  rw [L1, L2, V1, V2, pe i0 (fun i => ∫ t, g2 i t ∂μ), pe i0 (fun i => ∫ t, b i t * CoordinateAddChar₂ c i t ∂μ)] at hfin
  have e3 : ∏ i ∈ Finset.univ.erase i0, ∫ t, g2 i t ∂μ = ∏ i ∈ Finset.univ.erase i0, ∫ t, b i t * CoordinateAddChar₂ c i t ∂μ :=
    Finset.prod_congr rfl fun i hi => by rw [hfactorOfNeIndex i (Finset.ne_of_mem_erase hi)]
  rw [e3] at hfin
  beta_reduce at hfin
  rw [g20, integral_const_mul, H2, bi0] at hfin
  simp only [E0] at hfin
  refine fin a _ _ _ b3 ?_ hfin
  refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
  rw [bne i (Finset.ne_of_mem_erase hi)]
  unfold CoordinateAddChar₂; split_ifs
  · exact b2
  · simpa using b1

end GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant
