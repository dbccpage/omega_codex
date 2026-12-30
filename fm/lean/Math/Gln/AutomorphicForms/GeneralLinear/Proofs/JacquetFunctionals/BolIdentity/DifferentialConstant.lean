import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BolIdentity.WeylConjugation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolDifferentialConstant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.BolIdentity GeneralLinearForms.Proofs₂.InducedFunctionDecay GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant

theorem main : St_k1 → ChainRuleAlongCurve → ElementaryMatricesGenerateUnipotent → St_D → BolLemma → BorelFunctionalIntertwiningMap → St_big1 → ExistsBumpNonzeroIntegral → ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant → St_Dct := by
  intro _ _ el sD bol ind1 big1 bmq nh μ n c p q k L ℓ a hμ hc hpq hk hB hlam hD ha
  have := hμ.1
  have hne : p ≠ q := fun h => by rw [h] at hpq; omega
  obtain ⟨β, hβ, b1, b2, _, _⟩ := bmq ℂ μ c hμ.1 hc
  have so : SO Set.univ β := fun w _ => hβ.1.contDiffAt
  have hlt : Fin.rev q < Fin.rev p := Fin.rev_lt_rev.2 (Fin.lt_def.2 (by omega))
  let i0 : IncreasingIndexPair n := ⟨(Fin.rev q, Fin.rev p), hlt⟩
  have hadj : i0.1.1.val + 1 = i0.1.2.val := by
    show (Fin.rev q).val + 1 = (Fin.rev p).val
    rw [Fin.val_rev, Fin.val_rev]; have := q.2; omega
  obtain ⟨f, hf, hfv⟩ := big1 ℂ n L _ (bump_prod_comp_shearInverse i0 (fun _ => β) (fun _ => hβ))
  have hN := (nh ℂ μ hμ.1 n).1
  obtain ⟨ctk, hDf⟩ := (sD n p q k).2 ℓ hD
  have hF := (ind1 ℂ n L (adL n p q k L) ℓ (ctk L) (bol n p q k L ℓ hpq hk hB hD) f hf).1
  let bb : IncreasingIndexPair n → ℂ → ℂ := fun i => if i = i0 then db^[k] β else β
  have bb0 : bb i0 = db^[k] β := if_pos rfl
  have bbne : ∀ i, i ≠ i0 → bb i = β := fun i h => if_neg h
  have hbb : ∀ i, IsSmoothCompactlySupported (bb i) := fun i => by
    by_cases h : i = i0
    · subst h; rw [bb0]; exact ⟨contDiff_of_smoothOn_univ (so.it k), hasCompactSupport_iterate_db hβ.2 k⟩
    · rw [bbne i h]; exact hβ
  obtain ⟨J2, V2⟩ := integrable_and_integral_eq_prod_of_comp_shearMap ArchimedeanShearInvariance.main μ hμ.1 i0 (fun x => functionalRightTranslate ℓ f (wl n * nN x) * ek (-(c * sup 0 (nN x)))) (fun i z => bb i z * CoordinateAddChar₂ c i z)
    (fun i => integrable_bump_mul_continuous μ _ _ (hbb i) (continuous_coordinateAddChar c i)) (fun x => by
      rw [sup_Sh hN i0 hadj, ek_neg_superdiagonal_sum_eq_prod_Ek, Finset.prod_mul_distrib]
      congr 1
      rw [hDf f hf.1, D_eq el hne.symm hf.1]
      have e : LeftExpTranslate q p f (wl n * nN (ShearMap₂ i0 x)) = fun τ => (∏ i ∈ Finset.univ.erase i0, β (x i)) * β (x i0 + τ) := by
        funext τ
        unfold LeftExpTranslate
        rw [← mul_assoc, exp_single_mul_longWeyl el hne.symm, mul_assoc, key el hN i0 hadj x τ, hfv, shearInverse_shearMap, pe i0, Function.update_self]
        have e2 : ∏ i ∈ Finset.univ.erase i0, β (Function.update x i0 (x i0 + τ) i) = ∏ i ∈ Finset.univ.erase i0, β (x i) :=
          Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [e2]; ring
      have so' : SO Set.univ (fun w => β (x i0 + w)) := fun w _ => (hβ.1.comp (contDiff_const.add contDiff_id)).contDiffAt
      rw [e, iterate_db_const_mul so', iterate_db_comp_add so]
      beta_reduce
      rw [add_zero, pe i0 (fun i => bb i (x i)), bb0]
      have e3 : ∏ i ∈ Finset.univ.erase i0, bb i (x i) = ∏ i ∈ Finset.univ.erase i0, β (x i) :=
        Finset.prod_congr rfl fun i hi => by rw [bbne i (Finset.ne_of_mem_erase hi)]
      rw [e3]; ring)
  have L2 := hlam.int (adL n p q k L) _ hF J2
  unfold UnipotentIntegral₂ at L2
  intro a0
  have h0 := ha f hf
  rw [a0, zero_mul, L2, V2] at h0
  refine Finset.prod_ne_zero_iff.2 (fun i _ => ?_) h0
  by_cases h : i = i0
  · subst h
    rw [bb0]
    have : ∀ z, CoordinateAddChar₂ c i0 z = ek (-(c * z)) := fun z => if_pos hadj
    simp only [this]
    exact int_ne μ c hc β hβ k b2
  · rw [bbne i h]
    unfold CoordinateAddChar₂; split_ifs
    · exact b2
    · simpa using b1

end GeneralLinearForms.Proofs₂.BolDifferentialConstant
