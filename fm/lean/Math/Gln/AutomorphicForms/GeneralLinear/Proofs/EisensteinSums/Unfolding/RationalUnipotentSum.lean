import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.ColumnTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.Periodisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.FundamentalDomain

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellUnfolding₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_uni uni_val uni_add)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)
open GeneralLinearForms.Proofs₂.UnfoldingShear (cont_uni su continuous_superdiagonalEntry superdiagonalEntry_add su_ra_eq_algebraMap_sup_uni blockUnipotent_rational)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem rational_blockWeyl : (rat (wb i l : GL (Fin (i + l)) k) : G k (i + l)) = wb i l := by
  apply Units.ext; ext a b
  show algebraMap k (Ad k) ((1 : Matrix _ _ k).submatrix _ _ a b) = (1 : Matrix _ _ (Ad k)).submatrix _ _ a b
  simp only [submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem k1 (ξ : Blk (i + l) l → k) (x : Blk (i + l) l → Ad k) (h : G k (i + l)) : rat (wb i l * uni ξ) * (uni x * h) = wb i l * uni (ra ξ + x) * h := by
  rw [map_mul, rational_blockWeyl, ← blockUnipotent_rational, uni_add]; simp only [mul_assoc]

def ph (f : G k (i + l) → ℂ) (h : G k (i + l)) : ℂ := ∑' ξ : Blk (i + l) l → k, f (rat (wb i l * uni ξ) * h)

theorem inv_gen (f : G k (i + l) → ℂ) (hQ : ∀ γ ∈ RationalParabolicSubgroup k i l, ∀ h, f (rat γ * h) = f h) (y : GL (Fin (i + l)) k) (q : GL (Fin (i + l)) k) (hq : q ∈ RationalParabolicSubgroup k i l)
    (τ : (Blk (i + l) l → k) ≃ (Blk (i + l) l → k)) (e : ∀ ξ, wb i l * uni ξ * y = q * (wb i l * uni (τ ξ))) (h : G k (i + l)) : ph f (rat y * h) = ph f h := by
  unfold ph
  rw [← τ.tsum_eq fun ξ => f (rat (wb i l * uni ξ) * h)]
  refine tsum_congr fun ξ => ?_
  rw [← mul_assoc, ← map_mul, e, map_mul, mul_assoc, hQ q hq]

theorem inv0 (hm : St_mat) (hw : WeylConjugateBlockSwap) (hu : UnipotentColumnIdentities) (f : G k (i + l) → ℂ) (hQ : ∀ γ ∈ RationalParabolicSubgroup k i l, ∀ h, f (rat γ * h) = f h) : IsInvariantRationalUnipotentFromRow 0 (ph f) := by
  have key : ∀ t j (γ : GL (Fin (i + l)) k), i + l ≤ j + t → IsUnipotentTrivialColumns₂ j γ → ∀ h, ph f (rat γ * h) = ph f h := by
    intro t
    induction t with
    | zero =>
      intro j γ hj hz h
      have : γ = 1 := (((hm k (i + l)).z0 γ).2.2.2.1).1 ⟨hz.1, fun r s _ hne => hz.2 r s (by have := s.2; omega) hne⟩
      rw [this, map_one, one_mul]
    | succ t ih =>
      intro j γ hj hz h
      by_cases hjn : i + l ≤ j
      · exact ih j γ (by omega) hz h
      · obtain ⟨x, y', hy', rfl⟩ := (hm k (i + l)).zc j γ hz
        rw [map_mul, mul_assoc, ih (j + 1) y' (by omega) hy']
        by_cases hjl : j < l
        · obtain ⟨d, hd⟩ := blockWeyl_unipotent_mul_col_of_lt (i := i) hm hw hjl x
          exact inv_gen f hQ _ (bl 1 d) (Subgroup.subset_closure ⟨0, 1, d, by rw [uni_zero, one_mul]⟩)
            (shE (fun q : Blk (i + l) l => ¬ q.1.1.val < j) (BlockRowShift j (by omega) x) (blockRowShift_eq_zero _ x) (blockRowShift_congr _ x)) hd h
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjl)
          obtain ⟨a, ξ₂, ha⟩ := blockWeyl_unipotent_mul_col_of_le hw hu (show j' < i by omega) x
          have hp' : l + j' ≤ i + l := by omega
          exact inv_gen f hQ _ (bl a 1) (Subgroup.subset_closure ⟨0, a, 1, by rw [uni_zero, one_mul]⟩)
            ((shE (fun q : Blk (i + l) l => q.1.2.val ≠ l + j') (fun ξ => eU (l + j') (sh hp' ξ x)) (eU0 hp' x) (eU1 hp' x)).trans (Equiv.addLeft ξ₂)) ha h
  intro γ g hγ
  exact key (i + l) 0 γ (by omega) (((hm k (i + l)).z0 γ).2.1.1 (((hm k (i + l)).z0 γ).1.2 hγ)) g

variable [AdeleTopologyProperties k]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → GodementJacquet.St_ht → BigCellFactorsUnique → WeylConjugateBlockSwap → UnipotentColumnIdentities → BigCellUnfolding := by
  intro _ hbox _ hp ha hm ht _ hw hu k _ _ _ i l c f V r cf _ hQ sV bV
  have hψ := ps_of hp k
  have H := ht k (i + l)
  have A := ha k (Blk (i + l) l)
  haveI := A.haar
  haveI := A.prob
  have V0 : ∀ ξ, 0 ≤ V ξ := fun ξ => by
    have h1 := (norm_nonneg _).trans (bV ξ 1)
    have h2 : 0 < hh (1 : G k (i + l)) ^ r := pow_pos (lt_of_lt_of_le one_pos (H.one 1).1) r
    exact nonneg_of_mul_nonneg_left h1 h2
  have h1 : ∀ g : G k (i + l), 0 ≤ hh g := fun g => zero_le_one.trans (H.one g).1
  have cφ : Continuous (ph f) := by
    rw [continuous_iff_continuousAt]
    intro h₀
    have ho : IsOpen {h : G k (i + l) | hh h < hh h₀ + 1} := isOpen_lt H.cont continuous_const
    refine (continuousOn_tsum (u := fun ξ => V ξ * (hh h₀ + 1) ^ r) (fun ξ => (cf.comp (continuous_const.mul continuous_id)).continuousOn) (sV.mul_right _) ?_).continuousAt
      (ho.mem_nhds (by simp))
    intro ξ h hh'
    exact (bV ξ h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h1 h) (le_of_lt hh') r) (V0 ξ))
  obtain ⟨R, hR⟩ := GeneralLinearForms.Proofs₂.AdelicStrongApproximation.bdd (k := k)
  obtain ⟨C₁, C0, hC₁⟩ : ∃ C₁, 0 ≤ C₁ ∧ ∀ x ∈ Set.univ.pi fun _ : Blk (i + l) l => D0 k, hh (uni x : G k (i + l)) ≤ C₁ := by
    have hK : IsCompact (Set.univ.pi fun _ : Blk (i + l) l => box (k := k) R) := isCompact_univ_pi fun _ => hbox k R
    obtain ⟨C₁, hC⟩ := (hK.image (H.cont.comp cont_uni)).bddAbove
    exact ⟨max C₁ 0, le_max_right _ _, fun x hx => (hC ⟨x, Set.pi_mono (fun _ _ => hR) hx, rfl⟩).trans (le_max_left _ _)⟩
  have bt : ∀ ξ h, ∀ x ∈ Set.univ.pi fun _ : Blk (i + l) l => D0 k, ‖f (wb i l * uni (ra ξ + x) * h)‖ ≤ V ξ * (C₁ ^ r * hh h ^ r) := by
    intro ξ h x hx
    rw [← k1, ← mul_pow]
    refine (bV ξ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h1 _) (((H.one _).2.2.2 h).trans (mul_le_mul_of_nonneg_right (hC₁ x hx) (h1 h))) r) (V0 ξ))
  have cg : ∀ h, Continuous fun X : Blk (i + l) l → Ad k => f (wb i l * uni X * h) := fun h => cf.comp ((continuous_const.mul cont_uni).mul continuous_const)
  have cs : Continuous fun X : Blk (i + l) l → Ad k => conj (psi (algebraMap k _ c * su X)) := continuous_conj.comp (hψ.cont.comp (continuous_const.mul continuous_superdiagonalEntry))
  haveI : Countable (AddSubgroup.pi Set.univ fun _ : Blk (i + l) l => AdeleRing.principalSubgroup (𝓞 k) k) := GeneralLinearForms.Proofs₂.PoissonUnfolding.eqv.symm.countable_iff.mpr inferInstance
  have tl : ∀ ξ h, ∫⁻ x in Set.univ.pi fun _ : Blk (i + l) l => D0 k, ‖f (wb i l * uni (ra ξ + x) * h)‖ₑ ∂muP k _ ≤ ENNReal.ofReal (V ξ * (C₁ ^ r * hh h ^ r)) := by
    intro ξ h
    calc ∫⁻ x in Set.univ.pi fun _ : Blk (i + l) l => D0 k, ‖f (wb i l * uni (ra ξ + x) * h)‖ₑ ∂muP k _
        ≤ ∫⁻ _ in Set.univ.pi fun _ : Blk (i + l) l => D0 k, ENNReal.ofReal (V ξ * (C₁ ^ r * hh h ^ r)) ∂muP k _ := by
          refine lintegral_mono_ae ((ae_restrict_iff'₀ A.dom.nullMeasurableSet).2 (Eventually.of_forall fun x hx => ?_))
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (bt ξ h x hx)
      _ = ENNReal.ofReal (V ξ * (C₁ ^ r * hh h ^ r)) := by simp
  have st : ∀ h : G k (i + l), Summable fun ξ => V ξ * (C₁ ^ r * hh h ^ r) := fun h => sV.mul_right _
  have tot : ∀ h, ∑' ξ : Blk (i + l) l → k, ∫⁻ x in Set.univ.pi fun _ : Blk (i + l) l => D0 k, ‖f (wb i l * uni (ra ξ + x) * h)‖ₑ ∂muP k _ ≤ ENNReal.ofReal ((∑' ξ, V ξ) * C₁ ^ r * hh h ^ r) := by
    intro h
    refine (ENNReal.tsum_le_tsum fun ξ => tl ξ h).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ξ => mul_nonneg (V0 ξ) (mul_nonneg (pow_nonneg C0 r) (pow_nonneg (h1 h) r))) (st h), tsum_mul_right, mul_assoc]
  have li : ∀ h, ∫⁻ X : Blk (i + l) l → Ad k, ‖f (wb i l * uni X * h)‖ₑ ∂muP k _ ≤ ENNReal.ofReal ((∑' ξ, V ξ) * C₁ ^ r * hh h ^ r) := by
    intro h
    rw [A.dom.lintegral_eq_tsum'' fun X => ‖f (wb i l * uni X * h)‖ₑ, ← GeneralLinearForms.Proofs₂.PoissonUnfolding.eqv.tsum_eq]
    exact tot h
  refine ⟨cφ, inv0 hm hw hu f hQ, (∑' ξ, V ξ) * C₁ ^ r, fun h => ⟨li h, ?_⟩⟩
  have nψ : ∀ X : Blk (i + l) l → Ad k, ‖conj (psi (algebraMap k _ c * su X))‖ₑ = 1 := fun X => by
    rw [← ofReal_norm_eq_enorm, RCLike.norm_conj, hψ.nrm]; simp
  have ig : Integrable (fun X : Blk (i + l) l → Ad k => f (wb i l * uni X * h) * conj (psi (algebraMap k _ c * su X))) (muP k _) := by
    refine ⟨((cg h).mul cs).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [enorm_mul, nψ, mul_one]
    exact (li h).trans_lt ENNReal.ofReal_lt_top
  show avg (fun X : Blk (i + l) l → Ad k => ph f (uni X * h) * conj (psi (algebraMap k _ c * su X))) = ∫ X, f (wb i l * uni X * h) * conj (psi (algebraMap k _ c * su X)) ∂muP k _
  rw [A.dom.integral_eq_tsum'' _ ig, ← GeneralLinearForms.Proofs₂.PoissonUnfolding.eqv.tsum_eq]
  unfold avg ph
  have e : ∀ x : Blk (i + l) l → Ad k, (∑' ξ : Blk (i + l) l → k, f (rat (wb i l * uni ξ) * (uni x * h))) * conj (psi (algebraMap k _ c * su x)) =
      ∑' ξ : Blk (i + l) l → k, f (wb i l * uni (ra ξ + x) * h) * conj (psi (algebraMap k _ c * su (ra ξ + x))) := by
    intro x
    rw [← tsum_mul_right]
    refine tsum_congr fun ξ => ?_
    rw [k1, superdiagonalEntry_add hm, su_ra_eq_algebraMap_sup_uni hm, mul_add, hψ.add, hψ.psi_algebraMap_mul_algebraMap, one_mul]
  simp only [e]
  rw [integral_tsum]
  · rfl
  · exact fun ξ => (((cg h).mul cs).comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · simp only [enorm_mul, nψ, mul_one]
    exact ((tot h).trans_lt ENNReal.ofReal_lt_top).ne

end GeneralLinearForms.Proofs₂.BigCellUnfolding₂
