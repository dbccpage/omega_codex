import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.RationalUnipotentSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.IntegrandBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of avg_smul)
open GeneralLinearForms.Proofs₂.UnfoldingShear (cont_uni su continuous_superdiagonalEntry)
open GeneralLinearForms.Proofs₂.FourierCoefficientIntegrals (unipotent_mul_adelic)
open GeneralLinearForms.Proofs₂.BigCellUnfolding₂ (ph uni_zero)
open GeneralLinearForms.GodementJacquet.FirstBlockPairingDecay (continuous_blockDiag)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

variable {k : Type} [Field k] [NumberField k] {i l m : ℕ}

theorem blockDiag_mul_mul {R : Type} [CommRing R] (a a' : GL (Fin i) R) (d d' : GL (Fin l) R) : bl (a * a') (d * d') = bl a d * bl a' d' := by
  apply Units.ext; simp [bl, fromBlocks_multiply]
theorem rational_blockDiag (α : GL (Fin i) k) (δ : GL (Fin l) k) : (rat (bl α δ) : G k (i + l)) = bl (rat α) (rat δ) := by
  apply Units.ext; ext a b
  show algebraMap k (Ad k) ((bl α δ).val a b) = (bl (rat α) (rat δ)).val a b
  simp only [bl, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;> simp [rat]

variable [AdeleTopologyProperties k]

theorem coU (hm : St_mat) (c : k) (H H' : G k m → ℂ) (e : ∀ a, Uni a → H a = H' a) : co c 0 H 1 = co c 0 H' 1 := by
  have key : ∀ j a, Uni a → coF c H j a = coF c H' j a := by
    intro j
    induction j with
    | zero => exact e
    | succ j ih =>
      intro a hu
      show step c _ (coF c H j) a = step c _ (coF c H' j) a
      unfold step
      congr 1; funext x
      rw [ih _ (unipotent_mul_adelic hm ((hm _ m).col _ x x).1.1 hu)]
  exact key _ 1 (((hm _ m).z0 1).1.2 ((hm _ m).qs 0).1)
theorem co_mulC (c : k) (H : G k m → ℂ) (C : ℂ) : co c 0 (fun a => H a * C) 1 = co c 0 H 1 * C := by
  have key : ∀ j, coF c (fun a => H a * C) j = fun a => coF c H j a * C := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      funext a
      show step c _ (coF c (fun a => H a * C) j) a = step c _ (coF c H j) a * C
      rw [ih]
      unfold step
      rw [mul_comm _ C, ← avg_smul]
      congr 1; funext x; ring
  exact congrFun (key _) 1

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_uni → MirabolicExpansion.St_co1 → GodementJacquet.St_ht → WeylConjugateBlockSwap → UnipotentColumnIdentities → EisensteinSums.St_ord → BigCellUnfolding → LeviUnipotentConjKeepsMeasure → WhittakerCoefficientFubini → EisensteinSums.BigCellUnfolding₃ := by
  intro _ _ _ hp _ ha hm hom hun _ ht hw _ hord hA hshr hI k _ _ _ i l c f V r g cf fU hQ sV bV
  have hψ := ps_of hp k
  have H := ht k (i + l)
  have A := ha k (Blk (i + l) l)
  haveI := A.haar
  obtain ⟨cφ, iφ, C, hC⟩ := hA k i l c f V r cf fU hQ sV bV
  have h1 : ∀ x : G k (i + l), 0 ≤ hh x := fun x => zero_le_one.trans (H.one x).1
  have nψ : ∀ X : Blk (i + l) l → Ad k, ‖conj (psi (algebraMap k _ c * su X))‖ₑ = 1 := fun X => by
    rw [← ofReal_norm_eq_enorm, RCLike.norm_conj, hψ.nrm]; simp
  have cs : Continuous fun X : Blk (i + l) l → Ad k => conj (psi (algebraMap k _ c * su X)) := continuous_conj.comp (hψ.cont.comp (continuous_const.mul continuous_superdiagonalEntry))
  obtain ⟨K, hK⟩ : ∃ K : G k i → G k l → (Blk (i + l) l → Ad k) → ℂ, ∀ a d X, K a d X = f (bl a d * (wb i l * uni X * g)) * conj (psi (algebraMap k _ c * su X)) := ⟨_, fun _ _ _ => rfl⟩
  have cK : Continuous fun q : G k i × (G k l × (Blk (i + l) l → Ad k)) => K q.1 q.2.1 q.2.2 := by
    simp only [hK]
    refine (cf.comp ((continuous_blockDiag.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((continuous_const.mul (cont_uni.comp (continuous_snd.comp continuous_snd))).mul continuous_const))).mul (cs.comp (continuous_snd.comp continuous_snd))
  have S1 : ∀ a d, Uni a → Uni d → (∫ X : Blk (i + l) l → Ad k, f (wb i l * uni X * ((wb i l)⁻¹ * bl a d * wb i l * g)) * conj (psi (algebraMap k _ c * su X)) ∂muP k _ = ∫ X, K a d X ∂muP k _) ∧
      ∫⁻ X, ‖K a d X‖ₑ ∂muP k _ = ∫⁻ X : Blk (i + l) l → Ad k, ‖f (wb i l * uni X * ((wb i l)⁻¹ * bl a d * wb i l * g))‖ₑ ∂muP k _ := by
    intro a d ua ud
    obtain ⟨T, mT, eT⟩ := hshr k i l a d ua ud
    have e : ∀ X, f (wb i l * uni X * ((wb i l)⁻¹ * bl a d * wb i l * g)) * conj (psi (algebraMap k _ c * su X)) = K a d (T X) := by
      intro X
      have e1 : wb i l * uni X * ((wb i l)⁻¹ * bl a d * wb i l * g) = bl a d * (wb i l * uni (T X) * g) := by
        have := (eT X).1
        rw [← (hw (Ad k) i l).1 a d] at this
        calc wb i l * uni X * ((wb i l)⁻¹ * bl a d * wb i l * g) = wb i l * (uni X * ((wb i l)⁻¹ * bl a d * wb i l)) * g := by group
          _ = bl a d * (wb i l * uni (T X) * g) := by rw [this]; group
      rw [hK, e1]; unfold su; rw [(eT X).2]
    have cKa : Continuous fun X => K a d X := cK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    constructor
    · simp only [e]
      rw [← integral_map mT.aemeasurable (by rw [mT.map_eq]; exact cKa.aestronglyMeasurable), mT.map_eq]
    · rw [← mT.lintegral_comp cKa.measurable.enorm]
      refine lintegral_congr fun X => ?_
      rw [← e, enorm_mul, nψ, mul_one]
  obtain ⟨_, Bi, _, _, _, _, _, _, _, _, ⟨Ci, hCi⟩, hBi, _⟩ := hun k i 0
  obtain ⟨_, Bl, _, _, _, _, _, _, _, _, ⟨Cl, hCl⟩, hBl, _⟩ := hun k l 0
  obtain ⟨Mi, hMi⟩ := (((hom k i).cpt Ci).image (ht k i).cont).bddAbove
  obtain ⟨Ml, hMl⟩ := (((hom k l).cpt Cl).image (ht k l).cont).bddAbove
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = hh (wb i l : G k (i + l)) * (Mi * Ml) * hh (wb i l : G k (i + l)) * hh g := ⟨_, rfl⟩
  have bd : ∀ a d, Uni a → Uni d → ∫⁻ X, ‖K a d X‖ₑ ∂muP k _ ≤ ENNReal.ofReal (max C 0 * D ^ r) := by
    intro a d ua ud
    obtain ⟨γ, hγ, _⟩ := hBi a (((hm _ i).z0 a).2.1.1 ua)
    obtain ⟨δ, hδ, _⟩ := hBl d (((hm _ l).z0 d).2.1.1 ud)
    have uγ : Uni (rat γ.1 : G k i) := (((hm k i).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ.1).2.2.2 0 γ.2 |>.1
    have uδ : Uni (rat δ.1 : G k l) := (((hm k l).map (Ad k) (algebraMap k (Ad k))).2.2.2 δ.1).2.2.2 0 δ.2 |>.1
    have e : ∀ X, K a d X = K (rat γ.1 * a) (rat δ.1 * d) X := by
      intro X
      have e0 : bl (rat γ.1 * a) (rat δ.1 * d) * (wb i l * uni X * g) = rat (bl γ.1 δ.1) * (bl a d * (wb i l * uni X * g)) := by rw [blockDiag_mul_mul, ← rational_blockDiag, mul_assoc]
      rw [hK, hK, e0, hQ _ (Subgroup.subset_closure ⟨0, γ.1, δ.1, by rw [uni_zero, one_mul]⟩)]
    simp only [e]
    rw [(S1 _ _ (unipotent_mul_adelic hm uγ ua) (unipotent_mul_adelic hm uδ ud)).2]
    refine (hC _).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have b1 : hh (rat γ.1 * a) ≤ Mi := hMi ⟨_, hCi hγ, rfl⟩
    have b2 : hh (rat δ.1 * d) ≤ Ml := hMl ⟨_, hCl hδ, rfl⟩
    have b0 : hh ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d) * wb i l * g) ≤ D := by
      have q1 := (H.one ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d) * wb i l)).2.2.2 g
      have q2 := (H.one ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d))).2.2.2 (wb i l)
      have q3 := (H.one ((wb i l : G k (i + l))⁻¹)).2.2.2 (bl (rat γ.1 * a) (rat δ.1 * d))
      have q4 := (ht k i).bl l (rat γ.1 * a) (rat δ.1 * d)
      have q5 : hh ((wb i l : G k (i + l))⁻¹) = hh (wb i l : G k (i + l)) := (H.one _).2.1
      have p1 : 0 ≤ hh (rat γ.1 * a) := zero_le_one.trans ((ht k i).one _).1
      have p2 : 0 ≤ hh (rat δ.1 * d) := zero_le_one.trans ((ht k l).one _).1
      have q6 : hh (bl (rat γ.1 * a) (rat δ.1 * d)) ≤ Mi * Ml := q4.trans (mul_le_mul b1 b2 p2 (p1.trans b1))
      rw [q5] at q3
      rw [hD]
      calc _ ≤ hh ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d) * wb i l) * hh g := q1
        _ ≤ (hh ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d)) * hh (wb i l : G k (i + l))) * hh g := mul_le_mul_of_nonneg_right q2 (h1 g)
        _ ≤ ((hh (wb i l : G k (i + l)) * (Mi * Ml)) * hh (wb i l : G k (i + l))) * hh g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (q3.trans (mul_le_mul_of_nonneg_left q6 (h1 _))) (h1 _)) (h1 g)
    calc C * hh ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d) * wb i l * g) ^ r ≤ max C 0 * hh ((wb i l)⁻¹ * bl (rat γ.1 * a) (rat δ.1 * d) * wb i l * g) ^ r :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (h1 _) r)
      _ ≤ max C 0 * D ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h1 _) b0 r) (le_max_right _ _)
  have hB : ENNReal.ofReal (max C 0 * D ^ r) < ⊤ := ENNReal.ofReal_lt_top
  have I1 := (hI k i c (G k l × (Blk (i + l) l → Ad k)) 0 (fun a q => K a q.1 q.2) 0 cK (by simp) (by simp)).2.1
  have I2 := fun d (ud : Uni d) => hI k i c (Blk (i + l) l → Ad k) (muP k _) (fun a X => K a d X) _ (cK.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))) hB (fun a ua => bd a d ua ud)
  have I3 := hI k l c (Blk (i + l) l → Ad k) (muP k _) (fun d X => co c 0 (fun a => K a d X) 1) _ I1 hB (fun d ud => (I2 d ud).2.2)
  have eK : ∀ X, co c 0 (fun d => co c 0 (fun a => K a d X) 1) 1 = cd c (ca c f) (wb i l * uni X * g) * conj (psi (algebraMap k _ c * su X)) := by
    intro X
    have : ∀ d : G k l, co c 0 (fun a => K a d X) 1 = ca c f (bl 1 d * (wb i l * uni X * g)) * conj (psi (algebraMap k _ c * su X)) := by
      intro d
      simp only [hK]
      rw [co_mulC]; unfold ca
      congr 2; funext a
      have e0 : bl a 1 * (bl 1 d * (wb i l * uni X * g)) = bl a d * (wb i l * uni X * g) := by rw [← mul_assoc, ← blockDiag_mul_mul, mul_one, one_mul]
      rw [e0]
    simp only [this]
    rw [co_mulC]; rfl
  simp only [eK] at I3
  refine ⟨?_, ?_⟩
  · have e : (fun X : Blk (i + l) l → Ad k => cd c (ca c f) (wb i l * uni X * g)) = fun X => cd c (ca c f) (wb i l * uni X * g) * conj (psi (algebraMap k _ c * su X)) * psi (algebraMap k _ c * su X) := by
      funext X
      have := hψ.conj (algebraMap k _ c * su X)
      linear_combination (-(cd c (ca c f) (wb i l * uni X * g))) * this
    refine ⟨?_, ?_⟩
    · rw [e]; exact (I3.2.1.mul (hψ.cont.comp (continuous_const.mul continuous_superdiagonalEntry))).aestronglyMeasurable
    · unfold HasFiniteIntegral
      refine lt_of_le_of_lt (le_of_eq ?_) (I3.2.2.trans_lt hB)
      refine lintegral_congr fun X => ?_
      rw [enorm_mul, nψ, mul_one]
  · refine Eq.trans ?_ I3.1
    show co c 0 (ph f) g = _
    rw [hord k i l c (ph f) g cφ iφ]
    refine coU hm c _ _ fun d ud => ?_
    rw [← (I2 d ud).1]
    refine coU hm c _ _ fun a ua => ?_
    rw [← (S1 a d ua ud).1]
    refine Eq.trans ?_ (hC ((wb i l)⁻¹ * bl a d * wb i l * g)).2
    unfold PiU
    simp only [mul_assoc]; rfl

end GeneralLinearForms.Proofs₂.BlockUnfolding
