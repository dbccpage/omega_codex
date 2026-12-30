import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.RankBound.FoxModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.RelationEigenvector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.KernelDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.Cusps.FreeBasis

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem rk_cast {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    (ρ : H0 →* MulAut V) {g n : ℕ} (α β : Fin g → V) (x : Fin n → V) (hn : 0 + 1 = n)
    (h1 : MarkSys p α β x) (h2 : Marked p ρ x) :
    MarkSys p α β (fun i : Fin (0 + 1) => x (Fin.cast hn i)) ∧
      Marked p ρ (fun i : Fin (0 + 1) => x (Fin.cast hn i)) := by
  subst hn
  exact ⟨h1, h2⟩

theorem rk_cst {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {ρ : H0 →* MulAut V}
    {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
    (hg : IsFreeProPBasis p (⊤ : Subgroup V) (g * 2 + m) (bs α β x)) (hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V))
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ H0) (i j : Fin (g * 2)) :
    coeff 0 (fU p hg hK σ (ab m i) (ab m j)) = fa p hg hK σ (ab m j) (ab m i) := by
  rw [fU, Matrix.map_apply, k0_coeff, if_pos (fun c => by simp), foxMatrix_apply' hg hK σ hσ hσ, coeff_zero_foxDeriv]
  simp [fa, ab, abelianizationMatrix_apply' hg hK σ hσ hσ]

theorem rk_lin (g m : ℕ) (i l : Fin (g * 2)) :
    (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (coeff (Finsupp.single (ab m l) 1) (foxRelationVector p g m (ab m i))) =
      if l = symplecticIndexSwap g i then symplecticSign g i else 0 := by
  simp only [foxRelationVector, ab, Fin.addCases_left]
  unfold symplecticSign
  split_ifs <;> simp_all [coeff_X, Finsupp.single_left_inj, Fin.castAdd_inj]

theorem rk_ex {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) (hc : One c) :
    ∃ (h : ℕ) (b : Fin h → (⊤ : Subgroup c.F)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
      (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) (rh : Fin h → padicIntMvPowerSeries p h) (s : Fin h → ℂ_[p])
      (π : Equiv.Perm (Fin h)), foxData p c b a U rh s π := by
  obtain ⟨⟨-, hH0, hF1, -, hAct, -⟩, hM0, hMk0⟩ := c.hyp
  have hn : 0 + 1 = c.n := hc.1.symm
  obtain ⟨hM, hMk⟩ := rk_cast p c.ρ c.α c.β c.x hn hM0 hMk0
  set x : Fin (0 + 1) → c.F := fun i => c.x (Fin.cast hn i) with hx
  have hxi : ∀ i : Fin c.n, c.x i = x (Fin.last 0) := fun i => by
    have := i.2
    exact congrArg c.x (Fin.ext (by simp; omega))
  obtain ⟨e, he, he1, hρx⟩ := hc.2 (Fin.cast hn (Fin.last 0))
  have hg := AbsoluteGrothendieck.SenOperatorTraceBound.SenBoundCusps.isFreeProPBasis_surface_generators p c.α c.β x hM
  have hK : actionPreservesSubgroup p c.ρ B.H0 (⊤ : Subgroup c.F) := fun _ _ _ =>
    iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hV : IsOpen ((⊤ : Subgroup c.F) : Set c.F) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  have hab : ∀ i : Fin (c.g * 2 + 0), ∃ j : Fin (c.g * 2), i = ab 0 j := fun i => ⟨i, rfl⟩
  have hk0 : ∀ (z : Fin (c.g * 2 + 0) → ℂ_[p]) (f : padicIntMvPowerSeries p (c.g * 2 + 0)),
      evalPadicIntSeries p z (k0 p c.g 0 f) = evalPadicIntSeries p z f := fun z f => k0_val p z (fun c' => c'.elim0) f
  have hev := crossedHom_eq_sum_basis_evalPadicIntSeries p hF1 hV hg (padicFoxDerivative hg) (binomialAbelianization hg) (padicFoxDerivative_crossed hg)
    (padicFoxDerivative_gen hg) (binomialAbelianization_gen hg) (padicFoxDerivative_lc hg) (binomialAbelianization_lc hg)
  refine ⟨c.g * 2 + 0, bs c.α c.β x, fa p hg hK, fU p hg hK, foxRelationVector p c.g 0, symplecticSign c.g, symplecticIndexSwap c.g,
    by omega, hg, fmod p hg hK hH0 hAct hMk, fun σ ψ hψ φ hφ j => ?_, fun ψ hψ φ hφ i => ?_, fun ψ i => ?_,
    fun i => ?_, fun z hzn i => ?_, fun σ hσ => foxMatrix_mulVec_relation_eigenvector p hg hK hAct hMk hM e he he1 hρx ⟨σ, hσ⟩,
    fun σ hσ i j => ?_, fun i l => ?_, fun σ μ hμ => ⟨fun l j => ?_, fun k l j => ?_⟩, fun φ ψ => ?_⟩
  · have e1 : φ (restrictedAutomorphism hK σ σ.2 (bs c.α c.β x j)) =
        φ ⟨c.ρ σ (bs c.α c.β x j : c.F), Subgroup.mem_top _⟩ := rfl
    rw [← e1, hev ψ hψ φ hφ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fU, Matrix.map_apply, hk0, foxMatrix_apply hg hK σ σ.2]
  · have hz : ∀ k, ‖(ψ (bs c.α c.β x k) : ℂ_[p]) - 1‖ < 1 := by
      obtain ⟨n, hn⟩ := hψ.2
      exact fun k => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₃ p (n := n) (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])
    simp only [hxi i]
    rw [hev ψ hψ φ hφ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := foxDerivativeCuspZero_last_cusp p hg hM.2.2.1 j
    rw [foxDerivativeCuspZero] at h1
    rw [← hk0, h1, ← seriesEvalRingHom_apply p _ hz, map_neg, seriesEvalRingHom_apply, mul_neg]
  · simp only [hxi i]
    exact AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.char_last_cusp_eq_one p c.α c.β x hM.2.2.1 ψ fun c' => c'.elim0
  · unfold symplecticSign
    split_ifs <;> norm_num
  · obtain ⟨i, rfl⟩ := hab i
    show _ = symplecticSign c.g i * z (ab 0 (symplecticIndexSwap c.g i))
    simp only [foxRelationVector, ab, Fin.addCases_left]
    unfold symplecticSign
    split_ifs
    · rw [← seriesEvalRingHom_apply p z hzn, map_neg, seriesEvalRingHom_apply, evalPadicIntSeries_X]
      ring
    · rw [evalPadicIntSeries_X]
      ring
  · obtain ⟨i, rfl⟩ := hab i
    obtain ⟨j, rfl⟩ := hab j
    exact rk_cst p hg hK σ hσ i j
  · obtain ⟨i, rfl⟩ := hab i
    obtain ⟨l, rfl⟩ := hab l
    exact rk_lin p c.g 0 i l
  · obtain ⟨hμc, hμ0, hμm, hμg⟩ := hμ
    rw [fU, Matrix.map_apply, k0_coeff, if_pos (fun c => by simp), foxMatrix_apply hg hK σ σ.2]
    exact coeff_zero_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg _ l
  · obtain ⟨hμc, hμ0, hμm, hμg⟩ := hμ
    rw [fU, Matrix.map_apply, k0_coeff, if_pos (fun c' => c'.elim0), foxMatrix_apply hg hK σ σ.2]
    exact coeff_single_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg _ k l
  · show _ = ∑ i : Fin (c.g * 2), ψ (bs c.α c.β x (ab 0 i)) *
      (symplecticSign c.g i * φ (bs c.α c.β x (ab 0 (symplecticIndexSwap c.g i))))
    have ha : ∀ i, bs c.α c.β x (ab 0 (finProdFinEquiv (i, 0))) = ta c i := fun i => Subtype.ext (surfaceBasis_alpha _ _ _ i)
    have hb : ∀ i, bs c.α c.β x (ab 0 (finProdFinEquiv (i, 1))) = tb c i := fun i => Subtype.ext (surfaceBasis_beta _ _ _ i)
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, om]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_two, symplecticIndexSwap_apply, symplecticSign, Equiv.symm_apply_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ha, hb, if_true, one_ne_zero, if_false]
    ring
end
end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
