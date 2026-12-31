import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Scaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Collected

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafRestrictionNorm
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m h : ℕ}

theorem m2_Le_pow {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) (n : ℕ) :
    HasGaussNormLe r (g ^ n) (K ^ n) := by
  induction n with
  | zero => simpa using gaussLe_one₂ r
  | succ n ih => rw [pow_succ, pow_succ]; exact gaussLe_mul hr ih hg

theorem m2_Le_prod {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) {g : ι → PS m CC}
    {K : ι → ℝ} (hg : ∀ i, HasGaussNormLe r (g i) (K i)) : HasGaussNormLe r (∏ i ∈ s, g i) (∏ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussLe_one₂ r
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact gaussLe_mul hr (hg a) ih

theorem m2_subst_le {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {W : Fin h → PS m CC} (hW : HasSubst W) {ρ B : ℝ}
    (hB : 0 ≤ B) (hρ : ∀ l, HasGaussNormLe r (W l) ρ) (F : MvPowerSeries (Fin h) CC)
    (hF : ∀ d : Fin h →₀ ℕ, ‖coeff d F‖ * d.prod (fun _ e => ρ ^ e) ≤ B) : polyradiusGaussNorm r (subst W F) ≤ B := by
  refine polyradiusGaussNorm_le_of_forall_le hB fun I => ?_
  rw [finsupp_prod_pow_eq_prod, coeff_subst hW]
  have hw := prod_pow_multiIndex_nonneg hr I
  refine finsum_induction (fun x : CC => ‖x‖ * ∏ i, r i ^ I i ≤ B) (by simpa using hB) (fun x y hx hy => ?_)
    fun d => ?_
  · refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max x y) hw).trans ?_
    rw [max_mul_of_nonneg _ _ hw]
    exact max_le hx hy
  · have h1 := (m2_Le_prod hr d.support fun l => m2_Le_pow hr (hρ l) (d l)).2 I
    rw [smul_eq_mul, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (hF d)

theorem nu_leaf_restriction_le_polyradiusGaussNorm [CharZero CC] {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    {r : Fin (m + 1) → ℝ} (Q : DiscCoordinates β) (hio : ∀ x, ‖io x‖ = ‖x‖)
    (lin : ∀ i a, β i a = ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * β i (Pi.single l 1)) (hG : Gen β r) (f : padicComplexPowerSeries p h)
    {ρ : ℝ} (hf : IsRestricted (fun _ : Fin h => ρ) f) (hY : ∀ l, Q.nu r (basisExpSubOne β l) ≤ ρ) :
    Q.nu r (onL io β f) ≤ polyradiusGaussNorm (fun _ : Fin h => ρ) f := by
  obtain ⟨Ξ, S⟩ := Set_exists hio lin fun i => (hG i).1
  have hs : HasSubst (basisExpSubOne β) := onL_hs β
  have e : sb Q.l (onL io β f) = subst (fun l => sb Q.l (basisExpSubOne β l)) (map io f) :=
    subst_comp_subst_apply hs (nu_hasSubst Q.l_zero) _
  have hs' : HasSubst fun l => sb Q.l (basisExpSubOne β l) := by
    have := hs.comp (nu_hasSubst Q.l_zero)
    simp only [substAlgHom_apply] at this
    exact this
  rw [DiscCoordinates.nu, e]
  refine m2_subst_le (fun i => (nu_rho_pos Q hG i).le) hs'
    (polyradiusGaussNorm_nonneg _ _)
    (fun l => gaussLe_mono (nu_Le_gauss (nu_restr Q hG ⟨1, HLe_Y S l⟩)) (hY l)) _ fun d => ?_
  rw [coeff_map, hio]
  exact norm_coeff_mul_le_polyradiusGaussNorm hf d

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafRestrictionNorm
