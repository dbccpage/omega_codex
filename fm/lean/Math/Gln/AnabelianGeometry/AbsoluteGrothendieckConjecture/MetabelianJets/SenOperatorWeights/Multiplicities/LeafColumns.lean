import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.LeafInequality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.CosetRepresentatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.JacobianMatrix

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {X : Ctx p}

def sh_F {h : ℕ} (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin h → ℤ_[p]) → CC) : padicIntMvPowerSeries p h →+* LeafSeriesFractionField 0 CC :=
  (ik : PS 0 CC →+* LeafSeriesFractionField 0 CC).comp ((leafRestrictionRingHom io β).comp (zA p))

theorem sh_F_apply {h : ℕ} (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin h → ℤ_[p]) → CC) (g : padicIntMvPowerSeries p h) :
    sh_F io β g = ik (onL io β (zA p g)) := by
  rw [← leafRestrictionRingHom_apply]; rfl

def sh_D (M : Mod X) (io : ℂ_[p] →+* CC) (β : Fin 1 → (Fin M.h → ℤ_[p]) → CC) (y : X.Ph) : Fin M.R → LeafSeriesFractionField 0 CC :=
  fun r => sh_F io β (M.D y r)

variable (M : Mod X) {io : ℂ_[p] →+* CC} {β : Fin 1 → (Fin M.h → ℤ_[p]) → CC} {w : Fin 1 → ℤ}

theorem sh_F_th (hT : M.Tan io β w) (a : Fin M.h → ℤ_[p]) : sh_F io β (th p a) = sh_e β a := by
  rw [sh_F_apply, tan_th M.toDat hT]; rfl

theorem leaf_differential_eq_exp_sub_one (hT : M.Tan io β w) (r : Fin M.R) :
    (M.lf io β w).dK r = sh_e β (M.ab (X.pr (M.b r))) - 1 := by
  rw [LeafModule₂.dK, leafModule_d_eq_exp_sub_one M.toDat hT, map_sub, map_one, M.δ_eq]; rfl

theorem sh_D_b (i : Fin M.R) : sh_D M io β (M.b i) = Pi.single i 1 := by
  funext r
  rw [sh_D, M.foxDerivationMatrix.2.1 i]
  rcases eq_or_ne r i with rfl | hr
  · simp [Fin.castAdd]
  · rw [Pi.single_eq_of_ne (show r ≠ Fin.castAdd 0 i from hr), map_zero, Pi.single_eq_of_ne hr]

theorem sh_D_d (hRel : Rel_Cut p) (hT : M.Tan io β w) {y : X.Ph} (hy : y ∈ M.V.comap X.pr) :
    sh_D M io β y ⬝ᵥ (M.lf io β w).dK = sh_e β (M.ab (X.pr y)) - 1 := by
  have e := ((hRel X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full M.free M.foxDerivationMatrix
    M.cos).2.2.2.1 y hy
  have e' := congrArg (sh_F io β) e
  simp only [L0.dZ, map_sum, map_mul, map_sub, map_one, sh_F_th M hT] at e'
  simpa only [dotProduct, leaf_differential_eq_exp_sub_one M hT, sh_D] using e'

theorem sh_D_rel (hRel : Rel_Cut p) {ψ : Fin M.R → LeafSeriesFractionField 0 CC} (hψ : ψ ∈ (M.lf io β w).W1) {y : X.Ph}
    (hy : X.pr y = 1) : ψ ⬝ᵥ sh_D M io β y = 0 := by
  have e := ((hRel X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full M.free M.foxDerivationMatrix
    M.cos).2.2.2.2.1 y hy
  change ψ ⬝ᵥ (fun r => sh_F io β (M.D y r)) = 0
  generalize M.D y = m at e
  induction e using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simp only [← M.ρ_eq k, sh_F_apply]
    exact (mem_W1 _ _).1 hψ k
  | zero => simp [dotProduct]
  | add x y _ _ hx hy =>
    simp only [dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  | smul a x _ hx =>
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm _ (sh_F io β a),
      ← Finset.mul_sum] at hx ⊢
    rw [hx, mul_zero]

theorem sh_ab_conj {g y : X.Ph} (hg : g ∈ M.V.comap X.pr) (hy : y ∈ M.V.comap X.pr) :
    M.ab (X.pr (g * y * g⁻¹)) = M.ab (X.pr y) := by
  have e := sh_ab_div (isHom_module_ab_comp_pr M) (Subgroup.mul_mem _ hg hy) hg
  rw [ab_map_mul_of_isHom (isHom_module_ab_comp_pr M) hg hy] at e
  rw [e]; ring

theorem sh_D_conj (hT : M.Tan io β w) {g y : X.Ph} (hg : g ∈ M.V.comap X.pr) (hy : y ∈ M.V.comap X.pr) :
    sh_D M io β (g * y * g⁻¹) = sh_e β (M.ab (X.pr g)) • sh_D M io β y -
      (sh_e β (M.ab (X.pr y)) - 1) • sh_D M io β g := by
  have e1 := M.foxDerivationMatrix.1 _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg hy) (Subgroup.inv_mem _ hg)) _ hg
  have e2 := M.foxDerivationMatrix.1 _ hg _ hy
  simp only [inv_mul_cancel_right, sh_ab_conj M hg hy] at e1
  funext r
  have e := congrArg (sh_F io β) (congrFun (e1.symm.trans e2) r)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, sh_F_th M hT] at e
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sh_D]
  linear_combination e

theorem sh_F_le [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] (hT : M.Tan io β w) {r : Fin 1 → ℝ}
    (hr : ∀ i, 0 < r i) (g : padicIntMvPowerSeries p M.h) : NLe β r (sh_F io β g) 1 := by
  rw [sh_F_apply]
  exact NLe_of_HLe (hle_leafRestriction_zA_one hT.1 (fun i => (hT.2.2 i).2.1) hr g)

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
