import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.TensorProduct

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Filter Matrix
variable {p : ℕ} [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {X : Fr p} {ρ : X.E →* Matrix ι ι ℚ_[p]} {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {φ' : κ → X.Q → ℚ_[p]}
def ntL (φ : ι → X.Q → ℚ_[p]) : (ι → ℂ_[p]) →ₗ[ℂ_[p]] X.F where
  toFun := cb φ
  map_add' a b := by ext; simp [cb, Finset.sum_add_distrib]
  map_smul' a b := by ext; simp [cb, Finset.mul_sum]
omit [DecidableEq ι] in
lemma combination_comp_linearMap (l : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p]) (c : ι → ℂ_[p]) (q : X.Q) : cb φ (l ∘ c) q = l (cb φ c q) := by simp [cb]
lemma combination_rep_mulVec_apply (h : TransformsBy₂ ρ φ) (e : X.E) (c : ι → ℂ_[p]) (q : X.Q) : cb φ (bc (ρ e) *ᵥ c) q = cb φ c (X.κ e⁻¹ q) := by
  simp only [cb, bc_mulVec_apply, (h.2 _).2, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm]
  exact Finset.sum_comm
lemma continuous_combination_of_transformsBy₂ (h : TransformsBy₂ ρ φ) (c : ι → ℂ_[p]) : Continuous (cb φ c) := continuous_finsetSum _ fun i _ => (h.2 i).1.smul continuous_const
lemma transformsBy_matrixRepSum₂ (h : TransformsBy₂ ρ φ) (h' : TransformsBy₂ ρ' φ') : TransformsBy₂ (matrixRepSum ρ ρ') (Sum.elim φ φ') := ⟨continuous_matrixRepSum h.1 h'.1, by
  rintro (i | i)
  · exact ⟨(h.2 i).1, fun e q => by simpa [matrixRepSum] using (h.2 i).2 e q⟩
  · exact ⟨(h'.2 i).1, fun e q => by simpa [matrixRepSum] using (h'.2 i).2 e q⟩⟩
lemma transformsBy_matrixRepTensor₂ (h : TransformsBy₂ ρ φ) (h' : TransformsBy₂ ρ' φ') : TransformsBy₂ (matrixRepTensor ρ ρ') fun t q => φ t.1 q * φ' t.2 q := ⟨continuous_matrixRepTensor h.1 h'.1, fun t => ⟨(h.2 _).1.mul (h'.2 _).1, fun e q => by
  simp only [(h.2 _).2, (h'.2 _).2, Finset.sum_mul_sum, Fintype.sum_prod_type]
  simp [matrixRepTensor, mul_mul_mul_comm]⟩⟩
lemma eventually_rel_action_inv_of_diagonal {R : X.Q → X.Q → Prop} (hR : ∀ q, ∀ᶠ x in nhds (q, q), R x.1 x.2) : ∀ᶠ e in nhds (1 : X.E), ∀ q, R q (X.κ e⁻¹ q) := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e q => R q (X.κ e⁻¹ q)) fun q _ =>
    ((continuous_snd.prodMk (X.con.2.2.comp (continuous_inv.prodMap continuous_id))).tendsto' (1, q) (q, q) (by simp)).eventually (hR q)
  exact this.mono fun e he q => he q trivial
end ProPGrothendieck.SurfaceGroupOuterActions.K
