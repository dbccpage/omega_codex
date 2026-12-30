import Gln.AutomorphicForms.GeneralLinear.ComplexPlaces.InfinitesimalCharacters

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConjugateSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ComplexPlaces

variable {n : ℕ} {H : Type} [Group H]

def cm (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := X.map conj

theorem cm_eq (X : Matrix (Fin n) (Fin n) ℂ) : cm X = (Xᴴ)ᵀ := by
  ext a b; simp [cm, conjTranspose_apply]

theorem cm_exp (X : Matrix (Fin n) (Fin n) ℂ) : cm (NormedSpace.exp X) = NormedSpace.exp (cm X) := by
  rw [cm_eq, cm_eq, Matrix.exp_transpose, Matrix.exp_conjTranspose]

theorem cm_smul (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : cm ((t : ℂ) • X) = (t : ℂ) • cm X := by
  ext a b; simp [cm]

theorem conjGL_val₂ (x : GL (Fin n) ℂ) : (cjG n x).val = cm x.val := rfl

theorem conjGL_conjGL₇ (x : GL (Fin n) ℂ) : cjG n (cjG n x) = x := by
  apply Units.ext; rw [conjGL_val₂, conjGL_val₂]; ext a b; simp [cm]

theorem conjGL_exp_smul (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    cjG n (Matrix.isUnit_exp ((t : ℂ) • X)).unit = (Matrix.isUnit_exp ((t : ℂ) • cm X)).unit := by
  apply Units.ext
  rw [conjGL_val₂]
  show cm (NormedSpace.exp _) = NormedSpace.exp _
  rw [cm_exp, cm_smul]

theorem lie_comp_conjGL (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (φ : H → ℂ) (g : H) :
    lie (j.comp (cjG n)) X φ g = lie j (cm X) φ g := by
  unfold lie
  simp only [MonoidHom.comp_apply, RCLike.ofReal_eq_complex_ofReal, conjGL_exp_smul]

theorem lie_conj (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (φ : H → ℂ) (g : H) :
    lie j X (fun x => conj (φ x)) g = conj (lie j X φ g) := by
  unfold lie
  exact deriv.star (f := fun t : ℝ => φ (g * j (Matrix.isUnit_exp (((t : ℝ) : ℂ) • X)).unit)) (x := 0)

theorem lie_neg (j : GL (Fin n) ℂ →* H) (X : Matrix (Fin n) (Fin n) ℂ) (φ : H → ℂ) (g : H) :
    lie j (-X) φ g = - lie j X φ g := by
  unfold lie
  have := deriv_comp_neg (fun t : ℝ => φ (g * j (Matrix.isUnit_exp (((t : ℝ) : ℂ) • X)).unit)) 0
  rw [neg_zero] at this
  rw [← this]
  congr 1; funext t
  have e : ((t : ℝ) : ℂ) • (-X) = (((-t : ℝ)) : ℂ) • X := by push_cast; simp
  simp only [RCLike.ofReal_eq_complex_ofReal, e]

theorem elemDeriv_comp_conjGL (j : GL (Fin n) ℂ →* H) (a b : Fin n) (φ : H → ℂ) (g : H) :
    elementaryLieDerivative (j.comp (cjG n)) a b φ g = conj (elementaryLieDerivative j a b (fun x => conj (φ x)) g) := by
  unfold elementaryLieDerivative
  have e1 : cm (single a b (1 : ℂ)) = single a b 1 := by ext c d; simp [cm, single_apply]
  have e2 : cm (single a b (RCLike.I : ℂ)) = - single a b (RCLike.I : ℂ) := by
    ext c d; simp [cm, single_apply]; split_ifs <;> simp
  rw [lie_comp_conjGL, lie_comp_conjGL, e1, e2, lie_neg, lie_conj, lie_conj]
  have h2 : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp [h2]

end GeneralLinearForms.Proofs₂.ConjugateSmoothness
