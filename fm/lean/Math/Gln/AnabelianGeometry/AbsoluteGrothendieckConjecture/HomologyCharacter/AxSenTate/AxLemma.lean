import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.Continuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Contractions

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem adm_norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]

theorem adm_ax_alg (S : Subgroup (padicAbsGaloisGroup p)) (y : PadicAlgCl p) (ε : ℝ)
    (h : ∀ σ ∈ S, ‖σ y - y‖ ≤ ε) :
    ∃ x : PadicAlgCl p, (∀ σ ∈ S, σ x = x) ∧ ‖y - x‖ ≤ (p : ℝ) ^ 2 * ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hyi : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  let E : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    IntermediateField.adjoin ℚ_[p] ((minpoly ℚ_[p] y).rootSet (PadicAlgCl p))
  have hspl : (minpoly ℚ_[p] y).IsSplittingField ℚ_[p] E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ_[p] E := Polynomial.IsSplittingField.finiteDimensional E (minpoly ℚ_[p] y)
  have : Normal ℚ_[p] E := Normal.of_isSplittingField (minpoly ℚ_[p] y)
  have hyE : y ∈ E := IntermediateField.subset_adjoin _ _ (by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hyi, minpoly.aeval _ _⟩)
  let T : Subgroup (E ≃ₐ[ℚ_[p]] E) := S.map (AlgEquiv.restrictNormalHom E)
  let F : IntermediateField ℚ_[p] E := IntermediateField.fixedField T
  have hpF : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    show ‖(((p : F) : E) : PadicAlgCl p)‖ = _
    push_cast
    exact adm_norm_p
  let : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨(p : F)⁻¹, by rw [norm_inv, hpF, inv_inv]; exact hp1⟩ }
  let : NormedAlgebra ℚ_[p] F :=
    { (inferInstance : Algebra ℚ_[p] F) with
      norm_smul_le := fun c z => by
        show ‖c • ((z : E) : PadicAlgCl p)‖ ≤ ‖c‖ * ‖((z : E) : PadicAlgCl p)‖
        exact norm_smul_le _ _ }
  have : CompleteSpace F := FiniteDimensional.complete ℚ_[p] F
  have : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : CharZero F := algebraRat.charZero F
  let : NormedAlgebra F E :=
    { (inferInstance : Algebra F E) with
      norm_smul_le := fun c z => by
        rw [Algebra.smul_def, norm_mul]
        rfl }
  have : Normal F E := Normal.tower_top_of_normal ℚ_[p] F E
  obtain ⟨z, hz⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axLemmaFiniteNormal_normed (F := F) (E := E) hp.out hpF ⟨y, hyE⟩ ε (by
    intro e
    have he : e.restrictScalars ℚ_[p] ∈ F.fixingSubgroup := fun a => e.commutes a
    rw [IntermediateField.fixingSubgroup_fixedField] at he
    obtain ⟨τ, hτ, hτe⟩ := he
    have h1 := AlgEquiv.restrictNormalHom_apply E τ ⟨y, hyE⟩
    rw [hτe] at h1
    show ‖((e ⟨y, hyE⟩ : E) : PadicAlgCl p) - y‖ ≤ ε
    have h2 : ((e ⟨y, hyE⟩ : E) : PadicAlgCl p) = τ y := h1
    rw [h2]
    exact h τ hτ)
  refine ⟨((z : E) : PadicAlgCl p), fun σ hσ => ?_, hz⟩
  have h1 := AlgEquiv.restrictNormalHom_apply E σ (z : E)
  have h2 : AlgEquiv.restrictNormalHom E σ (z : E) = (z : E) := z.2 ⟨_, σ, hσ, rfl⟩
  rw [h2] at h1
  exact h1.symm

theorem adm_ax (S : Subgroup (padicAbsGaloisGroup p)) (c : ℂ_[p]) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ σ ∈ S, ‖σ • c - c‖ ≤ ε) :
    ∃ x : PadicAlgCl p, (∀ σ ∈ S, σ x = x) ∧ ‖c - (x : ℂ_[p])‖ ≤ (p : ℝ) ^ 2 * ε := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨y, hy⟩ : ∃ y : PadicAlgCl p, dist c (y : ℂ_[p]) < ε :=
    UniformSpace.Completion.denseRange_coe.exists_dist_lt c hε
  rw [dist_eq_norm] at hy
  obtain ⟨x, hx, hyx⟩ := adm_ax_alg S y ε (fun σ hσ => by
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq,
      ← PadicComplex.coe_eq, ← padicAbsGalois_smul_coe]
    have e : σ • (y : ℂ_[p]) - y = (σ • c - c) + (c - y) - σ • (c - (y : ℂ_[p])) := by
      rw [show σ • (c - (y : ℂ_[p])) = σ • c - σ • (y : ℂ_[p]) from map_sub (galoisExtendCompletion σ) c y]
      ring
    rw [e]
    exact adm_sub_le (adm_add_le (h σ hσ) hy.le) (by rw [norm_padicAbsGalois_smul]; exact hy.le))
  refine ⟨x, hx, ?_⟩
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, ← PadicComplex.coe_eq,
    ← PadicComplex.coe_eq] at hyx
  have e : c - (x : ℂ_[p]) = (c - y) + ((y : ℂ_[p]) - x) := by ring
  rw [e]
  exact adm_add_le (hy.le.trans (le_mul_of_one_le_left hε.le (one_le_pow₀ hp1.le))) hyx

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
