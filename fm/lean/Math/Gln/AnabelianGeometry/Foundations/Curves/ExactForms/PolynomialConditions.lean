import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.FormsSubspace
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LinearDependenceMinors
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.HomogeneousDeterminant
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.BihomogeneousExpansion

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O MvPolynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem cartierKernelPolynomialCondition_holds (p : ℕ) : CartierKernelPolynomialCondition k F p := by
  classical
  intro hk hp hpr Cr hC G hfd e f r r' a b
  haveI := Fact.mk hpr
  haveI : PerfectRing k p := PerfectField.toPerfectRing p
  have hsemi : ∀ (y : k) z, Cr (algebraMap k F y • z) = (frobeniusEquiv k p).symm y • Cr z :=
    j0PolD_semi hC
  obtain ⟨P, hP⟩ : ∃ P, P = j0PolD_P a b e f := ⟨_, rfl⟩
  let n := Module.finrank k (BoundedPoleForms k F (-G))
  let w : Module.Basis (Fin n) k (BoundedPoleForms k F (-G)) := Module.finBasis k _
  let u : P.support × Fin n → KaehlerDifferential k F :=
    fun x => Cr (P.coeff x.1 • (w x.2 : KaehlerDifferential k F))
  haveI : FiniteDimensional k (Submodule.span k (Set.range u)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range u)
  let N := Module.finrank k (Submodule.span k (Set.range u))
  let bU : Module.Basis (Fin N) k (Submodule.span k (Set.range u)) := Module.finBasis k _
  let u' : P.support → Fin n → Submodule.span k (Set.range u) :=
    fun α j => ⟨u (α, j), Submodule.subset_span ⟨(α, j), rfl⟩⟩
  let q : (Fin r ⊕ Fin r' → k) → (Fin r ⊕ Fin r' →₀ ℕ) → k := fun x α => ∏ i, x i ^ α i
  let v : (Fin r ⊕ Fin r' → k) → Fin n → Submodule.span k (Set.range u) :=
    fun x j => ∑ α : P.support, (frobeniusEquiv k p).symm (q x α) • u' α j
  let H : Set.powersetCard (Fin N) n → MvPolynomial (Fin r ⊕ Fin r') k := fun t =>
    (Matrix.of fun i j => ∑ α : P.support, monomial (α : Fin r ⊕ Fin r' →₀ ℕ)
      (bU.coord (Set.powersetCard.ofFinEmbEquiv.symm t j) (u' α i) ^ p)).det
  refine ⟨Finset.univ.image H, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨t, rfl⟩
    refine ⟨n * e, n * f, ?_, ?_⟩
    · have := j0PolC_det_hom (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0))
        (Matrix.of fun i j => ∑ α : P.support, monomial (α : Fin r ⊕ Fin r' →₀ ℕ)
          (bU.coord (Set.powersetCard.ofFinEmbEquiv.symm t j) (u' α i) ^ p)) e
        (fun i j => IsWeightedHomogeneous.sum _ _ _ (fun α _ => isWeightedHomogeneous_monomial _ _ _
          ((hP ▸ j0PolD_hom1 a b e f) (mem_support_iff.mp α.2))))
      rw [Fintype.card_fin] at this; exact this
    · have := j0PolC_det_hom (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1))
        (Matrix.of fun i j => ∑ α : P.support, monomial (α : Fin r ⊕ Fin r' →₀ ℕ)
          (bU.coord (Set.powersetCard.ofFinEmbEquiv.symm t j) (u' α i) ^ p)) f
        (fun i j => IsWeightedHomogeneous.sum _ _ _ (fun α _ => isWeightedHomogeneous_monomial _ _ _
          ((hP ▸ j0PolD_hom2 a b e f) (mem_support_iff.mp α.2))))
      rw [Fintype.card_fin] at this; exact this
  · intro s s'
    have hkey : ∀ c : Fin n → k, Cr ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) •
        ((∑ j, c j • w j : BoundedPoleForms k F (-G)) : KaehlerDifferential k F)) =
        ((∑ j, (frobeniusEquiv k p).symm (c j) • v (Sum.elim s s') j :
          Submodule.span k (Set.range u)) : KaehlerDifferential k F) := by
      intro c
      rw [j0PolD_expand a b e f s s', ← hP, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [j0PolD_key P.support Cr (frobeniusEquiv k p).symm (map_mul _) hsemi _ _ c _]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Submodule.coe_smul, Submodule.coe_sum]
      congr 1
      rw [← Finset.sum_coe_sort P.support]
      rfl
    have hL : (∃ η : KaehlerDifferential k F, η ≠ 0 ∧ FormIn (-G) η ∧
        Cr ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) • η) = 0) ↔
        ¬ LinearIndependent k (v (Sum.elim s s')) := by
      rw [Fintype.not_linearIndependent_iff]
      constructor
      · rintro ⟨η, hne, hF, h0⟩
        have hW : η ∈ BoundedPoleForms k F (-G) := (j0PolA_mem_iff _ η).2 hF
        refine ⟨fun j => (frobeniusEquiv k p).symm (w.repr ⟨η, hW⟩ j), ?_, ?_⟩
        · have h1 := hkey (w.repr ⟨η, hW⟩)
          rw [w.sum_repr] at h1
          have h2 : ((∑ j, (frobeniusEquiv k p).symm (w.repr ⟨η, hW⟩ j) • v (Sum.elim s s') j :
              Submodule.span k (Set.range u)) : KaehlerDifferential k F) = 0 := by
            rw [← h1]; exact h0
          exact (Submodule.coe_eq_zero).mp h2
        · by_contra hall
          push Not at hall
          apply hne
          have h3 : w.repr ⟨η, hW⟩ = 0 := by
            ext j
            exact (map_eq_zero_iff _ (frobeniusEquiv k p).symm.injective).mp (hall j)
          have h4 : (⟨η, hW⟩ : BoundedPoleForms k F (-G)) = 0 := w.repr.map_eq_zero_iff.mp h3
          exact congrArg Subtype.val h4
      · rintro ⟨g, hg, j0, hj0⟩
        refine ⟨((∑ j, (frobeniusEquiv k p) (g j) • w j : BoundedPoleForms k F (-G)) :
          KaehlerDifferential k F), ?_, ?_, ?_⟩
        · intro h
          have h' : (∑ j, (frobeniusEquiv k p) (g j) • w j : BoundedPoleForms k F (-G)) = 0 :=
            (Submodule.coe_eq_zero).mp h
          have h5 := (Fintype.linearIndependent_iff.mp w.linearIndependent) _ h' j0
          exact hj0 ((map_eq_zero_iff _ (frobeniusEquiv k p).injective).mp h5)
        · exact (j0PolA_mem_iff _ _).1 (Submodule.coe_mem _)
        · rw [hkey]
          simp only [RingEquiv.symm_apply_apply]
          rw [hg]
          rfl
    have hE : ∀ t, eval (Sum.elim s s') (H t) = (Matrix.of fun i j =>
        bU.coord (Set.powersetCard.ofFinEmbEquiv.symm t j) (v (Sum.elim s s') i)).det ^ p := by
      intro t
      rw [← frobenius_def, RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
        eval_monomial, frobenius_def, v]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [map_smul, smul_eq_mul, mul_pow, frobeniusEquiv_symm_pow_p,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm]
    rw [hL, not_linearIndependent_iff_minors_eq_zero bU (v (Sum.elim s s'))]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine forall_congr' (fun t => ?_)
    rw [hE t, pow_eq_zero_iff hpr.ne_zero]

end G
end PadicSections

end
