import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitOrbitalRegularity.OrbitPoint
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5y_reg
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.InertOrbitalIntegrability
open ArtinGaloisProofs.a5y_conv (eN val_eN_inl val_eN_inr submatrix_sX_eq_fromBlocks₂ bar_mul bar_up)
open ArtinGaloisProofs.InertUnramifiedVector (σσ σe σδ two_δ_ne cAt cont_cAt)
open ArtinGaloisProofs.WhittakerOfAverage (cAt_two)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r j : ℕ}

theorem TbY_lowerLeft_row_apply (y : Fin r → Q.y.K) (hjr : n ≤ j + r) (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n)
    (X : Fin (j - r) × Fin r → Q.y.K) (yd : TYd n r j → Q.y.K) (yk : TYk n r j → Q.x.K)
    (z : Fin r × Fin (n - j - 1) → Q.x.K) (c : Fin r) (hc : c.val < j + r - n + 1) :
    (TbY Q y h X yd yk z).toBlocks₂₁ ⟨j - r, by omega⟩ c = 2 * Q.δv * Q.e.f (y c) := by
  have e := sum_lowerRight_mul_translated_lowerLeft Q y hjr h hrj X yd yk z ⟨j - r, by omega⟩ c
  rw [sum_Y Q h X yd yk _ _ _ le_rfl (fun b hb => translated_lowerLeft_eq_zero_of_lower_row Q y hjr h hrj h2 X yd yk z _ b rfl
    (by have := Fin.lt_def.1 hb; simp at this; omega) c (Or.inr hc))] at e
  rw [Finset.Icc_self, Finset.sum_singleton, orbitalSectionLowerRightBlock_apply_self, one_mul, E2_applyY Q y hjr, if_neg (by simp only [Fin.val_mk]; omega),
    if_pos ⟨rfl, hc⟩, orbitalSectionLowerLeftBlock_apply, dif_neg (by simp)] at e
  rw [e]; ring

theorem orbit_compact (h : r ≤ n) (hrj : r ≤ j) (h2 : 2 * r < n) (hjn : j < n) (hjr : n ≤ j + r)
    (K : Set (Matrix (Fin n) (Fin n) Q.x.K)) (hK : IsCompact K) :
    ∃ C : Set ((Fin (j - r) × Fin r → Q.y.K) × ((TYd n r j → Q.y.K) × ((TYk n r j → Q.x.K) ×
      (Fin r × Fin (n - j - 1) → Q.x.K)))), IsCompact C ∧ ∃ Cy : Set Q.y.K, IsCompact Cy ∧
      ∀ (y : Fin r → Q.y.K) X yd yk z, Q.act (Q.sX n r (EJy Q n r j y)) (Q.stabiliserQuotientSection n r j X yd yk z) ∈ K →
        (X, (yd, (yk, z))) ∈ C ∧ ∀ c : Fin r, c.val < j + r - n + 1 → y c ∈ Cy := by
  refine ⟨(fun T : Matrix (Fin n) (Fin n) Q.x.K => orbitMapLeftInverse Q h hrj h2 hjn (T.submatrix (eN h) (eN h))) '' K,
    hK.image ((continuous_recoverPoint Q h hrj h2 hjn).comp (continuous_id.matrix_submatrix _ _)),
    ⋃ c : Fin r, (fun T : Matrix (Fin n) (Fin n) Q.x.K =>
      cAt Q (T (eN h (Sum.inr ⟨j - r, by omega⟩)) (eN h (Sum.inl c)))) '' K,
    isCompact_iUnion fun c => hK.image (cont_cAt Q _ (continuous_id.matrix_elem _ _)),
    fun y X yd yk z hT => ⟨⟨_, hT, orbitMapLeftInverse_translated_eq Q y hjr h hrj h2 hjn X yd yk z⟩, fun c hc => ?_⟩⟩
  refine Set.mem_iUnion.2 ⟨c, _, hT, ?_⟩
  have e := TbY_lowerLeft_row_apply Q y hjr h hrj h2 hjn X yd yk z c hc
  show cAt Q ((TbY Q y h X yd yk z).toBlocks₂₁ ⟨j - r, by omega⟩ c) = y c
  rw [e, cAt_two]

end ArtinGaloisProofs.a5y_reg
