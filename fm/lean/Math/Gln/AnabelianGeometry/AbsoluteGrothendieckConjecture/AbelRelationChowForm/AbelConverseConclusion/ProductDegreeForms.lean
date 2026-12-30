import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.L0 MvPolynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ} {HH : Type} [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
  [IsGalois (GaussCompletion K d) HH] {D : Fin (d + 1) → Derivation ℤ HH HH} {Y : Type} [Fintype Y]
  {u : Y → Fin (d + 1) → HH} {M : Y → HH} {Γ : Type} [Fintype Γ] {x : Γ → Fin (d + 1) → K}
  {CC : Type} [Field CC] [Algebra ℂ_[p] CC]

theorem coeff_prod_linearForms_mem (hK : isDiscretelyValuedNorm K) (hyp : isHyperplaneMomentData K d HH D u M x) (iK : K →+* ℂ_[p]) (j : HH →+* CC)
    (hκ : ∀ c, j (extensionConstHom K d HH c) = algebraMap ℂ_[p] CC (iK c)) (S : IntermediateField ℂ_[p] CC)
    (hθ : ∀ a, j (extensionVar K d HH a) ∈ S) {δ : ℕ} (e : Y ≃ Fin δ) (mm : Fin (d + 1) →₀ ℕ) :
    coeff mm (∏ a, ∑ l, C (j (u (e.symm a) l)) * X l : MvPolynomial (Fin (d + 1)) CC) ∈ S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := hyp
  obtain ⟨r, hr⟩ := (momentsRationality_thm K hK d HH D h1 Y u M h2 h3 h4 h5 h6 h7 h8 Γ x h9 h10).1 mm
  have e1 : (∏ a, ∑ l, C (j (u (e.symm a) l)) * X l : MvPolynomial (Fin (d + 1)) CC) =
      map j (∏ y, ∑ l, X l * C (u y l)) := by
    rw [map_prod, ← e.symm.prod_comp]
    exact Finset.prod_congr rfl fun a _ => by simp only [map_sum, map_mul, map_X, map_C, mul_comm]
  rw [e1, CompatibilityTheory.MvPolynomial.coeff_map, hr]
  exact rationalFunction_image_mem_subfield K d ((j.comp (algebraMap _ HH)).comp (toGaussCompletion K d)) S.toSubfield
    (fun c => (hκ c).symm ▸ S.algebraMap_mem _) hθ r

theorem lr_p11 (hK : isDiscretelyValuedNorm K) (hyp : isHyperplaneMomentData K d HH D u M x) (iK : K →+* ℂ_[p]) (j : HH →+* CC)
    (hκ : ∀ c, j (extensionConstHom K d HH c) = algebraMap ℂ_[p] CC (iK c)) (y : Y) :
    Algebra.trdeg ℂ_[p] (L0.Rat p fun l => j (u y l)) ≤ 1 := by
  let _ : Algebra K HH := (extensionConstHom K d HH).toAlgebra
  exact lr_trdeg_le iK j hκ (u y) (hyp.2.2.1 y) (pointFieldTranscendenceDegreeOne_holds K hK d HH D Y u M Γ x hyp (fun _ => rfl) y)

theorem aeval_relations_map_to_gaussField (hK : isDiscretelyValuedNorm K) (hyp : isHyperplaneMomentData K d HH D u M x) (iK : K →+* ℂ_[p]) (j : HH →+* CC)
    (hκ : ∀ c, j (extensionConstHom K d HH c) = algebraMap ℂ_[p] CC (iK c)) (y : Y) :
    ∃ H G V W : MvPolynomial (Fin (d + 1)) ℂ_[p], ∀ y',
      (∀ P : MvPolynomial (Fin (d + 1)) ℂ_[p], aeval (fun l => j (u y l)) P = 0 ↔ aeval (fun l => j (u y' l)) P = 0) →
      ∃ v : HH, j v = aeval (fun l => j (u y' l)) V / aeval (fun l => j (u y' l)) W ∧ ∀ i,
        j (M y') * j (u y' i) = aeval (fun l => j (u y' l)) H / aeval (fun l => j (u y' l)) G * j (D i v) := by
  obtain ⟨H, G, V, W, h⟩ := weightFormPullback_holds K hK d HH D Y u M Γ x hyp y
  have e : ∀ (y : Y) (P : MvPolynomial (Fin (d + 1)) K),
      aeval (fun l => j (u y l)) (map iK P) = j (eval₂ (extensionConstHom K d HH) (u y) P) := fun y P => by
    rw [aeval_def, eval₂_map, eval₂_comp_left]
    congr 1
    exact RingHom.ext fun c => (hκ c).symm
  refine ⟨map iK H, map iK G, map iK V, map iK W, fun y' hy => ?_⟩
  obtain ⟨-, -, h3⟩ := h y' fun P => by
    have := hy (map iK P)
    rwa [e, e, map_eq_zero j, map_eq_zero j] at this
  exact ⟨_, by rw [map_div₀, e, e], fun i => by rw [← map_mul, h3, map_mul, map_div₀, e, e]⟩

theorem derivation_eq_sum_after_change_of_basis {H0 : Type} [Field H0] (ψ : H0 ≃+* HH) (jH : H0 →+* CC) (D' : Fin (d + 1) → Derivation ℤ H0 H0)
    (h : Fin (d + 1) → Fin (d + 1) → H0) (hD : ∀ i z, D i (ψ z) = ψ (∑ l, h i l * D' l z))
    (θ : Fin (d + 1) → CC) (hθ : ∀ l, θ l ≠ 0) (Dc : Fin (d + 1) → CC → CC) (v : HH)
    (hv : ∀ k, jH (D' k (ψ.symm v)) * θ k = Dc k (jH (ψ.symm v))) (i : Fin (d + 1)) :
    jH (ψ.symm (D i v)) = ∑ l, jH (h i l) * (θ l)⁻¹ * Dc l (jH (ψ.symm v)) := by
  conv_lhs => rw [← ψ.apply_symm_apply v, hD, ψ.symm_apply_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, ← hv, mul_comm _ (θ l), mul_assoc, inv_mul_cancel_left₀ (hθ l)]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
