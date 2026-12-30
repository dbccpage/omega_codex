import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem continuous_ringEquiv_of_norm_eq (σ : CC ≃+* CC) (hσ : ∀ c, ‖σ c‖ = ‖c‖) : Continuous σ :=
  (AddMonoidHomClass.isometry_of_norm σ hσ).continuous

theorem ringEquiv_eq_on_closure_union_singleton (L0 : Subfield CC) (x0 : CC) (τ g : CC ≃+* CC) (hτ : ∀ a ∈ L0, τ a = a)
    (hg : ∀ a ∈ L0, g a = a) (h : τ x0 = g x0) :
    ∀ z ∈ Subfield.closure ((L0 : Set CC) ∪ {x0}), τ z = g z := by
  have hle : Subfield.closure ((L0 : Set CC) ∪ {x0}) ≤
      (τ : CC →+* CC).eqLocusField (g : CC →+* CC) := by
    rw [Subfield.closure_le]
    rintro z (hz | hz)
    · show τ z = g z
      rw [hτ z hz, hg z hz]
    · rw [Set.mem_singleton_iff.1 hz]; exact h
  exact fun z hz => hle hz

theorem agree_cl (L0 : Subfield CC) (x0 : CC) (τ g : CC ≃+* CC) (hτn : ∀ c, ‖τ c‖ = ‖c‖)
    (hgn : ∀ c, ‖g c‖ = ‖c‖) (hτ : ∀ a ∈ L0, τ a = a)
    (hg : ∀ a ∈ L0, g a = a) (h : τ x0 = g x0) :
    ∀ z ∈ (Subfield.closure ((L0 : Set CC) ∪ {x0})).topologicalClosure, τ z = g z := by
  intro z hz
  have hsub : closure (Subfield.closure ((L0 : Set CC) ∪ {x0}) : Set CC) ⊆ {z | τ z = g z} :=
    closure_minimal (fun w hw => ringEquiv_eq_on_closure_union_singleton L0 x0 τ g hτ hg h w hw)
      (isClosed_eq (continuous_ringEquiv_of_norm_eq τ hτn) (continuous_ringEquiv_of_norm_eq g hgn))
  exact hsub hz

theorem dense_isAlgebraic_of_le (L0 K : Subfield CC) (hle : L0 ≤ K)
    (hd : closure {s : CC | isAlgebraicOverSubfield L0 s} = Set.univ) : Dense {s : CC | IsAlgebraic K s} := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← hd]
  apply closure_mono
  intro s hs
  obtain ⟨q, hq0, hqc, hqs⟩ := hs
  exact AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.isAlgebraic_of_isAlgebraicOverSubfield K s ⟨q, hq0, fun n => hle (hqc n), hqs⟩

theorem mem_of_fixed_by_isometric_aut (K : Subfield CC) (hKc : IsClosed (K : Set CC)) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hdense : Dense {s : CC | IsAlgebraic K s}) (c : CC)
    (h : ∀ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) → (∀ a ∈ K, σ a = a) → σ c = c) : c ∈ K := by
  obtain ⟨y, hy, hle⟩ := ax_lemma_of_dense_algebraic K hKc hp hdense c 0
    (fun σ h1 h2 => by rw [h σ h1 h2, sub_self, norm_zero])
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at hle
  rwa [hle]

theorem eval_ringEquiv_root_eq_zero (τ : CC ≃+* CC) (f : Polynomial CC) (hf : ∀ n, τ (f.coeff n) = f.coeff n)
    (β : CC) (hβ : f.eval β = 0) : f.eval (τ β) = 0 := by
  have hmap : f.map (τ : CC →+* CC) = f := by
    ext n; rw [coeff_map]; exact hf n
  rw [← hmap, eval_map]
  exact (eval₂_hom (τ : CC →+* CC) β).trans (by rw [hβ]; exact map_zero _)

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
