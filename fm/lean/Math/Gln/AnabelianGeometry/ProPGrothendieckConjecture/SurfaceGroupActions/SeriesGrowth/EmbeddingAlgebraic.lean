import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open UniformSpace

theorem isUltrametricDist_completion₄ (K : Type) [NormedField K] [IsUltrametricDist K] : IsUltrametricDist (Completion K) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe]
    exact IsUltrametricDist.norm_add_le_max a b

theorem exists_isometric_extension_completion {k D : Type} [NormedField k] [NormedField D] [CompleteSpace D] (f : k →+* D) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    ∃ F : Completion k →+* D, (∀ x, ‖F x‖ = ‖x‖) ∧ ∀ x : k, F x = f x := by
  have hc : Continuous f := (AddMonoidHomClass.isometry_of_norm f hf).continuous
  refine ⟨Completion.extensionHom f hc, fun x => ?_, Completion.extensionHom_coe f hc⟩
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (Completion.continuous_extension.norm) continuous_norm
  | ih a => rw [Completion.extensionHom_coe, hf, Completion.norm_coe]

theorem norm_le_one_of_isAlgebraic {k A E : Type} [Field k] [Field A] [Algebra k A] [Algebra.IsAlgebraic k A] [NormedField E] [IsUltrametricDist E]
    (φ : A →+* E) (h : ∀ x, ‖φ (algebraMap k A x)‖ ≤ 1) (x : A) : ‖φ x‖ ≤ 1 := by
  let v := NormedField.valuation (K := E)
  let ψ : k →+* v.integer := (φ.comp (algebraMap k A)).codRestrict v.integer fun y => by
    have := h y
    exact this
  obtain ⟨p, hp, hx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  have hi : IsIntegral v.integer (φ x) := by
    refine ⟨p.map ψ, hp.map ψ, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap v.integer E).comp ψ = φ.comp (algebraMap k A) := rfl
    rw [this, ← Polynomial.hom_eval₂, hx, map_zero]
  exact (Valuation.integer.integers v).mem_of_integral hi

theorem norm_eq_one_of_isAlgebraic {k A E : Type} [Field k] [Field A] [Algebra k A] [Algebra.IsAlgebraic k A] [NormedField E] [IsUltrametricDist E]
    (φ : A →+* E) (h : ∀ x, ‖φ (algebraMap k A x)‖ ≤ 1) {x : A} (hx : x ≠ 0) : ‖φ x‖ = 1 := by
  refine le_antisymm (norm_le_one_of_isAlgebraic φ h x) ?_
  have h1 := norm_le_one_of_isAlgebraic φ h x⁻¹
  have h2 : 0 < ‖φ x‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hx)
  rw [map_inv₀, norm_inv] at h1
  exact (inv_le_one₀ h2).1 h1

theorem norm_eq_of_isAlgebraic_of_complete {k A E D : Type} [NormedField k] [IsUltrametricDist k] [CompleteSpace k] [Field A] [Algebra k A] [Algebra.IsAlgebraic k A]
    [NormedField E] [IsUltrametricDist E] [NormedField D] [IsUltrametricDist D]
    (φ : A →+* E) (ψ : A →+* D) (h : ∀ x, ‖φ (algebraMap k A x)‖ = ‖x‖) (h' : ∀ x, ‖ψ (algebraMap k A x)‖ = ‖x‖) (x : A) : ‖φ x‖ = ‖ψ x‖ := by
  by_cases ht : ∃ y : k, 1 < ‖y‖
  · letI : NontriviallyNormedField k := ⟨ht⟩
    have a := spectralNorm_unique_field_norm_ext (K := k) (f := (NormedField.toAbsoluteValue E).comp φ.injective) h x
    have b := spectralNorm_unique_field_norm_ext (K := k) (f := (NormedField.toAbsoluteValue D).comp ψ.injective) h' x
    exact a.trans b.symm
  · push Not at ht
    by_cases hx : x = 0
    · simp [hx]
    · rw [norm_eq_one_of_isAlgebraic (k := k) φ (fun y => (h y).trans_le (ht y)) hx, norm_eq_one_of_isAlgebraic (k := k) ψ (fun y => (h' y).trans_le (ht y)) hx]

theorem exists_isometric_ringHom_extension {k k' K K' D : Type} [Field k] [NormedField k'] [IsUltrametricDist k'] [CompleteSpace k'] [NormedField K] [Algebra k K] [Algebra.IsAlgebraic k K]
    [NormedField K'] [IsUltrametricDist K'] [NormedField D] [IsUltrametricDist D] [IsAlgClosed D]
    (i : k →+* k') (j : K →+* K') (G : k' →+* K') (F : k' →+* D) (hj : ∀ x, ‖j x‖ = ‖x‖) (hG : ∀ x, ‖G x‖ = ‖x‖) (hF : ∀ x, ‖F x‖ = ‖x‖)
    (hc : ∀ x, G (i x) = j (algebraMap k K x)) : ∃ g : K →+* D, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ x, g (algebraMap k K x) = F (i x) := by
  letI : Algebra k' K' := G.toAlgebra
  letI : Algebra k' D := F.toAlgebra
  let A := algebraicClosure k' K'
  have hm : ∀ x, j x ∈ A := fun x => by
    rw [mem_algebraicClosure_iff']
    obtain ⟨p, hp, hx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
    refine ⟨p.map i, hp.map i, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap k' K').comp i = j.comp (algebraMap k K) := RingHom.ext hc
    rw [this, ← Polynomial.hom_eval₂, hx, map_zero]
  let j' : K →+* A := j.codRestrict A hm
  let L : A →ₐ[k'] D := IsAlgClosed.lift
  refine ⟨(L : A →+* D).comp j', fun x => ?_, fun x => ?_⟩
  · rw [← hj x]
    exact norm_eq_of_isAlgebraic_of_complete (k := k') (L : A →+* D) (algebraMap A K') (fun y => (congrArg norm (L.commutes y)).trans (hF y)) (fun y => hG y) (j' x)
  · have : j' (algebraMap k K x) = algebraMap k' A (i x) := Subtype.ext (hc x).symm
    rw [RingHom.comp_apply, this]
    exact L.commutes (i x)

theorem isometryExtendsAlgebraic_holds : IsometryExtendsAlgebraic := by
  intro k K D _ _ _ _ _ _ _ _ _ f hf
  letI : NormedField k := NormedField.induced k K (algebraMap k K) (algebraMap k K).injective
  have hn : ∀ x : k, ‖algebraMap k K x‖ = ‖x‖ := fun _ => rfl
  haveI : IsUltrametricDist k := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [← hn, ← hn, ← hn, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  haveI := isUltrametricDist_completion₄ k
  haveI := isUltrametricDist_completion₄ K
  obtain ⟨F, hF, hF'⟩ := exists_isometric_extension_completion f fun x => (hf x).trans (hn x)
  obtain ⟨G, hG, hG'⟩ := exists_isometric_extension_completion ((Completion.coeRingHom : K →+* Completion K).comp (algebraMap k K)) fun x => (Completion.norm_coe _).trans (hn x)
  obtain ⟨g, hg, hg'⟩ := exists_isometric_ringHom_extension (Completion.coeRingHom : k →+* Completion k) (Completion.coeRingHom : K →+* Completion K) G F (fun x => Completion.norm_coe x) hG hF hG'
  exact ⟨g, hg, fun x => (hg' x).trans (hF' x)⟩
end ProPGrothendieck.SeriesGrowthTranscendence
