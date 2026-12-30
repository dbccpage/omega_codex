import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slices.Versality
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ChartExistence
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Slices

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g : ℕ} {G : Type} [Group G] [Fintype G]

omit [IsAlgClosed k] in
theorem Slices.derivation_eq_zero {K : Type} [Field K] [Algebra k K] {s : Set K}
    (hs : Algebra.IsAlgebraic (IntermediateField.adjoin k s) K) (D : Derivation ℤ K K)
    (hk : ∀ c, D (algebraMap k K c) = 0) (h : ∀ a ∈ s, D a = 0) (a : K) : D a = 0 := by
  have h₀ (a) (ha : a ∈ IntermediateField.adjoin k s) : D a = 0 := by
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap c => exact hk c
    | add a b _ _ ha hb | mul a b _ _ ha hb => simp [ha, hb]
    | inv a _ ha => simp [Derivation.leibniz_inv, ha]
  exact Rigidity.derivation_eq_zero_of_isAlgebraic (.mk' ⟨⟨D, D.map_add⟩, fun c f => by
    simp [Algebra.smul_def, h₀ _ c.2]⟩ D.leibniz) (hs.1 a)

omit [IsAlgClosed k] in
theorem Slice.isGeneric_iff_isTranscendenceBasis (S : Slice k g G) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Algebra k K] {η : S.A →ₐ[k] K} (hη : η S.boundary ≠ 0) {C : GaloisCurve K g G} (j : C.Presentation (S.fibre η)) :
    IsGeneric k K C.F g ↔ IsTranscendenceBasis k fun i => η (S.coordinate i) := by
  have key := j.exists_keepsPlaces_iff ((S.isSmooth_fibre η).2 hη.isUnit)
  refine ⟨fun h => ?_, fun h => ⟨by simpa using h.cardinalMk_eq_trdeg.symm, fun D hk hD a => ?_⟩⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin k (.range fun i => η (S.coordinate i))) K := by
      refine IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun a => by_contra fun ha => ?_⟩
      obtain ⟨δ, hδ⟩ := exists_derivation_eq_one ha
      have h₀ := S.isCoordinates_coordinate.eq_zero ((IsTangent.derivation (δ.restrictScalars k)).comp η)
        fun i => δ.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
      obtain ⟨D, hD, e⟩ := (key (δ.restrictScalars ℤ)).2 ⟨0, zero_mem _, lifts_zero _ h₀⟩
      simpa [e, hδ] using h.derivation D (fun c => (e _).trans ((map_eq_zero _).2 ((δ.restrictScalars k).map_algebraMap c))) hD a
    exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ _ (by simp [h.trdeg])
  · obtain ⟨δ, e⟩ := KeepsPlaces.exists_restriction hD
    simp only [e, map_eq_zero] at hk ⊢
    obtain ⟨ξ, hξ, hl⟩ := (key δ).1 ⟨D, hD, e⟩
    have := S.eq_zero_of_lifts η ⟨⟨fun a => δ (η a), by simp⟩, by simp [Algebra.smul_def, hk]⟩
      (by simp [add_comm, mul_comm]) hξ hl
    exact derivation_eq_zero h.isAlgebraic_field δ hk (Set.forall_mem_range.2 fun i => congr($this _)) a

variable (hg : 2 ≤ g)
include hg

theorem GaloisCurve.exists_slice_trait {T : Trait k} (C : GaloisCurve T.K g G) :
    ∃ (S : Slice k g G) (ψ : S.A →ₐ[k] T.O), T.special.comp ψ = S.centre ∧ ψ S.boundary ≠ 0 ∧
      Nonempty (C.Presentation ((S.fibre ψ).map (algebraMap T.O T.K))) := by
  obtain ⟨n, W, Δ, hW, hΔ, ⟨j⟩⟩ := C.exists_stable_model hg
  obtain ⟨U, hU⟩ := exists_chart _ (IsFractionRing.injective T.O T.K) hW hΔ T.special
  obtain ⟨ψ, hψ, rfl⟩ := U.exists_trait_lift T W U.centre hU
  obtain ⟨S⟩ := U.nonempty_transversal
  exact ⟨_, S.slice.exists_trait_of_chart hg T (hψ.trans S.centre_restrict.symm) (U.boundary_ne_zero_of_separable T hW hΔ) j⟩

theorem GaloisCurve.exists_slice (C : GaloisCurve k g G) :
    ∃ S : Slice k g G, S.chart.nodes = 0 ∧ Nonempty (C.Presentation (S.fibre S.centre)) := by
  obtain ⟨n, W, ⟨Δ, hW, hΔ⟩, j⟩ := C.exists_presentation hg
  obtain ⟨U, hU⟩ := exists_chart (.id k) Function.injective_id hW hΔ.map (.id k k)
  obtain rfl := hU.trans W.map_id
  obtain ⟨S⟩ := U.nonempty_transversal
  refine ⟨S.slice, ?_, by rwa [Slice.fibre_eq_chart_fibre, S.slice.centre_restrict]⟩
  simpa [Chart.boundary, U.centre_parameter] using (U.isSmooth_fibre_iff U.centre).1 ⟨Δ, hW, hΔ⟩

namespace Slice
variable (S : Slice k g G)

theorem exists_trait_point {T : Trait k} {C : GaloisCurve T.K g G} {C₀ : GaloisCurve k g G}
    (r : C.Reduction T C₀) {t : S.A →ₐ[k] k} (ht : t S.boundary ≠ 0) (j₀ : C₀.Presentation (S.fibre t)) :
    ∃ ψ : S.A →ₐ[k] T.O, T.special.comp ψ = t ∧
      Nonempty (C.Presentation ((S.fibre ψ).map (algebraMap T.O T.K))) := by
  obtain ⟨W, j, hW, -⟩ := r.exists_model ((S.isSmooth_fibre t).2 ht.isUnit) j₀
  obtain ⟨ψ, hψ, rfl⟩ := S.chart.exists_trait_lift T W _ (hW.trans (S.fibre_eq_chart_fibre t)).symm
  refine (S.exists_trait_of_chart hg T hψ (fun h => ht ?_) j).imp fun _ h => ⟨h.1, h.2.2⟩
  simpa [h, restrict_chart_boundary] using congr($hψ S.chart.boundary).symm

omit [IsAlgClosed k] hg in
theorem isGeneric_iff (_ : 2 ≤ g) (S : Slice k g G) {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Algebra k K] {η : S.A →ₐ[k] K}
    (hη : η S.boundary ≠ 0) {C : GaloisCurve K g G} (j : C.Presentation (S.fibre η)) :
    IsGeneric k K C.F g ↔ Function.Injective η ∧ Algebra.IsAlgebraic η.range K :=
  (S.isGeneric_iff_isTranscendenceBasis hη j).trans S.isCoordinates_coordinate.isTranscendenceBasis_iff

end Slice
end MainClauses.AnabelianReciprocity.Forms.Moduli
