import Gln.AnabelianGeometry.TeichmullerForms.Prym.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.LocalModels
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SeriesBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Series Polynomial

variable {G : Type} [Group G] [Fintype G] {Λ : Subgroup G} {g n : ℕ}

namespace SliceTorelli
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {W : Cover G n A} (φ : A →+* B) {t : B →+* C}
  {δ : B →+ C}

theorem isStationary_comp [Algebra ℚ A] {Δ : A[X]} (hW : W.IsStable g Δ) (h : IsStationary Λ (W.map φ) t δ) :
    IsStationary Λ W (t.comp φ) (δ.comp φ.toAddMonoidHom) := fun u hu => by
  have e : mapCoeff (δ.comp φ.toAddMonoidHom) u = mapCoeff δ (Series.map φ u) := by ext; simp
  rw [e, ← Cover.map_map]
  refine h _ ⟨(hW.differentials_one φ).2.2.eq_span.ge (Submodule.subset_span ⟨u, hu.1, rfl⟩),
    (mem_prymPart Λ).2 fun γ hγ => ?_⟩
  simpa using congrArg (Series.map φ) ((mem_prymPart Λ).1 hu.2 γ hγ)

theorem lifts_map (hδ : ∀ a b, δ (a * b) = δ a * t b + t a * δ b) {ξ : Series G n C}
    (h : W.Lifts (t.comp φ) (δ.comp φ.toAddMonoidHom) ξ) : (W.map φ).Lifts t δ ξ := fun w hw => by
  replace hw := (W.ring_map φ).eq_span.le hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u, hu, rfl⟩ := hw
    have e : mapCoeff (δ.comp φ.toAddMonoidHom) u = mapCoeff δ (Series.map φ u) := by ext; simp
    rw [← e, Series.map_map, Cover.map_map]
    exact h u hu
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add, map_add, map_add, mul_add, add_add_add_comm]
    exact add_mem hv hw
  | smul b w hw ih =>
    have e : mapCoeff δ (b • w) = δ b • Series.map t w + t b • mapCoeff δ w := by ext; simp [hδ]
    rw [e, map_const_smul, map_smul, mul_smul_comm, add_assoc, ← smul_add]
    exact add_mem (Subalgebra.smul_mem _ ((W.map φ).map_mem t ((W.ring_map φ).eq_span.ge hw)) _)
      (Subalgebra.smul_mem _ ih _)

end SliceTorelli

theorem SatisfiesTorelli.centre_eq_zero (hΛ : SatisfiesTorelli Λ g) (S : Slice Qbar g G) (ι : Qbar →+* ℂ)
    (D : Derivation Qbar S.A S.A)
    (h : IsStationary Λ S.cover (ι.comp (S.centre : S.A →+* Qbar))
      ((ι.comp (S.centre : S.A →+* Qbar)).toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)) (a : S.A) :
    S.centre (D a) = 0 := by
  let _ : Algebra ℚ S.chart.A := ((algebraMap Qbar _).comp (Rat.castHom Qbar)).toAlgebra
  let _ := ι.toAlgebra
  have e : ι.comp (S.chart.centre : S.chart.A →+* Qbar) =
      (ι.comp (S.centre : S.A →+* Qbar)).comp (S.restrict : S.chart.A →+* S.A) := by
    rw [← S.centre_restrict]
    rfl
  have h' := SliceTorelli.isStationary_comp (S.restrict : S.chart.A →+* S.A) S.chart.isStable h
  rw [← e] at h'
  obtain ⟨ξ, hξ, hl⟩ := hΛ.lifts _ S.chart ι (S.centre.toLinearMap ∘ₗ D.toLinearMap ∘ₗ S.restrict.toLinearMap)
    (fun a b => by simp [← S.centre_restrict]; ring) h'
  rw [e] at hl
  let t := (Algebra.ofId Qbar ℂ).comp S.centre
  have hδ (a b) : t (D (a * b)) = t (D a) * t b + t a * t (D b) := by simp; ring
  have := S.eq_zero_of_lifts t (t.toLinearMap ∘ₗ D.toLinearMap) hδ hξ
    (SliceTorelli.lifts_map (S.restrict : S.chart.A →+* S.A) (t := (t : S.A →+* ℂ))
      (δ := (t.toLinearMap ∘ₗ D.toLinearMap).toAddMonoidHom) hδ hl)
  exact (map_eq_zero ι).1 (LinearMap.congr_fun this a)

end MainClauses.AnabelianReciprocity.Forms.Prym
