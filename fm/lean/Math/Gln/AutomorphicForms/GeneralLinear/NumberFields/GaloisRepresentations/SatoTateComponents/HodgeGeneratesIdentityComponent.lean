import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace Hodge
theorem exists_rep (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [GaussianFoundations.Lie.IsLie G] :
    ∃ (d : ℕ) (ρ : Rep G d), Function.Injective ρ := by
  obtain ⟨d, ρ, c, s, i⟩ := GaussianFoundations.Lie.exists_faithful G
  have u g : ρ g ∈ unitaryGroup (Fin d) ℂ := mem_unitaryGroup_iff.2 (by rw [s, ← map_mul, mul_inv_cancel, map_one])
  exact ⟨d, ⟨ρ.codRestrict _ u, c.subtype_mk _⟩, fun _ _ e => i (congrArg Subtype.val e)⟩

def exp : Multiplicative ℂ →ₜ* ℂˣ where
  toMonoidHom := .mk' (fun ζ => expUnit₃ ζ.toAdd) fun _ _ => Units.ext (Complex.exp_add _ _)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
end Hodge

theorem s_hodge : ForLabels fun Λ ι => St_hodge Λ ι := by
  rintro K _ _ L _ _ Θ Z N ι hE hA hι Λ ⟨b, e⟩
  refine ⟨fun τ => (FiniteCoverTheory.Forms.atCoset Λ ι (b.symm τ).out).comp Hodge.exp, fun d ρ a l c hl τ ζ => ?_, fun G _ _ _ _ _ _ φ onto => ?_⟩
  · simpa using e d ρ a l (c.mono fun _ => And.right) hl (b.symm τ).out ζ (FiniteCoverTheory.Forms.atCoset Λ ι (b.symm τ).out (Hodge.exp (.ofAdd ζ))) rfl
  have := GaussianFoundations.Lie.normal_component (G := G)
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (Set.iUnion_subset fun τ => ?_)) isClosed_connectedComponent) ?_
  · have : PreconnectedSpace (Multiplicative ℂ) := inferInstanceAs (PreconnectedSpace ℂ)
    exact (isPreconnected_range (φ.continuous.comp (map_continuous _))).subset_connectedComponent ⟨1, by simp⟩
  generalize hS : (⋃ τ, Set.range _ : Set G) = S
  let A := (Subgroup.normalClosure S).topologicalClosure
  have cl : IsClosed (A : Set G) := Subgroup.isClosed_topologicalClosure _
  have : A.Normal := Subgroup.is_normal_topologicalClosure _
  have := GaussianFoundations.Lie.IsLie.quotient (S := A)
  obtain ⟨d, ρ, inj⟩ := Hodge.exists_rep (G ⧸ A)
  let q : G →ₜ* G ⧸ A := ⟨QuotientGroup.mk' A, QuotientGroup.continuous_mk⟩
  have fin := FiniteCoverTheory.Main.no_legs hE hA hι Λ.group d (ρ.comp (q.comp φ)) Λ.isOpen fun g u x hx => by
    obtain ⟨ζ, rfl⟩ := FiniteCoverTheory.Forms.unitExp_surjective u
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul Λ.group g⁻¹
    let y := FiniteCoverTheory.Forms.atCoset Λ ι (b.symm (b ↑g⁻¹)).out (expUnit₃ ζ)
    have m : φ y ∈ A := Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (hS ▸ Set.mem_iUnion.2 ⟨b ↑g⁻¹, .ofAdd ζ, rfl⟩))
    obtain rfl : x = w * y * w⁻¹ := Subtype.ext (by
      change _ = w.1 * ((b.symm (b ↑g⁻¹)).out⁻¹ * ι (FiniteCoverTheory.toWeil (FiniteCoverTheory.Forms.unitExp ζ)) * (b.symm (b ↑g⁻¹)).out) * w.1⁻¹
      rw [hx, b.symm_apply_apply, hw]; group)
    have : (ρ.comp (q.comp φ)) y = 1 := (congrArg ρ ((QuotientGroup.eq_one_iff _).2 m)).trans (map_one ρ)
    rw [map_mul, map_mul, this, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have : Finite (G ⧸ A) := Set.finite_univ_iff.1 ((fin.preimage inj.injOn).subset fun x _ => by
    obtain ⟨w, rfl⟩ := ((QuotientGroup.mk'_surjective A).comp onto) x
    exact ⟨w, rfl⟩)
  have := Subgroup.finiteIndex_of_finite_quotient (H := A)
  exact IsClopen.connectedComponent_subset ⟨cl, A.isOpen_of_isClosed_of_finiteIndex cl⟩ A.one_mem

end GeneralLinearForms.Link.SatoTateComponents
