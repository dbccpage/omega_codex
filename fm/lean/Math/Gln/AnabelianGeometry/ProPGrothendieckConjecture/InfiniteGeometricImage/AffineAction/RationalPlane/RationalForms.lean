import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.BaseFieldFunctional

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SO.F (continuous_log_and_tendsto_difference_quotient log_form_isForm lg_add_smul_of_form log_zero_form formSubmodule)
open ProPGrothendieck.SO.C (exists_surface_generators_dual_basis)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {s t : MulAut Y.Q}
theorem smul_eq_algebraMap_smul (c : ℚ_[p]) (v : Y.Q → ℂ_[p]) : c • v = (algebraMap ℚ_[p] ℂ_[p] c) • v := (algebraMap_smul ℂ_[p] c v).symm
theorem exists_rational_forms_submodule_log_stable (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (U : Set Y.Q)) (R : Set Y.Q) (L : ℂ_[p])
    (c1 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l) (c2 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y ∈ R, lg t l = 0 → lg s l y = L * l y) :
    ∃ (W : Submodule ℚ_[p] (Y.Q → ℂ_[p])) (T N : Module.End ℚ_[p] W), (∀ v, v ∈ W ↔ IsZeroExtendedHom U v ∧ hasBaseFieldValues v ∧ lg t (lg t v) = 0 ∧ ∀ y ∈ R, lg t v y = 0) ∧
      (∀ v : W, (T v).1 = lg s v.1) ∧ ∀ v : W, (N v).1 = lg t v.1 := by
  let W : Submodule ℚ_[p] (Y.Q → ℂ_[p]) :=
    { carrier := {v | IsZeroExtendedHom U v ∧ hasBaseFieldValues v ∧ lg t (lg t v) = 0 ∧ ∀ y ∈ R, lg t v y = 0}
      zero_mem' := ⟨(formSubmodule U).zero_mem, fun _ => zero_mem _, by rw [log_zero_form, log_zero_form], fun y _ => by rw [log_zero_form]; rfl⟩
      add_mem' := fun {a b} ha hb => ⟨(formSubmodule U).add_mem ha.1 hb.1, fun y => add_mem (ha.2.1 y) (hb.2.1 y),
        by rw [log_form_add ht o ha.1 hb.1, log_form_add ht o (log_form_isForm ht o ha.1) (log_form_isForm ht o hb.1), ha.2.2.1, hb.2.2.1, add_zero],
        fun y hy => by rw [log_form_add ht o ha.1 hb.1, Pi.add_apply, ha.2.2.2 y hy, hb.2.2.2 y hy, add_zero]⟩
      smul_mem' := fun c a ha => by
        rw [smul_eq_algebraMap_smul]
        exact ⟨(formSubmodule U).smul_mem _ ha.1, fun y => mul_mem ⟨c, rfl⟩ (ha.2.1 y),
          by rw [lg_smul_of_Ho ht o ha.1, lg_smul_of_Ho ht o (log_form_isForm ht o ha.1), ha.2.2.1, smul_zero],
          fun y hy => by rw [lg_smul_of_Ho ht o ha.1, Pi.smul_apply, ha.2.2.2 y hy, smul_zero]⟩ }
  have hW : ∀ v, v ∈ W ↔ IsZeroExtendedHom U v ∧ hasBaseFieldValues v ∧ lg t (lg t v) = 0 ∧ ∀ y ∈ R, lg t v y = 0 := fun _ => Iff.rfl
  have nt : ∀ a, IsZeroExtendedHom U a → lg t (lg s a) = lg s (lg t a) + L • lg t a := fun a ha => by rw [← c1 a ha]; abel
  have mT : ∀ a ∈ W, lg s a ∈ W := fun a ha => by
    have hn := log_form_isForm ht o ha.1
    refine ⟨log_form_isForm hs o ha.1, hasBaseFieldValues_lg hs o ha.1 ha.2.1, ?_, fun y hy => ?_⟩
    · rw [nt a ha.1, log_form_add ht o (log_form_isForm hs o hn) ((formSubmodule U).smul_mem L hn), lg_smul_of_Ho ht o hn, nt _ hn, ha.2.2.1, log_zero_form]
      simp
    · rw [nt a ha.1, Pi.add_apply, Pi.smul_apply, c2 _ hn y hy ha.2.2.1, ha.2.2.2 y hy]
      simp
  have mN : ∀ a ∈ W, lg t a ∈ W := fun a ha =>
    ⟨log_form_isForm ht o ha.1, hasBaseFieldValues_lg ht o ha.1 ha.2.1, by rw [ha.2.2.1, log_zero_form], fun y _ => by rw [ha.2.2.1]; rfl⟩
  refine ⟨W, ⟨⟨fun v => ⟨_, mT v.1 v.2⟩, fun a b => Subtype.ext (log_form_add hs o a.2.1 b.2.1)⟩, fun c a => Subtype.ext ?_⟩,
    ⟨⟨fun v => ⟨_, mN v.1 v.2⟩, fun a b => Subtype.ext (log_form_add ht o a.2.1 b.2.1)⟩, fun c a => Subtype.ext ?_⟩, hW, fun _ => rfl, fun _ => rfl⟩
  · show lg s (c • a.1) = c • lg s a.1
    rw [smul_eq_algebraMap_smul, smul_eq_algebraMap_smul, lg_smul_of_Ho hs o a.2.1]
  · show lg t (c • a.1) = c • lg t a.1
    rw [smul_eq_algebraMap_smul, smul_eq_algebraMap_smul, lg_smul_of_Ho ht o a.2.1]
theorem finiteDimensional_of_hasBaseFieldValues (o : IsOpen (U : Set Y.Q)) (W : Submodule ℚ_[p] (Y.Q → ℂ_[p])) (h : ∀ v ∈ W, IsZeroExtendedHom U v ∧ hasBaseFieldValues v) : FiniteDimensional ℚ_[p] W := by
  obtain ⟨n, x, l, -, b⟩ := exists_surface_generators_dual_basis Y o
  let E : W →ₗ[ℚ_[p]] (Fin n ⊕ Fin n → LinearMap.range (Algebra.linearMap ℚ_[p] ℂ_[p])) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((LinearMap.proj (x i).1).comp W.subtype) fun v => (h v.1 v.2).2 _
  refine Module.Finite.of_injective E ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (funext fun y => ?_))
  rw [b.2 _ (h v.1 v.2).1 y]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrArg Subtype.val (congrFun z i))
end ProPGrothendieck.SO.A
