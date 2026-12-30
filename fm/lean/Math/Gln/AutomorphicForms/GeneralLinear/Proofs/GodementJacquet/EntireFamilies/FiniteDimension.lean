import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.PrincipalSeriesZetaIntegrals

open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.FiniteDimensionality

theorem core (X Y : Type) (F : X → Y → ℂ) (hV : FiniteDimensional ℂ (Submodule.span ℂ (Set.range F))) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (c : ι → X → ℂ),
      (∀ r, c r ∈ Submodule.span ℂ (Set.range fun y x' => F x' y)) ∧ ∀ x' y, F x' y = ∑ r, c r x' * F (x r) y := by
  set V := Submodule.span ℂ (Set.range F)
  let g : X → V := fun x => ⟨F x, Submodule.subset_span ⟨x, rfl⟩⟩
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range g) := by
    rw [← Submodule.span_span_coe_preimage (R := ℂ) (s := Set.range F)]
    refine Submodule.span_mono ?_
    rintro ⟨v, hv⟩ ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let b := Module.Basis.ofSpan hs
  have : Finite _ := Module.Finite.finite_basis b
  letI := Fintype.ofFinite ((linearIndepOn_empty ℂ id).extend (Set.empty_subset (Set.range g)))
  have hb : ∀ i, ∃ x, g x = b i := fun i => Module.Basis.ofSpan_subset hs ⟨i, rfl⟩
  choose xx hxx using hb
  let ev : Y → Module.Dual ℂ V := fun y => (LinearMap.proj y).comp V.subtype
  let W := Submodule.span ℂ (Set.range ev)
  have hW : W = ⊤ := by
    have h0 : W.dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [Submodule.mem_bot]
      apply Subtype.ext
      funext y
      exact hv (ev y) (Submodule.subset_span ⟨y, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h0, Submodule.dualAnnihilator_bot]
  let T : Module.Dual ℂ V →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun φ x' => φ (g x'), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hT : Submodule.map T W ≤ Submodule.span ℂ (Set.range fun y x' => F x' y) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span ⟨y, rfl⟩
  refine ⟨_, inferInstance, xx, fun i x' => b.repr (g x') i, fun i => ?_, fun x' y => ?_⟩
  · apply hT
    refine ⟨b.coord i, ?_, rfl⟩
    rw [hW]; trivial
  · have h := congrArg (fun w : V => (w : Y → ℂ) y) (b.sum_repr (g x'))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    show (g x' : Y → ℂ) y = _
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hxx i]

theorem main : St_fin1 := by
  intro X Y F hV
  obtain ⟨ι, _, x, c, hc, h⟩ := core X Y F hV
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, x ∘ e.symm, c ∘ e.symm, fun r => hc _, fun x' y => ?_⟩
  rw [h x' y]
  exact (Equiv.sum_comp e.symm fun i => c i x' * F (x i) y).symm

end GeneralLinearForms.GodementJacquet.FiniteDimensionality
