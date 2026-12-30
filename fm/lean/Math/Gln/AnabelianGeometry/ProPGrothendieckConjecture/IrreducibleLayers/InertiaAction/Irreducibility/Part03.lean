import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open ProPGrothendieck.IR.J2 ProPGrothendieck.CuspidalExtension
theorem u0_holds : U0 := by
  intro p _ g n X D O _ _ ⟨d1, d2, _, d4⟩ sb _ _ U
  refine ⟨⟨d1.comap _, d2.preimage U.A.N.π.continuous, fun q => show U.A.N.π (U.A.N.j q) ∈ D from (Mx_proj_comp_j U.A.N q).symm ▸ D.one_mem, fun d m => d4 _ m⟩,
    ⟨sb.1.preimage U.A.φ.continuous, fun e y m => show U.A.φ (KernelConj U.A.N e y) ∈ O from (phi_kernelConj_eq_kernelConj_phi U.A e y).symm ▸ sb.2 _ _ m⟩, ?_⟩
  rintro v _ ⟨d, m, rfl⟩ _ ⟨d', m', rfl⟩
  obtain ⟨e, a, b, -⟩ := U.A.pt d
  obtain ⟨e', a', b', -⟩ := U.A.pt d'
  obtain ⟨k, k0, v⟩ := v _ ⟨e, show U.A.N.π e ∈ D from a.symm ▸ m, rfl⟩ _ ⟨e', show U.A.N.π e' ∈ D from a'.symm ▸ m', rfl⟩
  refine ⟨k, k0, fun l c ⟨y, o⟩ z z' s s' => ?_⟩
  obtain ⟨y, rfl⟩ := U.A.onto y
  have it : ∀ e y, U.A.φ ((KernelConj U.A.N e)^[k] y) = (KernelConj X.M (U.A.f e))^[k] (U.A.φ y) := fun e => Function.Semiconj.iterate_right (phi_kernelConj_eq_kernelConj_phi U.A e) k
  have q : U.A.φ ((KernelConj U.A.N e)^[k] ((KernelConj U.A.N e')^[k] y)) = z := by rw [it, it, b, b', s]; rfl
  have q' : U.A.φ ((KernelConj U.A.N e')^[k] ((KernelConj U.A.N e)^[k] y)) = z' := by rw [it, it, b, b', s']; rfl
  exact (congrArg l (Subtype.ext q.symm)).trans ((v (l.comp (U.A.φ.toMonoidHom.subgroupComap O)) (c.comp ((U.A.φ.continuous.comp continuous_subtype_val).subtype_mk _)) ⟨y, o⟩
    ⟨_, show U.A.φ _ ∈ O from Set.mem_of_eq_of_mem q z.2⟩ ⟨_, show U.A.φ _ ∈ O from Set.mem_of_eq_of_mem q' z'.2⟩ rfl rfl).trans (congrArg l (Subtype.ext q')))
end ProPGrothendieck.IR.LogKillsPowerClasses
