import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GraphFixed

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem vertexCurve_hypothesis_of_hyperbolic {Γ : Subgroup (padicAbsGaloisGroup p)} {B J : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {pr : B →* Γ} {y : J → pr.ker} {g m : ℕ} {α β : Fin g → pr.ker} {ev : Fin m ≃ J}
    (h : Hyp p pr α β fun j : Fin m => y (ev j)) : CvH p pr.ker.subtype (Γ.subtype.comp pr) y g := by
  refine ⟨continuous_subtype_val, Subtype.val_injective, continuous_subtype_val.comp h.2.1, ?_, ?_, h.2.2.2.1,
    m, α, β, _, ev, h.2.2.2.2.1, fun j => ⟨1, by rw [one_mul, inv_one, mul_one]⟩⟩
  · convert h.1 using 2
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h.2.2.1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · rw [Subgroup.range_subtype, ← MonoidHom.comap_ker, Subgroup.ker_subtype]
    rfl

theorem identifiesCurve_symm_trans {Γ : Subgroup (padicAbsGaloisGroup p)} {F E F' E' J : Type} [Group F] [Group E] [Group F'] [Group E']
    {C : Cv p F E J} {C' : Cv p F' E' J} {X : MarkedFunctionFieldAction p Γ J} {pr : E →* Γ} {pr' : E' →* Γ} {ψ : C.M ≃+* X.M}
    {ψ' : C.M ≃+* C'.M} (Θ : E ≃* E') (h : IdentifiesCurve C X pr ψ) (h1 : ProPCurveIsomorphisms.Semi p 1 ψ') (h2 : ∀ e : E, pr' (Θ e) = pr e)
    (h3 : ∀ (e : E) (z : C.M), ψ' (C.a e z) = C'.a (Θ e) (ψ' z))
    (h4 : ∀ (c : J) (z : C.M), z ∈ (C.b c).1 ↔ ψ' z ∈ (C'.b c).1) : IdentifiesCurve C' X pr' (ψ'.symm.trans ψ) := by
  refine ⟨fun s => ?_, fun e z => ?_, fun c z => ?_⟩
  · rw [RingEquiv.trans_apply, ← h.1 s]
    exact congrArg ψ (ψ'.symm_apply_eq.2 (h1 s).symm)
  · obtain ⟨e, rfl⟩ := Θ.surjective e
    obtain ⟨z, rfl⟩ := ψ'.surjective z
    rw [← h3, RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply,
      h.2.1, h2]
  · obtain ⟨z, rfl⟩ := ψ'.surjective z
    rw [RingEquiv.trans_apply, RingEquiv.symm_apply_apply, ← h.2.2, h4]

theorem re_edge {Γ : Subgroup (padicAbsGaloisGroup p)} {B1 B2 E : Type} [Group B1] [TopologicalSpace B1] [IsTopologicalGroup B1]
    [CompactSpace B1] [T2Space B1] [Group B2] [TopologicalSpace B2] [IsTopologicalGroup B2] [CompactSpace B2]
    [T2Space B2] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {pr1 : B1 →* Γ} {pr2 : B2 →* Γ}
    {y1 : pr1.ker} {y2 : pr2.ker} {Q : Subgroup (B1 × B2)} (h : IsEdgeExtension pr1 pr2 y1 y2 Q) {π : E →* Γ}
    [CompactSpace π.ker] {J : B1 →* E} (hJ : Continuous J) (hπ : ∀ γ : B1, π (J γ) = pr1 γ) {w : π.ker}
    (hw : J y1 = w) {A : Subgroup E} (hA : A = ExtensionNormaliser π (Cyc w)) (hk : A ⊓ π.ker = (Cyc w).map π.ker.subtype)
    {γ : E} (hγ : γ ∈ A) : ∃ η ∈ Q, J η.1 = γ := by
  have e1 : (Cyc w).map π.ker.subtype = (Cyc (((y1 : B1), (y2 : B2)⁻¹) : B1 × B2)).map
      (J.comp (MonoidHom.fst B1 B2)) := by
    rw [← grp_cyc_map _ continuous_subtype_val, ← grp_cyc_map (J.comp (MonoidHom.fst B1 B2)) (hJ.comp continuous_fst)]
    exact congrArg Cyc hw.symm
  have e2 : ∀ η ∈ Q, ∀ a ∈ (Cyc w).map π.ker.subtype, J η.1 * a * (J η.1)⁻¹ ∈ (Cyc w).map π.ker.subtype := by
    rw [e1]
    rintro η hη _ ⟨c, hc, rfl⟩
    obtain ⟨c1, c2⟩ := (h.2.2.2 c).2 hc
    refine ⟨η * c * η⁻¹, (h.2.2.2 _).1 ⟨Q.mul_mem (Q.mul_mem hη c1) (Q.inv_mem hη), ?_⟩, by simp⟩
    simp [c2]
  obtain ⟨η, hη, h1⟩ := h.2.2.1 (π γ)
  have e3 : J η.1 ∈ A := by
    rw [hA]
    refine Subgroup.mem_normalizer_iff.2 fun a => ⟨e2 η hη a, fun ha => ?_⟩
    have := e2 η⁻¹ (Q.inv_mem hη) _ ha
    simp only [Prod.fst_inv, map_inv, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] at this
    exact this
  have e4 : γ * (J η.1)⁻¹ ∈ A ⊓ π.ker := Subgroup.mem_inf.2 ⟨A.mul_mem hγ (A.inv_mem e3), by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπ, h1, mul_inv_cancel]⟩
  rw [hk, e1] at e4
  obtain ⟨c, hc, e5⟩ := e4
  refine ⟨c * η, Q.mul_mem ((h.2.2.2 c).2 hc).1 hη, ?_⟩
  rw [Prod.fst_mul, map_mul, show J c.1 = _ from e5, inv_mul_cancel_right]

end
end AbsoluteGrothendieck.NodalDataConverse
