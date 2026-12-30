import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexCurve.KernelTransport

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsQuotW Perf)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexCurve₂

variable {p : ℕ} [Fact p.Prime]

theorem auxiliary_structure_property {F F' E E' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F']
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
    {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} (hle : Γ' ≤ Γ) {ι : F →* E} {pr : E →* Γ} {ι' : F' →* E'} {pr' : E' →* Γ'}
    (κ : F →* F') (hκ : Continuous κ) (hb : Function.Bijective κ)
    (η : E' →* E) (hη : Continuous η) (hc : Function.Bijective η) (hι : ∀ f : F, η (ι' (κ f)) = ι f)
    (hpr : ∀ e : E', Subgroup.inclusion hle (pr' e) = pr (η e)) {n m g : ℕ} (σ : Fin m ≃ Fin n)
    {x : Fin n → F} {y : Fin m → F'} (hy : ∀ j : Fin m, IsConj (κ (x (σ j))) (y j)) {full : Prop}
    (h : IsQuotE p ι pr x g full) : IsQuotE p ι' pr' y g full := by
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ, ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩, hP, hF⟩ := h
  have h1 : IsQuotW p (ι'.comp κ) pr' (fun j : Fin m => x (σ j)) g M (fun j : Fin m => b (σ j)) S ρ
      (a.comp (Subgroup.inclusion hle)) ε (Φ.comp η) :=
    ⟨q1, q2.comp σ.injective, fun V => (q3 V).trans σ.surjective.exists, q4, q5, q6,
      fun s => ⟨(q7 (Subgroup.inclusion hle s)).1, fun c => (q7 (Subgroup.inclusion hle s)).2 (σ c)⟩,
      q8.comp hc.1, fun z => (q9 z).preimage hη,
      fun γ z => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hι]; exact q10 γ z,
      fun e z => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hpr]; exact q11 _ z,
      fun T hT => hc.2.exists.1 (q12 T fun z hz => hT z fun s => hz _), q13, fun c => q14 (σ c)⟩
  obtain ⟨Φ', h2⟩ := exists_curveQuotient_transport_along_kernelIso (ι' := ι') (y := y) κ hκ hb (fun _ => rfl) h1 q13 fun c => (q14 (σ c)).imp fun γ hγ =>
    ⟨hγ.1, (κ.map_isConj hγ.2).trans (hy c)⟩
  refine ⟨M, _, _, _, _, _, _, S, _, _, ε, Φ', h2, ?_, fun hf γ hγ => hF hf γ (hb.1 (hγ.trans (map_one κ).symm))⟩
  unfold Perf at hP ⊢
  rw [MonoidHom.ker_comp_of_injective ρ κ hb.1]
  exact hP

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.EdgelessGraphOfGroups
