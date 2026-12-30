import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GluingAndThickness

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_conj_padicPower_transport {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [Group F']
    [TopologicalSpace F'] [IsTopologicalGroup F'] [T2Space F'] (φ : F ≃* F') (hφ : Continuous φ) {y w v : F}
    {y2 w2 v2 s : F'} {h : ℤ_[p]ˣ} {h2 c : ℤ_[p]} (hw : IsPadicPower₄ p y h w) (hv : IsConj v w) (hw2 : IsPadicPower₄ p y2 h2 w2)
    (hv2 : IsConj v2 w2) (hs : IsPadicPower₄ p (s * v2 * s⁻¹) c (φ v)) :
    ∃ f : F', IsPadicPower₄ p y2 (h2 * c * (h⁻¹ : ℤ_[p]ˣ)) (f⁻¹ * φ y * f) := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 hv
  obtain ⟨b, rfl⟩ := isConj_iff.1 hv2
  have k1 := padicPower_conj (b * s⁻¹ * (φ a)⁻¹) (padicPower_map (φ : F →* F') hφ (padicPower_symm hw))
  have k2 := padicPower_conj (b * s⁻¹) hs
  rw [show b * s⁻¹ * (s * v2 * s⁻¹) * (b * s⁻¹)⁻¹ = b * v2 * b⁻¹ by group] at k2
  refine ⟨(b * s⁻¹ * (φ a)⁻¹)⁻¹, ?_⟩
  rw [inv_inv]
  refine padicPower_trans (padicPower_trans hw2 k2) ?_
  rw [show b * s⁻¹ * φ v * (b * s⁻¹)⁻¹ = b * s⁻¹ * (φ a)⁻¹ * φ (a * v * a⁻¹) * (b * s⁻¹ * (φ a)⁻¹)⁻¹ by
    rw [map_mul, map_mul, map_inv]; group]
  exact k1

variable (p)
theorem markingForAllRootSystems_of_preservesCuspClasses (hK : IsoPreservesCuspClasses p) : MarkingProperty p := by
  intro hp F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr g y h F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' g' y' h' ε σ Θ φ
    hε hC hH hC' hH' hΘ h1 h2
  have hI := induced_isomorphism_inputs_hold p
  obtain ⟨hι, hi, hc, ho, hr, hP, m, α, β, z, ev, hM, hy⟩ := id hH
  obtain ⟨hι', hi', hc', ho', hr', hP', m', α', β', z', ev', hM', hy'⟩ := id hH'
  have hφ : Continuous φ := (hι'.isClosedEmbedding hi').isInducing.continuous_iff.2 ((hΘ.comp hι).congr h1)
  choose γ w hν hw hcj using hC.2.2.2.2.2.2.2.2.2.2
  choose γ' w' hν' hw' hcj' using hC'.2.2.2.2.2.2.2.2.2.2
  have hS : IsCuspGeneratorFamily p ε C.S C.π (fun j : Fin m => C.b (ev j)) fun j : Fin m => w (ev j) :=
    ⟨hC.2.1.comp ev.injective, fun V => (hC.2.2.1 V).trans ev.surjective.exists, fun j => ⟨γ _, hν _, hcj _⟩⟩
  have hS' : IsCuspGeneratorFamily p ε C'.S C'.π (fun j : Fin m' => C'.b (ev' j)) fun j : Fin m' => w' (ev' j) :=
    ⟨hC'.2.1.comp ev'.injective, fun V => (hC'.2.2.1 V).trans ev'.surjective.exists, fun j => ⟨γ' _, hν' _, hcj' _⟩⟩
  obtain ⟨G1, ρ, a, hG, hX, hρ⟩ := exists_open_subgroup_section_curve hI hε hC hi hc ho hr hM.1 ev hS.2.2
  obtain ⟨G1', ρ', a', hG', hX', hρ'⟩ := exists_open_subgroup_section_curve hI hε hC' hi' hc' ho' hr' hM'.1 ev' hS'.2.2
  have hmax : ∀ c : J, MaxCyc (y c) := ev.surjective.forall.2 fun j => is_max hp hP hM (hy j)
  obtain ⟨hk, hm, -⟩ := hK hp G1 F ρ g m _ C.M _ C.S C.π a ε G1' F' ρ' g' m' _ C'.M _ C'.S C'.π a' ε
    σ φ hX hX' hG hG' hM.2.1 hM'.2.1 hφ (is_gm hi' hr' h1 h2 hρ hρ')
  obtain ⟨⟨ψ, Ψ, hs, hΨ⟩, -⟩ := hI.isom hp G1 F ρ g m _ C.M _ C.S C.π a ε G1' F' ρ' g' m' _ C'.M _ C'.S C'.π a' ε
    σ φ hX hX' hG hG' hM'.1 hM.2.1 hM'.2.1 hφ hk (is_gm hi' hr' h1 h2 hρ hρ')
  choose f hf using fun j : Fin m => ProPCurveIsomorphisms.Fn.exists_point_mem_iff_map_mem hS hC'.2.2.2.1 hS' hs hΨ j
    (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (cyc_eq_of_padicPower_unit (hw (ev j))) (hmax _)).1
  have hinj : Function.Injective f := fun j1 j2 e => hS.1 (Subtype.ext (SetLike.ext fun v =>
    (hf j1 v).trans (e ▸ (hf j2 v).symm)))
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hm]⟩
  have h3 : ∀ c : J, ∃ t : F', IsPadicPower₄ p (y' ((ev.symm.trans ((Equiv.ofBijective f hbij).trans ev')) c))
      (h' * chG p σ * (h⁻¹ : ℤ_[p]ˣ)) (t⁻¹ * φ (y c) * t) := ev.surjective.forall.2 fun j => by
    obtain ⟨s, k1⟩ := is_nu hI.pow hC'.2.2.2.1.1 hP' hε hs hΨ (hf j) (hν _) (hν' _)
    simpa using exists_conj_padicPower_transport φ hφ (hw _) (hcj _) (hw' _) (hcj' _) k1
  exact ⟨_, _, h3, extensionIsoFromTowers_holds p hI hp F E J C ι pr y h g F' E' J' C' ι' pr' y' h' g' ε σ Θ φ _ _ hε hC hH hC' hH'
    hΘ h1 h2 h3⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
