import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TowerIsomorphisms.UniquenessEquivariance

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem is_two {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
    [IsTopologicalGroup F'] [T2Space F'] (φ : F ≃* F') (hφ : Continuous φ) {y w v : F} {y1 y2 w2 v2 f s : F'}
    {h h2 u c : ℤ_[p]} (hw : IsPadicPower₄ p y h w) (hv : IsConj v w) (hw2 : IsPadicPower₄ p y2 h2 w2) (hv2 : IsConj v2 w2)
    (hf : IsPadicPower₄ p y1 u (f⁻¹ * φ y * f)) (hs : IsPadicPower₄ p (s * v2 * s⁻¹) c (φ v)) (hne : w ≠ 1) :
    ∃ A B : F', IsPadicPower₄ p y1 (h * u) A ∧ IsPadicPower₄ p y2 (h2 * c) B ∧ IsConj A B ∧ A ≠ 1 := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 hv
  obtain ⟨b, rfl⟩ := isConj_iff.1 hv2
  have k1 := padicPower_conj f⁻¹ (padicPower_map (φ : F →* F') hφ hw)
  rw [inv_inv] at k1
  have k2 := padicPower_conj (b * s⁻¹) hs
  rw [show b * s⁻¹ * (s * v2 * s⁻¹) * (b * s⁻¹)⁻¹ = b * v2 * b⁻¹ by group] at k2
  refine ⟨_, _, mul_comm u h ▸ padicPower_trans hf k1, padicPower_trans hw2 k2, isConj_iff.2 ⟨b * s⁻¹ * (φ a)⁻¹ * f, ?_⟩,
    fun e => hne (φ.injective ((conj_eq_one_iff.1 (by rw [inv_inv]; exact e : f⁻¹ * _ * f⁻¹⁻¹ = 1)).trans
      (map_one φ).symm))⟩
  simp only [MonoidHom.coe_coe, map_mul, map_inv]
  group

theorem extensionIsoFromTowers_proof : ExtensionIsoFromTowers₂ p := by
  intro hI hp F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr y h g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' y' h' g' ε σ Θ φ
    τ u hε hC hH hC' hH' hΘ h1 h2 h3
  obtain ⟨hι, hi, hc, ho, hr, hP, m, α, β, z, ev, hM, hy⟩ := hH
  obtain ⟨hι', hi', hc', ho', hr', hP', m', α', β', z', ev', hM', hy'⟩ := hH'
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
  have hk : ∀ c : J, ∃ t : F', ∀ d : F, d ∈ Cyc (w c) ↔ φ d ∈ Cyc (t * w' (τ c) * t⁻¹) := fun c =>
    (h3 c).imp fun f hf => is_keep φ hφ (hmax c) (cyc_eq_of_padicPower_unit (hw c)) (cyc_eq_of_padicPower_unit (hw' _)) hf
  obtain ⟨⟨ψ, Ψ, hs, hΨ⟩, huq⟩ := hI.isom hp G1 F ρ g m _ C.M _ C.S C.π a ε G1' F' ρ' g' m' _ C'.M _ C'.S C'.π a' ε
    σ φ hX hX' hG hG' hM'.1 hM.2.1 hM'.2.1 hφ
    ⟨fun j => ⟨ev'.symm (τ (ev j)), by simpa only [Equiv.apply_symm_apply] using hk (ev j)⟩,
      fun j => ⟨ev.symm (τ.symm (ev' j)), by simpa only [Equiv.apply_symm_apply] using hk (τ.symm (ev' j))⟩⟩
    (is_gm hi' hr' h1 h2 hρ hρ')
  obtain ⟨T, hT⟩ := is_res hΨ
  have hov : C.OverT C' ψ T := is_res_over hΨ hT
  have hu : ∀ T1 : CrossedProductExtension.Fx C.π ≃+* CrossedProductExtension.Fx C'.π, C.SemiT C' σ T1 → (∀ d : F, C.ConjugatesAction C' T1 (ι d) (ι' (φ d))) →
      T1 = T := fun T1 k1 k2 => by
    obtain ⟨ψ1, Ψ1, k3, k4, k5⟩ := is_up hC hC' hi' k1 k2
    exact RingEquiv.ext fun v => Subtype.ext ((k5 v).symm.trans ((huq ψ ψ1 Ψ Ψ1 hs hΨ k3 k4 v).symm.trans (hT v)))
  have key : ∀ j : Fin m, (h : ℤ_[p]) * u = h' * chG p σ ∧
      ∀ v : C.M, v ∈ (C.b (ev j)).1 ↔ ψ v ∈ (C'.b (τ (ev j))).1 := fun j => by
    have hne := (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (cyc_eq_of_padicPower_unit (hw (ev j))) (hmax _)).1
    obtain ⟨j', hb⟩ := ProPCurveIsomorphisms.Fn.exists_point_mem_iff_map_mem hS hC'.2.2.2.1 hS' hs hΨ j hne
    obtain ⟨s, k1⟩ := is_nu hI.pow hC'.2.2.2.1.1 hP' hε hs hΨ hb (hν _) (hν' _)
    obtain ⟨f, hf⟩ := h3 (ev j)
    obtain ⟨A, B, k2, k3, k4, k5⟩ := is_two φ hφ (hw _) (hcj _) (hw' _) (hcj' _) hf k1 hne
    obtain ⟨j1, e1⟩ := ev'.surjective (τ (ev j))
    rw [← e1] at k2 ⊢
    obtain ⟨rfl, k6⟩ := is_exp (y := fun i : Fin m' => y' (ev' i)) hp hP' hM' hy' k2 k3 k4 k5
    exact ⟨k6, hb⟩
  exact ⟨(key ⟨0, hM.1⟩).1, ψ, T, hs, hov, is_all hC hC' hi hr h1 h2 (tower_semilinear_of_semilinear_of_over hs hov)
    (restricted_iso_equivariant hC.2.2.2.1.2.1 (is_acts hC) (is_acts hC') hΨ hT) hu,
    ev.surjective.forall.2 fun j => (key j).2, hu⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
