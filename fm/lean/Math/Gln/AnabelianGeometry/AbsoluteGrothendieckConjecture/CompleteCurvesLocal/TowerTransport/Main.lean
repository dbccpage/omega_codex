import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerTransport.GroupIsomorphism

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_surf {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] {g : ℕ}
    {a b : Fin g → (⊤ : Subgroup F)} (ψ : (⊤ : Subgroup F) ≃* (⊤ : Subgroup F')) (c1 : Continuous ψ)
    (c2 : Continuous ψ.symm) (hS : SurfSys p ⊤ g a b) : SurfSys p ⊤ g (fun i => ψ (a i)) fun i => ψ (b i) := by
  refine ⟨hS.1, ?_, fun P _ _ hP α β h => ?_⟩
  · have h1 := congrArg ψ hS.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at h1
    simpa [Function.comp_def] using h1
  · obtain ⟨t, ⟨t1, t2, t3⟩, hu⟩ := hS.2.2 P hP α β h
    refine ⟨t.comp ψ.symm.toMonoidHom, ⟨t1.comp_continuous c2, fun i => by simp [t2], fun i => by simp [t3]⟩,
      fun t' ⟨s1, s2, s3⟩ => ?_⟩
    rw [← hu (t'.comp ψ.toMonoidHom) ⟨s1.comp_continuous c1, s2, s3⟩]
    ext y
    simp

theorem tr_g {X X' : Base p} (φ : X.F ≃* X'.F) (c1 : Continuous φ) (c2 : Continuous φ.symm) : X'.g = X.g := by
  have h := tr_surf (Subgroup.topEquiv.trans (φ.trans Subgroup.topEquiv.symm))
    ((c1.comp continuous_subtype_val).subtype_mk _) ((c2.comp continuous_subtype_val).subtype_mk _) X.hyp.2.1
  have h1 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ h
  have h2 := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ X'.hyp.2.1
  omega

theorem tr_main : ChangeOfSection p := by
  intro X X' A A' φ hc hG
  have hD := towerTransportData_of_galoisMorphism (AbsoluteGrothendieck.CurveSurfaceGroup.w86_Inn) hc hG
  have hE := AbsoluteGrothendieck.W71.gaussFieldIsometricEmbeddings_holds₂ p
  have hN := AbsoluteGrothendieck.W71.etaEmbeddingNaturality_holds p
  refine ⟨fun ⟨T, h1, h2⟩ => ⟨transportPretower hD T, tower_transportPretower hD T hE hN h1, op_transportPretower hD T h2⟩, fun hP V' hV' hn => ?_⟩
  have hV : IsOpen ((V'.comap φ.toMonoidHom : Subgroup X.F) : Set X.F) := hV'.preimage hc
  obtain ⟨m, w, Ω, i1, i2, i3, i4, θ, Y, ⟨s1, s2⟩, hθ, hY, hT⟩ := hP _ hV (hn.comap _)
  have one : ∀ y : ℂ_[p], chi p (1 : padicAbsGaloisGroup p) * (1 : padicAbsGaloisGroup p) • y = y := fun y => by
    rw [AbsoluteGrothendieck.CrossedProductTowers.E3.e3_chi_one, AbsoluteGrothendieck.CrossedProductTowers.E3.e3_smul_one, one_mul]
  have hr : ∀ u' : X'.F → ℂ_[p], transportCharacterRel (1 : padicAbsGaloisGroup p) φ (V'.comap φ.toMonoidHom) V' (fun v => u' (φ v)) u' :=
    fun u' v => ⟨Iff.rfl, (one _).symm⟩
  have hw : ∀ j, transportCharacterRel (1 : padicAbsGaloisGroup p) φ (V'.comap φ.toMonoidHom) V' (w j) fun v => w j (φ.symm v) :=
    fun j v => ⟨Iff.rfl, by rw [one]; exact congrArg (w j) (φ.symm_apply_apply v)⟩
  refine ⟨m, fun j v => w j (φ.symm v), Ω, i1, i2, i3, i4, θ, Y, ⟨fun j => mem_weightOneHoms_of_transportCharacterRel hD (hw j) hV (s1 j),
    fun u hu => ?_⟩, hθ, ?_, fun T g io hg hg0 h0 => ?_⟩
  · obtain ⟨c, hc⟩ := s2 _ ((mem_weightOneHoms_iff_of_transportCharacterRel hD (hr u) hV).1 hu)
    refine ⟨c, fun v hv => ?_⟩
    have := hc (φ.symm v) (show φ (φ.symm v) ∈ V' by rwa [φ.apply_symm_apply])
    rwa [φ.apply_symm_apply] at this
  · rw [gV, Subgroup.index_comap_of_surjective _ φ.surjective, ← tr_g φ hc hD.c2] at hY
    exact hY
  · let io' : (transportPretower (towerTransportData_symm hD) T).KK →ₐ[Qb p] Ω :=
      { toRingHom := (io : T.KK →+* Ω)
        commutes' := fun s => by
          have k := transport_algebraMap (towerTransportData_symm hD) T s
          rw [show ((1 : padicAbsGaloisGroup p)⁻¹) s = s by rw [inv_one]; rfl] at k
          exact (congrArg io k.symm).trans (io.commutes s) }
    exact hT (transportPretower (towerTransportData_symm hD) T) g io'
      (fun j => form_transportPretower_of_form (towerTransportData_symm hD) T hE hN (transportCharacterRel_symm (hw j)) (g j) (hg j)) hg0 h0

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.Tr
