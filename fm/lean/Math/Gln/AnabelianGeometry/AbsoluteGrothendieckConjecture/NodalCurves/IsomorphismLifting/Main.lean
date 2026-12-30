import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.IsomorphismLifting.InducedExtensionIsomorphism

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isConj_of_padicPower_isConj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {a b v w : F}
    {h : ℤ_[p]ˣ} (h1 : IsPadicPower₄ p a h v) (h2 : IsPadicPower₄ p b h w) (h3 : IsConj v w) : IsConj a b := by
  obtain ⟨s, rfl⟩ := isConj_iff.1 h3
  exact isConj_iff.2 ⟨s, padicPower_unique (padicPower_symm (padicPower_conj s h1)) (padicPower_symm h2)⟩

variable {F E J F' E' J' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group E]
  [TopologicalSpace E] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Group E'] [TopologicalSpace E']
  {C : Cv p F E J} {C' : Cv p F' E' J'} {ι : F →* E} {ι' : F' →* E'} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π}
  {ε : ℕ → Qb p} {pr : E →* padicAbsGaloisGroup p} {pr' : E' →* padicAbsGaloisGroup p} {y : J → F} {y' : J' → F'} {h h' : ℤ_[p]} {g g' : ℕ}
  {Ψ : AlgebraicClosure C.M ≃+* AlgebraicClosure C'.M} {φ : F ≃* F'}

theorem exists_cus_of_curve (hC : C.IsCurveGaloisGroup ε ι pr y h g) {m : ℕ} (ev : Fin m ≃ J) :
    ∃ x : Fin m → F, CurveSurfaceGroup.IsCuspGeneratorFamily p ε C.S C.π (fun j : Fin m => C.b (ev j)) x := by
  choose γ w h1 _ using hC.2.2.2.2.2.2.2.2.2.2
  refine ⟨fun j => C.π (γ (ev j)), hC.2.1.comp ev.injective, fun V => ?_, fun j => ⟨_, h1 _, IsConj.refl _⟩⟩
  rw [hC.2.2.1, ev.surjective.exists]

theorem tower_conj_inclusion (hC : C.IsCurveGaloisGroup ε ι pr y h g) (hC' : C'.IsCurveGaloisGroup ε ι' pr' y' h' g') (hI : ProPCurveIsomorphisms.Ind C.π C'.π ψ Ψ φ)
    (hT : ∀ z : Fx C.π, ((T z : Fx C'.π) : AlgebraicClosure C'.M) = Ψ z) (d : F) :
    C.ConjugatesAction C' T (ι d) (ι' (φ d)) := fun z => by
  obtain ⟨γ, rfl⟩ := hC.2.2.2.1.2.1 d
  obtain ⟨γ', hγ⟩ := exists_algEquiv_conj hI.1 γ
  apply Subtype.ext
  rw [← hI.2 γ γ' hγ, hT, hC.2.2.2.2.2.2.2.1 γ z, hC'.2.2.2.2.2.2.2.1 γ' (T z), hT, hγ]

theorem isConj_canonical_generator_images [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] (hP : CurveSurfaceGroup.Pow_Cut p) (hF : ProP p F')
    (hε : CurveSurfaceGroup.Eps p ε) (hc : Continuous C'.π) {V : Place (Qb p) C'.M} {γ δ : GaM C'.M} (h1 : CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V γ)
    (h2 : CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε V δ) : IsConj (C'.π γ) (C'.π δ) := by
  obtain ⟨O, h1⟩ := h1
  obtain ⟨O', h2⟩ := h2
  obtain ⟨s, hs⟩ := (hP (Qb p) C'.M (AlgebraicClosure C'.M) ε V hε).2.1 O O' h1.1.1 h2.1.1
  rw [← canonical_generator_image_eq hP hF C'.π hc hε (ProPCurveIsomorphisms.PlaceStabilisers.canonicalGenerator_conj_of_mem_iff h1 hs) h2, map_mul, map_mul, map_inv]
  exact isConj_iff.2 ⟨_, rfl⟩

theorem liftE_main : CurveIsoLiftsToExtensions₂ p := by
  intro hI _ F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr y h g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' y' g' ε ψ τ hε hC hH
    hC' hH' hr hψ ha hb
  obtain ⟨m, -, -, -, ev, -⟩ := hH.2.2.2.2.2.2
  obtain ⟨x, hx⟩ := exists_cus_of_curve hC ev
  obtain ⟨x', hx'⟩ := exists_cus_of_curve hC' (ev.trans τ)
  obtain ⟨Ψ, φ, hφ, -, hJ⟩ := (hI.fn C.M F m x _ C.S C.π ε C'.M F' m x' _ C'.S C'.π ε 1 ψ hC.2.2.2.1 hε hx
    hC'.2.2.2.1 hε hx' hψ).1 (fun c => ⟨c, hb (ev c)⟩) fun c => ⟨c, hb (ev c)⟩
  obtain ⟨T, hT⟩ := exists_tower_ringEquiv_of_induced hJ
  have hO : C.OverT C' ψ T := fun z => Subtype.ext ((hT _).trans (hJ.1 z))
  have hO' : C'.OverT C ψ.symm T.symm := symm_algebraMap_of_algebraMap hO
  obtain ⟨Θ, hΘ⟩ := exists_mulEquiv_tower_conj (T := T) hC.2.2.2.2.2.1 hC'.2.2.2.2.2.1 (fun e => by
      obtain ⟨e0, h0⟩ : pr e ∈ pr'.range := hr ▸ ⟨e, rfl⟩
      exact exists_tower_conj₂ hC hC' hO e e0 (ha e e0 h0.symm)) fun e' => by
      obtain ⟨e0, h0⟩ : pr' e' ∈ pr.range := hr.symm ▸ ⟨e', rfl⟩
      refine exists_tower_conj₂ hC' hC hO' e' e0 fun z => ?_
      rw [RingEquiv.symm_apply_eq, ha e0 e' h0, RingEquiv.apply_symm_apply]
  refine ⟨T, Θ, φ, hO, continuous_of_equivariant_open_stabilisers C.Φ C'.Φ T Θ hC'.2.2.2.2.2.1 hC.2.2.2.2.2.2.1 hC'.2.2.2.2.2.2.1 hΘ, hφ, hΘ,
    fun d => cj_unique_of_injective hC'.2.2.2.2.2.1 (hΘ (ι d)) (tower_conj_inclusion hC hC' hJ hT d), fun e => projection_eq_of_tower_conj hC hC' hO hψ (hΘ e),
    fun c => ?_⟩
  obtain ⟨γ, w, a1, a2, a3⟩ := hC.2.2.2.2.2.2.2.2.2.2 c
  obtain ⟨δ, w', b1, b2, b3⟩ := hC'.2.2.2.2.2.2.2.2.2.2 (τ c)
  obtain ⟨γ', hγ⟩ := exists_algEquiv_conj hJ.1 γ
  have h1 := isConj_canonical_generator_images hI.pow hH'.2.2.2.2.2.1 hε hC'.2.2.2.1.1 (canonical_generator_transport hJ.1 hψ (hb c) hγ a1) b1
  rw [hJ.2 γ γ' hγ] at h1
  exact isConj_of_padicPower_isConj (padicPower_map φ.toMonoidHom hφ a2) b2 (((φ.toMonoidHom.map_isConj a3).symm.trans h1).trans b3)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
