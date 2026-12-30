import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.InertiaSectionToExtension

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}

theorem ex_inner {g : ℕ} {a b : Fin g → (⊤ : Subgroup π.ker)} {e e1 : E} (h : π e1 = π e) {u : ℤ_[p]}
    (h1 : NodalSurfaceGroup.ActsOnSecondHomologyBy p a b (MulAut.conjNormal e1) u) : NodalSurfaceGroup.ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) u := by
  have h6 : e * e1⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have h7 : ∀ z : π.ker, MulAut.conjNormal e z = ⟨_, h6⟩ * MulAut.conjNormal e1 z * ⟨_, h6⟩⁻¹ :=
    fun z => Subtype.ext (by simp [mul_assoc])
  intro l l' hl hl'
  simp only [h7, ActionOnDouble.phi_conj p hl, ActionOnDouble.phi_conj p hl']
  exact h1 l l' hl hl'

theorem chi_on_H2_open_iff_inertia (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker} (hO : isInertiaSectionConjugation p π Γ ρ) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup π.ker)) : H2O p ρ a b 1 ↔ H2I p π a b := by
  obtain ⟨s, -, hs, hρ⟩ := hO
  have e0 : ∀ σ : InertiaOfOpenSubgroup p Γ, ρ σ = MulAut.conjNormal (s σ) := fun σ =>
    MulEquiv.ext fun f => Subtype.ext (by rw [hρ, MulAut.conjNormal_apply])
  have e1 : ∀ σ : InertiaOfOpenSubgroup p Γ, MarkedGraphOfGroups.chE π (s σ) = ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) := fun σ => by
    rw [zpow_one, MarkedGraphOfGroups.chE, hs]; rfl
  refine ⟨fun ⟨H1, h1, _, h3⟩ => ?_, fun ⟨U, h1, h2⟩ => ?_⟩
  · obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 h1
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hΩ (by
      change (1 : padicInertiaSubgroup p) ∈ Subtype.val ⁻¹' Ω
      rw [eΩ]; exact H1.one_mem)
    refine ⟨U.toSubgroup, U.isOpen, fun e he hi => ?_⟩
    let σ : InertiaOfOpenSubgroup p Γ := ⟨⟨π e, hi⟩, (π e).2⟩
    have h4 : π (s σ) = π e := Subtype.ext (hs σ)
    have h5 := h3 σ (by
      change (σ : padicInertiaSubgroup p) ∈ (H1 : Set (padicInertiaSubgroup p))
      rw [← eΩ]; exact hU he)
    rw [e0, ← e1, MarkedGraphOfGroups.chE, h4] at h5
    exact ex_inner h4 h5
  · refine ⟨U.comap (padicInertiaSubgroup p).subtype ⊓ InertiaOfOpenSubgroup p Γ, (h1.preimage continuous_subtype_val).inter (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ),
      inf_le_right, fun σ hσ => ?_⟩
    rw [e0, ← e1]
    exact h2 (s σ) (by rw [hs]; exact hσ.1) (by rw [hs]; exact (σ : padicInertiaSubgroup p).2)

theorem ex_h2i (hH : H2ConditionOpenSubgroup p) : InertiaChiOnH2Iff p := by
  intro hp Γ E _ _ _ _ _ _ π g a b ⟨hΓ, hπ, hs, hP, hS, hW⟩
  obtain ⟨ρ, hO, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hs hP
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  have hfd : ∀ U : Subgroup π.ker, IsOpen (U : Set π.ker) → FiniteDimensional ℂ_[p] (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms p U) :=
    fun U hU => AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent.finiteDimensional_continuousHom_of_isOpen (AbsoluteGrothendieck.ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hP hS) U hU
  have h := hH _ π.ker ρ g a b ⟨hp, InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ, hP, ⟨g, a, b, hS⟩, inertiaSection_action p π Γ ρ hO,
    lc_g1 p π Γ hΓ hπ hfd ρ hO hW⟩ hS (weights_zero_one_of_inertia_section p hp π Γ hΓ hπ hfd ρ hO hW)
  have k : W1E p π ↔ H2I p π a b :=
    ⟨fun h1 => (chi_on_H2_open_iff_inertia hΓ hO a b).1 (h.1 (ex_w1 hΓ hO h1)),
      fun h1 => weight_one_extension_of_weight_one hp hΓ hπ hfd hO hW (h.2 ((chi_on_H2_open_iff_inertia hΓ hO a b).2 h1))⟩
  exact ⟨k, fun h1 => ⟨hΓ, hπ, hs, hP, hS, k.1 h1, hW⟩, fun h1 => k.2 h1.2.2.2.2.2.1⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
