import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.SingleLevel.CoverClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.SingleLevel.CoverAsCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.OpenSubgroupQuotient

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem germMorphism_of_coverActions {F E F' E' F1 : Type} [Group F] [Group E] [Group F'] [Group E'] [Group F1] [TopologicalSpace F1]
    [IsTopologicalGroup F1] {ι : F →* E} {pr : E →* padicAbsGaloisGroup p} {ι' : F' →* E'} {pr' : E' →* padicAbsGaloisGroup p}
    {σ : padicAbsGaloisGroup p} {Θ : E ≃* E'} {φ : F ≃* F'} {N' : Subgroup E'} {N : Subgroup E}
    (hN : ∀ e : E, e ∈ N ↔ Θ e ∈ N') {q : N.comap ι →* F1} {q' : N'.comap ι' →* F1}
    (hk : ι'.range = pr'.ker) (hpr : ∀ e : E, pr' (Θ e) = σ * pr e * σ⁻¹) (hι : ∀ d : F, Θ (ι d) = ι' (φ d))
    (hs : Function.Surjective q')
    (hq : ∀ (u : N.comap ι) (u' : N'.comap ι'), (u' : F') = φ u → q u = q' u')
    {G1 G1' : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {ρ1' : G1' →* MulAut F1}
    (h : ∀ τ : G1, ∃ e ∈ N, pr e = τ ∧ ∀ u u' : N.comap ι, ι u' = e * ι u * e⁻¹ → q u' = ρ1 τ (q u))
    (h' : ∀ τ : G1', ∃ e ∈ N', pr' e = τ ∧ ∀ u u' : N'.comap ι', ι' u' = e * ι' u * e⁻¹ → q' u' = ρ1' τ (q' u)) :
    IsOpenOuterEquivariant p σ ρ1 ρ1' (MulEquiv.refl F1) := by
  refine ⟨⊤, isOpen_univ, fun τ τ' _ hτ => ?_⟩
  obtain ⟨e, a1, a2, a3⟩ := h τ
  obtain ⟨e', b1, b2, b3⟩ := h' τ'
  obtain ⟨d, hd⟩ : Θ e * e'⁻¹ ∈ ι'.range := by
    rw [hk, MonoidHom.mem_ker, map_mul, map_inv, hpr, a2, b2, hτ, mul_inv_cancel]
  have d1 : d ∈ N'.comap ι' := by
    rw [Subgroup.mem_comap, hd]
    exact N'.mul_mem ((hN e).1 a1) (N'.inv_mem b1)
  refine ⟨q' ⟨d, d1⟩, fun y => ?_⟩
  obtain ⟨w, rfl⟩ := hs y
  obtain ⟨w2, hw⟩ : e' * ι' w * e'⁻¹ ∈ ι'.range := by
    rw [hk]
    exact (MonoidHom.normal_ker pr').conj_mem _ (hk ▸ ⟨_, rfl⟩) _
  have w1 : w2 ∈ N'.comap ι' := by
    rw [Subgroup.mem_comap, hw]
    exact N'.mul_mem (N'.mul_mem b1 w.2) (N'.inv_mem b1)
  have hm : ∀ v : N'.comap ι', φ.symm v ∈ N.comap ι := fun v => by
    rw [Subgroup.mem_comap, hN, hι, φ.apply_symm_apply]
    exact v.2
  rw [MulEquiv.refl_apply, MulEquiv.refl_apply, ← b3 w ⟨w2, w1⟩ hw, ← map_inv, ← map_mul, ← map_mul,
    ← hq ⟨_, hm w⟩ w (by simp), ← hq ⟨_, hm (⟨d, d1⟩ * ⟨w2, w1⟩ * ⟨d, d1⟩⁻¹)⟩ _ (by simp)]
  refine (a3 _ _ (Θ.injective ?_)).symm
  rw [map_mul, map_mul, map_inv, hι, hι, φ.apply_symm_apply, φ.apply_symm_apply]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hd, hw]
  group

theorem levelIsomorphism_of_germIsomorphism {c : Prop} (hL : Lev_Cut p) (hI : IsomOverOpenSubgroupFromFields p c) : IsomTheoremAtOneLevel p c := by
  intro hp F _ _ _ _ _ _ E _ _ _ _ _ _ J C ι pr g F' _ _ _ _ _ _ E' _ _ _ _ _ _ J' C' ι' pr' g' σ Θ φ N'
    hC hcl hC' hcl' hc hΘ hpr hι hN'
  have c1 := hC.2.2.2.2.1
  have c2 := hC'.2.2.2.2.1
  have hφ : Continuous φ := by
    rw [(c2.1.isClosedEmbedding c2.2.1).isInducing.continuous_iff]
    exact (hΘ.comp c1.1).congr fun d => hι d
  have hφ' : Continuous φ.symm := (hφ.homeoOfEquivCompactToT2 (f := φ.toEquiv)).symm.continuous
  let N : Subgroup E := N'.comap Θ.toMonoidHom
  have hN : IsOpen (N : Set E) := hN'.preimage hΘ
  have hU : ∀ d : F, d ∈ N.comap ι ↔ φ d ∈ N'.comap ι' := fun d => by
    rw [Subgroup.mem_comap, Subgroup.mem_comap, Subgroup.mem_comap, ← hι]
    rfl
  obtain ⟨F1, _, _, _, _, _, _, q', hq'⟩ := (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p F' (N'.comap ι') (hN'.preimage c2.1)).1
  obtain ⟨q, hq, hqq⟩ := exists_maxProP_quotient_transport hq' φ hφ hφ' hU
  have d1 := hC.2.2.2.2.2.1
  have d2 := hC'.2.2.2.2.2.1
  obtain ⟨M1, _, _, _, _, _, S1, π1, i0, i, l1, l2, l3, l4, l5, -, -, l8⟩ :=
    hL C.M F C.S C.π (N.comap ι) F1 q d1.1 d1.2.1 d1.2.2 hcl (hN.preimage c1.1) hq
  obtain ⟨M1', _, _, _, _, _, S1', π1', i0', i', m1, m2, m3, m4, m5, -, m7, m8⟩ :=
    hL C'.M F' C'.S C'.π (N'.comap ι') F1 q' d2.1 d2.2.1 d2.2.2 hcl' (hN'.preimage c2.1) hq'
  have hv : identifiesOpenSubgroupField p C.π (N.comap ι) q π1 i := ⟨fun s => by rw [← l2, i0.commutes], l3, l4, l5⟩
  have hv' : identifiesOpenSubgroupField p C'.π (N'.comap ι') q' π1' i' := ⟨fun s => by rw [← m2, i0'.commutes], m3, m4, m5⟩
  obtain ⟨G1, ρ1, x, b, a, ε, k1, k2, k3⟩ := exists_cover_isCurve_over_openSubgroup hC hv hN l1
  obtain ⟨G1', ρ1', x', b', a', ε', n1, n2, n3⟩ := exists_cover_isCurve_over_openSubgroup hC' hv' hN' m1
  obtain ⟨⟨ψ, Ψ, s1, s2⟩, hun⟩ := hI hp G1 F1 ρ1 _ _ x M1 b S1 π1 a ε G1' F1 ρ1' _ _ x' M1' b' S1' π1' a' ε' σ
    (MulEquiv.refl F1) k2 n2 k1 n1 (hc.imp id fun k => Finset.card_pos.2 (m7 k))
    (l8 (hC.1.symm ▸ hC.2.2.2.1)) (m8 (hC'.1.symm ▸ hC'.2.2.2.1)) continuous_id
    (germMorphism_of_coverActions (fun _ => Iff.rfl) c2.2.2.2.2 hpr hι hq'.2.1 hqq k3 n3)
  refine ⟨⟨_, levelInducing_of_semilinear_inducing hv hv' hU hqq (eq_one_iff_mem_pResidual_of_maxProP hq') s1 s2⟩, fun Ψ1 Ψ2 t1 t2 z hz => ?_⟩
  obtain ⟨ψ1, u1, u2⟩ := exists_semilinear_inducing_of_levelInducing hv hv' hU hqq (eq_one_iff_mem_pResidual_of_maxProP hq') t1
  obtain ⟨ψ2, u3, u4⟩ := exists_semilinear_inducing_of_levelInducing hv hv' hU hqq (eq_one_iff_mem_pResidual_of_maxProP hq') t2
  simpa using hun _ _ _ _ u1 u2 u3 u4 ⟨_, symm_mem_kernelFixedField hv hU hqq (eq_one_iff_mem_pResidual_of_maxProP hq') hz⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
