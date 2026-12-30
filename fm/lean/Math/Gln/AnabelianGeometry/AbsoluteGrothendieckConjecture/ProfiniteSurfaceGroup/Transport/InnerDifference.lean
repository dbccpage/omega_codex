import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Transport.OpenStabiliser

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {M : Type} [Field M] [Algebra (Qb p) M]
  {F1 : Type} [Group F1] {KK : Type} [Field KK] [Algebra (Qb p) KK]
  {af : F1 →* RingAut KK} {D : Type} [Group D] [TopologicalSpace D]
  {pr : D →* padicAbsGaloisGroup p} {Φ : D →* RingAut KK} {κ : D →* MulAut F1}
  {j : M →ₐ[Qb p] KK} {ρ : GaM M →* F1} {θ0 : KK ≃+* CrossedProductExtension.Fx ρ} {ac : F1 →* RingAut (ProPCurveIsomorphisms.KernelFixedField₃ ρ)}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {s : G1 →* RingAut (AlgebraicClosure M)} {a : G1 →* RingAut M}
  {ρ1 : G1 →* MulAut F1}

theorem section_conj_inner_difference_aux (hAr : IsArithmeticSemilinearAction p af pr Φ) (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f))
    (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m)
    (hθ2 : ∀ (γ : GaM M) (z : KK), ((θ0 (af (ρ γ) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ (θ0 z : CrossedProductExtension.Fx ρ))
    (hs : Function.Surjective ρ) (ha : ProPCurveIsomorphisms.Acts ρ ac) (hinj : Function.Injective ac)
    (hf : ∀ (σ : G1) (z : M), s σ (algebraMap M _ z) = algebraMap M _ (a σ z)) (hCj : CurveSurfaceGroup.IsConjugationAction₂ p s ρ ρ1)
    (hS1 : ∀ (σ : G1) (c : Qb p), s σ (algebraMap M _ (algebraMap (Qb p) M c)) =
      algebraMap M _ (algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c)))
    {B0 : Finset M} (hB0 : ∀ (L : Type) [Field L] (g1 g2 : M →+* L),
      (∀ s : Qb p, g1 (algebraMap (Qb p) M s) = g2 (algebraMap (Qb p) M s)) → (∀ z ∈ B0, g1 z = g2 z) →
      ∀ z : M, g1 z = g2 z)
    (hsB : ∀ (σ : G1), ∀ z ∈ B0, s σ (algebraMap M _ z) = algebraMap M _ z)
    (σ : G1) (d1 : D) (hd1 : pr d1 = σ) (hB1 : ∀ z ∈ B0, Φ d1 (j z) = j z) :
    ∃ u : F1, ∀ v : F1, ρ1 σ v = u * κ d1 v * u⁻¹ := by
  have hag : ∀ m : M, ((θ0 (Φ d1 (j m)) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = s σ (algebraMap M _ m) := by
    refine hB0 (AlgebraicClosure M) (((CrossedProductExtension.Fx ρ).val.toRingHom.comp θ0.toRingHom).comp
      ((Φ d1 : KK ≃+* KK).toRingHom.comp j.toRingHom))
      ((s σ : AlgebraicClosure M ≃+* AlgebraicClosure M).toRingHom.comp (algebraMap M _)) (fun c => ?_) (fun z hz => ?_)
    · show ((θ0 (Φ d1 (j (algebraMap (Qb p) M c))) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) =
        s σ (algebraMap M _ (algebraMap (Qb p) M c))
      rw [j.commutes, hAr.2.2.1 d1 c, tr_lin hθ1, hS1, hd1]
      rfl
    · show ((θ0 (Φ d1 (j z)) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = s σ (algebraMap M _ z)
      rw [hB1 z hz, hθ1, hsB σ z hz]
      rfl
  have : IsAlgClosure (ProPCurveIsomorphisms.KernelFixedField₃ ρ) (AlgebraicClosure M) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M) _⟩
  let Φt : ProPCurveIsomorphisms.KernelFixedField₃ ρ ≃+* ProPCurveIsomorphisms.KernelFixedField₃ ρ := θ0.symm.trans ((Φ d1 : KK ≃+* KK).trans θ0)
  let H := IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) Φt
  have hH : ∀ w : ProPCurveIsomorphisms.KernelFixedField₃ ρ, (Φt w : AlgebraicClosure M) = H w := fun w =>
    (IsAlgClosure.equivOfEquiv_algebraMap _ _ Φt w).symm
  let γ : GaM M := AlgEquiv.ofRingEquiv (f := H.trans (s σ).symm) fun m => by
    show (s σ).symm (H (algebraMap M _ m)) = algebraMap M _ m
    rw [RingEquiv.symm_apply_eq]
    have e : algebraMap M (AlgebraicClosure M) m = ((algebraMap M (CrossedProductExtension.Fx ρ) m : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) := rfl
    rw [e, ← hH]
    show ((θ0 (Φ d1 (θ0.symm (algebraMap M (CrossedProductExtension.Fx ρ) m))) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = _
    rw [tr_sym hθ1, hag]
    rfl
  have hΦ : ∀ w : ProPCurveIsomorphisms.KernelFixedField₃ ρ, (Φt w : AlgebraicClosure M) = s σ (ac (ρ γ) w : AlgebraicClosure M) := fun w => by
    rw [hH, ha]
    exact (RingEquiv.apply_symm_apply (s σ) (H w)).symm
  have e1 : ∀ (g : F1) (w : ProPCurveIsomorphisms.KernelFixedField₃ ρ), Φt (ac g w) = ac (κ d1 g) (Φt w) := fun g w => by
    show θ0 (Φ d1 (θ0.symm (ac g w))) = ac (κ d1 g) (θ0 (Φ d1 (θ0.symm w)))
    rw [fieldEquiv_symm_action_comm hs ha hθ2, ← fieldEquiv_action_comm hs ha hθ2, ← hκ d1 g]
    show θ0 (Φ d1 (af g (θ0.symm w))) = θ0 (Φ d1 (af g ((Φ d1).symm (Φ d1 (θ0.symm w)))))
    rw [RingEquiv.symm_apply_apply]
  have hsw : ∀ w : ProPCurveIsomorphisms.KernelFixedField₃ ρ, s σ (w : AlgebraicClosure M) ∈ ProPCurveIsomorphisms.KernelFixedField₃ ρ := fun w => section_mem_kernelFixedField hf hCj σ w.2
  have key : ∀ g : F1, κ d1 g * ρ1 σ (ρ γ) = ρ1 σ (ρ γ) * ρ1 σ g := fun g => hinj (RingEquiv.ext fun w' => by
    obtain ⟨w, rfl⟩ : ∃ w : ProPCurveIsomorphisms.KernelFixedField₃ ρ, (⟨s σ w, hsw w⟩ : ProPCurveIsomorphisms.KernelFixedField₃ ρ) = w' :=
      ⟨⟨s σ⁻¹ w', section_mem_kernelFixedField hf hCj σ⁻¹ w'.2⟩, Subtype.ext (by
        change (s σ * s σ⁻¹) (w' : AlgebraicClosure M) = w'
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl)⟩
    have e2 : ac (ρ1 σ (ρ γ)) ⟨s σ w, hsw w⟩ = Φt w := Subtype.ext (by
      rw [hΦ, section_action_semiconj hf hCj hs ha])
    have m1 : ac (κ d1 g * ρ1 σ (ρ γ)) ⟨s σ w, hsw w⟩ = ac (κ d1 g) (ac (ρ1 σ (ρ γ)) ⟨s σ w, hsw w⟩) := by
      rw [map_mul]
      rfl
    have m2 : ac (ρ1 σ (ρ γ) * ρ1 σ g) ⟨s σ w, hsw w⟩ = ac (ρ1 σ (ρ γ * g)) ⟨s σ w, hsw w⟩ := by
      rw [map_mul (ρ1 σ)]
    have m3 : ac (ρ γ * g) w = ac (ρ γ) (ac g w) := by
      rw [map_mul]
      rfl
    apply Subtype.ext
    rw [m1, m2, e2, ← e1, hΦ, ← m3, section_action_semiconj hf hCj hs ha])
  refine ⟨(ρ1 σ (ρ γ))⁻¹, fun v => ?_⟩
  rw [show ρ1 σ v = (ρ1 σ (ρ γ))⁻¹ * (ρ1 σ (ρ γ) * ρ1 σ v) by group, ← key v]
  group

theorem section_conj_inner_difference [IsTopologicalGroup D] [CompactSpace D] (hAr : IsArithmeticSemilinearAction p af pr Φ)
    (hκ : ∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f)) (hi : Function.Injective af)
    (hθ1 : ∀ m : M, θ0 (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m)
    (hθ2 : ∀ (γ : GaM M) (z : KK), ((θ0 (af (ρ γ) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ (θ0 z : CrossedProductExtension.Fx ρ))
    (hs : Function.Surjective ρ) (ha : ProPCurveIsomorphisms.Acts ρ ac) (hinj : Function.Injective ac)
    (hf : ∀ (σ : G1) (z : M), s σ (algebraMap M _ z) = algebraMap M _ (a σ z)) (hCj : CurveSurfaceGroup.IsConjugationAction₂ p s ρ ρ1)
    (hS1 : ∀ (σ : G1) (c : Qb p), s σ (algebraMap M _ (algebraMap (Qb p) M c)) =
      algebraMap M _ (algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c)))
    {B0 : Finset M} (hB0 : ∀ (L : Type) [Field L] (g1 g2 : M →+* L),
      (∀ s : Qb p, g1 (algebraMap (Qb p) M s) = g2 (algebraMap (Qb p) M s)) → (∀ z ∈ B0, g1 z = g2 z) →
      ∀ z : M, g1 z = g2 z)
    (hsB : ∀ (σ : G1), ∀ z ∈ B0, s σ (algebraMap M _ z) = algebraMap M _ z)
    (hG1 : ∀ σ : G1, ∃ d1 : D, pr d1 = σ ∧ ∀ z ∈ B0, Φ d1 (j z) = j z) (σ : G1) (d : D) (hd : pr d = σ) :
    ∃ u : F1, ∀ v : F1, ρ1 σ v = u * κ d v * u⁻¹ := by
  obtain ⟨d1, h1, h2⟩ := hG1 σ
  obtain ⟨u, hu⟩ := section_conj_inner_difference_aux hAr hκ hθ1 hθ2 hs ha hinj hf hCj hS1 hB0 hsB σ d1 h1 h2
  obtain ⟨w, hw⟩ := exists_inner_of_projection_eq hAr hκ hi d1 d (h1.trans hd.symm)
  exact ⟨u * w, fun v => by rw [hu, hw]; group⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr
