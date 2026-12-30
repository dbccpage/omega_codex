import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.InertialTransport

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor IsPrincipalDivisorOf IsArtinSchreierCurve)
open scoped Classical IntermediateField
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n)
theorem reduction_coe_eq_residue (y : M.V i) : M.red i y = M.R i y := by
  unfold GaussModel.red
  rw [dif_pos y.2]
theorem residue_eq_zero_iff_valuation_lt_one₃ (y : M.V i) : M.R i y = 0 ↔ (M.V i).valuation y < 1 := by
  have := (M.rd i).2.1
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff (M.R i), isUnit_iff_ne_zero, not_not]
theorem reduction_transcendental_artinSchreier {x w : F} (hx : LiesOverGaussPoint₂ b x (M.V i)) (hw : w ∈ M.V i) (h : (M.V i).valuation (w ^ l - w - x ^ 2) < 1) :
    Transcendental κ (M.red i w) ∧ M.red i w ^ l - M.red i w = M.red i x ^ 2 := by
  have xm : x ∈ M.V i := by
    have := hx.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this.le
  have e : M.red i w ^ l - M.red i w = M.red i x ^ 2 := by
    have := (residue_eq_zero_iff_valuation_lt_one₃ M i (⟨w, hw⟩ ^ l - ⟨w, hw⟩ - ⟨x, xm⟩ ^ 2)).2 h
    rw [map_sub, map_sub, map_pow, map_pow, ← reduction_coe_eq_residue, ← reduction_coe_eq_residue, sub_eq_zero] at this
    exact this
  refine ⟨fun ha => ?_, e⟩
  have h1 : IsAlgebraic κ (M.red i x) := IsAlgebraic.of_pow two_pos (e ▸ (ha.pow l).sub ha)
  obtain ⟨c, hc⟩ := (M.rd i).1.2.2 _ h1
  obtain ⟨c, rfl⟩ := b.ok.2.1 c
  have cm : algebraMap Ω F c ∈ M.V i := (hx.1 _).2 c.2
  have h2 : M.R i (⟨x, xm⟩ - ⟨_, cm⟩) = 0 := by
    rw [map_sub, (M.rd i).2.2.2 c cm, hc, ← reduction_coe_eq_residue, sub_self]
  exact absurd ((residue_eq_zero_iff_valuation_lt_one₃ M i _).1 h2) (not_lt.2 (hx.2 c c.2).ge)
theorem reduction_one_add_add_smul {w : F} {c : Ω} (hc : ‖b.j c‖ < 1) (h : M.red i w ≠ 0) : M.red i (1 + w + c • w) = M.red i w + 1 := by
  have hw : w ∈ M.V i := by
    by_contra n
    exact h (dif_neg n)
  have co : c ∈ b.O := (b.ok.2.2.1 c).2 hc.le
  have cm : algebraMap Ω F c ∈ M.V i := (algebraMap_mem_V_iff M i c).2 co
  have e : 1 + w + c • w = ((1 + ⟨w, hw⟩ + ⟨_, cm⟩ * ⟨w, hw⟩ : M.V i) : F) := by
    rw [Algebra.smul_def]; rfl
  rw [e, reduction_coe_eq_residue, map_add, map_add, map_mul, (M.rd i).2.2.2 ⟨c, co⟩ cm, residue_eq_zero_of_norm_lt_one₄ b ⟨c, co⟩ hc, map_zero, zero_mul, add_zero, map_one, ← reduction_coe_eq_residue, add_comm]
end
theorem adjoin_pair_generators_eq_top {κ L : Type} [Field κ] [Field L] [Algebra κ L] (x w : L) (x₀ w₀ : κ⟮x, w⟯) (hx : x₀.1 = x) (hw : w₀.1 = w) : IntermediateField.adjoin κ {x₀, w₀} = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_pair, hx, hw]
theorem pointMap_id₂ {κ L : Type} [Field κ] [Field L] [Algebra κ L] (a : κ) : ∀ v : PtL a L, H.mp a (AlgHom.id κ L) v = v := by
  rintro (_ | ⟨p, q, h⟩)
  · exact LtL_E2_E.mp_zero a _
  · exact (LtL_E2_E.mp_some a (AlgHom.id κ L) h).2
theorem apply_eq_zero_of_orbit_sum_constant {l : ℕ} [Fact l.Prime] {κ L Z W : Type} [Field κ] [Field L] [Algebra κ L] [AddCommGroup Z] [AddCommGroup W] [Module ℚ_[l] Z] [Module ℚ_[l] W] (a : κ)
    (J : PtL a L →+ Z →ₗ[ℚ_[l]] W) (z : Z) (s : L →ₐ[κ] L) (hc : ∀ P, J (ct a P) = 0) (st : ∀ u, J (H.mp a s u) z = J u z) (u : PtL a L)
    (cu : ¬ IsNonconstantPoint a (∑ i ∈ Finset.range l, H.mp a (s ^ i) u)) : J u z = 0 := by
  have pw : ∀ n : ℕ, J (H.mp a (s ^ n) u) z = J u z := by
    intro n
    induction n with
    | zero => exact congrArg (fun p => J p z) (pointMap_id₂ a u)
    | succ n ih =>
      rw [← ih, ← st (H.mp a (s ^ n) u), LtL_E2_E.mp_comp, pow_succ']
      rfl
  have h1 : J (∑ i ∈ Finset.range l, H.mp a (s ^ i) u) = 0 := by
    by_contra n
    exact cu fun h => h.elim fun P hP => n (hP ▸ hc P)
  have h2 := DFunLike.congr_fun h1 z
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun n _ => pw n, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ_[l], LinearMap.zero_apply] at h2
  exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem exists_artinSchreier_model_field (hl : l ≠ 2) (i₀ : Fin M.n) {x w : F} (tw : Transcendental κ (M.red i₀ w)) (eq : M.red i₀ w ^ l - M.red i₀ w = M.red i₀ x ^ 2) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (x₀ w₀ : L) (e : L →ₐ[κ] M.Fb i₀), IsArtinSchreierCurve (k := κ) l x₀ w₀ ∧ mapsCoordinatesToReductions M x w x₀ w₀ i₀ e := by
  obtain ⟨L, _, _, x₀, w₀, e₀, hg, p₀⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (x₀ w₀ : L) (e : L →ₐ[κ] M.Fb i₀),
      IntermediateField.adjoin κ {x₀, w₀} = ⊤ ∧ mapsCoordinatesToReductions M x w x₀ w₀ i₀ e :=
    ⟨κ⟮M.red i₀ x, M.red i₀ w⟯, inferInstance, inferInstance, ⟨_, IntermediateField.subset_adjoin _ _ (Or.inl rfl)⟩, ⟨_, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩,
      IntermediateField.val _, adjoin_pair_generators_eq_top _ _ _ _ rfl rfl, rfl, rfl⟩
  have tw₀ : Transcendental κ w₀ := fun h => tw (p₀.2 ▸ h.algHom e₀)
  have eq₀ : w₀ ^ l - w₀ = x₀ ^ 2 := e₀.injective (by
    show e₀ _ = e₀ _
    rw [map_sub, map_pow, map_pow, p₀.1, p₀.2, eq])
  exact ⟨L, _, _, x₀, w₀, e₀, ⟨Fact.out, hl, ((Pf.hM0 l Ω F).2 κ b).1, b.ok.1.2.1, tw₀, hg, eq₀⟩, p₀⟩
variable {M} {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R L B : Type} [NormedCommRing R] [Field L] [Algebra κ L] [NormedField B] [Algebra κ B]
  {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ} {x w : F} {x₀ w₀ : L} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (Y : TiltedEllipticCover E B)
  {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : U →ₗ[ℚ_[l]] S.Z)
include Y in
theorem q5_z (hι : CoverInclusionCondition X T ι) (h : IsArtinSchreierCurve (k := κ) l x₀ w₀) (z : ConstantPreservingAut₃ Ω F) (z1 : OnK z 1) (zt : z.σ M.t = M.t) (zx : z.σ x = x) {d : Ω} (hd : ‖b.j d‖ < 1) (zw : z.σ w = 1 + w + d • w)
    (s₀ : L →ₐ[κ] L) (sx : s₀ x₀ = x₀) (sw : s₀ w₀ = w₀ + 1) (u : PtL a L) (cu : ¬ IsNonconstantPoint a (∑ i ∈ Finset.range l, H.mp a (s₀ ^ i) u)) (v : U) (hv : ms T z v = v) :
    modelPointHom x w x₀ w₀ X E u (ι v) = 0 := by
  have w0 : w₀ ≠ 0 := fun h0 => h.2.2.2.2.1 (h0 ▸ isAlgebraic_zero)
  have hφ : ∀ i e, mapsCoordinatesToReductions M x w x₀ w₀ i e → e (s₀ x₀) = M.red i (z.σ x) ∧ e (s₀ w₀) = M.red i (z.σ w) := fun i e h => ⟨by rw [sx, zx, h.1], by
    rw [sw, zw, reduction_one_add_add_smul M i hd (by rw [← h.2]; exact (map_ne_zero e).2 w0), map_add, map_one, h.2]⟩
  have st := modelPointHom_inertial_transport x w x₀ w₀ X E Y h.2.2.2.2.2.1 z 1 1 1 z1 (fun _ => rfl) (Wm_one_zero k) zt (Lf_one₂ Pf.hN1 E) s₀ hφ ι hι v v hv.symm
  simp only [Units.val_one, Module.End.one_apply] at st
  exact apply_eq_zero_of_orbit_sum_constant a (modelPointHom x w x₀ w₀ X E) (ι v) s₀ (modelPointHom_const x w x₀ w₀ X E) st u cu
end
theorem exists_unit_eq_boundedHomSpace_action {l : ℕ} [Fact l.Prime] {G E : Type} [Group G] [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l G E) {σ : G} (hσ : σ ∈ C.I) : ∃ t : (End ℚ_[l] E)ˣ, t.1 = C.t σ :=
  ⟨⟨C.t σ, C.t σ⁻¹, by rw [← C.mul.2 _ hσ _ (inv_mem hσ), mul_inv_cancel, C.mul.1], by rw [← C.mul.2 _ (inv_mem hσ) _ hσ, inv_mul_cancel, C.mul.1]⟩, rfl⟩
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F L : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [Field L] [Algebra κ L] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k₀ k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : Lw b a ε k} (c : Lc τ T Λ M) {x w : F} {x₀ w₀ : L}
theorem comp_inclusion_mem_lattice {j : CoverHom Λ.E c.S} (h : j ∈ InducedHomLattice c.X Λ.E) : j ∘ₗ c.ι ∈ c.lat := by
  have h1 : j ∘ₗ c.ι ∈ MapSubgroupAlongEmbedding c.X Λ.E c.ι := AddSubgroup.subset_closure ⟨j, h, rfl⟩
  unfold Lc.lat
  exact Submodule.subset_span h1
set_option maxHeartbeats 1000000 in
theorem modelPointHom_equivariant_of_fixing (C : Cy l (Au l) Λ.E.toSv.Z) (hI : Λ.IsCompatibleCyclotomicDatum k₀ C) (hg : IntermediateField.adjoin κ {x₀, w₀} = ⊤) (u : PtL a L) (σ : Au l) (hσ : σ ∈ C.I) (s : ConstantPreservingAut₃ Ω F) (o : AutLiesOver b s σ)
    (st : s.σ M.t = M.t) (sx : s.σ x = x) (sw : s.σ w = w) (v v' : c.U) (hv : v'.1 = ms T s v) :
    modelPointHom x w x₀ w₀ c.X Λ.E u (c.ι v') = C.t σ (modelPointHom x w x₀ w₀ c.X Λ.E u (c.ι v)) := by
  obtain ⟨g, hs, hj⟩ := o
  have hi := (hI.2.2 σ).2.1.1 hσ
  have z0 : (fun c => σ c ^ l ^ 0) = ⇑σ := by funext c; simp
  obtain ⟨t, ht⟩ := exists_unit_eq_boundedHomSpace_action C hσ
  have hL : Λ.E.C.LiftsCoefficientMap Λ.E.C (fun c => σ c ^ l ^ 0) Λ.ρ t.1.toAddMonoidHom := by
    rw [z0, ht]; exact (hI.2.2 σ).2.2.2 hσ
  have := modelPointHom_inertial_transport x w x₀ w₀ c.X Λ.E Λ.Y hg s g σ t hs hj ⟨hi.1.1, hI.1.2 σ hi.1, fun c hc => by simpa using hi.2 c hc⟩ st hL (AlgHom.id κ L)
    (fun i e h => ⟨by rw [sx]; exact h.1, by rw [sw]; exact h.2⟩) c.ι c.ok.2.1 v v' hv u
  rwa [pointMap_id₂, ht] at this
end
set_option maxHeartbeats 1000000 in
theorem q5_of (nz : ZeroMapOnlyConstants) (as : ArtinSchreierMapConstantTrace) : Q5 := by
  intro l _ Ω κ F _ _ _ _ b a ε k₁ τ T hl hS hA k₀ k Λ C M c z x w hI hD hT hM
  obtain ⟨-, zx, ⟨d, hd, zw⟩, ⟨U, gU, wU⟩, hv⟩ := hT
  obtain ⟨i₀, rfl⟩ := hM U gU
  obtain ⟨tw, eq⟩ := reduction_transcendental_artinSchreier M i₀ gU wU (hv _ gU wU)
  obtain ⟨L, _, _, x₀, w₀, e₀, h, p₀⟩ := exists_artinSchreier_model_field M hl i₀ tw eq
  obtain ⟨s₀, u, sx, sw, nu, cu⟩ := as l κ L a ε x₀ w₀ hS ((Pf.hM0 l Ω F).2 κ b).2.1 h
  refine ⟨_, comp_inclusion_mem_lattice c (modelPointHom_mem_lattice x w x₀ w₀ c.X Λ.E u), fun h0 => ?_, fun v hv => ?_, fun σ hσ s o st sx sw v v' hv => ?_⟩
  · rw [modelPointHom_eq_sum] at h0
    refine nz l Ω κ F b a ε k₁ τ T hl hS hA k Λ M c _ _ (modelPointPartHom_spec x w x₀ w₀ c.X Λ.E u) h0 i₀ ?_
    unfold modelPointOnPart
    rw [dif_pos ⟨e₀, p₀⟩]
    exact pointMap_nonconstant a _ nu
  · rw [LinearMap.comp_apply]
    exact q5_z c.X Λ.E Λ.Y c.ι c.ok.2.1 h z hD.1 hD.2.2.1 zx hd zw s₀ sx sw u cu v hv
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact modelPointHom_equivariant_of_fixing c C hI h.2.2.2.2.2.1 u σ hσ s o st sx sw v v' hv
end ProPGrothendieck.AbsoluteGenusZero.N
