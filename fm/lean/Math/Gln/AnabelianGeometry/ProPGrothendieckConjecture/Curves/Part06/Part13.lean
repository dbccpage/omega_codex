import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.ReductionOverDisc
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Nonvanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.AutomorphismShift

noncomputable section
namespace ProPGrothendieck.CurveTowers.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor IsPrincipalDivisorOf IsArtinSchreierCurve)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F L : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Field L] [Algebra Ω F] [Algebra κ L]
  {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ} (x w : F) (x₀ w₀ : L) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n)
def componentAddHom : PtL a L →+ CoverHom E S := AddMonoidHom.mk' (fun u => modelPointPartHom x w x₀ w₀ X E u i) fun u v => by
  refine Uc_unique Pf.hG3 Pf.hY0 Pf.hU0 X E i (modelPointPartHom_spec x w x₀ w₀ X E _ i) ?_
  have e : modelPointOnPart M a x w x₀ w₀ (u + v) i = modelPointOnPart M a x w x₀ w₀ u i + modelPointOnPart M a x w x₀ w₀ v i := by
    unfold modelPointOnPart
    split_ifs
    · exact pointMap_add a _ u v
    · exact (add_zero _).symm
  rw [e]
  exact Uc_add₂ Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 X E i (modelPointPartHom_spec x w x₀ w₀ X E _ i) (modelPointPartHom_spec x w x₀ w₀ X E _ i)
theorem componentAddHom_apply (u : PtL a L) : componentAddHom x w x₀ w₀ X E i u = modelPointPartHom x w x₀ w₀ X E u i := rfl
theorem componentAddHom_constant_eq_zero (c : Pt a) : componentAddHom x w x₀ w₀ X E i (ct a c) = 0 := by
  rw [componentAddHom_apply]
  refine Uc_unique Pf.hG3 Pf.hY0 Pf.hU0 X E i (modelPointPartHom_spec x w x₀ w₀ X E _ i) ?_
  unfold modelPointOnPart
  split_ifs
  · rw [PadicSections.G.LtL_T1_B.map_constantPoint]
    exact Uc_ct_zero Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 X E i c
  · exact Uc_zero_zero Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 X E i
theorem componentAddHom_mem (u : PtL a L) : componentAddHom x w x₀ w₀ X E i u ∈ InducedHomLattice X E := by
  rw [componentAddHom_apply]
  exact AddSubgroup.subset_closure ⟨i, _, modelPointPartHom_spec x w x₀ w₀ X E u i⟩
theorem componentAddHom_inertial_transport {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B) (hg : IntermediateField.adjoin κ {x₀, w₀} = ⊤) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l)
    (t : (End ℚ_[l] E.toSv.Z)ˣ) (hs : OnK s g) (hj : ∀ c, b.j (g c) = σ (b.j c)) (hW : IsInverseFrobeniusPowerLift k σ 0) (ht : s.σ M.t = M.t)
    (hL : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ 0) ρ t.1.toAddMonoidHom) (φ : L →ₐ[κ] L) (h : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e) (hk : ∀ y, s.σ y ∈ M.V i ↔ y ∈ M.V i)
    (hφ : ∀ e, mapsCoordinatesToReductions M x w x₀ w₀ i e → e (φ x₀) = M.red i (s.σ x) ∧ e (φ w₀) = M.red i (s.σ w))
    {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : U →ₗ[ℚ_[l]] S.Z) (hι : CoverInclusionCondition X T ι) (v v' : U) (hv : v'.1 = ms T s v) (u : PtL a L) :
    componentAddHom x w x₀ w₀ X E i (H.mp a φ u) (ι v') = t.1 (componentAddHom x w x₀ w₀ X E i u (ι v)) := by
  have he : PreservesIntegralConstants b M.t s.σ := preservesIntegralConstants_of_OnK_of_Iso hs hj hW.1 ht
  have hκ : ∀ c c' : b.O, s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1 → b.r c = b.r c' := by
    intro c c' hc
    have h1 : c'.1 = g c.1 := (algebraMap Ω F).injective (by rw [← hc, hs])
    have h2 : ‖b.j (c' - c : b.O)‖ < 1 := by
      have := hW.2.2 (b.j c.1) ((b.ok.2.2.1 c.1).1 c.2)
      simp only [pow_zero, pow_one] at this
      push_cast; rw [map_sub, h1, hj]; exact this
    have := residue_eq_zero_of_norm_lt_one₄ b (c' - c) h2
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  refine Exists.elim (isInducedByPoint_transport_comp_comm Pf.hU5 Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 E Y X s g σ t hs hj hW ht hL he hκ) fun s' hs' => ?_
  have hIn := hs'.1
  have hJ := hs'.2
  have hsv : s' (ι v) = ι v' := by
    have h1 := hIn _ _ (hι v)
    have e : (Pic.push s ∘ fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) = fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v'.1) := by
      funext n
      rw [Function.comp_apply, PadicSections.G.EquivariantMatrixRingMap.spec T, map_smul, hv]
    rw [e] at h1
    ext n
    exact Exists.elim (h1 n) fun _ e1 => Exists.elim (hι v' n) fun _ e2 => e1.trans e2.symm
  have hsp := sourceComponent_spec M s.σ he
  have fx : SourceComponent M s.σ he i = i := M.ff.2.2.1 (by
    ext z
    rw [← hk z, hsp i (s.σ z), RingEquiv.symm_apply_apply])
  have pe : ∀ e, mapsCoordinatesToReductions M x w x₀ w₀ i e → mapsCoordinatesToReductions M x w x₀ w₀ (SourceComponent M s.σ he i)
      ((ComponentResidueAlgEquiv M s.σ he hκ _ i (hsp i)).symm.toAlgHom.comp (e.comp φ)) := by
    intro e h
    have r : ∀ y, (ComponentResidueAlgEquiv M s.σ he hκ _ i (hsp i)).symm (M.red i (s.σ y)) = M.red (SourceComponent M s.σ he i) y := fun y => by
      rw [AlgEquiv.symm_apply_eq, componentResidueAlgEquiv_apply, red_map_eq_componentResidueFieldEquiv M s.σ _ i (hsp i)]
    exact ⟨(congrArg _ (hφ e h).1).trans (r x), (congrArg _ (hφ e h).2).trans (r w)⟩
  have tr : (ComponentPointTransport M a s he hκ ⟨i, modelPointOnPart M a x w x₀ w₀ (H.mp a φ u) i⟩).2 = modelPointOnPart M a x w x₀ w₀ u (SourceComponent M s.σ he i) := by
    show H.mp a (ComponentResidueAlgEquiv M s.σ he hκ _ i (hsp i)).symm.toAlgHom (modelPointOnPart M a x w x₀ w₀ (H.mp a φ u) i) = _
    unfold modelPointOnPart
    have h1 := pe _ h.choose_spec
    have h' : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ (SourceComponent M s.σ he i) e := ⟨_, h1⟩
    rw [dif_pos h, dif_pos h', LtL_E2_E.mp_comp, LtL_E2_E.mp_comp, AlgHom.comp_assoc,
      algHom_ext_of_adjoin_pair_eq_top hg _ _ (h1.1.trans h'.choose_spec.1.symm) (h1.2.trans h'.choose_spec.2.symm)]
  have one := hJ ⟨i, modelPointOnPart M a x w x₀ w₀ (H.mp a φ u) i⟩ (modelPointPartHom x w x₀ w₀ X E (H.mp a φ u) i) (modelPointPartHom x w x₀ w₀ X E u (SourceComponent M s.σ he i))
    (modelPointPartHom_spec x w x₀ w₀ X E _ i) (by rw [tr]; exact modelPointPartHom_spec x w x₀ w₀ X E _ _)
  have key : ∀ (V W : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid W] [Module ℚ_[l] W] (t : W →ₗ[ℚ_[l]] W) (s' : V →ₗ[ℚ_[l]] V)
      (A A' A₁ B B₁ : V →ₗ[ℚ_[l]] W) (p q : V), t ∘ₗ A' = B ∘ₗ s' → A' = A → A₁ = A → B₁ = B → s' p = q → B₁ q = t (A₁ p) := by
    intro V W _ _ _ _ t s' A A' A₁ B B₁ p q h1 h2 h3 h4 h5
    rw [h4, h3, ← h2, ← h5]
    exact (LinearMap.congr_fun h1 p).symm
  exact @key _ _ (_) (_) (_) (_) _ _ _ _ _ _ _ _ _ one (congrArg (modelPointPartHom x w x₀ w₀ X E u) fx) (componentAddHom_apply x w x₀ w₀ X E i u)
    (componentAddHom_apply x w x₀ w₀ X E i (H.mp a φ u)) hsv
end
theorem mem_of_valuation_sub_lt_one {F : Type} [Field F] (P : ValuationSubring F) {y z : F} (hz : z ∈ P) (h : P.valuation (y - z) < 1) : y ∈ P := by
  simpa using add_mem ((P.valuation_le_one_iff _).1 h.le) hz
theorem inertial_apply_mem_iff {F : Type} [Field F] (P : ValuationSubring F) (s : F ≃+* F) (h : ∀ a ∈ P, P.valuation (s a - a) < 1) (y : F) : s y ∈ P ↔ y ∈ P := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => mem_of_valuation_sub_lt_one P m (h y m)⟩
  have y0 : y ≠ 0 := fun e => n (e ▸ zero_mem P)
  have l : P.valuation y⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (not_le.1 fun k => n ((P.valuation_le_one_iff _).1 k))
  have l2 := P.valuation.map_add_lt (h _ ((P.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, map_inv₀, map_inv₀] at l2
  exact absurd l2 (not_lt.2 ((one_le_inv₀ (by simpa [pos_iff_ne_zero] using y0)).2 ((P.valuation_le_one_iff _).2 m)))
theorem apply_mem_iff_of_pow_eq_one {F : Type} [Field F] (P : ValuationSubring F) (s : F ≃+* F) {n : ℕ} (n0 : n ≠ 0) (e : s ^ n = 1) (h : ∀ a ∈ P, s a ∈ P) (y : F) : s y ∈ P ↔ y ∈ P := by
  refine ⟨fun m => ?_, h y⟩
  have : ∀ j : ℕ, (s ^ (j + 1)) y ∈ P := fun j => by
    induction j with
    | zero => simpa using m
    | succ j i => rw [pow_succ']; exact h _ i
  have := this (n - 1)
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero n0), e] at this
theorem red_eq_red_add_natCast {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n) {y z : F} (n : ℕ) (hz : z ∈ M.V i)
    (h : (M.V i).valuation (y - z - n) < 1) : M.red i y = M.red i z + n := by
  have hy : y ∈ M.V i := mem_of_valuation_sub_lt_one _ (add_mem hz (natCast_mem _ n)) (by rwa [← sub_sub])
  have := (residue_eq_zero_iff_valuation_lt_one₃ M i (⟨y, hy⟩ - ⟨z, hz⟩ - n)).2 h
  rw [map_sub, map_sub, map_natCast, ← reduction_coe_eq_residue, ← reduction_coe_eq_residue, sub_sub, sub_eq_zero] at this
  exact this
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F L : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [Field L] [Algebra κ L] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k₀ k : FinitePadicSubfield l}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} (c : AbsoluteGenusZero.N.Lc τ T Λ M) {x w : F} {x₀ w₀ : L} {i : Fin M.n}
set_option maxHeartbeats 1000000 in
theorem componentAddHom_equivariant (C : Cy l (Au l) Λ.E.toSv.Z) (hI : Λ.IsCompatibleCyclotomicDatum k₀ C) (hg : IntermediateField.adjoin κ {x₀, w₀} = ⊤) (h : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e) (xm : x ∈ M.V i) (wm : w ∈ M.V i)
    (u : PtL a L) (σ : Au l) (hσ : σ ∈ C.I) (s : ConstantPreservingAut₃ Ω F) (o : AutLiesOver b s σ) (st : s.σ M.t = M.t) (iu : AutomorphismPlaceCondition s (M.V i)) (v v' : c.U) (hv : v'.1 = ms T s v) :
    componentAddHom x w x₀ w₀ c.X Λ.E i u (c.ι v') = C.t σ (componentAddHom x w x₀ w₀ c.X Λ.E i u (c.ι v)) := by
  obtain ⟨g, hs, hj⟩ := o
  have hi := (hI.2.2 σ).2.1.1 hσ
  have z0 : (fun c => σ c ^ l ^ 0) = ⇑σ := by funext c; simp
  obtain ⟨t, ht⟩ := exists_unit_eq_boundedHomSpace_action C hσ
  have hL : Λ.E.C.LiftsCoefficientMap Λ.E.C (fun c => σ c ^ l ^ 0) Λ.ρ t.1.toAddMonoidHom := by
    rw [z0, ht]; exact (hI.2.2 σ).2.2.2 hσ
  have rd : ∀ y ∈ M.V i, M.red i (s.σ y) = M.red i y := fun y m => by simpa using red_eq_red_add_natCast M i 0 m (by simpa using iu y m)
  have := componentAddHom_inertial_transport x w x₀ w₀ c.X Λ.E i Λ.Y hg s g σ t hs hj ⟨hi.1.1, hI.1.2 σ hi.1, fun c hc => by simpa using hi.2 c hc⟩ st hL (AlgHom.id κ L) h (inertial_apply_mem_iff _ _ iu)
    (fun e h => ⟨by rw [rd x xm]; exact h.1, by rw [rd w wm]; exact h.2⟩) c.ι c.ok.2.1 v v' hv u
  rwa [pointMap_id₂, ht] at this
set_option maxHeartbeats 1000000 in
theorem componentAddHom_apply_eq_zero_of_fixed (hg : IntermediateField.adjoin κ {x₀, w₀} = ⊤) (h : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e) (z : ConstantPreservingAut₃ Ω F) (hD : IsCommutingOrderPrimeAut τ M.t k z) (hT : IsOnePartOverDisc b z x w (M.V i))
    (s₀ : L →ₐ[κ] L) (sx : s₀ x₀ = x₀) (sw : s₀ w₀ = w₀ + 1) (u : PtL a L) (cu : ¬ IsNonconstantPoint a (∑ i ∈ Finset.range l, H.mp a (s₀ ^ i) u)) (v : c.U) (hv : ms T z v = v) :
    componentAddHom x w x₀ w₀ c.X Λ.E i u (c.ι v) = 0 := by
  obtain ⟨-, wm, -, zx, zw, zk⟩ := hT
  have hφ : ∀ e, mapsCoordinatesToReductions M x w x₀ w₀ i e → e (s₀ x₀) = M.red i (z.σ x) ∧ e (s₀ w₀) = M.red i (z.σ w) := fun e h => ⟨by rw [sx, zx, h.1], by
    rw [sw, red_eq_red_add_natCast M i 1 wm (by simpa using zw), map_add, map_one, h.2, Nat.cast_one]⟩
  have st := componentAddHom_inertial_transport x w x₀ w₀ c.X Λ.E i Λ.Y hg z 1 1 1 hD.1 (fun _ => rfl) (Wm_one_zero k) hD.2.2.1 (Lf_one₂ Pf.hN1 Λ.E) s₀ h
    (apply_mem_iff_of_pow_eq_one _ _ (Fact.out : l.Prime).ne_zero hD.2.1 zk) hφ c.ι c.ok.2.1 v v hv.symm
  simp only [Units.val_one, Module.End.one_apply] at st
  exact apply_eq_zero_of_orbit_sum_constant a (componentAddHom x w x₀ w₀ c.X Λ.E i) (c.ι v) s₀ (componentAddHom_constant_eq_zero x w x₀ w₀ c.X Λ.E i) st u cu
end
set_option maxHeartbeats 1000000 in
theorem q7_holds : Q7 := by
  intro l _ Ω κ F _ _ _ _ b a ε k₁ τ T hl hS hA k₀ k Λ C M c z x w i hI hD hT
  have xm : x ∈ M.V i := by
    have := hT.1.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at this
    exact (ValuationSubring.valuation_le_one_iff _ _).1 this.le
  obtain ⟨tw, eq⟩ := reduction_transcendental_artinSchreier M i hT.1 hT.2.1 hT.2.2.1
  obtain ⟨L, _, _, x₀, w₀, e₀, h, p₀⟩ := exists_artinSchreier_model_field M hl i tw eq
  obtain ⟨s₀, u, sx, sw, nu, cu⟩ := as_holds l κ L a ε x₀ w₀ hS ((Pf.hM0 l Ω F).2 κ b).2.1 h
  refine ⟨_, comp_inclusion_mem_lattice c (componentAddHom_mem x w x₀ w₀ c.X Λ.E i u), fun h0 => ?_, fun v hv => ?_, fun σ hσ s o st iu v v' hv => ?_⟩
  · refine nz_holds l Ω κ F b a ε k₁ τ T hl hS hA k Λ M c (Pi.single i (modelPointOnPart M a x w x₀ w₀ u i)) (Pi.single i (componentAddHom x w x₀ w₀ c.X Λ.E i u)) (fun j => ?_) ?_ i ?_
    · obtain rfl | n := eq_or_ne j i
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        exact modelPointPartHom_spec x w x₀ w₀ c.X Λ.E u j
      · rw [Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]
        exact Uc_zero_zero Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 c.X Λ.E j
    · rw [Fintype.sum_pi_single']
      exact h0
    rw [Pi.single_eq_same]
    unfold modelPointOnPart
    rw [dif_pos ⟨e₀, p₀⟩]
    exact pointMap_nonconstant a _ nu
  · rw [LinearMap.comp_apply]
    exact componentAddHom_apply_eq_zero_of_fixed c h.2.2.2.2.2.1 ⟨e₀, p₀⟩ z hD hT s₀ sx sw u cu v hv
  · rw [LinearMap.comp_apply, LinearMap.comp_apply]
    exact componentAddHom_equivariant c C hI h.2.2.2.2.2.1 ⟨e₀, p₀⟩ xm hT.2.1 u σ hσ s o st iu v v' hv
end ProPGrothendieck.CurveTowers.L
