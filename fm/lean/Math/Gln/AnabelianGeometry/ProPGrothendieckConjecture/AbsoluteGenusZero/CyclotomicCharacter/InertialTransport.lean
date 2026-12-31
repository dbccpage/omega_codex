import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor IsPrincipalDivisorOf IsArtinSchreierCurve)
open scoped Classical
section
variable {κ L L' : Type} [Field κ] [Field L] [Field L'] [Algebra κ L] [Algebra κ L'] (a : κ)
theorem pointMap_add (e : L →ₐ[κ] L') (u v : PtL a L) : H.mp a e (u + v) = H.mp a e u + H.mp a e v :=
  LtL_existsEquivariantCorrespondence_im_add e.toRingHom (e.commutes a) u v
theorem pointMap_nonconstant (e : L →ₐ[κ] L') {u : PtL a L} (h : IsNonconstantPoint a u) : IsNonconstantPoint a (H.mp a e u) := by
  rintro ⟨P, hP⟩
  refine h ⟨P, ?_⟩
  have h1 : H.mp a e (u - ct a P) = 0 := by
    have := pointMap_add a e (u - ct a P) (ct a P)
    rw [sub_add_cancel, PadicSections.G.LtL_T1_B.map_constantPoint, hP] at this
    exact (add_eq_right.1 this.symm)
  have h2 : ∀ v : PtL a L, H.mp a e v = 0 → v = 0 := by
    rintro (_ | ⟨x, y, h⟩) hv
    · rfl
    · obtain ⟨h', e'⟩ := LtL_E2_E.mp_some a e h
      rw [e'] at hv
      cases hv
  exact (sub_eq_zero.1 (h2 _ h1)).symm
theorem algHom_ext_of_adjoin_pair_eq_top {x w : L} (h : IntermediateField.adjoin κ {x, w} = ⊤) (e e' : L →ₐ[κ] L') (hx : e x = e' x) (hw : e w = e' w) : e = e' := by
  ext y
  have hy : y ∈ IntermediateField.adjoin κ {x, w} := h ▸ IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [e.commutes, e'.commutes]
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | inv p _ hp => rw [map_inv₀, map_inv₀, hp]
  | mul p q _ _ hp hq => rw [map_mul, map_mul, hp, hq]
end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F L : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Field L] [Algebra Ω F] [Algebra κ L]
  {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (a : κ) {ε : ℤˣ} (x w : F) (x₀ w₀ : L)
def mapsCoordinatesToReductions (i : Fin M.n) (e : L →ₐ[κ] M.Fb i) : Prop := e x₀ = M.red i x ∧ e w₀ = M.red i w
def modelPointOnPart (u : PtL a L) (i : Fin M.n) : PtL a (M.Fb i) := if h : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e then H.mp a h.choose u else 0
variable {M a} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε)
def modelPointPartHom (u : PtL a L) (i : Fin M.n) : CoverHom E S := CoverHomOfPoint Pf.hG3 Pf.hY0 Pf.hU0 X E ⟨i, modelPointOnPart M a x w x₀ w₀ u i⟩
theorem modelPointPartHom_spec (u : PtL a L) (i : Fin M.n) : IsInducedByPoint X E i (modelPointOnPart M a x w x₀ w₀ u i) (modelPointPartHom x w x₀ w₀ X E u i) :=
  isInducedByPoint_coverHomOfPoint Pf.hG3 Pf.hY0 Pf.hU0 X E ⟨i, modelPointOnPart M a x w x₀ w₀ u i⟩
def modelPointHom : PtL a L →+ CoverHom E S := AddMonoidHom.mk' (fun u => ∑ i, modelPointPartHom x w x₀ w₀ X E u i) fun u v => by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Uc_unique Pf.hG3 Pf.hY0 Pf.hU0 X E i (modelPointPartHom_spec x w x₀ w₀ X E _ i) ?_
  have e : modelPointOnPart M a x w x₀ w₀ (u + v) i = modelPointOnPart M a x w x₀ w₀ u i + modelPointOnPart M a x w x₀ w₀ v i := by
    unfold modelPointOnPart
    split_ifs
    · exact pointMap_add a _ u v
    · exact (add_zero _).symm
  rw [e]
  exact Uc_add₂ Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 X E i (modelPointPartHom_spec x w x₀ w₀ X E _ i) (modelPointPartHom_spec x w x₀ w₀ X E _ i)
theorem modelPointHom_eq_sum (u : PtL a L) : modelPointHom x w x₀ w₀ X E u = ∑ i, modelPointPartHom x w x₀ w₀ X E u i := rfl
theorem modelPointHom_const (c : Pt a) : modelPointHom x w x₀ w₀ X E (ct a c) = 0 := by
  rw [modelPointHom_eq_sum]
  refine Finset.sum_eq_zero fun i _ => Uc_unique Pf.hG3 Pf.hY0 Pf.hU0 X E i (modelPointPartHom_spec x w x₀ w₀ X E _ i) ?_
  unfold modelPointOnPart
  split_ifs
  · rw [PadicSections.G.LtL_T1_B.map_constantPoint]
    exact Uc_ct_zero Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 X E i c
  · exact Uc_zero_zero Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 X E i
theorem modelPointHom_mem_lattice (u : PtL a L) : modelPointHom x w x₀ w₀ X E u ∈ InducedHomLattice X E := by
  rw [modelPointHom_eq_sum]
  exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨i, _, modelPointPartHom_spec x w x₀ w₀ X E u i⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem modelPointHom_inertial_transport {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B) (hg : IntermediateField.adjoin κ {x₀, w₀} = ⊤) (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l)
    (t : (End ℚ_[l] E.toSv.Z)ˣ) (hs : OnK s g) (hj : ∀ c, b.j (g c) = σ (b.j c)) (hW : IsInverseFrobeniusPowerLift k σ 0) (ht : s.σ M.t = M.t)
    (hL : E.C.LiftsCoefficientMap E.C (fun c => σ c ^ l ^ 0) ρ t.1.toAddMonoidHom) (φ : L →ₐ[κ] L)
    (hφ : ∀ i e, mapsCoordinatesToReductions M x w x₀ w₀ i e → e (φ x₀) = M.red i (s.σ x) ∧ e (φ w₀) = M.red i (s.σ w))
    {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} (ι : U →ₗ[ℚ_[l]] S.Z) (hι : CoverInclusionCondition X T ι) (v v' : U) (hv : v'.1 = ms T s v) (u : PtL a L) :
    modelPointHom x w x₀ w₀ X E (H.mp a φ u) (ι v') = t.1 (modelPointHom x w x₀ w₀ X E u (ι v)) := by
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
  obtain ⟨s', hIn, hJ⟩ := isInducedByPoint_transport_comp_comm Pf.hU5 Pf.hG3 Pf.hY0 Pf.hU0 Pf.hE2 E Y X s g σ t hs hj hW ht hL he hκ
  have hsv : s' (ι v) = ι v' := by
    have h1 := hIn _ _ (hι v)
    have e : (Pic.push s ∘ fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) = fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v'.1) := by
      funext n
      rw [Function.comp_apply, PadicSections.G.EquivariantMatrixRingMap.spec T, map_smul, hv]
    rw [e] at h1
    ext n
    obtain ⟨_, e1⟩ := h1 n
    obtain ⟨_, e2⟩ := hι v' n
    exact e1.trans e2.symm
  have hsp := sourceComponent_spec M s.σ he
  have inj : Injective (SourceComponent M s.σ he) := fun i i' h => M.ff.2.2.1 (by ext z; rw [hsp i, hsp i', h])
  have pe : ∀ i e, mapsCoordinatesToReductions M x w x₀ w₀ i e → mapsCoordinatesToReductions M x w x₀ w₀ (SourceComponent M s.σ he i)
      ((ComponentResidueAlgEquiv M s.σ he hκ _ i (hsp i)).symm.toAlgHom.comp (e.comp φ)) := by
    intro i e h
    have r : ∀ y, (ComponentResidueAlgEquiv M s.σ he hκ _ i (hsp i)).symm (M.red i (s.σ y)) = M.red (SourceComponent M s.σ he i) y := fun y => by
      rw [AlgEquiv.symm_apply_eq, componentResidueAlgEquiv_apply, red_map_eq_componentResidueFieldEquiv M s.σ _ i (hsp i)]
    exact ⟨(congrArg _ (hφ i e h).1).trans (r x), (congrArg _ (hφ i e h).2).trans (r w)⟩
  have back : ∀ i, (∃ e, mapsCoordinatesToReductions M x w x₀ w₀ (SourceComponent M s.σ he i) e) → ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e := by
    intro i hi
    have hm : Set.MapsTo (SourceComponent M s.σ he) {i | ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e} {i | ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e} := fun i ⟨e, h⟩ => ⟨_, pe i e h⟩
    obtain ⟨i', h1, h2⟩ := (((Set.toFinite _).injOn_iff_bijOn_of_mapsTo hm).1 inj.injOn).surjOn hi
    exact inj h2 ▸ h1
  have tr : ∀ i, (ComponentPointTransport M a s he hκ ⟨i, modelPointOnPart M a x w x₀ w₀ (H.mp a φ u) i⟩).2 = modelPointOnPart M a x w x₀ w₀ u (SourceComponent M s.σ he i) := by
    intro i
    show H.mp a (ComponentResidueAlgEquiv M s.σ he hκ _ i (hsp i)).symm.toAlgHom (modelPointOnPart M a x w x₀ w₀ (H.mp a φ u) i) = _
    unfold modelPointOnPart
    by_cases h : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e
    · have h1 := pe i _ h.choose_spec
      have h' : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ (SourceComponent M s.σ he i) e := ⟨_, h1⟩
      rw [dif_pos h, dif_pos h', LtL_E2_E.mp_comp, LtL_E2_E.mp_comp, AlgHom.comp_assoc,
        algHom_ext_of_adjoin_pair_eq_top hg _ _ (h1.1.trans h'.choose_spec.1.symm) (h1.2.trans h'.choose_spec.2.symm)]
    · rw [dif_neg h, dif_neg fun h' => h (back i h'), LtL_E2_E.mp_zero]
  have one : ∀ i, t.1 ∘ₗ modelPointPartHom x w x₀ w₀ X E u (SourceComponent M s.σ he i) = modelPointPartHom x w x₀ w₀ X E (H.mp a φ u) i ∘ₗ s' := fun i =>
    hJ ⟨i, modelPointOnPart M a x w x₀ w₀ (H.mp a φ u) i⟩ _ _ (modelPointPartHom_spec x w x₀ w₀ X E _ i) (by rw [tr i]; exact modelPointPartHom_spec x w x₀ w₀ X E _ _)
  rw [modelPointHom_eq_sum, modelPointHom_eq_sum, ← (Finite.injective_iff_bijective.1 inj).sum_comp (modelPointPartHom x w x₀ w₀ X E u), ← hsv, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (DFunLike.congr_fun (one i) (ι v)).symm
end
end ProPGrothendieck.AbsoluteGenusZero.N
