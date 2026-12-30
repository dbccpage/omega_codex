import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.FiniteOrbits

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G PadicSections.G.LocalCurveModels IntermediateField
open PadicSections.G.ArtinSchreierPicard (IsArtinSchreierCurve)
open scoped Classical
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem as_shift {l : ℕ} {x w : F} (hA : IsArtinSchreierCurve (k := κ) l x w) : ∃ s : F ≃ₐ[κ] F, s x = x ∧ s w = w + 1 := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have := hA.2.2.2.1
  have : CharP F l := charP_of_injective_algebraMap (algebraMap κ F).injective l
  have : IsDomain (PadicSections.H.ArtinSchreierRing l κ) := PadicSections.H.artinSchreier_ring_isDomain l κ hA.2.1
  have hB : IsArtinSchreierCurve (k := κ) l x (w + 1) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hA
    refine ⟨h1, h2, h3, h4, fun h => h5 ?_, ?_, ?_⟩
    · have := (h.isIntegral.sub isIntegral_one).isAlgebraic
      rwa [add_sub_cancel_right] at this
    · rw [eq_top_iff, ← h6, adjoin_le_iff]
      intro z hz
      rcases hz with hz | hz
      · exact subset_adjoin _ _ (Or.inl hz)
      · have hz' : z = w := hz
        have h : w + 1 - 1 ∈ adjoin κ {x, w + 1} := sub_mem (subset_adjoin _ _ (Or.inr rfl)) (one_mem _)
        rw [add_sub_cancel_right] at h
        rw [hz']; exact h
    · rw [add_pow_char, one_pow, ← h7]; ring
  have hv : ∀ y, ((ArtinSchreierPicard.FunctionFieldMap.eqv hA).symm.trans (ArtinSchreierPicard.FunctionFieldMap.eqv hB)) (ArtinSchreierPicard.FunctionFieldMap.Phi hA y) = ArtinSchreierPicard.FunctionFieldMap.Phi hB y := fun y =>
    congrArg (ArtinSchreierPicard.FunctionFieldMap.eqv hB) ((ArtinSchreierPicard.FunctionFieldMap.eqv hA).symm_apply_apply y)
  refine ⟨AlgEquiv.ofRingEquiv (f := (ArtinSchreierPicard.FunctionFieldMap.eqv hA).symm.trans (ArtinSchreierPicard.FunctionFieldMap.eqv hB)) fun c => ?_, ?_, ?_⟩
  · have := hv (algebraMap κ _ c)
    rwa [ArtinSchreierPicard.FunctionFieldMap.Phi_k, ArtinSchreierPicard.FunctionFieldMap.Phi_k] at this
  · have := hv (PadicSections.H.ArtinSchreierBaseCoord l κ)
    rw [ArtinSchreierPicard.FunctionFieldMap.phi_artinSchreierBaseCoord, ArtinSchreierPicard.FunctionFieldMap.phi_artinSchreierBaseCoord] at this
    exact this
  · have := hv (PadicSections.H.ArtinSchreierRoot l κ)
    rw [ArtinSchreierPicard.FunctionFieldMap.Phi_s, ArtinSchreierPicard.FunctionFieldMap.Phi_s] at this
    exact this

theorem as_deg [IsAlgClosed κ] (hF : IsFunField κ F) (D : HDiv κ F) (k : ℕ) (hk : k ≠ 0)
    (h : k • (QuotientAddGroup.mk D : Pic κ F) = 0) : D.deg = 0 := by
  have hkD : (k : ℤ) • D ∈ Prin κ F := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul, natCast_zsmul]; exact h
  have := Pf.principalDivisorDegreeZero_holds₂ κ F hF _ hkD
  change degHom κ F ((k : ℤ) • D) = 0 at this
  rw [map_zsmul, smul_eq_mul] at this
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by exact_mod_cast h) hk
  · exact h

theorem artinSchreier_map_auxiliary {l : ℕ} {a : κ} {ε : ℤˣ} {x w : F} (hS : IsSupersingularParameter l ε a) (hb : PadicSections.V.IsAlgebraicOverFiniteField κ) (hA : IsArtinSchreierCurve (k := κ) l x w) :
    ∃ u : PtL a F, IsNonconstantPoint a u := by
  by_contra hn
  have hn' : ∀ u : PtL a F, ¬ IsNonconstantPoint a u := fun u hu => hn ⟨u, hu⟩
  have hl := hA.1
  have : Fact l.Prime := ⟨hl⟩
  have := hA.2.2.1
  have := hA.2.2.2.1
  have : ExpChar κ l := ExpChar.prime hl
  obtain ⟨hF, -, -, hpt, hga⟩ := (Pf.seventh_auxiliary_statement_holds l κ).2 F x w hA
  obtain ⟨s, hs, hx, hw⟩ := hga (iterateFrobeniusEquiv κ l 4)
  have hsc : ∀ c, s.σ (algebraMap κ F c) = algebraMap κ F (c ^ l ^ 4) := hs
  have hFo : IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * 2)) s := by
    refine ⟨hsc, fun z => ⟨⟨s.σ z, rfl⟩, ?_⟩⟩
    refine as_orb (κ := κ) (S := {x, w}) s.σ (fun c => ?_) ?_ z (hA.2.2.2.2.2.1 ▸ mem_top)
    · obtain ⟨m, hm, hcm⟩ := PadicSections.G.JacobianFrobeniusFixedField.orbit_fin hl c (hb c)
      refine ⟨m, hm, ?_⟩
      have hit : ∀ k : ℕ, ∀ c : κ, (s.σ ^ k) (algebraMap κ F c) = algebraMap κ F (c ^ (l ^ 4) ^ k) := by
        intro k
        induction k with
        | zero => intro c; simp
        | succ k ih =>
          intro c
          rw [pow_succ]; show (s.σ ^ k) (s.σ (algebraMap κ F c)) = _
          rw [hsc, ih, ← pow_mul, pow_succ' (l ^ 4) k]
      rw [hit, ← pow_mul, mul_comm 4 m, pow_mul, PadicSections.G.JacobianFrobeniusFixedField.pow_iter hcm 4]
    · intro z hz
      rcases hz with hz | hz
      · rw [hz]; exact hx
      · rw [show z = w from hz]; exact hw
  obtain ⟨c, hc⟩ := Pf.hB2 l 2 2 κ F a ε s (LtL_T2_G.constant_extension_self hl ‹_› ‹_› hb hF) Nat.prime_two hA.2.1.symm two_pos hS hFo
  have kill : ∀ (y : Pic κ F) (n : ℕ), 2 ^ n • y = 0 → 2 ^ c • y = 0 := by
    intro y n hy
    obtain ⟨y', h1, h2⟩ := hc y n hy fun u =>
      (Pf.hE2 κ F a hF hS.1 u).2.2.1 (hn' u) y (mem_p0_of_torsion hF y (2 ^ n) (Nat.one_le_two_pow) hy)
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y'
    have h3 := Pf.ninth_auxiliary_statement_holds l 1 κ F x w s _ hA hs hx hw (fun c => rfl) D (as_deg hF D _ (by positivity) h2)
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul] at h3
    have h4 : ((ε : ℤ) * l) ^ 2 = ((l ^ (2 * 1) : ℕ) : ℤ) := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [h]
    rw [h1, h4, natCast_zsmul]
    exact h3
  obtain ⟨V, ⟨hV, hV0⟩, -⟩ := hpt 0 0 (by simp [hl.ne_zero])
  obtain ⟨V', ⟨hV', hV1⟩, -⟩ := hpt 0 1 (by simp)
  have hne : V ≠ V' := by
    rintro rfl
    exact zero_ne_one (ArtinSchreierPicard.FiniteUniformizer.v_uniq hV0 hV1)
  obtain ⟨h1, h2⟩ := Pf.eighth_auxiliary_statement_holds l κ F x w hA V V' hV hV' hne
  obtain ⟨T⟩ := Pf.tb_holds₂ 2 κ F (Or.inr hb) hF (by exact_mod_cast hS.1.1)
  have h3 : 2 ^ 1 • (QuotientAddGroup.mk (Finsupp.single V 1 - Finsupp.single V' 1) : Pic κ F) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_one, smul_sub, Finsupp.smul_single, Finsupp.smul_single]
    exact h2
  obtain ⟨v, hv⟩ := T.rng _ 1 h3
  have h4 : 2 ^ c • T.b (((2 : ℚ_[2]) ^ c)⁻¹ • v) = T.b v := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2], smul_smul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have h5 := kill (T.b (((2 : ℚ_[2]) ^ c)⁻¹ • v)) (1 + c) (by rw [pow_add, mul_smul, h4, hv, h3])
  rw [h4, hv, QuotientAddGroup.eq_zero_iff] at h5
  exact h1 h5

theorem as_co {L L' : Type} [Field L] [Field L'] [Algebra κ L] [Algebra κ L'] (a : κ) (e : L →ₐ[κ] L') {u : PtL a L} {X Y : L}
    (h : PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ u X Y) : PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ (H.mp a e u) (e X) (e Y) :=
  co_im_of_co e.toRingHom (e.commutes a) h

theorem as_z {L L' : Type} [Field L] [Field L'] [Algebra κ L] [Algebra κ L'] (a : κ) (e : L →ₐ[κ] L') : H.mp a e (0 : PtL a L) = 0 :=
  LtL_existsEquivariantCorrespondence_im_zero e.toRingHom _

theorem as_mul (a : κ) (s t : F →ₐ[κ] F) (u : PtL a F) : H.mp a (s * t) u = H.mp a s (H.mp a t u) := by
  rcases u with _ | ⟨X, Y, h⟩
  · change H.mp a (s * t) (0 : PtL a F) = H.mp a s (H.mp a t (0 : PtL a F))
    rw [as_z, as_z, as_z]
  · exact point_eq_of_co_of_co₂ (as_co a (s * t) ⟨h, rfl⟩) (as_co a s (as_co a t ⟨h, rfl⟩))

theorem legendreCurve_map {K L : Type} [Field K] [Field L] (f : K →+* L) {a : K} {a' : L} (ha : f a = a') : (LegendreAffineCurve a).map f = LegendreAffineCurve a' := by
  subst ha
  simp [LegendreAffineCurve, WeierstrassCurve.map]

theorem as_const [IsAlgClosed κ] {a : κ} (ha : IsLegendreParameter a) {x : F} (hx : Transcendental κ x) (v : PtL a F)
    (hv : ∀ X Y, PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ v X Y → X ∈ κ⟮x⟯ ∧ Y ∈ κ⟮x⟯) : ¬ IsNonconstantPoint a v := by
  rcases v with _ | ⟨X, Y, h⟩
  · intro hN
    exact hN ⟨0, LtL_existsEquivariantCorrespondence_im_zero (algebraMap κ F) _⟩
  · obtain ⟨hX, hY⟩ := hv X Y ⟨h, rfl⟩
    have h0 : (LegendreAffineCurve (algebraMap κ κ⟮x⟯ a)).Nonsingular ⟨X, hX⟩ ⟨Y, hY⟩ := by
      rw [← (LegendreAffineCurve (algebraMap κ κ⟮x⟯ a)).map_nonsingular (κ⟮x⟯.val.toRingHom).injective,
        legendreCurve_map κ⟮x⟯.val.toRingHom (κ⟮x⟯.val.commutes a)]
      exact h
    have hF : IsFunField κ κ⟮x⟯ := by
      refine ⟨⟨{⟨x, mem_adjoin_simple_self κ x⟩}, by rw [Finset.coe_singleton]; exact as_gen x⟩,
        ⟨⟨x, mem_adjoin_simple_self κ x⟩, fun h => hx (h.algHom κ⟮x⟯.val), ⟨fun z => ?_⟩⟩, fun b hb => ?_⟩
      · exact isAlgebraic_algebraMap (A := κ⟮x⟯) (⟨z, (as_gen (κ := κ) x).symm ▸ mem_top⟩ : adjoin κ {(⟨x, mem_adjoin_simple_self κ x⟩ : κ⟮x⟯)})
      · exact minpoly.mem_range_of_degree_eq_one κ b (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible hb.isIntegral))
    have h1 := (Pf.auxiliaryLemma_Iz κ κ⟮x⟯ a hF ha (.some _ _ h0)).2.1 _ (as_gen x)
    obtain ⟨P, hP⟩ := not_not.1 h1
    intro hN
    refine hN ⟨P, ?_⟩
    rw [← im_ct_eq_ct κ⟮x⟯.val.toRingHom κ⟮x⟯.val.commutes a P, hP]
    exact point_eq_of_co_of_co₂ (as_co a κ⟮x⟯.val ⟨h0, rfl⟩) ⟨h, rfl⟩

theorem as_holds : ArtinSchreierMapConstantTrace := by
  intro l κ F _ _ _ a ε x w hS hb hA
  obtain ⟨s, hx, hw⟩ := as_shift hA
  obtain ⟨u, hu⟩ := artinSchreier_map_auxiliary hS hb hA
  have := hA.2.2.1
  have := hA.2.2.2.1
  have : CharP F l := charP_of_injective_algebraMap (algebraMap κ F).injective l
  refine ⟨s, u, hx, hw, hu, as_const hS.1 (ArtinSchreierPicard.ArtinSchreierExistence₂.tr_Y hA) _ fun X Y h => ?_⟩
  let m : PtL a F →+ PtL a F := AddMonoidHom.mk' (H.mp a (s : F →ₐ[κ] F)) (LtL_existsEquivariantCorrespondence_im_add (s : F →ₐ[κ] F).toRingHom ((s : F →ₐ[κ] F).commutes a))
  have h1 : H.mp a (s : F →ₐ[κ] F) (∑ i ∈ Finset.range l, H.mp a ((s : F →ₐ[κ] F) ^ i) u) = ∑ i ∈ Finset.range l, H.mp a ((s : F →ₐ[κ] F) ^ i) u := by
    change m _ = _
    rw [map_sum]
    have e1 := Finset.sum_range_succ (fun i => H.mp a ((s : F →ₐ[κ] F) ^ i) u) l
    have e2 := Finset.sum_range_succ' (fun i => H.mp a ((s : F →ₐ[κ] F) ^ i) u) l
    rw [e1, as_ord (s : F →ₐ[κ] F) hx hw hA.2.2.2.2.2.1, pow_zero, add_left_inj] at e2
    rw [e2]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', as_mul]; rfl
  have h2 := as_co a (s : F →ₐ[κ] F) h
  rw [h1] at h2
  obtain ⟨_, e1⟩ := h
  obtain ⟨_, e2⟩ := h2
  rw [e1] at e2
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e2
  exact ⟨as_fixed hA.1.two_le s hx hw hA.2.2.2.2.2.1 hA.2.2.2.2.2.2 X e2.1.symm,
    as_fixed hA.1.two_le s hx hw hA.2.2.2.2.2.1 hA.2.2.2.2.2.2 Y e2.2.symm⟩
end ProPGrothendieck.AbsoluteGenusZero.N
