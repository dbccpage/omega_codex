import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)

theorem s2_tr {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (D : Derivation (Qb p) F F) {z : F}
    (h : D z ≠ 0) : Transcendental (Qb p) z := by
  intro hy
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) z
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hy.isIntegral))
  exact h (by rw [← hc, D.map_algebraMap])

section
variable {p : ℕ} [Fact p.Prime] (X : Fr p)

theorem exists_disc_of_special_fibre_point (d0 : CurvesPositiveChar.D0) {W : ValuationSubring X.T.KK} (pt : IsSpecialFibrePoint₂ p X.v W) :
    ∃ (Wd : ResidueDisc₂ X.T.KK) (s : X.T.KK), Wd.W = W ∧ (Wd.A : Set X.T.KK) = ModelLocalRing (fx (Qb p) X.T.af ⊤) X.x W ∧
      IsDiscParameter₂ X.v X.D (fx (Qb p) X.T.af ⊤) Wd s := by
  obtain ⟨hv, hc, dx, gd⟩ := X.gd
  obtain ⟨x0, ch⟩ := CurvesPositiveChar.d0_chart p X.T.KK X.v X.D _ X.odd hv hc X.g X.x X.auxiliaryFullCondition.1 (tower_isGalois_fixedField_top X.T) dx gd
  obtain ⟨y, hy, yW⟩ : ∃ y, (y = X.x ∨ y = X.x⁻¹) ∧ y ∈ W :=
    (W.mem_or_inv_mem X.x).elim (fun h => ⟨_, .inl rfl, h⟩) (fun h => ⟨_, .inr rfl, h⟩)
  have H := (ch y hy).2 W pt yW
  have eL := chartLocalRing_eq_Lr x0 gd.1.1.1 yW hy
  obtain ⟨s₀, -, u₀⟩ := H.par
  obtain ⟨A, s, φ, hA, ss, hX, h1, h2, h3, h4⟩ :=
    (d0 p X.T.KK X.v X.D _ X.odd hv hc X.g X.x X.auxiliaryFullCondition.1 (tower_isGalois_fixedField_top X.T) dx gd).2 W pt s₀ u₀
  have mA : ∀ a, a ∈ A ↔ a ∈ chartLocalRing (fx (Qb p) X.T.af ⊤) y W := fun a => by
    rw [← SetLike.mem_coe, hA, ← eL]
    rfl
  have hu : IsParameterAt (fx (Qb p) X.T.af ⊤) W s.1 := ⟨mem_field_of_mem_chartLocalRing ((mA _).1 s.2), by
    rw [W.valuation.map_eq_of_sub_lt (valuation_lt_valuation_of_abv_lt_one pt ss (H.un1 u₀))]
    exact u₀.2⟩
  have sz : ∀ V, ProPGrothendieck.CurveTowers.T.L.PlaceLiesInLocalDisc p (⟨W, A⟩ : ResidueDisc₂ X.T.KK) V ↔ ProPGrothendieck.CurveTowers.G.PlaceLiesInResidueDisc (fx (Qb p) X.T.af ⊤) X.x W V := fun V =>
    ⟨fun z => ⟨z.1, fun a ha => z.2 a (by rw [← SetLike.mem_coe, hA]; exact ha)⟩,
      fun z => ⟨z.1, fun a ha => z.2 a (by rw [← hA]; exact ha)⟩⟩
  refine ⟨⟨W, A⟩, s.1, rfl, hA, pt, hu, fun a => ⟨fun ha => ⟨mem_field_of_mem_chartLocalRing ((mA a).1 ha), H.v1 ((mA a).1 ha), fun V z => ?_⟩,
    fun ⟨aL, a1, hV⟩ => h3 a aL a1 fun V z => hV V ((sz V).2 z)⟩, fun a ha => H.mem_valuationSubring_of_mem_localRing ((mA a).1 ha),
    fun a aL => ⟨?_, fun aW => (H.nor a aL aW).imp fun b o => ⟨(mA b).2 o.1, o.2⟩⟩, s.2, φ, hX, h1,
    fun c hc' => (h2 c hc').imp fun V o => ⟨(sz V).2 o.1, o.2⟩, fun V c z l => h4 V c ((sz V).1 z) l⟩
  · obtain ⟨c, hc', -⟩ := z.2 a ha
    have h5 : a - algebraMap _ _ c ∈ V := (V.valuation_le_one_iff _).1 hc'.le
    have h6 := add_mem h5 (z.1.2 _ (isAlgebraic_algebraMap c))
    rwa [sub_add_cancel] at h6
  · obtain ⟨c, c0, c1, e⟩ : ∃ c : Qb p, c ≠ 0 ∧ ‖c‖ ≤ 1 ∧ X.v (c • a) ≤ 1 := by
      by_cases h : X.v a ≤ 1
      · exact ⟨1, one_ne_zero, by simp, by simpa using h⟩
      · have a0 : a ≠ 0 := fun o => h (by simp [o])
        obtain ⟨c, c0, e, e1⟩ := H.nrm' aL a0
        exact ⟨c⁻¹, inv_ne_zero c0, by rw [norm_inv, ← e]; exact inv_le_one_of_one_le₀ (not_le.1 h).le, e1.le⟩
    obtain ⟨q, hq, hqa⟩ := H.den (IntermediateField.smul_mem _ aL (x := c)) e
    have q0 : q ≠ 0 := fun o => by
      have := H.vD hq
      simp [o] at this
    have qB := mem_dsB_of_mem_integralPolynomialRing H.sm.1.1 (mem_integralPolynomialRing_of_isNormOneDenominator hq)
    refine ⟨algebraMap _ _ c * q, (mA _).2 (mul_mem ((chartLocalRing _ y W).algebraMap_mem ⟨c, c1⟩) (mem_chartLocalRing_of_mem_dsB qB)),
      mul_ne_zero (by simpa using c0) q0, (mA _).2 (mem_chartLocalRing_of_mem_dsB ?_)⟩
    have e2 : a * (algebraMap _ _ c * q) = q * (c • a) := by
      rw [Algebra.smul_def]
      ring
    rw [e2]
    exact hqa
end

theorem s2_of (h4 : H4) (d0 : CurvesPositiveChar.D0) (_km : Z.TowerLayersStatement) (s1 : S1) : S2 := by
  intro p _ X w y g
  obtain ⟨hv, hc, dx, gd⟩ := X.gd
  rcases s1 p X w _ rfl g.1 with h | ⟨W, pt, hW⟩
  · exact ⟨X.x, s2_eq g.1 h gd.1⟩
  obtain ⟨Wd, s, rfl, eA, dk⟩ := exists_disc_of_special_fibre_point X d0 pt
  have DL : ∀ a ∈ fx (Qb p) X.T.af ⊤, X.D a ∈ fx (Qb p) X.T.af ⊤ := fun a h => (gd.1.2.2.2.2 a h).1
  have tr : ∀ z, X.D z ≠ 0 → Transcendental (Qb p) z := fun z h => s2_tr X.D h
  have al : ∀ z, X.D z ≠ 0 → Algebra.IsAlgebraic (Qb p)⟮z⟯ X.T.KK := fun z h => ProPGrothendieck.CurveTowers.T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (tr z h)
  obtain ⟨-, un, -, -, fr0, hs, φ, -, f0, -, -⟩ := id dk
  have d0s : X.D s ≠ 0 := fun o => by
    have hz : ∀ a : Wd.A, X.D a.1 = 0 := fun a => by
      obtain ⟨a', ha', -⟩ := (f0 a).2.2.2
      rw [← ha', o, mul_zero]
    obtain ⟨b, hb, b0, hxb⟩ := (fr0 X.x gd.1.1.1).1
    have h1 := hz ⟨_, hxb⟩
    rw [show ((⟨X.x * b, hxb⟩ : Wd.A) : X.T.KK) = X.x * b from rfl, X.D.leibniz, hz ⟨b, hb⟩, dx] at h1
    simp at h1
    exact b0 h1
  have le1 : ∀ a ∈ Wd.A, w a ≤ 1 := fun a ha => (hW a (by rw [← eA]; exact ha)).1
  have ws : w s < 1 := (hW s (by rw [← eA]; exact hs)).2 un.2.1
  obtain ⟨a, b, g2⟩ := (fixedField_property_of_transcendental X h4 ⊤ un.1 (tr s d0s)).2.1 w y g
  have a0 : a ≠ 0 := fun o => by
    have h1 := g2.2 (-b)
    rw [o, zero_smul, zero_sub, map_neg, sub_neg_eq_add, neg_add_cancel, map_zero] at h1
    have h2 : (1 : ℝ) ≤ max 1 ‖-b‖ := le_max_left _ _
    linarith
  have ap : 0 < ‖a‖ := norm_pos_iff.2 a0
  have lin : ∀ e : Qb p, w (s - algebraMap _ _ (a⁻¹ * b) - algebraMap _ _ e) = max ‖a⁻¹‖ ‖e‖ := by
    intro e
    have h1 := g2.2 (a * e)
    have e1 : a • s - algebraMap _ _ b - algebraMap _ _ (a * e)
        = algebraMap _ _ a * (s - algebraMap _ _ (a⁻¹ * b) - algebraMap _ _ e) := by
      have a0' : algebraMap (Qb p) X.T.KK a ≠ 0 := by simpa using a0
      rw [Algebra.smul_def, map_mul, map_mul, map_inv₀]
      field_simp
    rw [e1, map_mul, g.1.2, norm_mul] at h1
    rw [norm_inv, ← mul_right_inj' ap.ne', h1, mul_max_of_nonneg _ _ ap.le, mul_inv_cancel₀ ap.ne']
  have h6 := lin (-(a⁻¹ * b))
  rw [map_neg, sub_neg_eq_add, sub_add_cancel, norm_neg] at h6
  have ϖ1 : ‖a⁻¹‖ < 1 := (le_max_left _ _).trans_lt (h6 ▸ ws)
  have c1 : ‖a⁻¹ * b‖ < 1 := (le_max_right _ _).trans_lt (h6 ▸ ws)
  have em := (ProPGrothendieck.CurveTowers.T.B.h0_of p X.T.KK X.v X.D _ X.odd hv hc s (al s d0s) d0s).1 Wd dk
  have vs : X.v s = 1 := by
    obtain ⟨m, φe, f1, f2⟩ := em.2.2.2
    exact le_antisymm (pt.1 _ (Wd.W.mem_of_valuation_le_one _ un.2.1.le))
      (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have ev : Wd.W.valuation (s - algebraMap _ _ (a⁻¹ * b)) = Wd.W.valuation s :=
    Valuation.map_sub_eq_of_lt_left _ (valuation_lt_valuation_of_abv_lt_one pt (by rw [hc]; exact c1) vs)
  have dkσ := ProPGrothendieck.CurveTowers.T.B.disc_reparametrization_holds p X.T.KK X.v X.D _ X.odd hv hc s (al s d0s) d0s Wd (s - algebraMap _ _ (a⁻¹ * b))
    (sub_mem hs (em.2.1 _ c1.le)) dk
    ⟨sub_mem un.1 (IntermediateField.algebraMap_mem _ _), ev ▸ un.2.1, fun z h l => ev ▸ un.2.2 z h l⟩
  have dσ : X.D (s - algebraMap _ _ (a⁻¹ * b)) ≠ 0 := by
    rw [map_sub, X.D.map_algebraMap, sub_zero]
    exact d0s
  exact ⟨a • (s - algebraMap _ _ (a⁻¹ * b)), s2_circ X.odd hv hc g.1.1 g.1.2 al tr DL dσ dkσ (inv_ne_zero a0) ϖ1 lin le1
    (by rw [smul_smul, inv_mul_cancel₀ a0, one_smul])⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
