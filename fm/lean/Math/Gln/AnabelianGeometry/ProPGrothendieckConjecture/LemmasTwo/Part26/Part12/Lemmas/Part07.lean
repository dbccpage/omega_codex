import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part26

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open ProPGrothendieck.CurveTowers
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2 LocalSheetsToOrbit LocalDiscAuxiliaryLemma TM
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (eq_S eq_P eq_Z eq_vlt eq_vle eq_d1)
theorem normalisingMapsMoveZeros_of_powerSeriesLayers (pt : T.L.LocalDiscPointsLemma) : NormalisingMapsMoveZeros := by
  intro p _ Y T v D x ζ O na vc gd dx iso hin hζ N φ c W s W' s' z ⟨cc, hc, ab, ru, _, g, cs⟩ co co' h n
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ T.KK := tower_isAlgebraic_adjoin_transcendental T (transcendental_chart_coordinate na vc gd.1)
  have cm : ∀ d a, T.af (c d) (φ a) = φ (T.af d a) := fun d a => (RingEquiv.congr_fun (hc d) a).symm
  have fm : ∀ U U' : Subgroup Y.Q, (∀ d, c d ∈ U' ↔ d ∈ U) → ∀ a, φ a ∈ fx (Qb p) T.af U' ↔ a ∈ fx (Qb p) T.af U := fun U U' hU a => by
    simp only [section12_lemma19]
    exact ⟨fun k d m => φ.injective (by rw [← cm]; exact k _ ((hU d).2 m)), fun k => c.surjective.forall.2 fun d m => by rw [cm, k d ((hU d).1 m)]⟩
  have Z : eq_Z v (fx (Qb p) T.af ⊤) φ g.toRingEquiv := ⟨fm ⊤ ⊤ (fun _ => by simp), ab, cs, isom_bar g⟩
  obtain ⟨V, hV, l1⟩ : ∃ V : ResidueDisc₂ T.KK, (∀ a, φ a ∈ V.W ↔ a ∈ W.W) ∧ ∀ a, φ a ∈ V.A ↔ a ∈ W.A := ⟨⟨W.W.comap φ.symm.toRingHom, W.A.comap φ.symm.toRingHom⟩, fun a => by simp, fun a => by simp⟩
  have l0 : ∀ {σ g} {W V : ResidueDisc₂ T.KK}, eq_Z v (fx (Qb p) T.af ⊤) σ g → (∀ a, σ a ∈ V.A ↔ a ∈ W.A) → ∀ a ∈ LocalDiscRegularFunctions T W, σ a ∈ LocalDiscRegularFunctions T V := fun {σ g W V} Z h a ⟨c, c0, i⟩ => by
    refine ⟨g c, by simpa using c0, ?_⟩
    rw [Algebra.smul_def, ← Z.cst, ← map_mul, ← Algebra.smul_def]
    exact i.map_of_comp_eq (σ.toRingHom.restrict _ _ fun b m => (h b).2 m) σ.toRingHom rfl
  have l2 : ∀ a, φ a ∈ LocalDiscRegularFunctions T V ↔ a ∈ LocalDiscRegularFunctions T W := fun a => ⟨fun m => by simpa using l0 (V := W) Z.symm (fun a => by simp [← l1]) _ m, l0 Z l1 a⟩
  have l3 : φ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T V := Set.ext (φ.surjective.forall.2 fun a => by rw [l2, φ.injective.mem_set_image])
  have cv : CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D V (φ s) := ⟨isDiscParameter_map Z hV l1 (eq_d1 al dx Z) co.1, fun U => c.surjective.forall.2 fun d u k => by
    have hU : ∀ a, φ a ∈ U ↔ a ∈ U.comap φ.toRingHom := fun _ => .rfl
    rw [co.2 (U.comap φ.toRingHom) d (eq_sz Z hV l1 hU u) fun a => by rw [← hU, ← hU, ← cm, k], map_one]⟩
  rw [l3] at h
  obtain ⟨R, B, t, hR, hB, S, -⟩ := eq_disc pt p Y T v D x ζ O na vc gd dx iso hin hζ W s co
  obtain ⟨z', m⟩ : ∃ z', MovesLocalPointTo T W φ z z' := ⟨fun b => g • z (φ.symm b), g, cs, fun a _ => by simp⟩
  have mv : ∀ a ∈ LocalDiscRegularFunctions T W, z' (φ a) = galoisExtendCompletion g (z a) := by
    obtain ⟨g', a, b⟩ := m
    obtain rfl : g' = g := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((a c).symm.trans (cs c))
    exact b
  have pn : IsLocalDiscPoint T V z' := by
    refine ⟨g.surjective.forall.2 fun c => ?_, φ.surjective.forall.2 fun a a1 => φ.surjective.forall.2 fun b b1 => ?_, φ.surjective.forall.2 fun a a1 a2 => ?_⟩
    · rw [← cs, mv _ (hR.le (S.cst c)), n.1, galoisExtendCompletion_coe]
    · rw [l2] at a1 b1
      rw [← map_add, ← map_mul, mv _ (hR.le (add_mem (hR.ge a1) (hR.ge b1))), mv _ (hR.le (mul_mem (hR.ge a1) (hR.ge b1))), mv a a1, mv b b1, (n.2.1 a a1 b b1).1, (n.2.1 a a1 b b1).2, map_add, map_mul]
      exact ⟨rfl, rfl⟩
    · rw [l1] at a1
      rw [mv a (hR.le (S.le (hB.ge a1))), galoisExtendCompletion_norm]
      exact n.2.2 a a1 ((eq_vlt hV a).1 a2)
  have w1 : v (D (φ x)) = 1 := by
    have k : ∀ {σ g}, eq_Z v (fx (Qb p) T.af ⊤) σ g → v (D (σ x)) ≤ 1 := fun Z => (gd.2.2.2.2 _ ((Z.mem x).2 gd.1.1)).2.trans (by simpa [dx, Z.abs] using gd.1.2.1)
    have := congrArg v (eq_d1 al dx Z (φ.symm x))
    rw [φ.apply_symm_apply, dx, map_one, map_mul, Z.abs] at this
    exact (k Z).antisymm (this.le.trans (mul_le_of_le_one_right (v.nonneg _) (k Z.symm)))
  have w0 : D (φ x) ≠ 0 := fun o => by simp [o] at w1
  have d1 := eq_d1 al dx Z
  generalize D (φ x) = w at w1 w0 d1
  have d2 : ∀ b, D (φ b) / D (φ s) = φ (D b / D s) := fun b => by rw [d1, d1, map_div₀, mul_div_mul_left _ _ w0]
  refine ⟨z', isLocalDiscPoint_of_regularFunctions_eq ⟨cv.1, vc⟩ ⟨co'.1, vc⟩ h pn, m, fun O' l l' hO hl cl ⟨_, _, a1, δ, δ0, r, a2⟩ => ?_⟩
  have oO : IsOpen (O' : Set Y.Q) := by
    have e : (O' : Set Y.Q) = c.toEquiv.symm ⁻¹' (O : Set Y.Q) := Set.ext (c.surjective.forall.2 fun d => by simpa using hO d)
    exact e ▸ O.isOpen'.preimage (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) cc)
  refine (eq_chg pt p Y T v D x ζ ⟨O', oO⟩ na vc gd dx iso hin hζ V _ W' s' z' cv co' h pn).1 l' ?_
  have ax : ∀ a r, IsLocalFormApproximation T v D ζ V (φ s) l' (φ a) r → IsLocalFormApproximation T v D ζ W s l a r := fun a r ⟨b1, b2, _, b4⟩ => ⟨(l2 a).1 b1, (fm _ _ hO a).1 b2, cl, b4.mono fun k f y ⟨y0, y1⟩ => by
    have := f (φ y) ⟨by simpa using y0, fun d' => by
      obtain ⟨d, hd⟩ := c.surjective d'.1
      have md : d ∈ O.toSubgroup := (hO d).1 (hd ▸ d'.2)
      have e : T.af d y = _ := y1 ⟨d, md⟩
      rw [← hd, cm, e, hl ⟨d, md⟩ d' hd.symm, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_pow, ru _ k (by rw [← map_pow, (hζ k).1.pow_eq_one, map_one])]⟩
    rwa [show (p : T.KK) ^ k * D (φ y) / φ y - φ a * D (φ s) = w * φ (p ^ k * D y / y - a * D s) by
      simp only [d1, map_sub, map_mul, map_div₀, map_pow, map_natCast]; ring, map_mul, w1, one_mul, ab] at this⟩
  refine ⟨cv, pn, φ.surjective.forall.2 fun a r o => ?_, δ, δ0, r, φ.surjective.forall.2 fun a => ⟨(a2 a).1, fun o => ?_⟩⟩
  · rw [mv a (ax a r o).1, galoisExtendCompletion_norm]
    exact a1 a r (ax a r o)
  · rw [d2, mv _ (hR.le (S.derivationDivMem₂ a (hR.ge (ax a r o).1))), galoisExtendCompletion_norm]
    exact (a2 a).2 (ax a r o)
theorem normalisingMapsMoveZeros_of_lemmas (_ : T.L.AllLocalLayersSmooth) (_ : T.L.LocalKummerFormExists) (pt : T.L.LocalDiscPointsLemma) (_ : T.L.LocalSheetsOfOneRadius) (_ : T.L.LocalPoleRemovalLemma) (_ : T.L.LocalKummerRootsExist) (_ : T.L.LocalDiscEquivariance) (_ : T.L.C2) (_ : T.L.C3) : NormalisingMapsMoveZeros := normalisingMapsMoveZeros_of_powerSeriesLayers pt
end ProPGrothendieck.MotivicMarkedExtensions.T1.L
