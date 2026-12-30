import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (eq_ring eq_par eq_S eq_P eq_t eq_lip norm_deriv_div_deriv_eq_one hasSum_taylorSeries_change_of_parameter eq_Z eq_lr eq_vlt eq_vle eq_d1 eq_d2)
section
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {s s' : T.KK} {W W' : ResidueDisc₂ T.KK}
theorem mem_discRing_iff_regular_fixed_abv_le_one (P : IsDiscParameter₂ v D (fx _ T.af ⊤) W s ∧ ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (a : T.KK) : a ∈ W.A ↔ a ∈ LocalDiscRegularFunctions T W ∧ a ∈ fx (Qb p) T.af ⊤ ∧ v a ≤ 1 :=
  ⟨fun m => ⟨(exists_isIntegral_smul_iff_mem P).2 (O.le_discRing₂ m), P.1.mL m, P.1.le m⟩, fun ⟨i, m, l⟩ => (P.1.2.2.1 a).2 ⟨m, l, fun _ o => mem_valuationSubring_of_sz_of_mem_ptR P o ((exists_isIntegral_smul_iff_mem P).1 i)⟩⟩
theorem isLocalDiscPoint_of_regularFunctions_eq (P : IsDiscParameter₂ v D (fx _ T.af ⊤) W s ∧ ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (P' : IsDiscParameter₂ v D (fx _ T.af ⊤) W' s' ∧ ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (h : LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W') {z} (n : IsLocalDiscPoint T W z) : IsLocalDiscPoint T W' z := by
  refine ⟨n.1, h ▸ n.2.1, fun a m l => ?_⟩
  have e : ∀ a, a ∈ W.A ↔ a ∈ W'.A := fun a => by rw [mem_discRing_iff_regular_fixed_abv_le_one P, mem_discRing_iff_regular_fixed_abv_le_one P', h]
  have m' := (e a).2 m
  exact n.2.2 a m' (((W.W.valuation_le_one_iff _).2 (P.1.2.2.2.1 _ m')).lt_of_ne fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim (fun z => by simp [z] at o) (· (P'.1.2.2.2.1 _ ((e _).1 (inv_mem_discRing_of_valuation_eq_one P m' o)))))
end
theorem eq_disc (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) : AW fun p _ _ T v D _ _ => ∀ W s, IsUnbranchedDiscParameter₂ T v D W s → ∃ (R B : Subring T.KK) (t : T.KK), (R : Set T.KK) = LocalDiscRegularFunctions T W ∧ (B : Set T.KK) = W.A ∧ eq_S D R B s t ∧
    ∀ z, IsLocalDiscPoint T W z → eq_P R B (fun c : Qb p => (c : ℂ_[p])) z ∧ ‖z t‖ < 1 := by
  intro p _ Y T v D x ζ O na vc gd dx iso hin hζ W s co
  obtain ⟨p1, -, p3, p4⟩ := pt p Y T v D x ζ O na vc gd dx iso hin hζ W s co
  obtain ⟨R, hR⟩ : ∃ R : Subring T.KK, (R : Set T.KK) = LocalDiscRegularFunctions T W := ⟨⨅ V : {V // PlaceLiesInLocalDisc p W V}, V.1.toSubring, Set.ext fun a => Subring.mem_iInf.trans (Subtype.forall.trans (p3 a).symm)⟩
  have k := fun b (m : b ∈ W.A) => (mem_discRing_iff_regular_fixed_abv_le_one ⟨co.1, vc⟩ b).1 m
  have s0 := co.1.d0 gd.1.1 dx
  refine ⟨R, W.A, s, hR, rfl, ⟨fun b m => hR.ge (k b m).1, fun c => hR.ge ((p3 _).2 fun V o => o.1.2 _ (isAlgebraic_algebraMap c)), co.1.sA, co.1.sA, ⟨0, by simp⟩, s0, fun a m => hR.ge (p1 a (hR.le m)),
    fun a m => (co.1.dA m).elim fun b o => by rw [← o.2, mul_div_cancel_right₀ _ s0]; exact o.1, exists_eq_algebraMap_add_mul_of_mem ⟨co.1, vc⟩⟩,
    fun z n => ⟨⟨n.1, ?_, fun a m b m' => n.2.1 a (hR.le m) b (hR.le m'), fun b m => ((p4 z n).1 b (k b m).1).trans (k b m).2.2⟩, n.2.2 s co.1.sA co.1.2.1.2.1⟩⟩
  have := n.1 1
  rwa [map_one, PadicComplex.coe_eq, map_one] at this
theorem eq_chg (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) : AW fun p _ _ T v D ζ O => ∀ W s W' s' z, IsUnbranchedDiscParameter₂ T v D W s → IsUnbranchedDiscParameter₂ T v D W' s' → LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W' → IsLocalDiscPoint T W z →
    (∀ l : O →* Multiplicative ℤ_[p], IsLocalSimpleZero T v D ζ W s l z → IsLocalSimpleZero T v D ζ W' s' l z) ∧ ∀ u, IsLocalDiscPoint T W u → ‖u s' - z s'‖ = ‖u s - z s‖ ∧ ∀ ρ : ℝ,
      (∀ a ∈ LocalDiscRegularFunctions T W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) → ‖u s - z s‖ < ρ → LiesOnSameLocalSheet T D W s O z u → LiesOnSameLocalSheet T D W' s' O z u := by
  intro p _ Y T v D x ζ O na vc gd dx iso hin hζ W s W' s' z co co' h n
  obtain ⟨R, B, t, hR, hB, S, hP⟩ := eq_disc pt p Y T v D x ζ O na vc gd dx iso hin hζ W s co
  obtain ⟨R', B', t', hR', hB', S', hP'⟩ := eq_disc pt p Y T v D x ζ O na vc gd dx iso hin hζ W' s' co'
  obtain rfl : R = R' := SetLike.coe_injective (hR.trans (h.trans hR'.symm))
  obtain rfl : B = B' := SetLike.coe_injective (hB.trans ((Set.ext fun a => by rw [SetLike.mem_coe, SetLike.mem_coe, mem_discRing_iff_regular_fixed_abv_le_one ⟨co.1, vc⟩, mem_discRing_iff_regular_fixed_abv_le_one ⟨co'.1, vc⟩, h]).trans hB'.symm))
  have n' := isLocalDiscPoint_of_regularFunctions_eq ⟨co.1, vc⟩ ⟨co'.1, vc⟩ h n
  obtain ⟨P, z1⟩ := hP z n
  have k : ∀ b ∈ B, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 := fun b m => have o := ((mem_discRing_iff_regular_fixed_abv_le_one ⟨co.1, vc⟩ b).1 (hB.le m)).2; ⟨(section12_lemma19 T _ b).2 fun d _ => (section12_lemma19 T _ b).1 o.1 d trivial, o.2⟩
  refine ⟨fun l ⟨_, _, a1, δ, δ0, r, a2⟩ => ?_, fun u m => ⟨(eq_lip S P (hP u m).1 z1 _ S'.sB).antisymm (eq_lip S' P (hP u m).1 (hP' z n').2 _ S.sB), fun ρ b l nb => ⟨n', isLocalDiscPoint_of_regularFunctions_eq ⟨co.1, vc⟩ ⟨co'.1, vc⟩ h m, fun a a1 a2 => ?_⟩⟩⟩
  · have eB := S.dB _ S'.sB
    have e1 := norm_deriv_div_deriv_eq_one S P S'
    have ax : ∀ a r r', r ≤ r' → IsLocalFormApproximation T v D ζ W' s' l a r → IsLocalFormApproximation T v D ζ W s l (a * (D s' / D s)) r' := fun a r r' o ⟨b1, b2, b3, b4⟩ => ⟨hR.le (mul_mem (hR'.ge b1) (S.le eB)), mul_mem b2 (k _ eB).1, b3, by
      rw [mul_assoc, div_mul_cancel₀ _ S.d0]
      exact b4.mono fun _ f y g => (f y g).trans_le o⟩
    have a3 : ∀ a r, IsLocalFormApproximation T v D ζ W' s' l a r → ‖z a‖ ≤ r := fun a r o => by
      have := a1 _ _ (ax a r r le_rfl o)
      rwa [(P.hom _ (hR'.ge o.1) _ (S.le eB)).2, norm_mul, e1, mul_one] at this
    refine ⟨co', n', a3, δ, δ0, min r (δ / 2), fun a => ⟨lt_min (a2 0).1 (half_pos δ0), fun o => ?_⟩⟩
    have aR : a ∈ R := hR'.ge o.1
    have w := (a2 _).2 (ax a _ r (min_le_left _ _) o)
    have d := S'.derivationDivMem₂ a aR
    have f := S.dB _ eB
    rw [show D (a * (D s' / D s)) / D s = a * (D (D s' / D s) / D s) + D a / D s' * (D s' / D s) * (D s' / D s) by
      rw [D.leibniz, div_mul_div_cancel₀ S'.d0, smul_eq_mul, smul_eq_mul]; ring, (P.hom _ (mul_mem aR (S.le f)) _ (mul_mem (mul_mem d (S.le eB)) (S.le eB))).1, (P.hom _ aR _ (S.le f)).2,
      (P.hom _ (mul_mem d (S.le eB)) _ (S.le eB)).2, (P.hom _ d _ (S.le eB)).2] at w
    replace w := w.trans (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul, norm_mul, norm_mul, e1, mul_one, mul_one, le_max_iff] at w
    exact w.resolve_left (not_le.2 ((mul_le_of_le_one_right (norm_nonneg _) (P.le _ f)).trans_lt ((a3 _ _ o).trans_lt ((min_le_right _ _).trans_lt (half_lt_self δ0)))))
  · have ct : ∀ s a n, ty T D s z a n = coeff n (eq_t D s z a) := fun s a n => by rw [eq_t, coeff_mk]; rfl
    have nb := nb.2.2
    simp only [ct] at b nb ⊢
    exact hasSum_taylorSeries_change_of_parameter S P S' (hP u m).1 z1 l ((b _ (hR.le (S.le S.sB)) (k _ S.sB).1 1).trans (k _ S.sB).2) (nb _ (hR.le (S.le S'.sB)) (k _ S'.sB).1) (hR'.ge a1) (b a (h.ge a1) a2) (nb a (h.ge a1) a2)
theorem eq_of (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) (ky : ProPGrothendieck.CurveTowers.T.L.LocalKummerRootsExist) : ProPGrothendieck.CurveTowers.T.L.LocalDiscEquivariance := by
  intro p _ Y T v D x ζ O na vc gd dx iso hin hζ N W s g σ hσ co cs
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ T.KK := tower_isAlgebraic_adjoin_transcendental T (transcendental_chart_coordinate na vc gd.1)
  have cm : ∀ d a, T.af d (σ a) = σ (T.af d a) := fun d a => (RingEquiv.congr_fun (hσ.2.1 d).eq a).symm
  have fm : ∀ U a, σ a ∈ fx (Qb p) T.af U ↔ a ∈ fx (Qb p) T.af U := fun U a => by simp only [section12_lemma19, cm, σ.injective.eq_iff]
  have Z : eq_Z v (fx (Qb p) T.af ⊤) σ g.toRingEquiv := ⟨fm ⊤, hσ.2.2, cs, isom_bar g⟩
  obtain ⟨V, hV, l1⟩ : ∃ V : ResidueDisc₂ T.KK, (∀ a, σ a ∈ V.W ↔ a ∈ W.W) ∧ ∀ a, σ a ∈ V.A ↔ a ∈ W.A := ⟨⟨W.W.comap σ.symm.toRingHom, W.A.comap σ.symm.toRingHom⟩, fun a => by simp, fun a => by simp⟩
  have l0 : ∀ {σ g} {W V : ResidueDisc₂ T.KK}, eq_Z v (fx (Qb p) T.af ⊤) σ g → (∀ a, σ a ∈ V.A ↔ a ∈ W.A) → ∀ a ∈ LocalDiscRegularFunctions T W, σ a ∈ LocalDiscRegularFunctions T V := fun {σ g W V} Z h a ⟨c, c0, i⟩ => by
    refine ⟨g c, by simpa using c0, ?_⟩
    rw [Algebra.smul_def, ← Z.cst, ← map_mul, ← Algebra.smul_def]
    exact i.map_of_comp_eq (σ.toRingHom.restrict _ _ fun b m => (h b).2 m) σ.toRingHom rfl
  have l2 : ∀ a, σ a ∈ LocalDiscRegularFunctions T V ↔ a ∈ LocalDiscRegularFunctions T W := fun a => ⟨fun m => by simpa using l0 (V := W) Z.symm (fun a => by simp [← l1]) _ m, l0 Z l1 a⟩
  have l3 : σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T V := Set.ext (σ.surjective.forall.2 fun a => by rw [l2, σ.injective.mem_set_image])
  have cv : IsUnbranchedDiscParameter₂ T v D V (σ s) := ⟨isDiscParameter_map Z hV l1 (eq_d1 al dx Z) co.1, fun U d u k => by
    have hU : ∀ a, σ a ∈ U ↔ a ∈ U.comap σ.toRingHom := fun _ => .rfl
    exact co.2 (U.comap σ.toRingHom) d (eq_sz Z hV l1 hU u) fun a => by rw [← hU, ← hU, ← cm, k]⟩
  refine ⟨⟨V, cv, l3, hV⟩, fun W' s' z co' h n => ?_⟩
  rw [l3] at h
  obtain ⟨R, B, t, hR, hB, S, -⟩ := eq_disc pt p Y T v D x ζ O na vc gd dx iso hin hζ W s co
  have mv : ∀ {z z'}, MovesLocalPointTo T W σ z z' → ∀ a ∈ LocalDiscRegularFunctions T W, z' (σ a) = galoisExtendCompletion g (z a) := fun ⟨g', a, b⟩ => by
    obtain rfl : g' = g := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((a c).symm.trans (cs c))
    exact b
  have pn : ∀ {z z'}, IsLocalDiscPoint T W z → MovesLocalPointTo T W σ z z' → IsLocalDiscPoint T V z' := fun {z z'} n m => by
    refine ⟨g.surjective.forall.2 fun c => ?_, σ.surjective.forall.2 fun a a1 => σ.surjective.forall.2 fun b b1 => ?_, σ.surjective.forall.2 fun a a1 a2 => ?_⟩
    · rw [← cs, mv m _ (hR.le (S.cst c)), n.1, galoisExtendCompletion_coe]
    · rw [l2] at a1 b1
      rw [← map_add, ← map_mul, mv m _ (hR.le (add_mem (hR.ge a1) (hR.ge b1))), mv m _ (hR.le (mul_mem (hR.ge a1) (hR.ge b1))), mv m a a1, mv m b b1, (n.2.1 a a1 b b1).1, (n.2.1 a a1 b b1).2, map_add, map_mul]
      exact ⟨rfl, rfl⟩
    · rw [l1] at a1
      rw [mv m a (hR.le (S.le (hB.ge a1))), galoisExtendCompletion_norm]
      exact n.2.2 a a1 ((eq_vlt hV a).1 a2)
  have w1 : v (D (σ x)) = 1 := by
    have k : ∀ {σ g}, eq_Z v (fx (Qb p) T.af ⊤) σ g → v (D (σ x)) ≤ 1 := fun Z => (gd.2.2.2.2 _ ((Z.mem x).2 gd.1.1)).2.trans (by simpa [dx, Z.abs] using gd.1.2.1)
    have := congrArg v (eq_d1 al dx Z (σ.symm x))
    rw [σ.apply_symm_apply, dx, map_one, map_mul, Z.abs] at this
    exact (k Z).antisymm (this.le.trans (mul_le_of_le_one_right (v.nonneg _) (k Z.symm)))
  have w0 : D (σ x) ≠ 0 := fun o => by simp [o] at w1
  have d1 := eq_d1 al dx Z
  generalize D (σ x) = w at w1 w0 d1
  have d2 : ∀ b, D (σ b) / D (σ s) = σ (D b / D s) := fun b => by rw [d1, d1, map_div₀, mul_div_mul_left _ _ w0]
  have m0 : MovesLocalPointTo T W σ z fun b => g • z (σ.symm b) := ⟨g, cs, fun a _ => by simp⟩
  refine ⟨⟨_, isLocalDiscPoint_of_regularFunctions_eq ⟨cv.1, vc⟩ ⟨co'.1, vc⟩ h (pn n m0), m0⟩, fun z' m _ => ⟨isLocalDiscPoint_of_regularFunctions_eq ⟨cv.1, vc⟩ ⟨co'.1, vc⟩ h (pn n m), ?_⟩⟩
  obtain ⟨c1, c2⟩ := eq_chg pt p Y T v D x ζ O na vc gd dx iso hin hζ V _ W' s' z' cv co' h (pn n m)
  refine ⟨fun l _ ⟨_, _, a1, δ, δ0, r, a2⟩ => c1 l ?_, fun u u' nu mu => ?_⟩
  · have ax : ∀ a r, IsLocalFormApproximation T v D ζ V (σ s) l (σ a) r → IsLocalFormApproximation T v D ζ W s l a r := fun a r ⟨b1, b2, b3, b4⟩ => ⟨(l2 a).1 b1, (fm _ a).1 b2, b3, b4.mono fun k f y ⟨y0, y1⟩ => by
      have := f (σ y) ⟨by simpa using y0, fun d => by rw [cm, y1, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_pow, (ky p Y T v D x ζ O na vc gd dx iso hin hζ k).2 N σ hσ]⟩
      rwa [show (p : T.KK) ^ k * D (σ y) / σ y - σ a * D (σ s) = w * σ (p ^ k * D y / y - a * D s) by
        simp only [d1, map_sub, map_mul, map_div₀, map_pow, map_natCast]; ring, map_mul, w1, one_mul, hσ.2.2] at this⟩
    refine ⟨cv, pn n m, σ.surjective.forall.2 fun a r o => ?_, δ, δ0, r, σ.surjective.forall.2 fun a => ⟨(a2 a).1, fun o => ?_⟩⟩
    · rw [mv m a (ax a r o).1, galoisExtendCompletion_norm]
      exact a1 a r (ax a r o)
    · rw [d2, mv m _ (hR.le (S.derivationDivMem₂ a (hR.ge (ax a r o).1))), galoisExtendCompletion_norm]
      exact (a2 a).2 (ax a r o)
  have sR := hR.le (S.le S.sB)
  have e : u' (σ s) - z' (σ s) = galoisExtendCompletion g (u s - z s) := by rw [mv mu s sR, mv m s sR, map_sub]
  obtain ⟨c2, c3⟩ := c2 u' (pn nu mu)
  rw [e, galoisExtendCompletion_norm] at c2 c3
  have ty1 : ∀ a ∈ LocalDiscRegularFunctions T W, ∀ k, ty T D (σ s) z' (σ a) k = galoisExtendCompletion g (ty T D s z a k) := fun a a1 k => by
    rw [ty, ty, ← (Function.Semiconj.iterate_right (f := σ) (ga := fun b => D b / D s) (gb := fun b => D b / D (σ s)) (fun b => (d2 b).symm) k).eq,
      mv m _ (hR.le (Set.MapsTo.iterate (s := (R : Set T.KK)) S.derivationDivMem₂ k (hR.ge a1))), map_div₀, map_natCast]
  refine ⟨c2, fun ρ b l nb => c3 ρ (σ.surjective.forall.2 fun a a1 a2 k => ?_) l ⟨pn n m, pn nu mu, σ.surjective.forall.2 fun a a1 a2 => ?_⟩⟩ <;> rw [l2] at a1 <;> rw [fm] at a2
  · rw [ty1 a a1, galoisExtendCompletion_norm, hσ.2.2]
    exact b a a1 a2 k
  · simpa only [ty1 a a1, e, mv mu a a1, Function.comp_def, map_mul, map_pow] using (nb.2.2 a a1 a2).map (galoisExtendCompletion g) (galoisExtendCompletion_continuous g)
end ProPGrothendieck.CurveTowers.T.L
