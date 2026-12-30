import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.O (eq_ring eq_par eq_S eq_P eq_t eq_lip norm_deriv_div_deriv_eq_one hasSum_taylorSeries_change_of_parameter eq_Z eq_lr eq_vlt eq_vle eq_d1 eq_d2)
theorem eq_s0 (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) : ProPGrothendieck.CurveTowers.A.P.ForAllCoversWithDerivation fun p _ _ T v D x => Gd v D (fx _ T.af ⊤) x → ∀ W, IsSpecialFibrePoint₂ p v W → ∃ r, (IsSpecialFibrePoint₂ p v W ∧ r ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ IsParameterAt (fx (Qb p) T.af ⊤) W r) ∧ v r = 1 ∧ D r ≠ 0 ∧
    ∀ b ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, D b / D r ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ ∃ c : Qb p, ∃ b' ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, b = algebraMap _ _ c + r * b' := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx gd W P
  obtain ⟨A, s, φ, hA, un, φs, h1, h2, h3⟩ := (ds p Y T v D x auxiliaryFullCondition na vc mx dx ⊤ gd).2 W P
  replace hA : (A : Set T.KK) = ModelLocalRing (fx (Qb p) T.af ⊤) x W := hA
  obtain ⟨V, v1, v2⟩ := h2 0 (by simp)
  obtain ⟨B, hB, o, -⟩ := eq_ring gd P
  obtain rfl : A = B := SetLike.coe_injective (hA.trans hB.symm)
  have s1 : v s = 1 := (P.1 _ (a1_lr P (hA.le s.2)).2).antisymm (by simpa [φs] using (h1 s).2.1.2 ⟨1, rfl⟩)
  have s0 : s.1 ≠ 0 := fun o => by simp [o] at s1
  have d0 : D s ≠ 0 := fun z => by
    have k : ∀ a ∈ A, D a = 0 := fun a m => by
      obtain ⟨a', e, -⟩ := (h1 ⟨a, m⟩).2.2.2
      rw [← e, z, mul_zero]
    have x0 : x ≠ 0 := fun o => by simp [o] at dx
    exact o.elim (fun m => by simpa [dx] using k _ m) fun m => by simpa [dx, D.leibniz_inv, x0] using k _ m
  refine ⟨s, ⟨P, hA.le s.2, un⟩, s1, d0, ?_⟩
  rw [← hA]
  intro b m
  obtain ⟨a', e, -⟩ := (h1 ⟨b, m⟩).2.2.2
  obtain ⟨c, -, -, k⟩ := (h3 V 0 v1 v2).2 ⟨b, m⟩
  exact ⟨by rw [← e, mul_div_cancel_right₀ _ d0]; exact a'.2, c, _, k, by rw [map_zero, sub_zero, mul_div_cancel₀ _ s0, add_sub_cancel]⟩
section
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {W W' : ValuationSubring T.KK}
theorem mem_localRing_iff_regular_fixed_val_le_one (gd : Gd v D (fx _ T.af ⊤) x) (P : IsSpecialFibrePoint₂ p v W) (a : T.KK) : a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ↔ a ∈ OrdinaryDiscRegularFunctions T x W ∧ a ∈ fx (Qb p) T.af ⊤ ∧ v a ≤ 1 := by
  refine ⟨fun m => ⟨⟨1, one_ne_zero, by rw [one_smul]; exact isIntegral_algebraMap (x := (⟨a, Subring.subset_closure m⟩ : Subring.closure _))⟩, (a1_lr P m).1, P.1 _ (a1_lr P m).2⟩, fun ⟨⟨c, c0, i⟩, m, l⟩ => ?_⟩
  obtain ⟨B, hB, -, -, -, nr, sa⟩ := eq_ring gd P
  rw [← hB] at i ⊢
  simpa [c0] using sa _ (nr _ (IntermediateField.smul_mem _ m) i) c⁻¹ (by simpa [c0] using l)
theorem isOrdinaryDiscPoint_of_regularFunctions_eq (gd : Gd v D (fx _ T.af ⊤) x) (P : IsSpecialFibrePoint₂ p v W) (P' : IsSpecialFibrePoint₂ p v W') (h : OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W') {z} (n : IsOrdinaryDiscPoint T x W z) : IsOrdinaryDiscPoint T x W' z := by
  refine ⟨n.1, h ▸ n.2.1, fun a m l => ?_⟩
  have e : ∀ a, a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ↔ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W' := fun a => by rw [mem_localRing_iff_regular_fixed_val_le_one gd P, mem_localRing_iff_regular_fixed_val_le_one gd P', h]
  obtain ⟨B, hB, -, -, iv, -⟩ := eq_ring gd P
  have m' := (e a).2 m
  exact n.2.2 a m' (((W.valuation_le_one_iff _).2 (a1_lr P m').2).lt_of_ne fun o => ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 l).elim (fun z => by simp [z] at o) (· (a1_lr P' ((e _).1 (hB.le (iv a (hB.ge m') o)))).2))
end
theorem eq_disc (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) : AW fun p _ _ T v D x _ _ => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ (R B : Subring T.KK) (t : T.KK), (R : Set T.KK) = OrdinaryDiscRegularFunctions T x W ∧ (B : Set T.KK) = ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ eq_S D R B s t ∧
    ∀ z, IsOrdinaryDiscPoint T x W z → eq_P R B (fun c : Qb p => (c : ℂ_[p])) z ∧ ‖z t‖ < 1 := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ W s co
  obtain ⟨p1, -, p3, p4⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ W s co
  obtain ⟨r, cr, r1, d0, h⟩ := eq_s0 ds p Y T v D x auxiliaryFullCondition na vc mx dx gd W co.1
  obtain ⟨B, hB, -, -, iv, -⟩ := eq_ring gd co.1
  obtain ⟨R, hR⟩ : ∃ R : Subring T.KK, (R : Set T.KK) = OrdinaryDiscRegularFunctions T x W := ⟨⨅ V : {V // PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V}, V.1.toSubring, Set.ext fun a => Subring.mem_iInf.trans (Subtype.forall.trans (p3 a).symm)⟩
  have k := fun b (m : b ∈ B) => (mem_localRing_iff_regular_fixed_val_le_one gd co.1 b).1 (hB.le m)
  rw [← hB] at h
  obtain ⟨t, tB, t1, st, s0, dv⟩ := eq_par vc co.1 (fun b m => (a1_lr co.1 (hB.le m)).2) iv (hB.ge cr.2.1) cr.2.2 r1 d0 h (hB.ge co.2.1) co.2.2
  refine ⟨R, B, t, hR, hB, ⟨fun b m => hR.ge (k b m).1, fun c => hR.ge ((p3 _).2 fun V o => o.1.2 _ (isAlgebraic_algebraMap c)), hB.ge co.2.1, tB, st, s0, fun a m => hR.ge (p1 a (hR.le m)),
    fun a m => (dv a m).1, fun a m => (dv a m).2⟩, fun z n => ⟨⟨n.1, ?_, fun a m b m' => n.2.1 a (hR.le m) b (hR.le m'), fun b m => ((p4 z n).1 b (k b m).1).trans (k b m).2.2⟩, n.2.2 t (hB.le tB) t1⟩⟩
  have := n.1 1
  rwa [map_one, PadicComplex.coe_eq, map_one] at this
theorem eq_chg (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) : AW fun p _ _ T v D x ζ O => ∀ W s W' s' z, IsUnbranchedDiscParameter T v x W s → IsUnbranchedDiscParameter T v x W' s' → OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W' → IsOrdinaryDiscPoint T x W z →
    (∀ l : O →* Multiplicative ℤ_[p], IsOrdinarySimpleZero T v D x ζ W s l z → IsOrdinarySimpleZero T v D x ζ W' s' l z) ∧ ∀ u, IsOrdinaryDiscPoint T x W u → ‖u s' - z s'‖ = ‖u s - z s‖ ∧ ∀ ρ : ℝ,
      (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) → ‖u s - z s‖ < ρ → LiesOnSameSheet T D x W s O z u → LiesOnSameSheet T D x W' s' O z u := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ W s W' s' z co co' h n
  obtain ⟨R, B, t, hR, hB, S, hP⟩ := eq_disc ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ W s co
  obtain ⟨R', B', t', hR', hB', S', hP'⟩ := eq_disc ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ W' s' co'
  obtain rfl : R = R' := SetLike.coe_injective (hR.trans (h.trans hR'.symm))
  obtain rfl : B = B' := SetLike.coe_injective (hB.trans ((Set.ext fun a => by rw [mem_localRing_iff_regular_fixed_val_le_one gd co.1, mem_localRing_iff_regular_fixed_val_le_one gd co'.1, h]).trans hB'.symm))
  have n' := isOrdinaryDiscPoint_of_regularFunctions_eq gd co.1 co'.1 h n
  obtain ⟨P, z1⟩ := hP z n
  have k : ∀ b ∈ B, b ∈ fx (Qb p) T.af O ∧ v b ≤ 1 := fun b m => have o := ((mem_localRing_iff_regular_fixed_val_le_one gd co.1 b).1 (hB.le m)).2; ⟨(tower_mem_fixedField_iff T _ b).2 fun d _ => (tower_mem_fixedField_iff T _ b).1 o.1 d trivial, o.2⟩
  refine ⟨fun l ⟨_, _, a1, δ, δ0, r, a2⟩ => ?_, fun u m => ⟨(eq_lip S P (hP u m).1 z1 _ S'.sB).antisymm (eq_lip S' P (hP u m).1 (hP' z n').2 _ S.sB), fun ρ b l nb => ⟨n', isOrdinaryDiscPoint_of_regularFunctions_eq gd co.1 co'.1 h m, fun a a1 a2 => ?_⟩⟩⟩
  · have eB := S.dB _ S'.sB
    have e1 := norm_deriv_div_deriv_eq_one S P S'
    have ax : ∀ a r r', r ≤ r' → IsOrdinaryFormApproximation T v D x ζ W' s' l a r → IsOrdinaryFormApproximation T v D x ζ W s l (a * (D s' / D s)) r' := fun a r r' o ⟨b1, b2, b3, b4⟩ => ⟨hR.le (mul_mem (hR'.ge b1) (S.le eB)), mul_mem b2 (k _ eB).1, b3, by
      rw [mul_assoc, div_mul_cancel₀ _ S.d0]
      exact b4.mono fun _ f y g => (f y g).trans_le o⟩
    have a3 : ∀ a r, IsOrdinaryFormApproximation T v D x ζ W' s' l a r → ‖z a‖ ≤ r := fun a r o => by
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
theorem eq_of (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (_ : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (_ : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (ky : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance := by
  intro p _ Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ N W s g σ hσ co cs
  have ht : Transcendental (Qb p) x := transcendental_chart_coordinate na vc gd.1.1
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ T.KK := k0_alg T mx ht
  have cm : ∀ d a, T.af d (σ a) = σ (T.af d a) := fun d a => (RingEquiv.congr_fun (hσ.2.1 d).eq a).symm
  have fm : ∀ U a, σ a ∈ fx (Qb p) T.af U ↔ a ∈ fx (Qb p) T.af U := fun U a => by simp only [tower_mem_fixedField_iff, cm, σ.injective.eq_iff]
  have Z : eq_Z v (fx (Qb p) T.af ⊤) σ g.toRingEquiv := ⟨fm ⊤, hσ.2.2, cs, isom_bar g⟩
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring T.KK, ∀ a, σ a ∈ V ↔ a ∈ W := ⟨W.comap σ.symm.toRingHom, fun a => by simp⟩
  have hV' : ∀ a, σ.symm a ∈ W ↔ a ∈ V := fun a => by simp [← hV]
  have P' := Z.pt hV co.1
  have l0 : ∀ {σ g W V}, eq_Z v (fx (Qb p) T.af ⊤) σ g → (∀ a, σ a ∈ V ↔ a ∈ W) → IsSpecialFibrePoint₂ p v W → (∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, σ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x V) ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, σ a ∈ OrdinaryDiscRegularFunctions T x V := fun {σ g W V} Z h P => by
    obtain ⟨r, cr, r1, -⟩ := eq_s0 ds p Y T v D x auxiliaryFullCondition na vc mx dx gd V (Z.pt h P)
    have k := fun a => eq_lr al gd Z h P cr.2.1 cr.2.2.2.1 r1 (a := a)
    refine ⟨k, fun a ⟨c, c0, i⟩ => ⟨g c, by simpa using c0, ?_⟩⟩
    rw [Algebra.smul_def, ← Z.cst, ← map_mul, ← Algebra.smul_def]
    have o : Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W) ≤ (Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x V)).comap σ.toRingHom := Subring.closure_le.2 fun a m => Subring.mem_comap.2 (Subring.subset_closure (k a m))
    generalize Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W) = A at i o
    generalize Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x V) = A' at o
    exact i.map_of_comp_eq ((σ.toRingHom.comp A.subtype).codRestrict A' fun b => o b.2) σ.toRingHom rfl
  have l1 : ∀ a, σ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x V ↔ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W := fun a => ⟨fun m => by simpa using (l0 Z.symm hV' P').1 _ m, (l0 Z hV co.1).1 a⟩
  have l2 : ∀ a, σ a ∈ OrdinaryDiscRegularFunctions T x V ↔ a ∈ OrdinaryDiscRegularFunctions T x W := fun a => ⟨fun m => by simpa using (l0 Z.symm hV' P').2 _ m, (l0 Z hV co.1).2 a⟩
  have l3 : σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x V := Set.ext (σ.surjective.forall.2 fun a => by rw [l2, σ.injective.mem_set_image])
  have cv : IsUnbranchedDiscParameter T v x V (σ s) := ⟨P', ⟨(l1 s).2 co.2.1, (fm _ s).2 co.2.2.1, (eq_vlt hV s).2 co.2.2.2.1, σ.surjective.forall.2 fun a => by rw [fm, eq_vlt hV, eq_vle hV]; exact co.2.2.2.2 a⟩, fun U d ⟨⟨u1, u2⟩, u3⟩ k => by
    have hU : ∀ a, σ a ∈ U ↔ a ∈ U.comap σ.toRingHom := fun _ => .rfl
    refine co.3 (U.comap σ.toRingHom) d ⟨⟨fun o => u1 (top_unique (σ.surjective.forall.2 fun a _ => (hU a).2 (o ▸ ValuationSubring.mem_top a))),
      fun a o => u2 (σ a) (o.ringHom_of_comp_eq g.toRingEquiv.toRingHom σ.toRingHom g.injective (RingHom.ext fun c => (cs c).symm))⟩, fun a m => ?_⟩ fun a => by rw [← hU, ← hU, ← cm, k]
    obtain ⟨c, c1, c2⟩ := u3 _ ((l1 a).2 m)
    obtain ⟨c, rfl⟩ := g.surjective c
    exact ⟨c, by rwa [← eq_vlt hU, map_sub, cs], fun o => (isom_bar g c).symm.trans_lt (c2 ((eq_vlt hV a).2 o))⟩⟩
  refine ⟨⟨V, cv, l3, hV⟩, fun W' s' z co' h n => ?_⟩
  rw [l3] at h
  obtain ⟨R, B, t, hR, hB, S, -⟩ := eq_disc ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ W s co
  have mv : ∀ {z z'}, MovesPointTo T x W σ z z' → ∀ a ∈ OrdinaryDiscRegularFunctions T x W, z' (σ a) = galoisExtendCompletion g (z a) := fun ⟨g', a, b⟩ => by
    obtain rfl : g' = g := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((a c).symm.trans (cs c))
    exact b
  have pn : ∀ {z z'}, IsOrdinaryDiscPoint T x W z → MovesPointTo T x W σ z z' → IsOrdinaryDiscPoint T x V z' := fun {z z'} n m => by
    refine ⟨g.surjective.forall.2 fun c => ?_, σ.surjective.forall.2 fun a a1 => σ.surjective.forall.2 fun b b1 => ?_, σ.surjective.forall.2 fun a a1 a2 => ?_⟩
    · rw [← cs, mv m _ (hR.le (S.cst c)), n.1, galoisExtendCompletion_coe]
    · rw [l2] at a1 b1
      rw [← map_add, ← map_mul, mv m _ (hR.le (add_mem (hR.ge a1) (hR.ge b1))), mv m _ (hR.le (mul_mem (hR.ge a1) (hR.ge b1))), mv m a a1, mv m b b1, (n.2.1 a a1 b b1).1, (n.2.1 a a1 b b1).2, map_add, map_mul]
      exact ⟨rfl, rfl⟩
    · rw [l1] at a1
      rw [mv m a (hR.le (S.le (hB.ge a1))), galoisExtendCompletion_norm]
      exact n.2.2 a a1 ((eq_vlt hV a).1 a2)
  have w1 := eq_d2 al dx gd Z
  have w0 : D (σ x) ≠ 0 := fun o => by simp [o] at w1
  have d1 := eq_d1 al dx Z
  generalize D (σ x) = w at w1 w0 d1
  have d2 : ∀ b, D (σ b) / D (σ s) = σ (D b / D s) := fun b => by rw [d1, d1, map_div₀, mul_div_mul_left _ _ w0]
  have m0 : MovesPointTo T x W σ z fun b => g • z (σ.symm b) := ⟨g, cs, fun a _ => by simp⟩
  refine ⟨⟨_, isOrdinaryDiscPoint_of_regularFunctions_eq gd P' co'.1 h (pn n m0), m0⟩, fun z' m _ => ⟨isOrdinaryDiscPoint_of_regularFunctions_eq gd P' co'.1 h (pn n m), ?_⟩⟩
  obtain ⟨c1, c2⟩ := eq_chg ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ V _ W' s' z' cv co' h (pn n m)
  refine ⟨fun l _ ⟨_, _, a1, δ, δ0, r, a2⟩ => c1 l ?_, fun u u' nu mu => ?_⟩
  · have ax : ∀ a r, IsOrdinaryFormApproximation T v D x ζ V (σ s) l (σ a) r → IsOrdinaryFormApproximation T v D x ζ W s l a r := fun a r ⟨b1, b2, b3, b4⟩ => ⟨(l2 a).1 b1, (fm _ a).1 b2, b3, b4.mono fun k f y ⟨y0, y1⟩ => by
      have := f (σ y) ⟨by simpa using y0, fun d => by rw [cm, y1, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, map_pow, (ky p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd iso hζ k).2 N σ hσ]⟩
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
  have ty1 : ∀ a ∈ OrdinaryDiscRegularFunctions T x W, ∀ k, ty T D (σ s) z' (σ a) k = galoisExtendCompletion g (ty T D s z a k) := fun a a1 k => by
    rw [ty, ty, ← (Function.Semiconj.iterate_right (f := σ) (ga := fun b => D b / D s) (gb := fun b => D b / D (σ s)) (fun b => (d2 b).symm) k).eq,
      mv m _ (hR.le (Set.MapsTo.iterate (s := (R : Set T.KK)) S.derivationDivMem₂ k (hR.ge a1))), map_div₀, map_natCast]
  refine ⟨c2, fun ρ b l nb => c3 ρ (σ.surjective.forall.2 fun a a1 a2 k => ?_) l ⟨pn n m, pn nu mu, σ.surjective.forall.2 fun a a1 a2 => ?_⟩⟩ <;> rw [l2] at a1 <;> rw [fm] at a2
  · rw [ty1 a a1, galoisExtendCompletion_norm, hσ.2.2]
    exact b a a1 a2 k
  · simpa only [ty1 a a1, e, mv mu a a1, Function.comp_def, map_mul, map_pow] using (nb.2.2 a a1 a2).map (galoisExtendCompletion g) (galoisExtendCompletion_continuous g)
end ProPGrothendieck.CurveTowers.A.P
