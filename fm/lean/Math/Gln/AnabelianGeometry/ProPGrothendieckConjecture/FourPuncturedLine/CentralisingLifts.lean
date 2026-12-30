import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.FunctionFieldTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField Polynomial NumberFieldCase₂.W
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {c : k}
theorem pt_tr (tr : Transcendental k t) : Algebra.trdeg k k⟮t⟯ = 1 := by
  rw [← (RatFunc.algEquivOfTranscendental t tr).trdeg_eq, ← trdeg_add_eq k (Polynomial k),
    trdeg_eq_zero_iff.2 (IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial k))), add_zero, Polynomial.trdeg_of_isDomain]
theorem pt_one {U : ValuationSubring Ω} {x : Ω} (n : x ≠ 0) (a : x ∈ U) (b : x⁻¹ ∈ U) : U.valuation x = 1 :=
  ((U.valuation_le_one_iff _).2 a).eq_of_not_lt fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim n (· b)
theorem pt_le {U : ValuationSubring Ω} {x y : Ω} (a : y ∈ U) (l : U.valuation (x - y) < 1) : x ∈ U := by
  simpa using add_mem ((U.valuation_le_one_iff _).1 l.le) a
theorem pt_val {U : ValuationSubring Ω} (h : ∀ a, algebraMap k Ω a ∈ U) (l : U.valuation (t - algebraMap k Ω c) < 1) {r : k[X]} (n : r ≠ 0) :
    U.valuation (aeval t r) = U.valuation (t - algebraMap k Ω c) ^ r.rootMultiplicity c := by
  obtain ⟨s, e, d⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r n c
  obtain ⟨w, x⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := s)
  have m : aeval t w ∈ U := Algebra.adjoin_le (S := { U.toSubring.toSubsemiring with algebraMap_mem' := h }) (Set.singleton_subset_iff.2 (pt_le (h c) l)) (aeval_mem_adjoin_singleton k t)
  have o : U.valuation (algebraMap k Ω (eval c s)) = 1 := pt_one (by simpa [dvd_iff_isRoot] using d) (h _) (map_inv₀ (algebraMap k Ω) _ ▸ h _)
  have : U.valuation (aeval t s) = 1 := by
    rw [sub_eq_iff_eq_add.1 x, map_add, aeval_C, U.valuation.map_add_eq_of_lt_right, o]
    rw [o, map_mul, map_mul, map_sub, aeval_X, aeval_C]
    exact (mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 m)).trans_lt l
  conv_lhs => rw [e]
  simp [this]
theorem mem_iff_mem_of_places_at_same_point {U W : ValuationSubring Ω} (n : t - algebraMap k Ω c ≠ 0) (h : ∀ a, algebraMap k Ω a ∈ U) (l : U.valuation (t - algebraMap k Ω c) < 1) (h' : ∀ a, algebraMap k Ω a ∈ W)
    (l' : W.valuation (t - algebraMap k Ω c) < 1) {z} (m : z ∈ k⟮t⟯) : z ∈ U ↔ z ∈ W := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  by_cases a : r = 0
  · simp [a]
  by_cases b : s = 0
  · simp [b]
  have : ∀ {U : ValuationSubring Ω}, (∀ a, algebraMap k Ω a ∈ U) → U.valuation (t - algebraMap k Ω c) < 1 → (aeval t r / aeval t s ∈ U ↔ s.rootMultiplicity c ≤ r.rootMultiplicity c) := fun {U} h l => by
    have p : 0 < U.valuation (t - algebraMap k Ω c) := zero_lt_iff.2 (by simpa using n)
    rw [← U.valuation_le_one_iff, map_div₀, pt_val h l a, pt_val h l b, div_le_one₀ (pow_pos p _), pow_le_pow_iff_right_of_lt_one₀ p l]
  rw [this h l, this h' l']
end
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {t : Ω} [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] {V : ValuationSubring Ω}
theorem pt_conj {q : ℚ} (tr : Transcendental ℚ t) (v : IsPlaceTrivialOnConstants ℚ V) (l : V.valuation (t - q) < 1) (s : Ω ≃ₐ[ℚ⟮t⟯] Ω) : ∃ g ∈ Ge ℚ⟮t⟯, ∀ y ∈ V, (s * g) y ∈ V := by
  let A := algebraicClosure ℚ Ω
  have le : ∀ x ∈ ℚ⟮t⟯, x ∈ A⟮t⟯ := (adjoin_le_iff (T := A⟮t⟯.toSubfield.toIntermediateField fun c => SubfieldClass.ratCast_mem _ c)).2 (Set.singleton_subset_iff.2 (mem_adjoin_simple_self A t))
  have : Algebra.IsAlgebraic A⟮t⟯ Ω := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮t⟯) z).ringHom_of_comp_eq
    ((algebraMap ℚ⟮t⟯ Ω).codRestrict A⟮t⟯ fun w => le _ w.2) (RingHom.id _) (RingHom.injective _) rfl⟩
  have := isGalois_of_isAlgClosed_of_charZero A⟮t⟯
  have e : algebraMap A Ω q = q := map_ratCast _ q
  have st : s (t - q) = t - q := by rw [map_sub, map_ratCast, show s t = t from s.commutes ⟨t, mem_adjoin_simple_self _ t⟩]
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := A⟮t⟯) V (V.comap (s : Ω →+* Ω)) (ValuationSubring.ext _ _ fun z => mem_iff_mem_of_places_at_same_point (k := A) (c := q) (U := V) (W := V.comap (s : Ω →+* Ω))
    (fun o => tr (by rw [sub_eq_zero.1 o]; exact mem_algebraicClosure_iff.1 (q : A).2)) (fun a => v.2 _ (mem_algebraicClosure_iff.1 a.2)) (e ▸ l)
    (fun a => v.2 _ (isAlgebraic_algEquiv_apply _ s (mem_algebraicClosure_iff.1 a.2))) (by
      rw [e, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at *
      refine l.imp_right fun a b => a ?_
      rwa [← st, ← map_inv₀]) z.2)
  exact ⟨.ofRingEquiv (f := g.toRingEquiv) fun x => g.commutes ⟨x.1, le _ x.2⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => g.commutes (algebraMap A _ ⟨x, mem_algebraicClosure_iff.2 a⟩), fun y m => (hg y).2 m⟩
omit [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] in
theorem pt_comp (v : IsPlaceTrivialOnConstants ℚ V) (r : ∀ x ∈ V, ∃ c, IsAlgebraic ℚ c ∧ V.valuation (x - c) < 1) (O : ValuationSubring Ω) :
    ∃ W : ValuationSubring Ω, (∀ y, y ∈ W ↔ ∃ c ∈ O, IsAlgebraic ℚ c ∧ V.valuation (y - c) < 1) ∧ ∀ y c, IsAlgebraic ℚ c → V.valuation (y - c) < 1 → (W.valuation y < 1 ↔ O.valuation c < 1) := by
  have ml : ∀ {a b c d}, IsAlgebraic ℚ c → IsAlgebraic ℚ d → V.valuation (a - c) < 1 → V.valuation (b - d) < 1 → V.valuation (a * b - c * d) < 1 := fun x y z w =>
    valuation_mul_sub_mul_lt_one₃ z w ((V.valuation_le_one_iff _).2 (pt_le (v.2 _ y) w)) ((V.valuation_le_one_iff _).2 (v.2 _ x))
  have iv : ∀ {y c}, IsAlgebraic ℚ c → c ≠ 0 → V.valuation (y - c) < 1 → V.valuation (y⁻¹ - c⁻¹) < 1 := fun {y c} a n l => by
    have o := pt_one n (v.2 _ a) (v.2 _ a.inv)
    have o' : V.valuation y = 1 := by rw [← o] at l ⊢; exact V.valuation.map_eq_of_sub_lt l
    rwa [inv_sub_inv (by rintro rfl; simp at o') n, map_div₀, map_mul, o, o', mul_one, div_one, Valuation.map_sub_swap]
  let W : ValuationSubring Ω :=
    { carrier := {y | ∃ c ∈ O, IsAlgebraic ℚ c ∧ V.valuation (y - c) < 1}
      mul_mem' := fun ⟨c, m, a, l⟩ ⟨d, n, b, o⟩ => ⟨c * d, mul_mem m n, a.mul b, ml a b l o⟩
      add_mem' := fun ⟨c, m, a, l⟩ ⟨d, n, b, o⟩ => ⟨c + d, add_mem m n, a.add b, by rw [add_sub_add_comm]; exact V.valuation.map_add_lt l o⟩
      one_mem' := ⟨1, O.one_mem, isAlgebraic_one, by simp⟩
      zero_mem' := ⟨0, O.zero_mem, isAlgebraic_zero, by simp⟩
      neg_mem' := fun ⟨c, m, a, l⟩ => ⟨-c, neg_mem m, a.neg, by rwa [neg_sub_neg, Valuation.map_sub_swap]⟩
      mem_or_inv_mem' := fun y => by
        by_cases m : y ∈ V
        · obtain ⟨c, a, l⟩ := r y m
          by_cases n : c ∈ O
          · exact .inl ⟨c, n, a, l⟩
          · exact .inr ⟨c⁻¹, (O.mem_or_inv_mem c).resolve_left n, a.inv, iv a (fun e => n (e ▸ O.zero_mem)) l⟩
        · exact .inr ⟨0, O.zero_mem, isAlgebraic_zero, by rw [sub_zero, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, inv_inv]; exact .inr m⟩ }
  refine ⟨W, fun _ => .rfl, fun y c a l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at h ⊢
    refine (em (c = 0)).imp_right fun n m => h.elim (fun e => n (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v a (by simpa [e] using l))) (· ⟨_, m, a.inv, iv a n l⟩)
  · rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
    refine (em (y = 0)).imp_right fun n ⟨d, m, b, o⟩ => ?_
    have := ml a b l o
    rw [mul_inv_cancel₀ n] at this
    have := congrArg O.valuation (sub_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v (isAlgebraic_one.sub (a.mul b)) this))
    rw [map_one, map_mul] at this
    exact ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 m)).trans_lt h).ne' this
omit [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] in
theorem pt_iff (s : Ω ≃+* Ω) (h : ∀ a ∈ V, V.valuation (s a - a) < 1) (a : Ω) : s a ∈ V ↔ a ∈ V := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => pt_le m (h a m)⟩
  have l : V.valuation a⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by rwa [inv_inv]))
  have := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv] at this
  exact this.elim (fun e => n (by rw [show a = 0 by simpa using e]; exact V.zero_mem)) (· m)
omit [IsAlgClosed Ω] in
include t in
theorem pt_emb (p : ℕ) [Fact p.Prime] : Nonempty (Ω →+* PadicAlgCl p) := by
  have h0 : Cardinal.aleph0 < Cardinal.mk (PadicAlgCl p) := Cardinal.aleph0_lt_continuum.trans_le ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
    (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective))
  obtain ⟨φ, -⟩ := emb_card ℚ Ω (PadicAlgCl p) Cardinal.mk_le_aleph0 h0 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ⟮t⟯ Ω).trans
    ((max_le ((cardinalMk_adjoin_le ℚ {t}).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl).trans h0.le))
  exact ⟨φ⟩
theorem pt_cen {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (d : X.D) (h : ∀ q, X.A.N.j q = d * X.A.N.j q * d⁻¹) (n : X.P) : Commute (X.A.N.π d) (X.M.j n) := by
  obtain ⟨e, e1, e2, e3⟩ := X.A.pt (X.A.N.π d)
  obtain ⟨q, hq⟩ := (X.A.N.ex (e * d⁻¹)).1 (by simp [e1])
  obtain rfl : e = X.A.N.j q * d := by simp [hq]
  obtain ⟨-, c1, c2⟩ := (CuspidalExtension.unitriangular_CU_holds p 0 4 X.Q X.A.N.S (by norm_num)).2.2 (Fin.last 3)
  have e4 := X.A.N.inj ((by rw [map_mul, map_mul, map_inv]; conv_lhs => rw [h (X.A.N.S.c _ _)]
                            group : X.A.N.j (q * X.A.N.S.c (Fin.last 3) (.ofAdd 1) * q⁻¹) = _).trans e3)
  rw [(c2 _ _ (isConj_iff.2 ⟨q, e4⟩).symm).2] at e4
  obtain ⟨a, rfl⟩ := c1 q (mul_inv_eq_iff_eq_mul.1 e4)
  have k1 : X.A.φ (X.A.N.S.c (Fin.last 3) (.ofAdd 1)) = 1 := X.A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  have k : X.A.φ (X.A.N.S.c (Fin.last 3) a) = 1 := PadicInt.denseRange_natCast.induction_on (p := fun a => X.A.φ (X.A.N.S.c (Fin.last 3) (.ofAdd a)) = 1) a.toAdd
    (isClosed_singleton.preimage (X.A.φ.continuous.comp ((X.A.N.S.c _).continuous.comp continuous_ofAdd))) fun m => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, k1, one_pow]
  obtain ⟨w, rfl⟩ := X.A.onto n
  rw [map_mul, X.A.fj, k, map_one, one_mul] at e2
  rw [← show _ = X.A.N.π d from e2, ← X.A.fj]
  exact (show Commute d _ from mul_inv_eq_iff_eq_mul.1 (h w).symm).map X.A.f
omit [IsAlgClosed Ω] in
theorem pt_rat (O : ValuationSubring Ω) (q : ℚ) {a : ℕ} (n : a ≠ 0) (h : ((q.den * a : ℕ) : Ω)⁻¹ ∈ O) : (q : Ω) ∈ O := by
  have : (a : Ω) ≠ 0 := Nat.cast_ne_zero.2 n
  convert mul_mem (mul_mem (intCast_mem O q.num) (natCast_mem O a)) h using 1
  rw [Rat.cast_def, Nat.cast_mul]
  field_simp
theorem pt_of' (p : ℕ) [Fact p.Prime] (b0 : G.B0) (cz : G.InertiaLiftsToCentraliser) : RationalPointSection p := by
  rintro Ω _ iq t _ V e q S' hp tr al ⟨q0, q1, he, mt, et⟩ hS
  have : CharZero Ω := algebraRat.charZero Ω
  obtain rfl : iq = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨X, j, ⟨T, u, P, ln, lk, -⟩, jc, -, jk, jπ, -⟩ := b0 p Ω t hp tr al
  have := isGalois_of_isAlgClosed_of_charZero ℚ⟮t⟯
  have hN : (ThricePuncturedProPKernel p t).Normal := jk ▸ inferInstance
  have hG := Ge_normal₃ ℚ⟮t⟯
  have NG : ThricePuncturedProPKernel p t ≤ Ge ℚ⟮t⟯ := Subgroup.map_subtype_le _
  have vq : ∀ c : ℚ, (c : Ω) ∈ V := fun c => pt_rat V c one_ne_zero (by_contra fun n => by
    have := (he (c.den * 1 : ℕ)).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr n))
    simp at this)
  have l : V.valuation (t - q) < 1 := (he (⟨t, mt⟩ - ⟨q, vq q⟩)).1 (by
    rw [map_sub, et, map_ratCast, sub_eq_zero]
    exact (eq_ratCast (e.comp ((Rat.castHom Ω).codRestrict V vq)) q).symm)
  have aq : ∀ c : ℚ, IsAlgebraic ℚ (c : Ω) := fun c => isAlgebraic_algebraMap c
  have v : IsPlaceTrivialOnConstants ℚ V := ⟨fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (fun z => tr (sub_eq_zero.1 z ▸ aq q)) (· (o ▸ ValuationSubring.mem_top _)), fun x a => mem_valuationSubring_of_isIntegral_base V vq a.isIntegral⟩
  have d := pt_tr tr
  have sv : ∀ s ∈ S', ∀ y c, V.valuation (y - c) < 1 → V.valuation (s y - y - (s c - c)) < 1 := fun s m y c o => by
    rw [sub_sub_sub_comm, ← map_sub]
    refine V.valuation.map_sub_lt ?_ o
    rwa [FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V s fun x => ⟨fun h => by simpa using (hS _).1 (inv_mem m) _ h, (hS _).1 m x⟩]
  have l2 : V.valuation (t * (1 - t) - (q * (1 - q) : ℚ)) < 1 := by
    push_cast
    exact valuation_mul_sub_mul_lt_one₃ l (by rwa [sub_sub_sub_cancel_left, Valuation.map_sub_swap]) ((V.valuation_le_one_iff _).2 (sub_mem V.one_mem mt)) ((V.valuation_le_one_iff _).2 (vq q))
  have n2 : q * (1 - q) ≠ 0 := mul_ne_zero (by rintro rfl; simp at q0) (sub_ne_zero.2 (by rintro rfl; simp at q1))
  refine ⟨?_, le_antisymm (fun γ m => ?_) (le_inf le_sup_right NG), eq_top_iff.2 fun s _ => ?_, q.den * (p * (q * (1 - q)))⁻¹.den, by positivity, fun O hO γ m i w g => ?_⟩
  · rw [Subgroup.mul_normal]
    refine (IsCompact.mul (IsClosed.isCompact ?_) (IsClosed.isCompact ?_)).isClosed
    · rw [show (S' : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω)) = ⋂ y ∈ V, {s | s y ∈ (V : Set Ω)} from Set.ext fun s => by simpa using hS s]
      exact isClosed_biInter fun y _ => (HigherDimensionalSources.isClopen_apply_mem y _).isClosed
    · exact jk ▸ isClosed_singleton.preimage jc
  · obtain ⟨m, g⟩ := m
    obtain ⟨s, ms, n, mn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    have gs : s ∈ Ge ℚ⟮t⟯ := (mul_mem_cancel_right (NG mn)).1 g
    refine mul_mem ⟨⟨s, gs⟩, Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V v (not_not.2 (pt_one (fun z => ?_) (mul_mem mt (sub_mem V.one_mem mt) :) (by_contra fun z => ?_))) _ fun x o => ?_, rfl⟩ mn
    · rw [show t * (1 - t) = 0 from congrArg Subtype.val z] at l2
      exact n2 (Rat.cast_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v (aq _) (by rwa [zero_sub, Valuation.map_neg] at l2)))
    · have := V.valuation.map_sub_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V (t * (1 - t))).2 (.inr z)) l2
      exact n2 (Rat.cast_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v (aq _) (by rwa [sub_sub_cancel] at this)))
    · obtain ⟨c, a, r⟩ := exists_isAlgebraic_valuation_sub_lt_one d v o
      simpa [(mem_Ge_iff_fixes_algebraic _ _).1 gs c a] using sv s ms x c r
  · obtain ⟨g, m, h⟩ := pt_conj tr v l s
    rw [← mul_inv_cancel_right s g]
    exact Subgroup.mul_mem_sup (Subgroup.mem_sup_left ((hS _).2 h)) (inv_mem m)
  obtain ⟨s, ms, n, mn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
  obtain ⟨W, w1, w2⟩ := pt_comp v (fun x => exists_isAlgebraic_valuation_sub_lt_one d v) O
  have qO := pt_rat O q (Rat.den_ne_zero _) hO
  have tW : t ∈ W := (w1 t).2 ⟨q, qO, aq q, l⟩
  have iW : ∀ a ∈ W, W.valuation (s a - a) < 1 := fun a o => by
    obtain ⟨c, x, y, z⟩ := (w1 a).1 o
    exact (w2 _ _ ((isAlgebraic_algEquiv_apply _ s y).sub y) (sv s ms a c z)).2 (by simpa [(mem_Ge_iff_fixes_algebraic _ _).1 (NG mn) c y] using i c x y)
  obtain ⟨τ, ov⟩ := cz p Ω X.Q _ T t u P hp (pt_emb (t := t) p) ln W s.toRingEquiv ⟨((W.valuation_le_one_iff _).2 (mul_mem (mul_mem (natCast_mem W p) tW) (sub_mem W.one_mem tW))).eq_of_not_lt fun o => by
    have := (w2 _ _ (aq (p * (q * (1 - q)))) (by
      rw [Rat.cast_mul, Rat.cast_natCast, mul_assoc, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (natCast_mem V p))).trans_lt l2)).1 o
    rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← Rat.cast_inv, Rat.cast_eq_zero] at this
    exact this.elim (mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) n2) (· (pt_rat O _ q.den_ne_zero (mul_comm q.den _ ▸ hO))), tW⟩
    (s.commutes ⟨t, mem_adjoin_simple_self _ t⟩) (pt_iff _ iW) iW
  obtain ⟨δ, d1, d2⟩ := lk s τ 1 ov
  obtain ⟨k, hk⟩ := (X.M.ex (j w)).1 (AlgEquiv.ext fun z => Subtype.ext ((jπ w z).trans ((mem_Ge_iff_fixes_algebraic _ _).1 g _ (mem_algebraicClosure_iff.1 z.2))))
  have c := pt_cen X δ d2 k
  rw [d1, hk] at c
  rw [← jk, MonoidHom.mem_ker] at mn ⊢
  simp only [map_mul, map_inv, mn, mul_one]
  rw [c.eq]
  group
end ProPGrothendieck.FourPuncturedLine
