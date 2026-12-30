import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem crossRatio_crossRatio_eq {k : Type} [Field k] {a b c x y z w : k} (h : a - b ≠ 0) (i : c - a ≠ 0) (j : c - b ≠ 0) (hx : x - b ≠ 0) (hy : y - b ≠ 0) (hz : z - b ≠ 0) (hw : w - b ≠ 0) :
    xr (xr a b c x) (xr a b c y) (xr a b c z) (xr a b c w) = xr x y z w := by
  have e : ∀ s t, s - b ≠ 0 → t - b ≠ 0 → xr a b c s - xr a b c t = (s - t) * ((a - b) * (c - b) / ((c - a) * (s - b) * (t - b))) := fun s t m n => by
    simp only [xr]; field_simp; ring
  rw [xr, e _ _ hw hx, e _ _ hz hy, e _ _ hw hy, e _ _ hz hx, xr]
  by_cases q : (w - y) * (z - x) = 0
  · rw [q, div_zero, mul_mul_mul_comm (w - y), q, zero_mul, div_zero]
  have := left_ne_zero_of_mul q
  have := right_ne_zero_of_mul q
  field_simp
theorem crossRatio_swap_eq_one_sub {k : Type} [Field k] {x y z w : k} (h : w - y ≠ 0) (i : z - x ≠ 0) : xr z y x w = 1 - xr x y z w := by
  have : x - z ≠ 0 := fun e => i (by linear_combination -e)
  simp only [xr]; field_simp; ring
section
variable {p : ℕ} [Fact p.Prime]
theorem appr_eq_val_toZModPow (x : ℤ_[p]) (n : ℕ) : x.appr n = (PadicInt.toZModPow n x).val := (ZMod.val_natCast_of_lt (x.appr_lt n)).symm
theorem norm_pow_sub_one_lt_one₄ {w : PadicAlgCl p} (h : ‖w - 1‖ < 1) (m : ℕ) : ‖w ^ m - 1‖ < 1 := by
  induction m with
  | zero => simp
  | succ m i =>
    rw [show w ^ (m + 1) - 1 = w * (w ^ m - 1) + (w - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt_one₆ h, one_mul]) h)
theorem norm_crossRatio_add_one_lt_one₂ {z o : PadicAlgCl p} (h : ‖z - 1‖ < 1) (z1 : z - 1 ≠ 0) (i : 1 ≤ ‖o - 1‖) : ‖xr 1 (z ^ 2) z o + 1‖ < 1 := by
  have h2 := norm_pow_sub_one_lt_one₄ h 2
  have e : ‖o - z ^ 2‖ = ‖o - 1‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := o - 1) (y := -(z ^ 2 - 1)) (by rw [norm_neg]; exact (h2.trans_le i).ne')
    rw [norm_neg, max_eq_left (h2.le.trans i)] at this
    rw [← this]; congr 1; ring
  have q : 0 < ‖o - 1‖ := one_pos.trans_le i
  have n : o - z ^ 2 ≠ 0 := norm_pos_iff.1 (e ▸ q)
  rw [show xr 1 (z ^ 2) z o + 1 = (-((z - 1) * (o - 1)) - (z ^ 2 - 1)) / (o - z ^ 2) by simp only [xr]; field_simp; ring, norm_div, e, div_lt_one q]
  exact padicAlgCl_norm_sub_le_max.trans_lt (max_lt (by rw [norm_neg, norm_mul]; exact mul_lt_of_lt_one_left q h) (h2.trans_le i))
variable {r : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] [Pf E]
  {X : Mx (cy p K Ω) 0 r P E} {κ : E →* CuspidalAut X.S} {ι : Ω →+* PadicAlgCl p} {u : Subgroup P → Cusp₂ X.S → PadicAlgCl p} {ζ : ℕ → PadicAlgCl p}
  (H : AllLayersGenusZero X.S) (ka : IsCuspidalConjugationAction X κ) (A : At u ζ) (gd : Gd X κ ι u) (al : CrossRatiosInRange X ι u) {O : Subgroup P} {a b c d : Cusp₂ X.S} (l : IsLayer₂ X.S O) (s : ThreeDistinctCuspClasses O a b c) (t : ThreeDistinctCuspClasses O a b d)
include H ka A gd al l s t
theorem crossRatio_stable_of_norm_sub_int_lt_one (t₀ : ℤ) (h : ‖cr u O a b c d - t₀‖ < 1) (q : ¬ (p : ℤ) ∣ t₀ * (t₀ - 1)) : CrossRatioRootsEquivariantNearOne X κ ι u O a b c d := by
  obtain ⟨k, hk⟩ := gd O a b c d t₀ l s t h q
  have l' := l.step k s.1
  obtain ⟨T, -, tv, -⟩ := (H _ l').1.2
  choose w hw using fun x => al _ a b c x l'
  have k1 : ∀ N, CuspidalAut.PreservesLayerAndCuspClasses (κ 1) N := fun N => by rw [map_one]; exact ⟨Subgroup.map_id N, fun _ => .rfl⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E)
    (U := ({e | CuspidalAut.PreservesLayerAndCuspClasses (κ e) O} ∩ {e | CuspidalAut.PreservesLayerAndCuspClasses (κ e) (sb O a b k)}) ∩ ⋂ x ∈ T, X.π ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[K] Ω) (w x)))
    (((ka.2 _ l).inter (ka.2 _ l')).inter (isOpen_biInter_finset fun x _ => (stabilizer_isOpen_of_isIntegral (w x)).preimage X.π.continuous))
    ⟨⟨k1 _, k1 _⟩, Set.mem_iInter₂.2 fun x _ => by simp⟩
  refine ⟨U.toOpenSubgroup, fun e m g pa c1 => hk e g pa c1 (hU m).1.1 (hU m).1.2 fun x => ?_⟩
  obtain ⟨y, ⟨my, cl⟩, -⟩ := tv x
  have f : X.π e (w y) = w y := Set.mem_iInter₂.1 (hU m).2 y my
  rw [show cr u (sb O a b k) a b c x = cr u (sb O a b k) a b c y by simp only [cr, (A.sep _ _ _ l').2 cl], ← hw, ← pa, f]
theorem crossRatio_three_cusps_two_orders (p2 : p ≠ 2) (n : ℕ) {y : P} (m : y ∈ O) {z o : PadicAlgCl p} {N : Subgroup P} (eN : N = sb O a b n) (ez : z = ζ n ^ (ps O a b y).appr n) (eo : o = cr u N a b c d)
    (pz : IsPrimitiveRoot z p) (h : 1 ≤ ‖cr u O a b c d - 1‖) : z = cr u N a b c (y • c) ∧ o ≠ z ^ 2 ∧
    (ThreeDistinctCuspClasses N c (y • y • c) (y • c) ∧ ThreeDistinctCuspClasses N c (y • y • c) d ∧ CrossRatioRootsEquivariantNearOne X κ ι u N c (y • y • c) (y • c) d ∧ cr u N c (y • y • c) (y • c) d = xr 1 (z ^ 2) z o) ∧
    ThreeDistinctCuspClasses N (y • c) (y • y • c) c ∧ ThreeDistinctCuspClasses N (y • c) (y • y • c) d ∧ CrossRatioRootsEquivariantNearOne X κ ι u N (y • c) (y • y • c) c d ∧ cr u N (y • c) (y • y • c) c d = 1 - xr 1 (z ^ 2) z o := by
  subst eN
  have l' := l.step n s.1
  have q := fun x y => A.sep _ x y l'
  have v := fun {x y} (h : ¬ SameCuspClass O x y) => sub_ne_zero.2 (mt (q x y).1 (mt (.mono (coveringSubgroup_le n)) h))
  have s1 := s.cl ⟨y, m, rfl⟩
  have s2 := s1.cl ⟨y, m, rfl⟩
  have e0 : cr u (sb O a b n) a b c c = 1 := (div_eq_one_iff_eq (mul_ne_zero (v s.2.2) (v s.2.1))).2 (mul_comm _ _)
  have e1 := A.deck O a b c c n l s s y m
  have e2 := A.deck O a b c _ n l s s1 y m
  rw [e0, mul_one, ← ez] at e1
  rw [e1, ← ez, ← sq] at e2
  have pp : p.Prime := Fact.out
  have n1 : ‖z - 1‖ < 1 := norm_sub_one_lt_one_of_pow_prime₂ (by simp [pz.pow_eq_one])
  have no : 1 ≤ ‖o - 1‖ := not_lt.1 fun f => not_lt.2 h (by rw [← A.root O a b c d n l s t, ← eo]; exact norm_pow_sub_one_lt_one₄ f _)
  have d0 : ∀ j, o ≠ z ^ j := fun j f => not_lt.2 no (f ▸ norm_pow_sub_one_lt_one₄ n1 j)
  have d1 : z ≠ 1 := pz.ne_one pp.one_lt
  have d2 : z ^ 2 ≠ 1 := pz.pow_ne_one_of_pos_of_lt two_ne_zero (lt_of_le_of_ne pp.two_le p2.symm)
  have d3 : z ≠ z ^ 2 := fun f => d1 (mul_left_cancel₀ (pz.ne_zero pp.ne_zero) (by linear_combination -f))
  have w : ∀ {x x' i j}, cr u (sb O a b n) a b c x = i → cr u (sb O a b n) a b c x' = j → i ≠ j → ¬ SameCuspClass (sb O a b n) x x' := fun i j k f =>
    k (by rw [← i, ← j]; simp only [cr, (q _ _).2 f])
  have b1 : cr u (sb O a b n) c (y • y • c) (y • c) d = xr 1 (z ^ 2) z o := by
    rw [← e2, ← e0, eo, ← e1]; exact (crossRatio_crossRatio_eq (v s.1) (v s.2.1) (v s.2.2) (v s.2.2) (v s2.2.2) (v s1.2.2) (v t.2.2)).symm
  have t1 : ThreeDistinctCuspClasses _ c (y • y • c) (y • c) := ⟨w e0 e2 d2.symm, w e1 e0 d1, w e1 e2 d3⟩
  have t2 : ThreeDistinctCuspClasses _ c (y • y • c) d := ⟨t1.1, w eo.symm e0 (by simpa using d0 0), w eo.symm e2 (d0 2)⟩
  have t3 : ThreeDistinctCuspClasses _ (y • c) (y • y • c) c := ⟨t1.2.2, mt .symm t1.2.1, t1.1⟩
  have t4 : ThreeDistinctCuspClasses _ (y • c) (y • y • c) d := ⟨t1.2.2, w eo.symm e1 (by simpa using d0 1), t2.2.2⟩
  have b2 : cr u (sb O a b n) (y • c) (y • y • c) c d = 1 - xr 1 (z ^ 2) z o := by
    rw [← b1]; exact crossRatio_swap_eq_one_sub (sub_ne_zero.2 (mt (q _ _).1 t2.2.2)) (sub_ne_zero.2 (mt (q _ _).1 t1.2.1))
  have nb := norm_crossRatio_add_one_lt_one₂ n1 (sub_ne_zero.2 d1) no
  have dv : ¬ (p : ℤ) ∣ 2 := fun f => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (by exact_mod_cast f))
  refine ⟨e1.symm, d0 2, ⟨t1, t2, crossRatio_stable_of_norm_sub_int_lt_one H ka A gd al l' t1 t2 (-1) ?_ (by simpa using dv), b1⟩, t3, t4, crossRatio_stable_of_norm_sub_int_lt_one H ka A gd al l' t3 t4 2 ?_ (by simpa using dv), b2⟩
  · rw [b1]; simpa using nb
  · rw [b2, ← norm_neg, show -(1 - xr 1 (z ^ 2) z o - ((2 : ℤ) : PadicAlgCl p)) = xr 1 (z ^ 2) z o + 1 by push_cast; ring]; exact nb
end
theorem ringHomClass_map_crossRatio {k k' : Type} [Field k] [Field k'] {F : Type} [FunLike F k k'] [RingHomClass F k k'] (f : F) (x y z w : k) : f (xr x y z w) = xr (f x) (f y) (f z) (f w) := by
  simp only [xr, map_div₀, map_mul, map_sub]
theorem equalityFromRootsOfUnity_of_crossRatios (ly : LayersGenusZero) (cx : CrossRatiosDetermineFourthPoint) (da : CuspCoordinatesDescent) (tp : CrossRatioTransport) : EqualityFromRootsOfUnity := by
  intro p _ n0 K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka A gd O a b c d e g α x x' l s t pa eα ex ex' h h' fo n
  subst ex ex'
  have pp : p.Prime := Fact.out
  have H : AllLayersGenusZero X.S := ly p n0 P X.S
  have al := da p n0 K Ω P E X p2 κ ι u ζ ka A gd
  have T := fun O a b c d l s t => tp p n0 K Ω P E X p2 κ ι u ζ ka A al O a b c d e g α l s t pa eα
  obtain ⟨-, lk, -, M⟩ := H O l
  obtain ⟨l', M⟩ := M α
  have tm : ∀ {c}, ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses (CuspidalAut.mp α O) (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) := fun s => ⟨mt (M _ _).1.1 s.1, mt (M _ _).1.1 s.2.1, mt (M _ _).1.1 s.2.2⟩
  obtain ⟨k, -, hm, hv⟩ := lk.cusp a
  obtain ⟨y, m, hy⟩ : ∃ y ∈ O, ps O a b y = p ^ n := ⟨_, (hm _).2 (dvd_mul_right _ ((p : ℤ_[p]) ^ n)), by rw [hv _ _ _ (lk.ps a b)]; simp [dv, SameCuspClass.rfl, s.1]⟩
  have ap : (ps O a b y).appr (n + 1) = p ^ n := by
    rw [hy, appr_eq_val_toZModPow, map_pow, map_natCast, ← Nat.cast_pow, ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right pp.one_lt n.lt_succ_self)]
  have pz : IsPrimitiveRoot (ζ (n + 1) ^ (ps O a b y).appr (n + 1)) p := ap ▸ (A.prim (n + 1)).pow (pow_pos pp.pos _) (pow_succ _ _)
  obtain ⟨ez, d1, ⟨t1, t2, s1, b1⟩, t3, t4, s2, b2⟩ := crossRatio_three_cusps_two_orders H ka A gd al l s t p2 (n + 1) m rfl rfl rfl pz h
  have lN := l.step (n + 1) s.1
  obtain ⟨z, hz⟩ := al _ a b c (y • c) lN
  obtain ⟨o, ho⟩ := al _ a b c d lN
  obtain ⟨o', ho'⟩ := al _ (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) (α.1.2.2 d) ((H _ lN).2.2.2 α).1
  rw [← ez] at hz
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have p0 : IsPrimitiveRoot z p := (IsPrimitiveRoot.map_iff_of_injective ι.injective).1 (hz ▸ pz)
  have p1 : IsPrimitiveRoot (X.π e z) p := p0.map_of_injective (X.π e).injective
  have gz : ι (X.π e z) = ζ (n + 1) ^ (ps (CuspidalAut.mp α O) (α.1.2.2 a) (α.1.2.2 b) (α.1.1 y)).appr (n + 1) := by
    have c1 : X.π e z = z ^ (PadicInt.toZModPow (n + 1) (cy p K Ω (X.π e)).1).val :=
      cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ (X.π e)) _ (by rw [pow_succ', pow_mul, p0.pow_eq_one, one_pow])
    rw [(M a b).2.1 y m, eα, (ka.1 e).2, c1, map_pow, hz, ← pow_mul, appr_eq_val_toZModPow, appr_eq_val_toZModPow, map_mul, ZMod.val_mul, mul_comm, ← pow_eq_pow_mod _ (A.prim (n + 1)).pow_eq_one]
  obtain ⟨-, d2, ⟨-, -, s3, b3⟩, -, -, s4, b4⟩ := crossRatio_three_cusps_two_orders H ka A gd al l' (tm s) (tm t) p2 (n + 1) (y := α.1.1 y) ⟨y, m, rfl⟩ ((M a b).2.2 _) gz ho' (p1.map_of_injective ι.injective) h'
  simp only [← CuspidalAut.smul] at s3 s4 b3 b4
  have f1 := T _ _ _ _ _ lN t1 t2 s1 s3
  have f2 := T _ _ _ _ _ lN t3 t4 s2 s4
  rw [b3, b1] at f1
  rw [b4, b2, map_sub, map_one] at f2
  rw [← A.root _ _ _ _ _ (n + 1) l' (tm s) (tm t), ← A.root _ _ _ _ _ (n + 1) l s t, ← (M a b).2.2, ← ho', ← ho, map_pow, ← div_pow, ← pa, ← map_div₀,
    isOfFinOrder_pow, or_iff_left (pow_pos pp.pos _).ne'] at fo
  rw [← hz, ← ho] at d1 f1 f2
  rw [ringHomClass_map_crossRatio, map_one, map_pow, ← pa, ← pa, ← map_one ι, ← map_pow, ← ringHomClass_map_crossRatio, ← ringHomClass_map_crossRatio] at f1 f2
  rw [← map_div₀] at f1
  rw [← map_sub, ← map_sub, ← map_div₀] at f2
  have I : ∀ {x}, IsOfFinOrder (ι x) → IsOfFinOrder x := fun h => (Function.Injective.isOfFinOrder_iff (f := ι.toMonoidHom) ι.injective).1 h
  have f0 := I fo
  have o0 : X.π e o ≠ 0 := fun f => f0.isUnit.ne_zero (by rw [f, div_zero])
  have eo : o' / X.π e o * X.π e o = o' := div_mul_cancel₀ _ o0
  have := cx Ω p (X.π e z) _ (X.π e o) (xr 1 (X.π e z ^ 2) (X.π e z)) pp p2 p1 f0 o0 (fun _ => rfl) (by
    rw [eo]
    rintro _ (rfl | rfl)
    · exact fun f => d1 (by rw [← map_pow] at f; rw [(X.π e).injective f, map_pow])
    · exact fun f => d2 (by rw [f, map_pow])) (eo.symm ▸ I f1) (eo.symm ▸ I f2)
  rw [Tr, ← ho, ← ho', ← pa, ← eo, this, one_mul]
end ProPGrothendieck.AbsoluteGenusZero
