import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
def rkGen (p : ℕ) {G : Type} [Group G] [TopologicalSpace G] (I : Set G) {r : ℕ} (x : Fin r → G) : Prop :=
  ∀ U W : Subgroup G, U.Normal → IsOpen (U : Set G) → (∃ e, U.index = p ^ e) → I ⊆ U → U ≤ W → (∀ i, x i ∈ W) → W = ⊤
theorem rk_line (p : ℕ) [Fact p.Prime] {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F] [IsAlgClosed F] {u : F}
    (n : Transcendental K u) [ha : Algebra.IsAlgebraic K⟮u⟯ F] (hι : Nonempty (K →+* Qb p)) {N : ℕ} (c : Fin N → K) : ∃ r ≤ N, ∃ x : Fin r → F ≃ₐ[K⟮u⟯] F,
      rkGen p {δ | ∃ O, IsPlaceTrivialOnConstants K O ∧ (∀ t, O.valuation (u - algebraMap K F (c t)) = 1) ∧ ∀ z ∈ O, O.valuation (δ z - z) < 1} x := by
  classical
  have : CharZero K⟮u⟯ := algebraRat.charZero _
  obtain ⟨-, _⟩ := isGalois_and_compactSpace_of_isAlgClosed K⟮u⟯ F
  have n' : Transcendental K (AdjoinSimple.gen K u) := fun a => n (isAlgebraic_iff.1 a)
  have tp : K⟮AdjoinSimple.gen K u⟯ = ⊤ := lift_injective _ (by simp)
  let w : Option (Fin N) → K⟮u⟯ := fun o => o.elim (AdjoinSimple.gen K u)⁻¹ fun t => AdjoinSimple.gen K u - algebraMap K _ (c t)
  have hw : ∀ o, ∃! V : ValuationSubring K⟮u⟯, (∀ c, algebraMap K _ c ∈ V) ∧ (w o)⁻¹ ∉ V := by
    rintro (_ | t)
    · exact existsUnique_place_at_zero (mt IsAlgebraic.inv_iff.1 n') (top_unique (tp.ge.trans (adjoin_simple_le_iff.2 (by simpa [w] using inv_mem (mem_adjoin_simple_self K (w none))))))
    · exact existsUnique_place_at_zero (fun a => n' (by simpa [w] using a.add (isAlgebraic_algebraMap (c t)))) (top_unique (tp.ge.trans (adjoin_simple_le_iff.2
        (by simpa [w] using add_mem (mem_adjoin_simple_self K (w (some t))) (_root_.algebraMap_mem _ (c t))))))
  choose V v1 v2 using hw
  let b : Option (Fin N) → Place K K⟮u⟯ := fun o => ⟨V o, (v1 o).1, fun e => (v1 o).2 (e.ge trivial)⟩
  let S := Finset.univ.image b
  have s1 : S.card ≤ N + 1 := Finset.card_image_le.trans (by simp)
  have s0 : S.card ≠ 0 := Finset.card_ne_zero.2 (Finset.univ_nonempty.image _)
  have g0 : IsFunctionFieldOfGenus K K⟮u⟯ 0 := ((gn_holds₂ _ (RatFunc _) _ 0 ⟨_, inferInstance, inferInstance, FunctionFieldAdelesRiemannRoch.genus_ratFunc_eq_zero⟩).1 (.refl _)
    (RatFunc.algEquivOfTranscendental u n).toRingEquiv (AlgEquiv.commutes _) 0).2 rfl
  obtain ⟨Q, _, _, _, _, π, α, β, x, hπ, h⟩ := exists_grp_and_pre p ha hι g0 S
  obtain ⟨y, f⟩ := exists_free_proP_basis h rfl (r := S.card - 1) (by omega)
  choose z hz using fun i => hπ.2.1 (y i)
  refine ⟨_, by omega, z, fun U W u1 u2 ⟨e, u3⟩ u4 u5 u6 => ?_⟩
  have : Finite (_ ⧸ U) := Nat.finite_of_card_ne_zero (u3.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have := QuotientGroup.discreteTopology u2
  obtain ⟨q, q1, q2⟩ := CurveSurfaceGroup.as_lift π (QuotientGroup.mk' U) hπ.1 hπ.2.1 QuotientGroup.continuous_mk fun γ o =>
    (QuotientGroup.eq_one_iff _).2 ((hπ.2.2 γ).1 o U u1 u2 ⟨e, u3⟩ fun X O δ hX ⟨o1, o2⟩ => u4 (by
      have k : ∀ a, algebraMap K F a ∈ O := fun a => o1.ge (X.2.1 a)
      have t : O ≠ ⊤ := fun e' => X.2.2 (by rw [← o1, e']; rfl)
      have m : ∀ o, algebraMap _ F (w o)⁻¹ ∈ O := fun o => by_contra fun m => hX (Finset.mem_image.2 ⟨o, Finset.mem_univ _, Subtype.ext (v2 o _ ⟨X.2.1, fun a => m (o1.ge a)⟩).symm⟩)
      have m0 : u ∈ O := by simpa [w] using m none
      refine ⟨O, ⟨t, fun a o => ?_⟩, fun t => ((O.valuation_le_one_iff _).2 (sub_mem m0 (k _))).eq_of_not_lt fun a => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 a).elim
        (fun a => n (sub_eq_zero.1 a ▸ isAlgebraic_algebraMap _)) (· (m (some t))),
        (mem_iff_map_mem_iff_valuation_sub_lt_one (k := K) O δ.toRingEquiv (fun a => δ.commutes (algebraMap K _ a)) (rational_residue_of_isAlgebraic _ F u ha ⟨O, k, t⟩)).1 o2⟩
      obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one K a (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible o.isIntegral))
      exact k a))
  have hp : IsPGroup p (_ ⧸ U) := .of_card u3
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := f (W.map (QuotientGroup.mk' U)) (hp.to_subgroup _) fun i => ⟨_, z i, u6 i, rfl⟩
  have e := (f _ hp (q ∘ y)).unique (y₁ := q) (y₂ := (Subgroup.subtype _).comp s) ⟨(IsLocallyConstant.iff_continuous _).2 q1, rfl⟩
    ⟨s1.comp Subtype.val, funext fun i => by rw [Function.comp_apply, Function.comp_apply, MonoidHom.comp_apply, show s (y i) = _ from congrFun s2 i, ← hz, q2]; rfl⟩
  refine top_unique fun g _ => ?_
  obtain ⟨a, a1, a2⟩ := (s (π g)).2
  have a3 : a⁻¹ * g ∈ U := QuotientGroup.eq.1 (a2.trans ((DFunLike.congr_fun e (π g)).symm.trans (q2 g)))
  simpa using W.mul_mem a1 (u5 a3)
section
variable {p m : ℕ} [Fact p.Prime] {G K : Type} [Group G] [Group K] (j : K →* G) (χ : G →* ℂ_[p]) {d : G}
theorem rk_dec (hd : IsPrimitiveRoot (χ d) (p ^ (m + 1))) (hn : ∀ g, χ g ^ p ^ (m + 1) = 1) (g : G) : ∃ i < p ^ (m + 1), χ (d ^ i) = χ g :=
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  by simpa using hd.eq_pow_of_pow_eq_one (hn g)
theorem rk_zero [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (jc : Continuous j) (ji : Function.Injective j)
    (hd : IsPrimitiveRoot (χ d) (p ^ (m + 1))) (hn : ∀ g, χ g ^ p ^ (m + 1) = 1) (hj : j.range = χ.ker) {I : Set G} {r : ℕ} {x : Fin r → G} (hx : rkGen p I x)
    {f : G → ℂ_[p]} (hf : ∀ a b, f (a * b) = f a + χ a * f b) (fc : Continuous (f ∘ j)) (hI : ∀ a ∈ I, χ a = 1 ∧ f a = 0) (h0 : ∀ i, f (x i) = 0) (g : G) : f g = 0 := by
  have p0 := (Fact.out : p.Prime).ne_zero
  have n1 : ∀ a, ‖χ a‖ = 1 := fun a => (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (m + 1) p0)).1 (by rw [← norm_pow, hn, norm_one])
  have f1 : f 1 = 0 := by simpa using hf 1 1
  have fi : ∀ a, χ a * f a⁻¹ = - f a := fun a => eq_neg_of_add_eq_zero_right (by rw [← hf, mul_inv_cancel, f1])
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e0 => ?_)
  let W : Subgroup G :=
    { carrier := {a | ‖f a‖ < ε}
      one_mem' := by simpa [f1]
      mul_mem' := fun {a b} h k => by
        show ‖f _‖ < ε
        rw [hf]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h (by rw [norm_mul, n1, one_mul]; exact k))
      inv_mem' := fun {a} h => by
        have := congrArg norm (fi a)
        rw [norm_mul, n1, one_mul, norm_neg] at this
        exact this.trans_lt h }
  have o : IsOpen (W.comap j : Set K) := isOpen_lt fc.norm continuous_const
  have u : (W.comap j).map j = W ⊓ χ.ker := by rw [Subgroup.map_comap_eq, hj, inf_comm]
  have : Finite (G ⧸ j.range) := Finite.of_surjective (fun i : Fin (p ^ (m + 1)) => ((d ^ i.1 : G) : G ⧸ j.range)) fun a => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨i, i1, i2⟩ := rk_dec χ hd hn a
    refine ⟨⟨i, i1⟩, QuotientGroup.eq.2 ?_⟩
    rw [hj, MonoidHom.mem_ker, map_mul, ← i2, ← map_mul, inv_mul_cancel, map_one]
  have := Subgroup.quotient_finite_of_isOpen _ o
  have fin : (W ⊓ χ.ker).FiniteIndex := ⟨by
    rw [← u, Subgroup.index_map_of_injective _ ji]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite⟩
  have nm : (W ⊓ χ.ker).Normal := ⟨fun a h b => ⟨by
    show ‖f _‖ < ε
    rw [hf, hf, map_mul, show χ a = 1 from h.2, mul_one, fi, add_neg_cancel_comm, norm_mul, n1, one_mul]
    exact h.1, χ.normal_ker.conj_mem a h.2 b⟩⟩
  have pg : IsPGroup p (G ⧸ (W ⊓ χ.ker)) := fun a => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    have k : χ (a ^ p ^ (m + 1)) = 1 := by rw [map_pow, hn]
    have e : ∀ i : ℕ, f ((a ^ p ^ (m + 1)) ^ i) = i * f (a ^ p ^ (m + 1)) := fun i => by
      induction i with
      | zero => simpa
      | succ i h => rw [pow_succ', hf, h, k]; push_cast; ring
    have l : ‖(p : ℂ_[p])‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
      exact Padic.norm_p_lt_one
    have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).mul_const (f (a ^ p ^ (m + 1)))
    rw [zero_mul] at t
    obtain ⟨i, hi⟩ := (t.eventually (Metric.ball_mem_nhds _ e0)).exists
    refine ⟨m + 1 + i, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
    exact ⟨show ‖f _‖ < ε by rw [e]; simpa using hi, pow_mem (show _ ∈ χ.ker from k) _⟩
  have := hx _ W nm (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (by
    rw [← u, Subgroup.coe_map]
    exact (((W.comap j).isClosed_of_isOpen o).isCompact.image jc).isClosed)) (IsPGroup.iff_card.1 pg)
    (fun a h => ⟨show ‖f a‖ < ε by simpa [(hI a h).2], (hI a h).1⟩) inf_le_left fun i => show ‖f _‖ < ε by simpa [h0]
  exact (show ‖f g‖ < ε from (this.ge trivial : g ∈ W)).le.trans (zero_add _).ge
theorem rk_rank [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] (jc : Continuous j) (ji : Function.Injective j)
    (hd : IsPrimitiveRoot (χ d) (p ^ (m + 1))) (hn : ∀ g, χ g ^ p ^ (m + 1) = 1) (hj : j.range = χ.ker) {I : Set G} {r N : ℕ} {x : Fin r → G} (hx : rkGen p I x)
    (hI : ∀ a ∈ I, χ a = 1) (H : Submodule ℂ_[p] (K → ℂ_[p])) (hH : ∀ l ∈ H, Continuous l ∧ (∀ a b, l (a * b) = l a + l b) ∧ (∀ v, j v ∈ I → l v = 0) ∧
      ∀ v w, j w * d = d * j v → l w = χ d * l v) (hr : r ≤ N + 1) : Module.finrank ℂ_[p] H ≤ N := by
  have c1 : ∀ v, χ (j v) = 1 := fun v => hj.le ⟨v, rfl⟩
  have d1 : χ d - 1 ≠ 0 := sub_ne_zero.2 (hd.ne_one (one_lt_pow₀ (Fact.out : p.Prime).one_lt m.succ_ne_zero))
  have dec : ∀ g, ∃ (v : K) (i : ℕ), g = j v * d ^ i := fun g => by
    obtain ⟨i, -, h⟩ := rk_dec χ hd hn g
    obtain ⟨v, hv⟩ : g * (d ^ i)⁻¹ ∈ j.range := by rw [hj, MonoidHom.mem_ker, map_mul, ← h, ← map_mul, mul_inv_cancel, map_one]
    exact ⟨v, i, by rw [hv, inv_mul_cancel_right]⟩
  choose ρ ι hρ using dec
  have key : ∀ l ∈ H, ∀ (v : K) (a : ℕ), l (ρ (j v * d ^ a)) = l v := fun l h v a => by
    have e := hρ (j v * d ^ a)
    generalize ι _ = b, ρ _ = w at e
    have k : j (w⁻¹ * v) = d ^ b * (d ^ a)⁻¹ := by rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have z := (hH l h).2.2.2 (w⁻¹ * v) (w⁻¹ * v) (by rw [k]; exact (((Commute.refl d).pow_left b).mul_left ((Commute.refl d).pow_left a).inv_left).eq)
    have z' : l (w⁻¹ * v) = 0 := (mul_eq_zero.1 (show (χ d - 1) * _ = 0 by rw [sub_mul, ← z, one_mul, sub_self])).resolve_left d1
    have := (hH l h).2.1 w (w⁻¹ * v)
    rw [mul_inv_cancel_left, z', add_zero] at this
    exact this.symm
  have cj : ∀ l ∈ H, ∀ (v : K) (a : ℕ), ∃ w, j w * d ^ a = d ^ a * j v ∧ l w = χ d ^ a * l v := fun l h v a => by
    induction a with
    | zero => exact ⟨v, by simp⟩
    | succ a k =>
      obtain ⟨w, w1, w2⟩ := k
      obtain ⟨s, hs⟩ : d * j w * d⁻¹ ∈ j.range := hj ▸ χ.normal_ker.conj_mem _ (c1 w) d
      refine ⟨s, by rw [hs, pow_succ', mul_assoc, inv_mul_cancel_left, mul_assoc, w1, mul_assoc], ?_⟩
      rw [(hH l h).2.2.2 w s (by rw [hs, inv_mul_cancel_right]), w2, pow_succ', mul_assoc]
  let Φ : (H × ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p] :=
    { toFun := fun l i => l.1.1 (ρ (x i)) + l.2 * (χ (x i) - 1)
      map_add' := fun l l' => funext fun i => by simp; ring
      map_smul' := fun a l => funext fun i => by simp; ring }
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun ⟨⟨l, h⟩, a⟩ e => by
    have k0 : ∀ v, l (ρ (j v)) = l v := fun v => by simpa using key l h v 0
    have l1 : l 1 = 0 := by simpa using (hH l h).2.1 1 1
    have z := rk_zero j χ jc ji hd hn hj hx (f := fun g => l (ρ g) + a * (χ g - 1)) (fun g g' => by
      obtain ⟨w, w1, w2⟩ := cj l h (ρ g') (ι g)
      have e1 : g * g' = j (ρ g * w) * d ^ (ι g + ι g') := by
        conv_lhs => rw [hρ g, hρ g']
        rw [map_mul, pow_add, mul_assoc, mul_assoc, ← mul_assoc (j w), w1, mul_assoc]
      have e2 : χ g = χ d ^ ι g := by conv_lhs => rw [hρ g, map_mul, c1, one_mul, map_pow]
      rw [map_mul, e1, key l h, (hH l h).2.1, w2, ← e2]; ring)
      ((hH l h).1.congr fun v => by simp [k0, c1]) (fun g o => ⟨hI g o, by
        obtain ⟨v, rfl⟩ := hj.ge (hI g o)
        simp [k0, c1, (hH l h).2.2.1 v o]⟩) (congrFun e)
    have zd := z d
    have kd := key l h 1 1
    rw [map_one, one_mul, pow_one, l1] at kd
    rw [kd, zero_add] at zd
    exact Prod.ext (Subtype.ext (funext fun v => by simpa [k0, c1] using z (j v))) ((mul_eq_zero.1 zd).resolve_right d1)
  have : Module.Free ℂ_[p] H := .of_divisionRing _ _
  by_cases fd : Module.Finite ℂ_[p] H
  · have := LinearMap.finrank_le_finrank_of_injective inj
    simp at this
    omega
  · simp [Module.finrank_of_not_finite fd]
end
theorem rk_main {p m N : ℕ} [Fact p.Prime] {K F : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field F] [Algebra K F] [IsAlgClosed F] {u y : F} (hι : Nonempty (K →+* Qb p))
    (ι : K →+* ℂ_[p]) [ha : Algebra.IsAlgebraic K⟮u, y⟯ F] (d : F ≃ₐ[K⟮u⟯] F) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (m + 1))) (y0 : y ≠ 0) (hy : d y = algebraMap K F ζ * y)
    {c : Fin (N + 1) → K} {e : Fin (N + 1) → ℤ} (hz : y ^ p ^ (m + 1) = ∏ t, (u - algebraMap K F (c t)) ^ e t) (H : Submodule ℂ_[p] (Ge K⟮u, y⟯ → ℂ_[p]))
    (hH : ∀ l ∈ H, l ∈ PadicComplexHoms p (MaxProPUnramifiedKernel K⟮u, y⟯ ∅ p : Set (Ge K⟮u, y⟯)) ∧ CarriesFunctionTo d l ((ι ζ)⁻¹ • l)) : Module.finrank ℂ_[p] H ≤ N := by
  have n1 : 1 < p ^ (m + 1) := one_lt_pow₀ (Fact.out : p.Prime).one_lt m.succ_ne_zero
  have n0 : 0 < p ^ (m + 1) := by omega
  have cst : ∀ z, IsAlgebraic K z → ∃ a, algebraMap K F a = z := fun z o =>
    minpoly.mem_range_of_degree_eq_one K z (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible o.isIntegral))
  have hK : ∀ (g : F ≃ₐ[K⟮u⟯] F) a, g (algebraMap K F a) = algebraMap K F a := fun g a => g.commutes (algebraMap K _ a)
  have hL : y ^ p ^ (m + 1) ∈ K⟮u⟯ := hz ▸ _root_.prod_mem fun t _ => zpow_mem (sub_mem (mem_adjoin_simple_self K u) (_root_.algebraMap_mem _ _)) _
  have ya : IsAlgebraic K⟮u⟯ y := .of_pow n0 (isAlgebraic_algebraMap (⟨_, hL⟩ : K⟮u⟯))
  have ut : Transcendental K u := fun o => by
    have := isAlgebraic_adjoin_simple o.isIntegral
    obtain ⟨a, rfl⟩ := cst y (ya.restrictScalars K)
    rw [hK] at hy
    exact hζ.ne_one n1 (by simpa using (mul_right_cancel₀ y0 ((one_mul _).trans hy)).symm)
  have le : K⟮u⟯ ≤ K⟮u, y⟯ := adjoin.mono _ _ _ (by simp)
  have ym : y ∈ K⟮u, y⟯ := subset_adjoin _ _ (by simp)
  have : Algebra.IsAlgebraic K⟮u⟯ F := by
    have := isAlgebraic_adjoin_simple ya.isIntegral
    have := isAlgebraic_intermediateField_of_algebraMap_mem (A := K⟮u, y⟯) K⟮u⟯⟮y⟯ fun a => (adjoin_simple_adjoin_simple K u y).ge a.2
    exact .trans _ K⟮u⟯⟮y⟯ _
  have ex : ∀ g : F ≃ₐ[K⟮u⟯] F, ∃ a : K, a ^ p ^ (m + 1) = 1 ∧ g y = algebraMap K F a * y := fun g => by
    have o : (g y / y) ^ p ^ (m + 1) = 1 := by rw [div_pow, ← map_pow, show g (y ^ _) = y ^ _ from g.commutes ⟨_, hL⟩]; exact div_self (pow_ne_zero _ y0)
    obtain ⟨a, h⟩ := cst _ (.of_pow n0 (o ▸ isAlgebraic_one))
    exact ⟨a, (algebraMap K F).injective (by rw [map_pow, h, o, map_one]), by rw [h, div_mul_cancel₀ _ y0]⟩
  choose ψ p1 p2 using ex
  have p3 : ∀ g a, g y = algebraMap K F a * y → ψ g = a := fun g a h => (algebraMap K F).injective (mul_right_cancel₀ y0 ((p2 g).symm.trans h))
  let χ : (F ≃ₐ[K⟮u⟯] F) →* ℂ_[p] :=
    { toFun := fun g => ι (ψ g)
      map_one' := by rw [p3 1 1 (by simp), map_one]
      map_mul' := fun a b => by rw [p3 (a * b) (ψ a * ψ b) (by rw [AlgEquiv.mul_apply, p2 b, map_mul, hK, p2 a, map_mul]; ring), map_mul] }
  have c1 : ∀ g, χ g = 1 ↔ g y = y := fun g => (map_eq_one_iff ι ι.injective).trans ⟨fun h => by rw [p2, h, map_one, one_mul], fun h => p3 g 1 (by simpa)⟩
  have cd : χ d = ι ζ := congrArg ι (p3 d ζ hy)
  let j0 : (F ≃ₐ[K⟮u, y⟯] F) →* F ≃ₐ[K⟮u⟯] F :=
    { toFun := fun v => { v.toRingEquiv with commutes' := fun z => v.commutes ⟨z, le z.2⟩ }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have := compactSpace_Ge K⟮u, y⟯
  obtain ⟨r, hr, x, hx⟩ := rk_line p ut hι c
  refine rk_rank (j0.comp (Ge _).subtype) χ ((continuous_galois_monoidHom_of_apply_eq j0 fun _ _ => rfl).comp continuous_subtype_val)
    (fun v w h => Subtype.ext (AlgEquiv.ext fun z => congrArg (fun a : F ≃ₐ[K⟮u⟯] F => a z) h)) (cd ▸ hζ.map_of_injective ι.injective) (fun g => (map_pow ι _ _).symm.trans (by rw [p1, map_one]))
    (Subgroup.ext fun g => ⟨fun ⟨v, h⟩ => (c1 g).2 (h ▸ v.1.commutes ⟨y, ym⟩), fun h => ⟨⟨{ g.toRingEquiv with commutes' := fun ⟨z, o⟩ => ?_ }, ?_⟩, rfl⟩⟩) hx ?_ H (fun l h => ?_) hr
  · show g z = z
    induction o using adjoin_induction with
    | mem z o => rcases o with rfl | rfl; exacts [g.commutes (AdjoinSimple.gen K _), (c1 g).1 h]
    | algebraMap a => exact hK g a
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  · refine (_root_.mem_fixingSubgroup_iff _).2 fun z o => ?_
    obtain ⟨a, rfl⟩ := cst z o
    exact hK g a
  · rintro g ⟨O, o1, o2, o3⟩
    have v1 : O.valuation y = 1 := by
      have := congrArg O.valuation hz
      simp only [map_pow, map_prod, map_zpow₀, o2, one_zpow, Finset.prod_const_one] at this
      exact (pow_eq_one_iff_of_nonneg zero_le n0.ne').1 this
    have := o3 y ((O.valuation_le_one_iff _).1 v1.le)
    rw [p2, ← sub_one_mul, map_mul, v1, mul_one, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at this
    rw [c1, p2, sub_eq_zero.1 (this.resolve_right (· (o1.2 _ ((isAlgebraic_algebraMap _).sub isAlgebraic_one).inv))), one_mul]
  · obtain ⟨⟨a1, a2, a3⟩, a4⟩ := hH l h
    refine ⟨a1, a2, fun v ⟨O, o1, _, o3⟩ => a3 v (Subgroup.mem_sInf.2 fun U k => k.2.2.2 O o1 id v o3), fun v w k => ?_⟩
    rw [← a4 v w (DFunLike.congr_fun k), cd, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ((map_ne_zero ι).2 (hζ.ne_zero n0.ne'))]
theorem rk_of (v1 : V1) : KummerCoveringRankBound := by
  intro p _ F _ _ _ k u y π d m V _ _ ι g hc hw N c e hz
  obtain ⟨-, -, -, h⟩ := v1 p F k u y π d m V ι g hc hw
  obtain ⟨-, -, cv, hπ, d1, y0, -, ζ, hζ, hy⟩ := hc
  have hζ' : IsPrimitiveRoot (ζ : Qb p) (p ^ (m + 1)) := hζ.map_of_injective (algebraMap k (Qb p)).injective
  let θ := (algebraMap (Qb p) ℂ_[p] ζ)⁻¹
  let H : Submodule ℂ_[p] (Ge (Qb p)⟮u, y⟯ → ℂ_[p]) :=
    { carrier := {l | l ∈ PadicComplexHoms p (MaxProPUnramifiedKernel (Qb p)⟮u, y⟯ ∅ p : Set (Ge (Qb p)⟮u, y⟯)) ∧ CarriesFunctionTo d l (θ • l)}
      zero_mem' := ⟨⟨continuous_const, by simp, by simp⟩, fun _ _ _ => by simp⟩
      add_mem' := fun a b => ⟨⟨a.1.1.add b.1.1, fun x z => by simp [a.1.2.1, b.1.2.1, add_add_add_comm], fun x o => by simp [a.1.2.2 x o, b.1.2.2 x o]⟩,
        fun v w o => by rw [smul_add, Pi.add_apply, a.2 v w o, b.2 v w o, Pi.add_apply]⟩
      smul_mem' := fun s _ a => ⟨⟨a.1.1.const_smul s, fun x z => by simp [a.1.2.1, mul_add], fun x o => by simp [a.1.2.2 x o]⟩,
        fun v w o => by rw [smul_comm, Pi.smul_apply, a.2 v w o, Pi.smul_apply]⟩ }
  rw [(h θ (hζ'.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).inv H _ (fun _ => .rfl) fun _ _ => rfl).2]
  have := cv.2.2.2.1
  have fx : ∀ z ∈ (Qb p)⟮u⟯, d z = z := fun z o => by
    induction o using adjoin_induction with
    | mem z o => exact o ▸ d.commutes (AdjoinSimple.gen k u)
    | algebraMap a => rw [hπ, d1]; rfl
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  exact Nat.mul_le_mul_right _ (rk_main ⟨.id _⟩ (algebraMap (Qb p) ℂ_[p]) { d.toRingEquiv with commutes' := fun z => fx z z.2 } hζ' y0 hy hz H fun _ o => o)
end ProPGrothendieck.AbsoluteGenusZero.N
