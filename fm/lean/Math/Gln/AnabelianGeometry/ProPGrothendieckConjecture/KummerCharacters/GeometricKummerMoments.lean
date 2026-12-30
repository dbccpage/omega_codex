import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.KummerMoments
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.LocalFields.Part01

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing PadicInt
open AbsoluteGrothendieck.ThricePuncturedLine (IsProLTripodExtension)
variable {p : ℕ} [Fact p.Prime]
section
variable {P : Type} [Group P] [TopologicalSpace P] {μ : List (Fin 2) → P → ℚ_[p]}
theorem weightedWordExpansion_one_eq_zero (h : IsWeightedWordExpansion (fun _ => 0) 1 μ) (w : List (Fin 2)) (n : w ≠ []) : μ w 1 = 0 := by
  induction e : w.length using Nat.strong_induction_on generalizing w with | h m i => ?_
  subst e
  have := h.2.2.1 w 1 1
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0 (fun j a b => by rw [i _ (by simp at a ⊢; omega) (w.take j) (by simp [b, n]) rfl, zero_mul]) (by simp [n])] at this
  simpa [h.2.1] using this
theorem moment_mul_eq_add_sum_choose [Pf P] (A : FreePair₂ p P) (h : IsExponentialMagnusExpansion ![A.x (ofAdd 1), A.y (ofAdd 1)] μ) (u v : P) (n : ℕ) : n.factorial * μ (xy (n + 1)) (u * v) = n.factorial * μ (xy (n + 1)) u +
    ∑ i ∈ Finset.range (n + 1), (A.ex u).toAdd.1 ^ i * ((n - i).factorial * μ (xy (n - i + 1)) v) * n.choose i := by
  have f : ∀ {n i : ℕ}, i ≤ n → (n.factorial : ℚ_[p]) = n.choose i * i.factorial * (n - i).factorial := fun a => by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial a).symm
  have x : ∀ n : ℕ, n.factorial * μ (.replicate n 0) u = (A.ex u).toAdd.1 ^ n := mem_closed_submonoid_of_generators_and_ker A (q := .id P) continuous_id rfl rfl
    ⟨⟨{u | ∀ n : ℕ, n.factorial * μ (.replicate n 0) u = (A.ex u).toAdd.1 ^ n}, fun {a b} s t n => by
      rw [h.1.2.2.1, map_mul, toAdd_mul, coe_add, add_pow, List.length_replicate, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i m => ?_
      replace m := Finset.mem_range_succ_iff.1 m
      rw [← s, ← t, f m]; simp [m]; ring⟩, fun n => by cases n <;> simp [h.1.2.1, weightedWordExpansion_one_eq_zero h.1]⟩ (by
        simp only [Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
        exact isClosed_iInter fun n => isClosed_eq (continuous_const.mul (h.1.1 _)) (by fun_prop))
    (fun n => by simp [show μ _ (A.x _) = _ from h.2.1 0 _, A.xx, n.factorial_ne_zero]) (fun n => by cases n <;> simp [show μ _ (A.y _) = _ from h.2.1 1 _, A.xy, List.replicate_succ])
    (fun z e => (show z = 1 from e) ▸ one_mem _) u
  rw [h.1.2.2.1, Finset.sum_range_succ, List.take_length, List.drop_length, mul_add, add_comm, show (xy (n + 1)).length = n + 1 by simp [xy], Finset.mul_sum]
  refine congrArg₂ _ (by simp [h.1.2.1]) (Finset.sum_congr rfl fun i m => ?_)
  replace m := Finset.mem_range_succ_iff.1 m
  rw [← x, f m]; simp [m, xy, List.take_append, List.drop_append]; ring
end
theorem kg_of_geometric_moments {k E : Type} [Field k] [CharZero k] [Group E] [TopologicalSpace E] [Pf E] {pr : E →* AbsGaloisGroup₂ k} {x : Fin 3 → pr.ker} {ε : ℕ+ → Kb k} {h : ℤ_[p]ˣ} (A : FreePair₂ p pr.ker) {d : AbsGaloisGroup₂ k → E}
    {f : AbsGaloisGroup₂ k → pr.ker} {μ : List (Fin 2) → pr.ker → ℚ_[p]} (hp : p ≠ 2) (hε : Eps ε) (c : Continuous pr) (T : IsProLTripodExtension p pr x ε h) (hx : A.x (ofAdd 1) = x 0) (hy : A.y (ofAdd 1) = x 1)
    (hd : ∀ g, pr (d g) = g) (bl : ∀ g, A.IsNormalisedAutomorphism (MulAut.conjNormal (d g), cy p k _ g) (f g)) (mg : IsExponentialMagnusExpansion ![x 0, x 1] μ) : AreKummerCharacterMoments fun n g => μ (xy (n + 1)) (f g) := by
  have pp := fun n => pow_pos (Fact.out : p.Prime).pos n
  have := co_cpt c
  have : Pf pr.ker := {}
  obtain ⟨Ω, _, _, _, _, _, ι, o⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : Algebra (RatFunc k) Ω) (_ : IsScalarTower k (RatFunc k) Ω) (_ : IsAlgClosure (RatFunc k) Ω)
    (ι : Kb k →+* Ω), IsEmbeddingOverBase k ι := ⟨_, _, _, _, inferInstance, inferInstance, co_emb k k⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc k)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := LineInertia.isGalois_ratFunc_closure (K := k) (Ω := Ω)
  have : CompactSpace (Geo k Ω) := isCompact_iff_compactSpace.1 LineInertia.ge_geo_closed.isCompact
  obtain ⟨π, p1, p2, p3, p4, p5, -⟩ := T Ω ι o
  have al : ∀ z, IsAlgebraic k (ι z) := fun z => (Algebra.IsAlgebraic.isAlgebraic z).algHom (⟨ι, o⟩ : Kb k →ₐ[k] Ω)
  have p6 : ∀ γ, π γ ∈ pr.ker ↔ γ ∈ Geo k Ω := fun γ => ⟨fun m z a => by
    obtain ⟨z, rfl⟩ := exists_apply_eq_of_isAlgebraic₃ o a
    rw [← p3, show pr (π γ) = 1 from m]; rfl, fun m => AlgEquiv.ext fun z => ι.injective ((p3 γ z).trans (m _ (al z)))⟩
  have e1 := fun M => (hε.1 M).map_of_injective ι.injective
  have e2 : ∀ M N : ℕ+, ι (ε (M * N)) ^ (N : ℕ) = ι (ε M) := fun M N => by rw [← map_pow, hε.2]
  obtain ⟨O, u, a1, a2, a3, a4⟩ := exists_cusp_inertia_lift p1 p2 p6 e1 e2 A.x A.ex A.xx (free_pair_centralizer_holds p _ A).1 0 (hx ▸ (p5 0).2)
  obtain ⟨W, v, b1, b2, b3, b4⟩ := exists_cusp_inertia_lift p1 p2 p6 e1 e2 A.y A.ey A.yy (free_pair_centralizer_holds p _ A).2 1 (hy ▸ (p5 1).2)
  obtain ⟨q, q1, q2⟩ : ∃ q : Geo k Ω →* pr.ker, Continuous q ∧ ∀ γ, (q γ).1 = π γ := ⟨(π.comp (Geo k Ω).subtype).codRestrict _ fun γ => (p6 _).2 γ.2,
    (p1.comp continuous_subtype_val).subtype_mk _, fun _ => rfl⟩
  have qu : q ⟨u, a2.1⟩ = _ := Subtype.ext ((q2 _).trans a3)
  have qv : q ⟨v, b2.1⟩ = _ := Subtype.ext ((q2 _).trans b3)
  have ind := mem_closed_submonoid_of_generators_and_ker A q1 qu qv
  have kr := fun (γ : Geo k Ω) (e : q γ = 1) N j r => fixes_root_of_inL (N := N) (j := j) (r := r) ((p4 γ).1 ((q2 γ).symm.trans (congrArg _ e)))
  have tx := fun γ : Ω ≃ₐ[RatFunc k] Ω => γ.commutes RatFunc.X
  have tn : ∀ b : k, algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω b ≠ 0 := fun b e => RatFunc.transcendental_X (K := k) ((algebraMap (RatFunc k) Ω).injective
    ((sub_eq_zero.1 e).trans (IsScalarTower.algebraMap_apply _ _ _ b)) ▸ isAlgebraic_algebraMap b)
  have a5 := O.mem_nonunits_iff.1 a1.2.2
  have b5 := W.mem_nonunits_iff.1 b1.2.2
  obtain ⟨ν, _, -, n1, n2⟩ := (p5 0).1
  obtain ⟨ν', _, -, n3, n4⟩ := (p5 1).1
  have t0 := tn 0
  have t1 := tn 1
  simp only [Matrix.cons_val, map_zero, map_one, sub_zero] at a5 b5 n2 n4 t0 t1
  generalize algebraMap (RatFunc k) Ω RatFunc.X = t at a5 b5 n2 n4 t0 t1 tx kr
  have qO : ∀ y : ℚ, (y : Ω) ∈ O := fun y => map_ratCast (algebraMap k Ω) y ▸ a1.2.1 y
  have qW : ∀ y : ℚ, (y : Ω) ∈ W := fun y => map_ratCast (algebraMap k Ω) y ▸ b1.2.1 y
  have mv : ∀ {V : ValuationSubring Ω} {γ : Ω ≃ₐ[RatFunc k] Ω}, (∀ z, z ∈ V ↔ γ z ∈ V) → ∀ {r}, r ∈ valuationPrincipalUnits V → γ r ∈ valuationPrincipalUnits V := fun {V γ} a r b => by
    simpa [valuationPrincipalUnits] using (valuation_map_lt_one_iff₆ γ.toRingHom a _).2 b
  have ev := fun z => (LineInertia.ge_ev_lc (F := RatFunc k) z).comp_continuous (continuous_subtype_val (p := (· ∈ Geo k Ω)))
  have sys : ∀ (V : ValuationSubring Ω) (w : Ω) (γ : Geo k Ω), (∀ y : ℚ, (y : Ω) ∈ V) → w ∈ valuationPrincipalUnits V → w ≠ 0 → (∀ γ : Ω ≃ₐ[RatFunc k] Ω, γ w = w) → ∃ (s : ℕ → Ω) (ζ : ℕ → Kb k), ∀ N,
      s N ^ p ^ N = w ∧ s N ∈ valuationPrincipalUnits V ∧ γ.1 (s N) = ι (ζ N) * s N ∧ ζ N ^ p ^ N = 1 ∧ ζ (N + 1) ^ p = ζ N ∧ ∀ δ : Ω ≃ₐ[RatFunc k] Ω, (∀ z, z ∈ V ↔ δ z ∈ V) → δ (s N) = s N :=
    fun V w γ a b w0 g => by
    choose s s1 s2 using fun N => existsUnique_root_mem_valuationPrincipalUnits a (pp N) b
    have s0 : ∀ N, s N ≠ 0 := fun N e => w0 (by rw [← (s1 N).1, e, zero_pow (pp N).ne'])
    have e : ∀ N, (γ.1 (s N) / s N) ^ p ^ N = 1 := fun N => by rw [div_pow, ← map_pow, (s1 N).1, g, div_self w0]
    choose ζ z using fun N => exists_apply_eq_of_isAlgebraic₃ o (.of_pow (pp N) (e N ▸ isAlgebraic_one))
    exact ⟨s, ζ, fun N => ⟨(s1 N).1, (s1 N).2, by rw [z, div_mul_cancel₀ _ (s0 N)], ι.injective (by rw [map_pow, z, e, map_one]), ι.injective (by
      rw [map_pow, z, z, div_pow, ← map_pow, s2 N _ ⟨by rw [← pow_mul, ← pow_succ', (s1 _).1], pow_mem (s1 _).2 p⟩]), fun δ y => s2 N _ ⟨by rw [← map_pow, (s1 N).1, g], mv y (s1 N).2⟩⟩⟩
  obtain ⟨s, ζ, hs⟩ := sys W t ⟨u, a2.1⟩ qW b5 t0 tx
  obtain ⟨ρ, η, hρ⟩ := sys O (1 - t) ⟨v, b2.1⟩⁻¹ qO (by simpa [valuationPrincipalUnits] using a5) (sub_ne_zero.2 (sub_ne_zero.1 t1).symm) (by simp [tx])
  have fx := fun z => ind (MulAction.stabilizer (Geo k Ω) z).toSubmonoid ((ev z).isClosed_fiber z)
  have ks : ∀ γ, q γ = 1 → ∀ N, γ.1 (s N) = s N := fun γ e N => by simpa using kr γ e N 0 (1 - s N) (by simpa using (hs N).1)
  have s0 : ∀ N, s N ≠ 0 := fun N e => by simpa [e] using valuation_eq_one_of_mem_principalUnits (hs N).2.1
  have ρ0 : ∀ N, ρ N ≠ 0 := fun N e => by simpa [e] using valuation_eq_one_of_mem_principalUnits (hρ N).2.1
  have vρ : ∀ N, ι (η N) * v (ρ N) = ρ N := fun N => by simpa [b2.1 _ (al _)] using (congrArg v (hρ N).2.2.1).symm
  have zp : ∀ N, IsPrimitiveRoot (ζ N) (p ^ N) := fun N => ⟨(hs N).2.2.2.1, fun j e => (e1 ⟨_, pp N⟩).2 j (by
    simpa [Subgroup.smul_def, n2 ⟨_, pp N⟩ _ (hs N).1, mul_pow, s0] using fx (s N ^ j) (show u _ = _ by rw [map_pow, (hs N).2.2.1, mul_pow, ← map_pow, e, map_one, one_mul])
      (show v _ = _ by rw [map_pow, (hs N).2.2.2.2.2 v b2.2]) (fun γ e => show γ.1 _ = _ by rw [map_pow, ks γ e]) ⟨ν, n1.1⟩)⟩
  refine ⟨η, ζ, fun N => ⟨⟨(hρ N).2.2.2.1, fun j e => (e1 ⟨_, pp N⟩).2 j ?_⟩, (hρ N).2.2.2.2.1⟩, fun N => ⟨zp N, (hs N).2.2.2.2.1⟩, fun g g1 N => ?_⟩
  · have := n4 ⟨_, pp N⟩ (-ρ N) (by rw [PNat.mk_coe, ((Fact.out : p.Prime).odd_of_ne_two hp).pow.neg_pow, (hρ N).1, neg_sub])
    rw [map_neg, mul_neg, neg_inj] at this
    simpa [Subgroup.smul_def, this, mul_pow, ρ0] using fx (ρ N ^ j) (show u _ = _ by rw [map_pow, (hρ N).2.2.2.2.2 u a2.2])
      (show v _ = _ by rw [map_pow, ← congrArg (· ^ j) (vρ N), mul_pow, ← map_pow ι, e, map_one, one_mul]) (fun γ e => show γ.1 _ = _ by rw [map_pow, kr γ e 0 N _ (by simp [(hρ N).1])]) ⟨ν', n3.1⟩
  obtain ⟨s1, s2, s3, s4, -, s5⟩ := hs N
  have : NeZero (p ^ N) := ⟨(pp N).ne'⟩
  obtain ⟨Z, z1⟩ : ∃ Z : AddChar (ZMod (p ^ N)) (Kb k), ∀ a, Z a = ζ N ^ a.val := ⟨.zmodChar _ s4, fun _ => rfl⟩
  obtain ⟨Y, y1⟩ : ∃ Y : AddChar (ZMod (p ^ N)) (Kb k), ∀ a, Y a = η N ^ a.val := ⟨.zmodChar _ (hρ N).2.2.2.1, fun _ => rfl⟩
  have z2 : ∀ {z : Kb k}, z ^ p ^ N = 1 → z ^ (1 : ZMod (p ^ N)).val = z := fun e => by rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ e, pow_one]
  have gz : ∀ {z : Kb k}, z ^ p ^ N = 1 → g z = z := fun e =>
    (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ g) _ e).trans (by rw [show cyclotomicCharacter _ p _ = 1 from g1, Units.val_one, map_one, z2 e])
  have z3 : ∀ (X : AddChar (ZMod (p ^ N)) (Kb k)) a, X a ^ p ^ N = 1 ∧ g (X a) = X a := fun X a => (and_iff_left_of_imp gz).2 (by
    rw [← X.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, X.map_zero_eq_one])
  have z4 : ∀ a ≠ 0, 1 - Z a ≠ 0 := fun a m e => m ((ZMod.val_eq_zero a).1 (Nat.eq_zero_of_dvd_of_lt ((zp N).2 _ (z1 a ▸ (sub_eq_zero.1 e).symm)) a.val_lt))
  have z5 : ∀ {V : ValuationSubring Ω}, (∀ c, algebraMap k Ω c ∈ V) → ∀ a, V.valuation (ι (Z a)) = 1 := fun m a => valuation_eq_one_of_pow₄ (pp N) (by rw [← map_pow, (z3 Z a).1, map_one, map_one])
  choose r r1 r2 using fun a => existsUnique_root_mem_valuationPrincipalUnits qO (pp N) (u := 1 - ι (Z a) * s N) (by
    simpa [valuationPrincipalUnits, z5 a1.2.1] using lt_of_pow_lt_pow_left₀ (p ^ N) zero_le (by rwa [← map_pow, s1, one_pow] : O.valuation (s N) ^ p ^ N < 1 ^ p ^ N))
  have rW : ∀ a, W.valuation (r a ^ p ^ N - ι (1 - Z a)) < 1 := fun a => by
    rw [(r1 a).1, map_sub ι, map_one, sub_sub_sub_cancel_left, ← mul_one_sub, map_mul, z5 b1.2.1, one_mul, Valuation.map_sub_swap]; exact s2
  have main : ∀ γ : Geo k Ω, ∃ (e : ZMod (p ^ N)) (c : ZMod (p ^ N) → ZMod (p ^ N)), toZModPow N (A.ex (q γ)).toAdd = e ∧ γ.1 (s N) = ι (Z e) * s N ∧
      (∀ a, ι (Y (c (a + e))) * γ.1 (r a) = r (a + e)) ∧ ∀ n : ℕ, n.factorial * μ (xy (n + 1)) (q γ) ∈ Set.image (α := ℤ_[p]) Subtype.val {z | toZModPow N z = ∑ a, a ^ n * c a} := by
    have o1 : ∀ n : ℕ, μ (xy (n + 1)) 1 = 0 := fun n => weightedWordExpansion_one_eq_zero mg.1 _ (by simp [xy])
    refine ind ⟨⟨{γ | _}, ?_⟩, by exact ⟨0, 0, by simp, by simp, by simp, fun n => ⟨0, by simp, by simp [o1]⟩⟩⟩ ?_ ⟨1, 0, by simp [qu, A.xx], by rw [z1, z2 s4, s3], fun a => ?_, fun n => ⟨0, by simp, ?_⟩⟩
      ⟨0, Pi.single 0 1, by simp [qv, A.xy], by simp [s5 v b2.2], fun a => ?_, fun n => ⟨0 ^ n, by simp [Pi.single_apply], ?_⟩⟩ fun γ e => ⟨0, 0, by simp [e], by simp [ks γ e], fun a => by
        simpa using kr γ e N N _ (by rw [(r1 a).1, sub_sub_cancel, mul_pow, ← map_pow, (z3 Z a).1, s1, map_one, one_mul]), fun n => ⟨0, by simp, by simp [e, o1]⟩⟩
    · rintro γ δ ⟨e, c, c1, c2, c3, c4⟩ ⟨e', c', d1, d2, d3, d4⟩
      choose z d4 d5 using d4
      refine ⟨e' + e, fun a => c a + c' (a - e), by simp [c1, d1, add_comm], by simp [d2, c2, γ.2 _ (al _), Z.map_add_eq_mul, mul_assoc], fun a => by
        rw [← add_assoc, ← c3, ← d3]; simp [γ.2 _ (al _), Y.map_add_eq_mul, mul_assoc], fun n => ?_⟩
      obtain ⟨y, c4, c5⟩ := c4 n
      refine ⟨y + ∑ i ∈ Finset.range (n + 1), (A.ex (q γ)).toAdd ^ i * z (n - i) * n.choose i, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, map_add, map_sum, map_mul, map_pow, map_natCast, mul_add, Finset.sum_add_distrib] at c4 d4 ⊢
        rw [c4, c1, ← Equiv.sum_comp (Equiv.addLeft e) fun a => a ^ n * c' (a - e)]
        simp only [d4, Equiv.coe_addLeft, add_sub_cancel_left, add_pow, Finset.sum_mul, Finset.mul_sum]
        exact congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
      · rw [map_mul, moment_mul_eq_add_sum_choose A (hx ▸ hy ▸ mg), ← c5]
        simp only [← d5]
        exact (map_add Coe.ringHom _ _).trans (by rw [map_sum]; rfl)
    · simp only [Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
      exact isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun c => (((isLocallyConstant_toZModPow₉ N).comp_continuous (continuous_toAdd.comp (A.ex.continuous.comp q1))).isClosed_fiber _).inter
        (((ev _).isClosed_fiber _).inter ((isClosed_iInter fun a => ((ev _).comp (_ * ·)).isClosed_fiber _).inter (isClosed_iInter fun n =>
          (((isLocallyConstant_toZModPow₉ N).isClosed_fiber _).isCompact.image continuous_subtype_val).isClosed.preimage (continuous_const.mul ((mg.1.1 _).comp q1)))))
    · simpa using r2 (a + 1) (u (r a)) ⟨by rw [← map_pow, (r1 a).1]; simp [a2.1 _ (al _), s3, Z.map_add_eq_mul, z1 1, z2 s4, mul_assoc], mv a2.2 (r1 a).2⟩
    · rw [qu, hx, show μ _ (x 0) = _ from mg.2.1 0 _, if_neg fun e => one_ne_zero (α := Fin 2) (List.eq_of_mem_replicate (e ▸ (by simp [xy] : 1 ∈ xy (n + 1))))]; simp
    · have v1 : ∀ a, v (r a ^ p ^ N) = r a ^ p ^ N := fun a => by rw [(r1 a).1]; simp [b2.1 _ (al _), s5 v b2.2]
      obtain rfl | a0 := eq_or_ne a 0
      · have r0 : r 0 ≠ 0 := fun e => by simpa [e] using valuation_eq_one_of_mem_principalUnits (r1 0).2
        have w : (ρ N / r 0) ^ p ^ N = ∑ i ∈ Finset.range (p ^ N), (s N ^ i - 1) + (p ^ N : ℕ) := by
          rw [div_pow, div_eq_iff (pow_ne_zero _ r0), (hρ N).1, (r1 0).1, ← s1, ← geom_sum_mul_neg]; simp
        have := inertia_fixes_root_of_fixed_unit₂ b1.2.1 (comap_ne_top_of_isPlaceOverPoint b1) b2 (pp N) (w ▸ valuation_add_eq_one_of_lt_one₂ (W.valuation.map_sum_lt one_ne_zero fun i _ => pow_mem s2 i) (valuation_eq_one_of_isAlgebraic₃ b1.2.1 (isAlgebraic_natCast _) (Nat.cast_ne_zero.2 (pp N).ne')))
          (by rw [div_pow, map_div₀, v1, (hρ N).1]; simp [tx])
        rw [map_div₀, div_eq_div_iff ((map_ne_zero v).2 r0) r0] at this
        rw [add_zero, Pi.single_eq_same, y1, z2 (hρ N).2.2.2.1]
        exact mul_left_cancel₀ (ρ0 N) (by linear_combination r 0 * vρ N - ι (η N) * this)
      simpa [a0] using inertia_fixes_root_of_fixed_unit₂ b1.2.1 (comap_ne_top_of_isPlaceOverPoint b1) b2 (pp N) (sub_add_cancel (r a ^ p ^ N) _ ▸ valuation_add_eq_one_of_lt_one₂ (rW a) (valuation_eq_one_of_isAlgebraic₃ b1.2.1 (al _) ((map_ne_zero ι).2 (z4 a a0)))) (v1 a)
    · rw [qv, hy, show μ _ (x 1) = _ from mg.2.1 1 _]; cases n <;> simp [xy, List.replicate_succ]
  obtain ⟨-, f1, -, f2, f3⟩ := bl g
  obtain ⟨γ, c1, c2⟩ := a4 (d g) (by simpa [g1] using f2 1)
  obtain ⟨δ, d1, d2⟩ := b4 ((f g).1⁻¹ * d g) (by rw [map_mul, MulAut.mul_apply, f3, g1]; ext; simp [mul_assoc])
  have c3 : ∀ z, γ (ι z) = ι (g z) := fun z => by rw [← p3, c1, hd]
  have d3 : ∀ z, δ (ι z) = ι (g z) := fun z => by rw [← p3, d1, map_mul, map_inv, hd, show pr (f g) = 1 from (f g).2, inv_one, one_mul]
  have w : π (γ * δ⁻¹) = f g := by simp [c1, d1]
  obtain ⟨e, c, m1, m2, m3, m4⟩ := main ⟨_, (p6 _).1 (w ▸ (f g).2)⟩
  rw [show q _ = f g from Subtype.ext ((q2 _).trans w)] at m1 m4
  obtain rfl : 0 = e := by simpa [f1] using m1
  refine ⟨c, fun a a0 y e => ?_, fun n => (m4 n).imp fun _ => And.symm⟩
  rw [← z1] at e
  replace m2 : γ (s N) = s N := by simpa [s5 _ (on_inv d2)] using (show γ (δ⁻¹ _) = _ from m2)
  replace m3 := congrArg δ (γ.injective (show γ (ι (Y (c a)) * δ⁻¹ (r a)) = γ (r a) by
    rw [map_mul, c3, (z3 Y _).2, r2 a (γ (r a)) ⟨by rw [← map_pow, (r1 a).1]; simp [c3, (z3 Z a).2, m2], mv c2 (r1 a).2⟩]; simpa using m3 a))
  rw [map_mul, d3, (z3 Y _).2, show δ (δ⁻¹ _) = _ from δ.apply_symm_apply _] at m3
  obtain ⟨j, ⟨j1, j2⟩, j3⟩ := existsUnique_root_mem_valuationPrincipalUnits qW (pp N) ((div_mem_valuationPrincipalUnits_iff (valuation_eq_one_of_isAlgebraic₃ b1.2.1 (al _) ((map_ne_zero ι).2 (z4 a a0)))).2 (rW a))
  have j0 : j ≠ 0 := fun e => by simpa [e] using valuation_eq_one_of_mem_principalUnits j2
  have y0 : y ≠ 0 := fun z => z4 a a0 (by rw [← e, z, zero_pow (pp N).ne'])
  have j4 : (r a / ι y / j) ^ p ^ N = 1 := by rw [div_pow, div_pow, ← map_pow, e, ← j1, div_self (pow_ne_zero _ j0)]
  obtain ⟨ξ, j5⟩ := exists_apply_eq_of_isAlgebraic₃ o (.of_pow (pp N) (j4 ▸ isAlgebraic_one))
  have := d3 ξ
  rw [gz (ι.injective (by rw [map_pow, j5, j4, map_one])), j5, map_div₀, map_div₀, d3, ← m3, j3 (δ j) ⟨by rw [← map_pow, j1, (r1 a).1]; simp [d3, (z3 Z a).2, s5 δ d2], mv d2 j2⟩,
    div_left_inj' j0, div_eq_div_iff (by simpa using y0) (by simpa using y0), mul_right_comm, mul_comm (r a), mul_left_inj' fun e => by simpa [e] using valuation_eq_one_of_mem_principalUnits (r1 a).2] at this
  exact ι.injective (by rw [← this, map_mul, y1])
end ProPGrothendieck.KummerCharacters₂
