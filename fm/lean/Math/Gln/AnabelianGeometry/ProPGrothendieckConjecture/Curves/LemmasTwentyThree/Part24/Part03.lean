import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A MulAction Module
open scoped Pointwise Classical
variable {p : ℕ} {X : S.CharPTower p} (p1 : P1) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary)
include p1 hp ok
theorem exists_order_at_place {W : ValuationSubring X.E} (h : IsPlaceTrivialOnConstants X.k W) {a : X.E} (a0 : a ≠ 0) : ∃ n, HasOrderAt₂ X W a n := by
  have := Fact.mk hp
  obtain ⟨⟨s, v⟩, ev, -⟩ := (p1 p X ⊤ hp ok).1 W h
  obtain ⟨r, l⟩ := p2_loc v ev
  obtain ⟨K, hK, _, td⟩ := p2_K X ⟨stabilizer X.F a, ok.2.2.1 a⟩ ok
  have f2 := (exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td).2 W ⟨s, (hK _).2 fun γ _ => v.2.1 γ trivial⟩ r l
  have m : a ∈ K := (hK _).2 fun γ o => o
  obtain ⟨i, f⟩ := (f2 ⟨a, m⟩).1
  obtain ⟨j, g⟩ := (f2 ⟨a⁻¹, inv_mem m⟩).1
  exact (exists_valuation_eq_zpow_uniformizer l a0 f g).imp fun n e s' v' => by rw [e, valuation_eq_of_extendsImageOnConstants v v']
theorem exists_level_riemann_inequality_and_residue_zero (V : OpenSubgroup X.F) {Q : Type} {W : Q → ValuationSubring X.E} (ds : PlacesInDistinctOrbits X V W) (cov : ∀ U, ¬ PlaceCondition X V W U) {s : Q → X.E} (pa : ∀ q, X.IsParameterAtPlace (W q) (s q)) :
    ∃ (K : IntermediateField X.k X.E) (r : Q → X.E →ₗ[X.k] X.k) (hL : ∀ q, p2L (W q) (s q) (r q)) (n : ℕ), (∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) ∧ 2 ≤ n ∧
      Nat.card {l : V.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ n ∧ (∃ m : Fin n → X.E, (∀ i, m i ∈ X.M V) ∧ LinearIndependent X.k m) ∧
      (∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap X.k X.E c) ∧ (∀ a ∈ K, {q | a ∉ W q}.Finite) ∧
      (∀ D : Q →₀ ℤ, D.degree + 1 ≤ finrank X.k (riemannRochSpaceOfDivisor K hL D) + n) ∧ ∀ y, ∀ u ∈ K, (∀ z ≠ y, u / X.d (s z) ∈ W z) → r y (u / X.d (s y)) = 0 := by
  have := Fact.mk hp
  let _ := ZMod.algebra X.k p
  obtain ⟨K, hK, _, td⟩ := p2_K X V ok
  obtain ⟨f1, f2⟩ := exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td
  obtain ⟨h1, h2, -⟩ := p1 p X V hp ok
  choose r hL using fun q => p2_loc (pa q) (h1 _ (ds q).1).2.1
  have sK : ∀ q, s q ∈ K := fun q => (hK _).2 fun γ _ => (pa q).2.1 γ trivial
  have f3 := fun q a (m : a ∈ K) => f2 (W q) ⟨_, sK q⟩ _ (hL q) ⟨a, m⟩
  choose φ cc po using fun z : Q × ℕ => exists_pole_cocycle_of_fixed (W z.1) p1 hp ok ((hK _).1 (pow_mem (inv_mem (sK z.1)) (z.2 + 1)))
  have ok' := ok
  obtain ⟨-, -, op, fx, dx, dg, -, -, hn⟩ := ok'
  obtain ⟨n, n2, cd, mm, -⟩ := hn V
  obtain ⟨γ, l, su, hl⟩ := p2_grp (k := X.k) cd
  have xK : X.x ∈ K := (hK _).2 fun γ _ => fx γ trivial
  have d0 : ∀ q, X.d (s q) ≠ 0 := fun q z => by
    obtain ⟨b, e⟩ := (f3 q _ xK).2
    have := congrArg X.d e
    rw [p2L.der] at this
    exact one_ne_zero (dx.symm.trans (this.trans (mul_eq_zero_of_right _ z)))
  have hD : ∀ q, ∀ a ∈ K, a ∈ W q → X.d a / X.d (s q) ∈ W q := fun q a u v => (hL q).reg X.d v (f3 q a u).2
  have hb : ∀ q, ∀ a ∈ K, ∃ n, a * s q ^ n ∈ W q := fun q a u => (f3 q a u).1
  have hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap X.k X.E c := fun a m o => h2 a fun U u => by_contra fun n =>
    cov U ⟨u, fun q γ g e => n (e ▸ (p2_mem ((hK a).1 m) g).2 (o q))⟩
  let K' : Submodule X.k X.E :=
    { carrier := {a | ∀ g ∈ V.toSubgroup, ∃ c : X.k, g • a = a + algebraMap _ _ c}
      add_mem' := fun {a b} u v g m => by
        obtain ⟨c, e⟩ := u g m
        obtain ⟨c', e'⟩ := v g m
        exact ⟨c + c', by rw [smul_add, e, e', map_add]; ring⟩
      zero_mem' := fun g _ => ⟨0, by simp⟩
      smul_mem' := fun t a u g m => by
        obtain ⟨c, e⟩ := u g m
        exact ⟨t * c, by rw [smul_comm, e, smul_add, map_mul, Algebra.smul_def t (algebraMap _ _ c)]⟩ }
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap X.k X.E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap X.k X.E).injective)
  let T : X.E →ₗ[X.k] (Fin n → X.k) := LinearMap.pi fun i => ρ ∘ₗ (DistribSMul.toLinearMap X.k X.E (γ i).1 - LinearMap.id)
  have hT : ∀ a ∈ K', T a = 0 → a ∈ K := fun a u z => by
    choose c e using fun g : V.toSubgroup => u g.1 g.2
    have c0 : ∀ i, c (γ i) = 0 := fun i => by
      have : ρ ((γ i).1 • a - a) = 0 := congrFun z i
      rw [e, add_sub_cancel_left] at this
      exact (LinearMap.congr_fun hρ (c (γ i))).symm.trans this
    have := hl c (fun x y => (algebraMap X.k X.E).injective (by
        have := e (x * y)
        rw [Subgroup.coe_mul, mul_smul, e, smul_add, e, smul_algebraMap] at this
        rw [map_add]; linear_combination -this))
      ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨_, (op a).preimage (show Continuous fun y : V.toSubgroup => x.1⁻¹ * y.1 by fun_prop), by simp, fun y u => (algebraMap X.k X.E).injective (by
        have : (x.1⁻¹ * y.1) • a = a := u
        rw [mul_smul, inv_smul_eq_iff, e, e] at this
        exact add_left_cancel this)⟩)
    exact (hK a).2 fun g m => by rw [e ⟨g, m⟩, this ⟨g, m⟩]; simp [c0]
  have kφ : ∀ z, φ z ∈ K' := fun z g m => ⟨cc z g, (po z).2 g m⟩
  have n1 : ∀ z, φ z - (s z.1)⁻¹ ^ (z.2 + 1) ∈ W z.1 := fun z => ((po z).1 _ (pa _).1).1 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have n0 : ∀ z, ∀ q ≠ z.1, φ z ∈ W q := fun z q o => ((po z).1 _ (pa _).1).2 fun γ u e => o ((ds _).2 _ γ u e.symm).symm
  have rm := degree_add_one_le_finrank_riemannRochSpace_add hL hc K' (fun g _ => ⟨0, by simp⟩) T hT fun z j => ⟨φ (z, j), kφ _, fun q => by
    by_cases c : q = z
    · subst c; simpa using n1 (q, j)
    · simpa [c] using n0 (z, j) q c⟩
  have hR : ∀ q, ∃ N, ∀ j, ∃ ρ ∈ K, (ρ - (s q)⁻¹ ^ (j + 1)) * s q ^ N ∈ W q ∧ ∀ q' ≠ q, ρ ∈ W q' := fun q => by
    let v : ℕ → Fin n → X.k := fun j => T (φ (q, j))
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian X.k (Fin n → X.k))
      ⟨fun N => Submodule.span X.k (v '' (Finset.range N : Finset ℕ)), fun _ _ le => Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.range_subset_range.2 le)))⟩
    refine ⟨N, fun j => ?_⟩
    obtain ⟨t, ht⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' X.k).1 ((hN (N + j + 1) (by omega)).ge (Submodule.subset_span ⟨j, by simp, rfl⟩))
    refine ⟨φ (q, j) - ∑ i ∈ Finset.range N, t i • φ (q, i), hT _ (sub_mem (kφ _) (sum_mem fun i _ => K'.smul_mem _ (kφ _))) ?_, ?_,
      fun q' o => sub_mem (n0 _ _ o) (sum_mem fun i _ => (hL _).sm _ (n0 _ _ o))⟩
    · rw [map_sub, map_sum]
      simp only [map_smul]
      exact sub_eq_zero.2 ht.symm
    · rw [sub_right_comm, sub_mul, Finset.sum_mul]
      refine sub_mem (mul_mem (n1 (q, j)) (pow_mem (hL q).s1 _)) (sum_mem fun i u => ?_)
      rw [smul_mul_assoc]
      refine (hL q).sm _ ((hL q).up ?_ (Finset.mem_range.1 u))
      convert add_mem (mul_mem (n1 (q, i)) (pow_mem (hL q).s1 (i + 1))) (one_mem _) using 1
      rw [sub_mul, ← mul_pow, inv_mul_cancel₀ (hL q).ne, one_pow, sub_add_cancel]
  have fi : ∀ a ∈ K, {q | a ∉ W q}.Finite := fun a u => ((f1 ⟨a, u⟩).preimage (f := fun q => (W q).comap (algebraMap K X.E)) fun q _ q' _ e => by
      by_contra o
      obtain ⟨N, hN⟩ := hR q
      obtain ⟨ρ, r0, r1, r2⟩ := hN N
      have : ρ ∈ W q := (SetLike.ext_iff.1 e ⟨ρ, r0⟩).2 (r2 q' (Ne.symm o))
      apply (hL q).s0
      convert sub_mem (mul_mem this (pow_mem (hL q).s1 N)) r1 using 1
      rw [sub_mul, sub_sub_cancel, pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (hL q).ne, one_pow, mul_one]).subset fun q o => ⟨(hL q).c, o⟩
  refine ⟨K, r, hL, n, hK, n2, cd, mm, hc, fi, rm, fun y u o w => ?_⟩
  have := p2_sum hL sK d0 hD hb hc hR ({y} ∪ ((fi u o).union (fi _ xK)).toFinset) o xK fun q c => by simp at c; exact c.2
  simp only [dx, mul_one] at this
  rwa [Finset.sum_eq_single_of_mem y (by simp) fun z _ c => (hL z).r0 _ (w z c)] at this
theorem exists_finsupp_order_of_fixed (V : OpenSubgroup X.F) {Q : Type} {W : Q → ValuationSubring X.E} (ds : PlacesInDistinctOrbits X V W) (cov : ∀ U, ¬ PlaceCondition X V W U) {a : X.E} (a0 : a ≠ 0) (m : X.IsFixedBySubgroup₆ V a) :
    ∃ A : Q →₀ ℤ, ∀ q, HasOrderAt₂ X (W q) a (A q) := by
  choose s pa using fun q => ((p1 p X V hp ok).1 _ (ds q).1).1
  obtain ⟨K, r, hL, n, hK, -, -, -, -, fi, -⟩ := exists_level_riemann_inequality_and_residue_zero p1 hp ok V ds cov pa
  choose e he using fun q => exists_order_at_place p1 hp ok (ds q).1 a0
  refine ⟨.ofSupportFinite (fun q => if a ∈ W q ∧ a⁻¹ ∈ W q then 0 else e q) (((fi a ((hK a).2 m)).union (fi _ (inv_mem ((hK a).2 m)))).subset fun q o => not_and_or.1 fun c => o (if_pos c)), fun q => ?_⟩
  change HasOrderAt₂ X _ _ (ite _ _ _)
  split_ifs with c
  exacts [fun _ _ => by rw [zpow_zero, (valuation_eq_one_iff_mem_and_inv_mem₇ a0).2 c], he q]
theorem exists_places_and_divisor_of_fixed (V : OpenSubgroup X.F) {a : X.E} (a0 : a ≠ 0) (m : X.IsFixedBySubgroup₆ V a) : ∃ (n : ℕ) (S : Fin n → ValuationSubring X.E) (d : Fin n → ℤ), PlacesInDistinctOrbits X V S ∧ HasDivisor₂ X V S d a := by
  obtain ⟨Q, W, -, -, ds, cov⟩ := exists_place_in_each_orbit V.toSubgroup (I := Empty) (S := nofun) nofun
  choose s pa using fun q => ((p1 p X V hp ok).1 _ (ds q).1).1
  obtain ⟨A, e⟩ := exists_finsupp_order_of_fixed p1 hp ok V ds cov a0 m
  let j := A.support.equivFin.symm
  refine ⟨_, fun i => W (j i), fun i => A (j i), fun i => ⟨(ds _).1, fun i' γ g o => j.injective (Subtype.ext ((ds _).2 _ γ g o))⟩, m, fun i => e _, fun U ⟨u, o⟩ => by_contra fun n => cov U ⟨u, ?_⟩⟩
  rintro q γ g rfl
  have : A q = 0 := by_contra fun z => o (j.symm ⟨q, Finsupp.mem_support_iff.2 z⟩) γ g (by simp)
  rw [valuation_eq_one_iff_mem_and_inv_mem₇ a0, p2_mem m g, p2_mem (fun δ i => by rw [smul_inv'', m δ i]) g, ← valuation_eq_one_iff_mem_and_inv_mem₇ a0, e q _ (pa q), this, zpow_zero] at n
  exact n rfl
end ProPGrothendieck.CurveTowers.W
