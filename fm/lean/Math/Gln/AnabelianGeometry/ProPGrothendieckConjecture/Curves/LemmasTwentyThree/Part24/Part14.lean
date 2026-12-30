import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.W.X Module IntermediateField
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlacesInDistinctOrbits PlaceCondition HasDivisor₂ IsLevelMapOver l3_ev l1_ne isIntegral_iff_forall_valuationSubring l2_cs)
open scoped Pointwise
theorem exists_valuation_sub_const_eq_of_unit_derivative {k E : Type} [Field k] [Field E] [Algebra k E] {W : ValuationSubring E} {s g : E} {r : E →ₗ[k] k} (hL : p2L W s r) {d : Derivation k E E} {K : IntermediateField k E} (sK : s ∈ K) (d0 : d s ≠ 0)
    (hD : ∀ a ∈ K, a ∈ W → d a / d s ∈ W) (gK : g ∈ K) (gW : g ∈ W) (u : W.valuation (d g / d s) = 1) : ∃ A : k, W.valuation (g - algebraMap k E A) = W.valuation s := by
  have l : W.valuation s < 1 := valuation_lt_one_iff_eq_zero_or_inv_notMem₉.2 (.inr hL.s0)
  obtain ⟨-, a1⟩ := valuation_sub_residue_and_deriv_sub_residue_lt_one hL sK d0 hD gK gW
  have bW := hL.tay 2 gW
  rw [Finset.sum_range_succ, Finset.sum_range_one] at bW
  generalize r (s⁻¹ ^ (0 + 1) * g) = A at *
  generalize r (s⁻¹ ^ (1 + 1) * g) = B at *
  have B0 : B ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, u] at a1
    exact lt_irrefl _ a1
  have vB : W.valuation (algebraMap k E B) = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff _).2 (hL.c B)) ?_
    have : W.valuation (algebraMap k E B) * W.valuation (algebraMap k E B⁻¹) = 1 := by rw [← map_mul, ← map_mul, mul_inv_cancel₀ B0, map_one, map_one]
    rw [← this]
    exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (hL.c B⁻¹))
  refine ⟨A, ?_⟩
  rw [show g - algebraMap k E A = (algebraMap k E B + (g - (A • s ^ 0 + B • s ^ 1)) / s ^ 2 * s) * s by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hL.ne]
    ring, map_mul, Valuation.map_add_eq_of_lt_left, vB, one_mul]
  rw [vB]
  exact valuation_mul_lt_one_of_mem₈ l bW
variable {p : ℕ} {X : S.CharPTower p} (V : Subgroup X.F) {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) (s : X.E)
def boundedPoleOrderFunctions (j : ℕ) : Submodule X.k X.E where
  carrier := {b | X.IsFixedBySubgroup₆ V b ∧ b * s ^ j ∈ W ∧ ∀ W', IsPlaceTrivialOnConstants X.k W' → (∀ γ ∈ V, W' ≠ γ • W) → b ∈ W'}
  add_mem' := fun {a b} ha hb => ⟨fun γ m => by rw [smul_add, ha.1 γ m, hb.1 γ m], by rw [add_mul]; exact add_mem ha.2.1 hb.2.1, fun W' w n => add_mem (ha.2.2 W' w n) (hb.2.2 W' w n)⟩
  zero_mem' := ⟨fun γ _ => smul_zero γ, by rw [zero_mul]; exact zero_mem W, fun W' _ _ => zero_mem W'⟩
  smul_mem' := fun c b hb => ⟨fun γ m => by rw [smul_comm, hb.1 γ m], by rw [Algebra.smul_def, mul_assoc]; exact mul_mem (place_algebraMap_mem w c) hb.2.1,
    fun W' w' n => by rw [Algebra.smul_def]; exact mul_mem (place_algebraMap_mem w' c) (hb.2.2 W' w' n)⟩
variable {V s}
theorem x3_T2 (i j : ℕ) (a b : X.E) (ha : a ∈ boundedPoleOrderFunctions V w s i) (hb : b ∈ boundedPoleOrderFunctions V w s j) : a * b ∈ boundedPoleOrderFunctions V w s (i + j) :=
  ⟨fun γ m => by rw [smul_mul', ha.1 γ m, hb.1 γ m], by rw [pow_add, mul_mul_mul_comm]; exact mul_mem ha.2.1 hb.2.1, fun W' w' n => mul_mem (ha.2.2 W' w' n) (hb.2.2 W' w' n)⟩
theorem x3_T3 (sW : s ∈ W) (i j : ℕ) (le : i ≤ j) : boundedPoleOrderFunctions V w s i ≤ boundedPoleOrderFunctions V w s j := fun b hb =>
  ⟨hb.1, by rw [← Nat.add_sub_of_le le, pow_add, ← mul_assoc]; exact mul_mem hb.2.1 (pow_mem sW _), hb.2.2⟩
theorem x3_T1 {ρ : X.E →ₗ[X.k] X.k} (hL : p2L W s ρ) (j : ℕ) : Module.Finite X.k (boundedPoleOrderFunctions V w s j) ∧ finrank X.k (boundedPoleOrderFunctions V w s j) ≤ j + 1 := by
  let Φ : boundedPoleOrderFunctions V w s j →ₗ[X.k] (Fin (j + 1) → X.k) := (LinearMap.pi fun i : Fin (j + 1) => ρ.comp (LinearMap.mulRight X.k (s ^ i.1 * s⁻¹))).comp (boundedPoleOrderFunctions V w s j).subtype
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun b hb => Subtype.ext (by
    have z : ∀ i : Fin (j + 1), ρ (b.1 * (s ^ i.1 * s⁻¹)) = 0 := fun i => congrFun hb i
    have bW : b.1 ∈ W := by
      have := hL.pol j b.2.2.1
      rwa [Finset.sum_eq_zero (fun i hi => by
        have := z ⟨i + 1, by simpa using Finset.mem_range.1 hi⟩
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hL.ne, mul_one] at this
        rw [this, zero_smul]), sub_zero] at this
    obtain ⟨c, hc⟩ := p1_con (k := X.k) (a := b.1) fun W' w' => by
      by_cases q : ∃ γ ∈ V, W' = γ • W
      · obtain ⟨γ, m, rfl⟩ := q
        exact (x3_mem b.2.1 m).2 bW
      · exact b.2.2.2 W' w' fun γ m e => q ⟨γ, m, e⟩
    have := z 0
    rw [hc, Fin.val_zero, pow_zero, one_mul, ← Algebra.smul_def, map_smul, hL.r1, smul_eq_mul, mul_one] at this
    rw [hc, this, map_zero]; rfl)
  exact ⟨Module.Finite.of_injective Φ inj, (LinearMap.finrank_le_finrank_of_injective inj).trans (by simp)⟩
theorem x3_cl [Fact p.Prime] {ρ : X.E →ₗ[X.k] X.k} (hL : p2L W s ρ) {K : IntermediateField X.k X.E} (hK : ∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) [Algebra.EssFiniteType X.k K] (td : Algebra.trdeg X.k K = 1) (sK : s ∈ K)
    (R : IntermediateField X.k X.E) {y : X.E} (yR : y ∈ R) (yK : y ∈ K) (yT : ∀ W', IsPlaceTrivialOnConstants X.k W' → (∀ γ ∈ V, W' ≠ γ • W) → y ∈ W') (yn : ∀ c, y ≠ algebraMap X.k X.E c) {a : X.E} (aK : a ∈ K) :
    ∃ q ∈ R, q ≠ 0 ∧ ∃ m, q * a ∈ boundedPoleOrderFunctions V w s m := by
  have tr : Transcendental X.k (⟨y, yK⟩ : K) := fun al => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible al.isIntegral))
    exact yn c (congrArg Subtype.val e).symm
  have tb := (algebraicIndependent_unique_type_iff (ι := Unit) (x := fun _ => (⟨y, yK⟩ : K)).2 tr).isTranscendenceBasis_of_lift_trdeg_le (by rw [td]; exact Cardinal.one_lt_aleph0) (by rw [td]; simp)
  have := tb.isAlgebraic
  obtain ⟨q, q0, qi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin X.k (Set.range fun _ : Unit => (⟨y, yK⟩ : K))) (⟨a, aK⟩ : K)).exists_integral_multiple
  have sub : ∀ B : Subalgebra X.k X.E, y ∈ B → ∀ z : Algebra.adjoin X.k (Set.range fun _ : Unit => (⟨y, yK⟩ : K)), (z.1.1 : X.E) ∈ B := fun B yB z =>
    (Algebra.adjoin_le (S := B.comap K.val) (by rintro _ ⟨_, rfl⟩; exact yB)) z.2
  refine ⟨q.1.1, sub R.toSubalgebra yR q, fun e => q0 (Subtype.ext (Subtype.ext e)), ?_⟩
  obtain ⟨m, hm⟩ := ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, sK⟩ ρ hL (q.1 * ⟨a, aK⟩)).1
  refine ⟨m, (hK _).1 (mul_mem q.1.2 aK), hm, fun W' w' n => ?_⟩
  exact (isIntegral_iff_forall_valuationSubring.1 qi) (W'.comap (algebraMap K X.E)) fun z => sub { W'.toSubring.toSubsemiring with algebraMap_mem' := place_algebraMap_mem w' } (yT W' w' n) z
omit w in
theorem exists_place_off_finite_orbits (ok : X.IsUnramifiedOrdinary) {I : Type} [Finite I] (S : I → ValuationSubring X.E) (hS : ∀ i, IsPlaceTrivialOnConstants X.k (S i)) : ∃ W, PlaceCondition X ⊤ S W := by
  have fi : {c : X.k | ∃ i, X.HasValueAtPlace₈ (S i) X.x c}.Finite := by
    rw [Set.setOf_exists]
    exact Set.finite_iUnion fun i => Set.Subsingleton.finite fun a ha b hb => value_at_place_unique (hS i) ha hb
  obtain ⟨c, hc⟩ := fi.exists_notMem
  obtain ⟨W, w, n⟩ : ∃ W, IsPlaceTrivialOnConstants X.k W ∧ (X.x - algebraMap _ _ c)⁻¹ ∉ W := by
    by_contra no
    obtain ⟨c', h⟩ := p1_con (k := X.k) (a := (X.x - algebraMap _ _ c)⁻¹) fun W w => by_contra fun n => no ⟨W, w, n⟩
    have dx := ok.2.2.2.2.1
    have : X.x = algebraMap _ _ (c'⁻¹ + c) := by rw [map_add, map_inv₀, ← h, inv_inv]; ring
    rw [this, X.d.map_algebraMap] at dx
    exact zero_ne_one dx
  refine ⟨W, w, fun i γ _ e => hc ⟨i, ?_⟩⟩
  have : X.HasValueAtPlace₈ W X.x c := valuation_lt_one_iff_eq_zero_or_inv_notMem₉.2 (.inr n)
  rwa [← e, ← ok.2.2.2.1 γ trivial, ev_smul_smul_iff] at this
omit w in
theorem exists_three_distinct_cosets_of_ne_top (hp : p.Prime) (p2 : p ≠ 2) (ok : X.IsUnramifiedOrdinary) {V : OpenSubgroup X.F} (vt : V ≠ ⊤) : ∃ q1 q2 q3 : X.F ⧸ V.toSubgroup, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 := by
  obtain ⟨e, he⟩ := ok.2.1 V
  have e0 : e ≠ 0 := fun z => vt (by
    rw [z, pow_zero, Subgroup.index_eq_one] at he
    exact SetLike.ext fun x => ⟨fun _ => trivial, fun _ => (he ▸ Subgroup.mem_top x : x ∈ V.toSubgroup)⟩)
  have c3 : 2 < Nat.card (X.F ⧸ V.toSubgroup) := by
    change 2 < V.toSubgroup.index
    rw [he]
    exact (lt_of_le_of_ne hp.two_le (Ne.symm p2)).trans_le (Nat.le_self_pow e0 p)
  have := Nat.finite_of_card_ne_zero (show Nat.card (X.F ⧸ V.toSubgroup) ≠ 0 by omega)
  have := Fintype.ofFinite (X.F ⧸ V.toSubgroup)
  rw [Nat.card_eq_fintype_card] at c3
  exact Fintype.two_lt_card_iff.1 c3
omit w in
theorem place_mem_orbit_of_same_ring_on_ratio_field (p1 : P1) (p2 : P2) (hp : p.Prime) (ok : X.IsUnramifiedOrdinary) (V : OpenSubgroup X.F) {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} (gv : HasTwoPoleForms X S) (vt : V ≠ ⊤)
    (pa : ∀ W W', AreGluedPlaces X V S (.refl _) W W' → ∃ γ ∈ V, W' = γ • W) (R : IntermediateField X.k X.E) (hR : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, m / m' ∈ R)
    {W W' : ValuationSubring X.E} (oW : PlaceCondition X ⊤ S W) (w' : IsPlaceTrivialOnConstants X.k W') (e : ∀ u ∈ R, u ∈ W' ↔ u ∈ W) : ∃ γ ∈ V, W' = γ • W := by
  obtain ⟨P, -, -⟩ := p1 p X V hp ok
  obtain ⟨-, -, un⟩ := p2 p X V hp ok
  obtain ⟨s, ps⟩ := (P W oW.1).1
  obtain ⟨m0, m0M, u0⟩ := un W s ps
  have ML : ∀ m ∈ X.M V, m ∈ LogFormsWithPolesInOrbits X V S ⊤ := fun m h => ⟨h.1, fun U _ t g => h.2 U t g⟩
  have m00 : m0 ≠ 0 := fun e => by simp [e] at u0
  have d0 : X.d s ≠ 0 := fun e => by simp [e] at u0
  have inW : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, m / m0 ∈ W := fun m mL => by
    rw [← div_div_div_cancel_right₀ d0, ← W.valuation_le_one_iff, map_div₀, u0, div_one]
    exact (W.valuation_le_one_iff _).2 (mL.2 W oW s ps)
  have lt' : ∀ u ∈ R, W'.valuation u < 1 ↔ W.valuation u < 1 := fun u h => by rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₉, valuation_lt_one_iff_eq_zero_or_inv_notMem₉, e _ (inv_mem h)]
  rcases l2_cs S w' with oW' | ⟨i, γ, rfl⟩
  · refine pa W W' ⟨oW, oW', ?_⟩
    obtain ⟨s', ps'⟩ := (P W' w').1
    obtain ⟨m1, m1M, u1⟩ := un W' s' ps'
    have d0' : X.d s' ≠ 0 := fun e => by simp [e] at u1
    have v0 : W'.valuation (m0 / X.d s') = 1 := by
      refine ((W'.valuation_le_one_iff _).2 (m0M.2 W' s' ps')).eq_of_not_lt fun l => ?_
      have := (e _ (hR m1 (ML m1 m1M) m0 (ML m0 m0M))).2 (inW m1 (ML _ m1M))
      rw [← div_div_div_cancel_right₀ d0', ← W'.valuation_le_one_iff, map_div₀, u1, one_div, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (div_ne_zero m00 d0')))] at this
      exact absurd l (not_lt.2 this)
    obtain ⟨a0, h0⟩ := (P W oW.1).2.1 _ (m0M.2 W s ps)
    obtain ⟨a0', h0'⟩ := (P W' w').2.1 _ (m0M.2 W' s' ps')
    have a00 : a0 ≠ 0 := fun z => by
      have := (l3_ev oW.1 h0 h0).2.2.2.2.2 z
      rw [u0] at this
      exact lt_irrefl _ this
    have a00' : a0' ≠ 0 := fun z => by
      have := (l3_ev w' h0' h0').2.2.2.2.2 z
      rw [v0] at this
      exact lt_irrefl _ this
    refine ⟨s, s', a0' / a0, div_ne_zero a00' a00, ps, ps', fun m mL a ha => ?_⟩
    obtain ⟨b, hb⟩ := (P W oW.1).2.1 _ (inW m mL)
    have zR := hR m mL m0 (ML m0 m0M)
    have e1 : b * a0 = a := value_at_place_unique oW.1 (by
      have := (l3_ev oW.1 hb h0).2.1
      rwa [div_mul_div_cancel₀ m00] at this) ha
    have hb' : X.HasValueAtPlace₈ W' (m / m0) b := (lt' _ (sub_mem zR (R.algebraMap_mem b))).2 hb
    have := (l3_ev w' hb' h0').2.1
    rw [div_mul_div_cancel₀ m00] at this
    change X.HasValueAtPlace₈ W' (m / X.d s') (a0' / a0 * a)
    rwa [show a0' / a0 * a = b * a0' by rw [← e1]; field_simp]
  · obtain ⟨g, hg⟩ : ∃ g : X.F, g ∉ V := by
      by_contra c
      exact vt (SetLike.ext fun x => ⟨fun _ => trivial, fun _ => by_contra fun n => c ⟨x, n⟩⟩)
    have pS := (gv.1 i).1
    have ds : PlacesInDistinctOrbits X V ![γ • S i, (g * γ) • S i] := distinct_orbits_vecCons (x3_d1 V (place_smul_of_place₂ X pS _)) (off_orbits_vecCons_iff.2 ⟨fun v m e => hg (by
      have t : γ⁻¹ * (v * (g * γ)) = 1 := ok.2.2.2.2.2.2.2.1 (S i) _ pS (by rw [mul_smul, mul_smul, e, inv_smul_smul])
      have h := congrArg (· * γ⁻¹) (inv_mul_eq_one.1 t)
      have h2 : v * g = 1 := by simpa [mul_assoc] using h.symm
      rw [eq_inv_of_mul_eq_one_right h2]
      exact inv_mem m), place_smul_of_place₂ X pS γ, fun i => i.elim0⟩)
    obtain ⟨mC, mCL, nr⟩ := gv.2 V i i γ (g * γ) ds
    have mL : mC ∈ LogFormsWithPolesInOrbits X V S ⊤ := ⟨mCL.1, fun U o => mCL.2 U ⟨o.1, Fin.forall_fin_two.2 ⟨fun δ _ e => o.2 i (δ * γ) trivial (by rw [mul_smul]; exact e),
      fun δ _ e => o.2 i (δ * (g * γ)) trivial (by rw [mul_smul]; exact e)⟩⟩⟩
    refine (nr fun sC pC => ?_).elim
    have := mul_mem ((e _ (hR mC mL m0 (ML m0 m0M))).2 (inW mC mL)) (m0M.2 _ sC pC)
    rwa [div_mul_div_cancel₀ m00] at this
end ProPGrothendieck.CurveTowers.W
