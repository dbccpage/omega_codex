import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w w' G : AbsoluteValue F ℝ} {u : F}
theorem aeval_induction_on_roots (P : (Qb p)[X]) (Φ : F → Prop) (m : ∀ a b, Φ a → Φ b → Φ (a * b)) (c : ∀ c : Qb p, Φ (algebraMap _ F c))
    (l : ∀ z, P.IsRoot z → Φ (u - algebraMap _ F z)) : Φ (aeval u P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, aeval_C, map_multiset_prod]
  refine m _ _ (c _) (Multiset.prod_induction _ _ m (by simpa using c 1) fun a h => ?_)
  simp only [Multiset.map_map, Multiset.mem_map] at h
  obtain ⟨z, h, rfl⟩ := h
  simpa using l z (isRoot_of_mem_roots h)
theorem abs_sub_eq_norm_of_lt (h : NormalizedValueCondition p w) {z : Qb p} (l : w u < ‖z‖) : w (u - algebraMap _ F z) = ‖z‖ := by
  rw [sub_eq_add_neg, h.1.add_eq_right_of_lt w.map_neg (by rwa [w.map_neg, h.2]), w.map_neg, h.2]
theorem abs_sub_le_max_norm (h : NormalizedValueCondition p w) (z : Qb p) : w (u - algebraMap _ F z) ≤ max (w u) ‖z‖ := by
  simpa [sub_eq_add_neg, h.2] using h.1 u (-algebraMap _ F z)
theorem valuation_gaussParameter_eq_one (h : LiesOverDiscBoundary p w u) : w u = 1 := by simpa using h.2 0
theorem exists_gs_of_transcendental (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) : ∃ G, LiesOverDiscBoundary p G u := by
  obtain ⟨v, a, b, c, d⟩ := M.cm_abs t al
  refine ⟨v, ⟨a, b⟩, fun z => ?_⟩
  rcases lt_or_ge 1 ‖z‖ with l | l
  · rw [abs_sub_eq_norm_of_lt ⟨a, b⟩ (c ▸ l), max_eq_right l.le]
  · refine le_antisymm (c ▸ abs_sub_le_max_norm ⟨a, b⟩ z) (not_lt.1 fun o => ?_)
    rw [max_eq_left l] at o
    have := d (X - C z) (by simpa using o) 1
    rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, norm_one] at this
    exact this.false
theorem pl_of_valuation_lt_one {V : ValuationSubring F} (c : ∀ c : Qb p, algebraMap _ F c ∈ V) {a : F} (a0 : a ≠ 0) (l : V.valuation a < 1) : IsPlaceTrivialOnConstants (Qb p) V := by
  refine ⟨fun o => ?_, fun x h => ?_⟩
  · rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, o] at l
    simp [a0] at l
  · obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact c y
theorem sub_algebraMap_ne_zero_of_transcendental (t : Transcendental (Qb p) u) (z : Qb p) : u - algebraMap _ F z ≠ 0 := fun o => t (sub_eq_zero.1 o ▸ isAlgebraic_algebraMap z)
theorem exists_place_valuation_sub_lt_one (t : Transcendental (Qb p) u) (z : Qb p) : ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 := by
  let A := (aeval (R := Qb p) u).range.toSubring
  let s : A := ⟨_, X - C z, rfl⟩
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) fun o => by
    obtain ⟨⟨_, g, rfl⟩, e⟩ := Ideal.mem_span_singleton'.1 (o.ge (Submodule.mem_top (x := 1)))
    have : g * (X - C z) = 1 := transcendental_iff_injective.1 t (by rw [map_mul, map_one]; exact congrArg Subtype.val e)
    simpa using congrArg (eval z) this
  have l : V.valuation (u - algebraMap _ F z) < 1 := by
    have : V.valuation (aeval u (X - C z)) < 1 := h2 ⟨s, Ideal.subset_span rfl, rfl⟩
    simpa using this
  exact ⟨V, pl_of_valuation_lt_one (fun c => h1 ⟨C c, aeval_C _ _⟩) (sub_algebraMap_ne_zero_of_transcendental t z) l, l⟩
theorem exists_fraction_roots_outside_disc (t : Transcendental (Qb p) u) {f : F} (m : f ∈ (Qb p)⟮u⟯)
    (r : ∀ z : Qb p, ‖z‖ ≤ 1 → ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 ∧ f ∈ V) :
    ∃ P Q : (Qb p)[X], Q ≠ 0 ∧ f * aeval u Q = aeval u P ∧ ∀ z, Q.IsRoot z → 1 < ‖z‖ := by
  have n : ∀ Q : (Qb p)[X], Q ≠ 0 → aeval u Q ≠ 0 := fun Q h o => h (transcendental_iff.1 t Q o)
  obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ f).1 m
  by_cases o : Q = 0
  · exact ⟨0, 1, one_ne_zero, by simp [e, o], by simp⟩
  obtain ⟨P, Q, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q o
  have q := right_ne_zero_of_mul o
  have e' : f * aeval u Q = aeval u P := by
    rw [e, map_mul, map_mul, mul_div_mul_left _ _ (n _ (left_ne_zero_of_mul o)), div_mul_cancel₀ _ (n _ q)]
  refine ⟨P, Q, q, e', fun z hz => not_le.1 fun l => ?_⟩
  obtain ⟨V, v, l, fv⟩ := r z l
  have k : ∀ c : Qb p, algebraMap _ F c ∈ V := fun c => v.2 _ (isAlgebraic_algebraMap c)
  have uv : u ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 l.le) (k z)
  have a : ∀ g : (Qb p)[X], aeval u g ∈ V := fun g => aeval_induction_on_roots g (· ∈ V) (fun _ _ => mul_mem) k fun y _ => sub_mem uv (k y)
  obtain ⟨α, β, h⟩ := h.isCoprime
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hz
  have := congrArg (aeval u) h
  rw [map_add, map_mul, map_mul, ← e', map_one, hR, map_mul, map_sub, aeval_X, aeval_C] at this
  refine ((valuation_lt_one_iff_eq_zero_or_inv_notMem V _).1 l).elim (sub_algebraMap_ne_zero_of_transcendental t z) fun o => o ?_
  rw [inv_eq_of_mul_eq_one_right (b := (aeval u α * f + aeval u β) * aeval u R) (by linear_combination this)]
  exact mul_mem (add_mem (mul_mem (a _) fv) (a _)) (a _)
theorem abs_pow_succ_le_mul_pow_of_linear (t : Transcendental (Qb p) u) {f : F} (m : f ∈ (Qb p)⟮u⟯)
    (r : ∀ z : Qb p, ‖z‖ ≤ 1 → ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 ∧ f ∈ V)
    (h : NormalizedValueCondition p w) (h' : NormalizedValueCondition p w') (g : NormalizedValueCondition p G) (l : w u ≤ 1) (l' : w' u ≤ 1) (lg : G u ≤ 1) {n : ℕ}
    (b : ∀ z : Qb p, w (u - algebraMap _ F z) ^ (n + 1) ≤ w' (u - algebraMap _ F z) * G (u - algebraMap _ F z) ^ n) : w f ^ (n + 1) ≤ w' f * G f ^ n := by
  obtain ⟨P, Q, q, e, z⟩ := exists_fraction_roots_outside_disc t m r
  have h1 := aeval_induction_on_roots (u := u) P (fun a => w a ^ (n + 1) ≤ w' a * G a ^ n) (fun a b ha hb => by
    simp only [map_mul, mul_pow]
    rw [mul_mul_mul_comm]
    exact mul_le_mul ha hb (by positivity) (by positivity)) (fun c => by rw [h.2, h'.2, g.2, pow_succ']) fun y _ => b y
  have h2 := aeval_induction_on_roots (u := u) Q (fun a => w' a = w a ∧ G a = w a) (fun a b ha hb => by simp [ha, hb]) (fun c => by simp [h.2, h'.2, g.2]) fun y hy => by
    rw [abs_sub_eq_norm_of_lt h (l.trans_lt (z y hy)), abs_sub_eq_norm_of_lt h' (l'.trans_lt (z y hy)), abs_sub_eq_norm_of_lt g (lg.trans_lt (z y hy))]
    simp
  have q0 : 0 < w (aeval u Q) := w.pos fun o => q (transcendental_iff.1 t Q o)
  simp only [← e, map_mul, h2.1, h2.2, mul_pow] at h1
  rw [mul_mul_mul_comm, ← pow_succ'] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)
theorem tc_adjoin_of_transcendental (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) : DiscFieldCondition u (Qb p)⟮u⟯ := by
  rintro w w' ⟨l, -, h, -⟩ ⟨l', r, h', -, r0, hr⟩ ε e0
  obtain ⟨G, g⟩ := exists_gs_of_transcendental t al
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one r0 (max_lt l l')
  refine ⟨ε ^ (n + 1), by positivity, fun a ⟨m, a1, a2⟩ s => le_of_pow_le_pow_left₀ n.succ_ne_zero e0.le ?_⟩
  refine (abs_pow_succ_le_mul_pow_of_linear t m (fun z hz => ?_) h h' g.1 l.le l'.le (valuation_gaussParameter_eq_one g).le fun z => ?_).trans
    ((mul_le_of_le_one_right (w'.nonneg _) (pow_le_one₀ (G.nonneg _) (a2 G g))).trans s)
  · obtain ⟨V, v, l⟩ := exists_place_valuation_sub_lt_one t z
    exact ⟨V, v, l, a1 V z v hz l⟩
  rw [g.2]
  rcases lt_or_ge (max (w u) (w' u)) ‖z‖ with o | o
  · rw [abs_sub_eq_norm_of_lt h (max_lt_iff.1 o).1, abs_sub_eq_norm_of_lt h' (max_lt_iff.1 o).2, pow_succ']
    gcongr
    exact le_max_right _ _
  · have o1 := (abs_sub_le_max_norm (u := u) h z).trans (max_le (le_max_left _ _) o)
    rw [pow_succ]
    refine mul_le_mul (((pow_le_pow_left₀ (w.nonneg _) o1 n).trans hn.le).trans (hr z)) ((o1.trans (max_lt l l').le).trans (one_le_pow₀ (le_max_left _ _))) (w.nonneg _) (w'.nonneg _)
theorem minpoly_coeff_mem_of_forall_algHom_mem {K E Ω : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K E] (a : E) (S : Subring Ω)
    (h : ∀ ψ : E →ₐ[K] Ω, ψ a ∈ S) (i : ℕ) : algebraMap K Ω ((minpoly K a).coeff i) ∈ S := by
  have := (IsAlgClosed.splits ((minpoly K a).map (algebraMap K Ω))).mem_lift_of_roots_mem_range (i := S.subtype) ((minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _) fun x hx => by
    obtain ⟨ψ, rfl⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := K) Ω a).ge (show x ∈ _ by classical simpa [rootSet, aroots] using hx)
    exact ⟨⟨_, h ψ⟩, rfl⟩
  obtain ⟨b, e⟩ := (lifts_iff_coeff_lifts _).1 this i
  rw [← coeff_map, ← e]
  exact b.2
theorem abs_minpoly_coeff_le_one (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (h : NormalizedValueCondition p w) (l : w u ≤ 1) {a : F} (r : HasNoPoleOverDisc p u a) (b : ∀ w, LiesOverDiscBoundary p w u → w a ≤ 1) (i : ℕ) :
    w ((minpoly (Qb p)⟮u⟯ a).coeff i) ≤ 1 := by
  let Ω := AlgebraicClosure F
  let j : F →ₐ[(Qb p)⟮u⟯] Ω := IsScalarTower.toAlgHom _ _ _
  have k : ∀ (ψ : F →ₐ[(Qb p)⟮u⟯] Ω) (c : Qb p), ψ (algebraMap _ F c) = algebraMap _ Ω c := fun ψ c => (ψ.restrictScalars (Qb p)).commutes c
  have k' : ∀ (ψ : F →ₐ[(Qb p)⟮u⟯] Ω) (c : Qb p), ψ (u - algebraMap _ F c) = j u - algebraMap _ Ω c := fun ψ c => by
    rw [map_sub, k]
    exact congrArg (· - _) (ψ.commutes (AdjoinSimple.gen _ u))
  have t' : Transcendental (Qb p) (j u) := (transcendental_algebraMap_iff (algebraMap F Ω).injective).2 t
  have : Algebra.IsAlgebraic (Qb p)⟮u⟯ Ω := Algebra.IsAlgebraic.trans _ F _
  obtain ⟨G, g⟩ := exists_gs_of_transcendental t' ⟨fun z => by
    have mm : ∀ x : (Qb p)⟮u⟯, algebraMap _ Ω x ∈ (Qb p)⟮j u⟯ := fun x =>
      (adjoin_simple_le_iff (K := (Qb p)⟮j u⟯.comap (j.restrictScalars (Qb p)))).2 (mem_adjoin_simple_self _ _) x.2
    exact ((Algebra.IsIntegral.isIntegral (R := (Qb p)⟮u⟯) z).map_of_comp_eq ((algebraMap _ Ω).codRestrict _ mm) (RingHom.id Ω) rfl).isAlgebraic⟩
  have gs : ∀ ψ : F →ₐ[(Qb p)⟮u⟯] Ω, LiesOverDiscBoundary p (G.comp (f := (ψ : F →+* Ω)) ψ.injective) u := fun ψ =>
    ⟨⟨fun x y => (congrArg G (map_add ψ x y)).trans_le (g.1.1 _ _), fun c => (congrArg G (k ψ c)).trans (g.1.2 c)⟩, fun c => (congrArg G (k' ψ c)).trans (g.2 c)⟩
  have := abs_pow_succ_le_mul_pow_of_linear (n := 0) t ((minpoly (Qb p)⟮u⟯ a).coeff i).2 (fun z hz => ?_) h (gs j).1 h l (valuation_gaussParameter_eq_one (gs j)).le l fun z => by
    simpa [(gs j).2] using (abs_sub_le_max_norm h z).trans (max_le_max l le_rfl)
  · rw [zero_add, pow_one, pow_zero, mul_one] at this
    exact this.trans (minpoly_coeff_mem_of_forall_algHom_mem a (abvValuationSubring G g.1.1).toSubring (fun ψ => b _ (gs ψ)) i)
  obtain ⟨V, v, lv⟩ := exists_place_valuation_sub_lt_one t' z
  have pl : ∀ ψ : F →ₐ[(Qb p)⟮u⟯] Ω, IsPlaceTrivialOnConstants (Qb p) (V.comap (ψ : F →+* Ω)) ∧ (V.comap (ψ : F →+* Ω)).valuation (u - algebraMap _ F z) < 1 := fun ψ => by
    have : (V.comap (ψ : F →+* Ω)).valuation (u - algebraMap _ F z) < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr fun o => ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 lv).elim (sub_algebraMap_ne_zero_of_transcendental t' z) fun q => q (by
      rw [← k' ψ, ← map_inv₀]; exact o))
    exact ⟨pl_of_valuation_lt_one (fun c => show ψ _ ∈ V from k ψ c ▸ v.2 _ (isAlgebraic_algebraMap c)) (sub_algebraMap_ne_zero_of_transcendental t z) this, this⟩
  exact ⟨_, (pl j).1, (pl j).2, minpoly_coeff_mem_of_forall_algHom_mem a V.toSubring (fun ψ => r _ z (pl ψ).1 hz (pl ψ).2) i⟩
theorem t1h_h1 : H1 := fun p _ F _ _ u L t al _ _ => ⟨fun w h l a ⟨_, r, b⟩ => by
  obtain ⟨q, e, -, mo⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (abvValuationSubring w h.1) F) (p := (minpoly (Qb p)⟮u⟯ a).map (algebraMap _ F))
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, abs_minpoly_coeff_le_one t al h l r b i⟩, by rw [coeff_map]; rfl⟩) ((minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _)
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral (abvValuationSubring w h.1) a from ⟨q, mo, by
    rw [← eval_map, e, eval_map_algebraMap, minpoly.aeval]⟩)
  exact c.2, tc_adjoin_of_transcendental t al⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
