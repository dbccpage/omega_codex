import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open IntermediateField ProPGrothendieck.CurveTowers.F Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {y : F} {W V : ValuationSubring F}

theorem algebraMap_mem_of_Pl (h : IsPlaceTrivialOnConstants (Qb p) V) (c : Qb p) : algebraMap _ F c ∈ V := h.2 _ (isAlgebraic_algebraMap c)
theorem valuation_algebraMap_eq_one_of_Pl (h : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (c0 : c ≠ 0) : V.valuation (algebraMap _ F c) = 1 := valuation_eq_one_of_inv_mem₅ (algebraMap_mem_of_Pl h c) (by rw [← map_inv₀]; exact algebraMap_mem_of_Pl h _) (by simpa using c0)
theorem value_unique_of_Pl (h : IsPlaceTrivialOnConstants (Qb p) V) {a : F} {c d : Qb p} (h1 : V.valuation (a - algebraMap _ F c) < 1) (h2 : V.valuation (a - algebraMap _ F d) < 1) : c = d := by
  have := V.valuation.map_sub_lt h2 h1
  rw [sub_sub_sub_cancel_left, ← map_sub] at this
  exact sub_eq_zero.1 (by_contra fun o => this.ne (valuation_algebraMap_eq_one_of_Pl h o))
theorem mem_of_valuation_sub_algebraMap_lt_one (h : IsPlaceTrivialOnConstants (Qb p) V) {a : F} {c : Qb p} (h1 : V.valuation (a - algebraMap _ F c) < 1) : a ∈ V :=
  sub_add_cancel a (algebraMap _ F c) ▸ add_mem ((V.valuation_le_one_iff _).1 h1.le) (algebraMap_mem_of_Pl h c)

theorem exists_value_of_Pl_of_isAlgebraic (ha : Algebra.IsAlgebraic (Qb p)⟮y⟯ F) (h : IsPlaceTrivialOnConstants (Qb p) V) (hy : y ∈ V) : ∃ γ : Qb p, V.valuation (y - algebraMap _ F γ) < 1 := by
  by_contra! k
  have h1 : ∀ P : (Qb p)[X], P ≠ 0 → V.valuation (aeval y P) = 1 := fun P P0 => by
    rw [(IsAlgClosed.splits P).eq_prod_roots, map_mul, map_mul, aeval_C, valuation_algebraMap_eq_one_of_Pl h (leadingCoeff_ne_zero.2 P0), one_mul, map_multiset_prod, map_multiset_prod]
    refine Multiset.prod_eq_one fun z hz => ?_
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp, map_sub, aeval_X, aeval_C] at hz
    obtain ⟨c, -, rfl⟩ := hz
    exact le_antisymm ((V.valuation_le_one_iff _).2 (sub_mem hy (algebraMap_mem_of_Pl h c))) (k c)
  refine h.1 (top_le_iff.1 (valuationSubring_le_of_le_of_isAlgebraic (K := (Qb p)⟮y⟯) le_top fun r _ => ?_))
  obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 r.2
  show r.1 ∈ V
  rw [e, ← V.valuation_le_one_iff, map_div₀]
  by_cases P0 : P = 0
  · simp [P0]
  by_cases Q0 : Q = 0
  · simp [Q0]
  rw [h1 P P0, h1 Q Q0, div_one]

theorem mul_derivation_mem_of_mul_mem_closure (C : Subring F) (S : Set F) (h : F) (h1 : S ⊆ C) (h2 : ∀ g ∈ S, h * D g ∈ C) {z w : F} (hz : z ∈ C) (hw : w ∈ Subring.closure S) (w0 : w ≠ 0) (wi : w⁻¹ ∈ C)
    (hu : z * w ∈ Subring.closure S) : h * D z ∈ C := by
  have le := Subring.closure_le.2 h1
  have k : ∀ u ∈ Subring.closure S, h * D u ∈ C := fun u hu => by
    induction hu using Subring.closure_induction with
    | mem g hg => exact h2 g hg
    | zero => simp
    | one => simp
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg, mul_neg]; exact neg_mem ha
    | mul a b a1 b1 ha hb =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, mul_left_comm h]
      exact add_mem (mul_mem (le a1) hb) (mul_mem (le b1) ha)
  convert mul_mem (sub_mem (k _ hu) (mul_mem hz (k _ hw))) wi using 1
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring

theorem exists_finite_subset_mem_subring_closure_union (S G : Set F) {z : F} (hz : z ∈ Subring.closure (S ∪ G)) : ∃ T ⊆ S, T.Finite ∧ z ∈ Subring.closure (T ∪ G) := by
  have m : ∀ T U : Set F, Subring.closure (T ∪ G) ≤ Subring.closure (T ∪ U ∪ G) := fun T U => Subring.closure_mono (Set.union_subset_union_left _ Set.subset_union_left)
  induction hz using Subring.closure_induction with
  | mem g hg => exact hg.elim (fun o => ⟨{g}, by simpa, Set.finite_singleton _, Subring.subset_closure (.inl rfl)⟩) fun o => ⟨∅, by simp, by simp, Subring.subset_closure (.inr o)⟩
  | zero => exact ⟨∅, by simp⟩
  | one => exact ⟨∅, by simp⟩
  | neg a _ ha => exact ha.imp fun T h => ⟨h.1, h.2.1, neg_mem h.2.2⟩
  | add a b _ _ ha hb =>
    obtain ⟨T, t1, t2, t3⟩ := ha
    obtain ⟨U, u1, u2, u3⟩ := hb
    exact ⟨T ∪ U, Set.union_subset t1 u1, t2.union u2, add_mem (m T U t3) (Set.union_comm U T ▸ m U T u3)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨T, t1, t2, t3⟩ := ha
    obtain ⟨U, u1, u2, u3⟩ := hb
    exact ⟨T ∪ U, Set.union_subset t1 u1, t2.union u2, mul_mem (m T U t3) (Set.union_comm U T ▸ m U T u3)⟩

theorem exists_ringHom_powerSeries_expansion {O R K : Type} [CommRing O] [CommRing R] [CommRing K] (ι : O →+* R) (j : O →+* K) (s : R) (ex : ∀ a, ∃ c b, a = ι c + s * b) (un : ∀ c b, ι c + s * b = 0 → c = 0 ∧ b = 0) :
    ∃ φ : R →+* PowerSeries K, ∀ c b, φ (ι c + s * b) = PowerSeries.C (j c) + PowerSeries.X * φ b := by
  choose c T e using ex
  let φ : R → PowerSeries K := fun a => PowerSeries.mk fun n => j (c (T^[n] a))
  have r : ∀ d b, φ (ι d + s * b) = PowerSeries.C (j d) + PowerSeries.X * φ b := fun d b => by
    obtain ⟨h1, h2⟩ := un (c (ι d + s * b) - d) (T (ι d + s * b) - b) (by rw [map_sub]; linear_combination -e (ι d + s * b))
    ext (_ | n)
    · simp [φ, sub_eq_zero.1 h1]
    · simp [φ, sub_eq_zero.1 h2, PowerSeries.coeff_succ_X_mul]
  clear_value φ
  have z : φ 0 = 0 := by
    have := r 0 0
    rw [map_zero, mul_zero, add_zero, map_zero, map_zero, zero_add] at this
    ext n
    induction n with
    | zero => rw [this]; simp
    | succ n ih => rw [this, PowerSeries.coeff_succ_X_mul, ih]; simp
  have k : ∀ d, φ (ι d) = PowerSeries.C (j d) := fun d => by simpa [z] using r d 0
  have ad : ∀ a b, φ (a + b) = φ a + φ b := fun a b => by
    ext n
    induction n generalizing a b with
    | zero => rw [e a, e b, add_add_add_comm, ← map_add, ← mul_add, r, r, r]; simp
    | succ n ih => rw [e a, e b, add_add_add_comm, ← map_add, ← mul_add, r, r, r]; simp [PowerSeries.coeff_succ_X_mul, ih]
  have mu : ∀ a b, φ (a * b) = φ a * φ b := fun a b => by
    have q : ∀ a b, φ (a * b) = PowerSeries.C (j (c a * c b)) + PowerSeries.X * (φ (ι (c a) * T b) + φ (T a * b)) ∧
        φ a * φ b = PowerSeries.C (j (c a * c b)) + PowerSeries.X * (φ (ι (c a)) * φ (T b) + φ (T a) * φ b) := fun a b => ⟨by
      rw [← ad, ← r, map_mul]; congr 1; linear_combination b * e a + ι (c a) * e b, by
      have h1 := r (c a) (T a)
      have h2 := r (c b) (T b)
      rw [← e] at h1 h2
      rw [k, map_mul, map_mul]; linear_combination φ b * h1 + PowerSeries.C (j (c a)) * h2⟩
    ext n
    induction n generalizing a b with
    | zero => rw [(q a b).1, (q a b).2]; simp
    | succ n ih => rw [(q a b).1, (q a b).2]; simp only [map_add, PowerSeries.coeff_succ_X_mul, ih]
  exact ⟨⟨⟨⟨φ, by simpa using k 1⟩, mu⟩, z, ad⟩, r⟩

theorem valuation_eq_one_of_mem_chartLocalRing (hV : ∀ a ∈ chartLocalRing L y W, a ∈ V) {a : F} (h : a ∈ chartLocalRing L y W) (e : W.valuation a = 1) : V.valuation a = 1 := valuation_eq_one_of_inv_mem₅ (hV _ h) (hV _ (inv_mem_chartLocalRing h e)) (ne_zero_of_valuation_eq_one₂ e)

namespace dsW
variable (H : dsW v D L y W)
include H
theorem loc (pl : IsPlaceTrivialOnConstants (Qb p) V) (hV : ∀ a ∈ chartLocalRing L y W, a ∈ V) {a : F} (ha : a ∈ chartLocalRing L y W) {c : Qb p} (h : V.valuation (a - algebraMap _ F c) < 1) : ‖c‖ ≤ 1 ∧ (W.valuation a < 1 → ‖c‖ < 1) := by
  have k : 1 ≤ ‖c‖ → ¬ W.valuation (algebraMap _ F c⁻¹ * a) < 1 := fun o o' => by
    have c0 : algebraMap _ F c ≠ 0 := by rw [_root_.map_ne_zero, ← norm_pos_iff]; linarith
    have := valuation_eq_one_of_mem_chartLocalRing hV (sub_mem (one_mem _) (mul_mem ((chartLocalRing L y W).algebraMap_mem ⟨c⁻¹, by rw [mem_unitBallValuationSubring_iff, norm_inv]; exact inv_le_one_of_one_le₀ o⟩) ha)) (W.valuation.map_one_sub_of_lt o')
    refine (valuation_mul_lt_one_of_lt_one_of_mem h (neg_mem (algebraMap_mem_of_Pl pl c⁻¹))).ne (this ▸ congrArg _ ?_)
    show _ = 1 - algebraMap (Qb p) F c⁻¹ * a
    rw [map_inv₀]; field_simp; ring
  refine ⟨not_lt.1 fun o => k o.le (valuation_mul_lt_one_of_lt_one_of_mem (valuation_lt_one_of_abv_lt_one H.pt (by rw [H.hc, norm_inv]; exact inv_lt_one_of_one_lt₀ o)) (H.mem_valuationSubring_of_mem_localRing ha)), fun a1 => not_le.1 fun o => k o ?_⟩
  rw [mul_comm]
  exact valuation_mul_lt_one_of_lt_one_of_mem a1 (H.pt.2.2.1 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ o))

theorem sz (pl : IsPlaceTrivialOnConstants (Qb p) V) (hV : ∀ a ∈ chartLocalRing L y W, a ∈ V) {a : F} (ha : a ∈ chartLocalRing L y W) : ∃ c : Qb p, V.valuation (a - algebraMap _ F c) < 1 := by
  obtain ⟨b, h1, h2, h3⟩ := ha
  obtain ⟨γ, hγ⟩ := exists_value_of_Pl_of_isAlgebraic H.alg pl (hV _ (H.mem_chartLocalRing_of_mem_polynomialRing self_mem_integralPolynomialRing))
  have g1 := (H.loc pl hV (H.mem_chartLocalRing_of_mem_polynomialRing self_mem_integralPolynomialRing) hγ).1
  obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_isIntegral V (fun c _ => algebraMap_mem_of_Pl pl c) ⟨γ, g1⟩ hγ h3.2
  obtain ⟨β, hβ⟩ := exists_valuation_sub_lt_one_of_isIntegral V (fun c _ => algebraMap_mem_of_Pl pl c) ⟨γ, g1⟩ hγ h1.2
  have β1 : ‖β.1‖ = 1 := (norm_coe_unitBall_le_one β).eq_of_not_lt fun o => hβ.ne (valuation_eq_one_of_mem_chartLocalRing hV (sub_mem (mem_chartLocalRing_of_mem_dsB h1) (Subalgebra.algebraMap_mem _ β)) ((H.cs o (abv_eq_one_of_valuation_eq_one H.pt h2)).trans h2))
  exact ⟨_, valuation_sub_algebraMap_div_lt_one (fun c _ => algebraMap_mem_of_Pl pl c) hc hβ c.2 β1⟩

theorem exists_place_containing_chartLocalRing {a : F} (ha : a ∈ chartLocalRing L y W) (a1 : v a = 1) (h : W.valuation a < 1) : ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ (∀ a ∈ chartLocalRing L y W, a ∈ V) ∧ V.valuation a < 1 := by
  let A : Subring F :=
    { carrier := {z | ∃ c : unitBallValuationSubring₂ p, c ≠ 0 ∧ c • z ∈ chartLocalRing L y W}
      mul_mem' := fun ⟨c, c0, hc⟩ ⟨d, d0, hd⟩ => ⟨c * d, mul_ne_zero c0 d0, by rw [← smul_mul_smul_comm]; exact mul_mem hc hd⟩
      one_mem' := ⟨1, one_ne_zero, by simp⟩
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := fun ⟨c, c0, hc⟩ => ⟨c, c0, by simpa using hc⟩
      add_mem' := fun ⟨c, c0, hc⟩ ⟨d, d0, hd⟩ => ⟨c * d, mul_ne_zero c0 d0, by
        rw [smul_add, mul_smul, mul_smul, smul_comm c d]; exact add_mem (Subalgebra.smul_mem _ hc d) (Subalgebra.smul_mem _ hd c)⟩ }
  have le : ∀ z ∈ chartLocalRing L y W, z ∈ A := fun z hz => ⟨1, one_ne_zero, by simpa using hz⟩
  have a0 : a ≠ 0 := fun o => by simp [o] at a1
  obtain ⟨V, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) (Ideal.span {⟨a, le a ha⟩}) (fun o => by
    obtain ⟨⟨z, c, c0, hc⟩, e⟩ := Ideal.mem_span_singleton'.1 (o.ge (Submodule.mem_top : (1 : A) ∈ _))
    obtain rfl : z = a⁻¹ := eq_inv_of_mul_eq_one_left (congrArg Subtype.val e)
    have e' : c.1⁻¹ • c.1 • a⁻¹ = a⁻¹ := inv_smul_smul₀ (by simpa using c0) _
    exact ((valuation_lt_one_iff_eq_zero_or_inv_notMem W a).1 h).elim a0 fun o => o (H.mem_valuationSubring_of_mem_localRing (e' ▸ H.sa hc c.1⁻¹ (e'.symm ▸ by simp [a1]))))
  have h3 : V.valuation a < 1 := V.mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
  have h4 : ∀ c : Qb p, algebraMap _ F c ∈ V := fun c => h1 (by
    by_cases o : c ∈ unitBallValuationSubring₂ p
    · exact le _ ((chartLocalRing L y W).algebraMap_mem ⟨c, o⟩)
    have c0 : c ≠ 0 := fun e => o (e ▸ zero_mem _)
    refine ⟨⟨c⁻¹, ((unitBallValuationSubring₂ p).mem_or_inv_mem c).resolve_left o⟩, fun e => inv_ne_zero c0 (congrArg Subtype.val e), ?_⟩
    show c⁻¹ • algebraMap _ F c ∈ _
    rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ c0, map_one]; exact one_mem _)
  refine ⟨V, ⟨fun o => ((valuation_lt_one_iff_eq_zero_or_inv_notMem V a).1 h3).elim a0 fun n => n (o ▸ trivial), fun x hx => ?_⟩, fun z hz => h1 (le z hz), h3⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.isIntegral.map_of_comp_eq ((algebraMap _ F).codRestrict V h4) (RingHom.id F) rfl)
  exact b.2

variable {s : F} (hs : s ∈ chartLocalRing L y W) (hu : IsParameterAt L W s)
include hs hu
theorem ord {a : F} (ha : a ∈ chartLocalRing L y W) (a1 : v a = 1) : ∃ n : ℕ, W.valuation s ^ n ≤ W.valuation a := by
  obtain ⟨b, -, h2, h3⟩ := hs
  obtain ⟨l, r, hr, e⟩ := H.exists_list_prod_sub_eq_mul ha a1 h3
  have e1 : W.valuation (s * b) = W.valuation s := by rw [map_mul, h2, mul_one]
  refine ⟨l.length, le_trans ?_ (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_localRing hr)))⟩
  rw [← map_mul, ← e]
  clear e
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ']
    refine mul_le_mul' ?_ ih
    rcases (norm_coe_unitBall_le_one c).eq_or_lt with o | o
    · have := valuation_algebraMap_eq_one_of_norm_eq_one H.pt.2.2.1 o
      exact hu.2.1.le.trans (this.symm.trans (W.valuation.map_sub_eq_of_lt_right (by rw [e1, this]; exact hu.2.1)).symm).le
    · exact (e1.symm.trans (H.cs o (by rw [map_mul, H.un1 hu, abv_eq_one_of_valuation_eq_one H.pt h2, mul_one])).symm).le

omit hs in
theorem w0 : 0 < W.valuation s := by
  rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact fun o => by simpa [o] using H.un1 hu

theorem fac (P : F → Prop) (h0 : ∀ a ∈ chartLocalRing L y W, W.valuation a = 1 → P a) (h1 : ∀ a ∈ chartLocalRing L y W, ∀ c : Qb p, ‖c‖ < 1 → P a → P ((s - algebraMap _ F c) * a))
    {a : F} (ha : a ∈ chartLocalRing L y W) (a1 : v a = 1) : P a := by
  obtain ⟨n, hn⟩ := H.ord hs hu ha a1
  induction n generalizing a with
  | zero => exact h0 a ha (le_antisymm ((W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_localRing ha)) (by simpa using hn))
  | succ n ih =>
    rcases ((W.valuation_le_one_iff _).2 (H.mem_valuationSubring_of_mem_localRing ha)).eq_or_lt with o | o
    · exact h0 a ha o
    obtain ⟨V, pl, hV, av⟩ := H.exists_place_containing_chartLocalRing ha a1 o
    obtain ⟨c, hc⟩ := H.sz pl hV hs
    have c1 := (H.loc pl hV hs hc).2 hu.2.1
    obtain ⟨d, b, hb, e⟩ := H.star (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.unc hu c1) ha
    change a = algebraMap _ F d.1 + (s - algebraMap _ F c) * b at e
    have : d.1 = 0 := value_unique_of_Pl pl (a := a) (by rw [e, add_sub_cancel_left]; exact valuation_mul_lt_one_of_lt_one_of_mem hc (hV b hb)) (by simpa using av)
    rw [this, map_zero, zero_add] at e
    rw [e, map_mul, H.un1 (H.unc hu c1), one_mul] at a1
    rw [e, map_mul, H.cs c1 (H.un1 hu), pow_succ', mul_le_mul_iff_right₀ (H.w0 hu)] at hn
    exact e ▸ h1 b hb c c1 (ih hb a1 hn)

theorem unV (pl : IsPlaceTrivialOnConstants (Qb p) V) (hV : ∀ a ∈ chartLocalRing L y W, a ∈ V) {c : Qb p} (hc : V.valuation (s - algebraMap _ F c) < 1) : IsParameterAt L V (s - algebraMap _ F c) := by
  have k : ∀ a ∈ chartLocalRing L y W, v a = 1 → ∃ n : ℕ, V.valuation a = V.valuation (s - algebraMap _ F c) ^ n := fun a ha a1 =>
    H.fac hs hu (fun a => ∃ n : ℕ, V.valuation a = V.valuation (s - algebraMap _ F c) ^ n) (fun a ha e => ⟨0, by rw [pow_zero, valuation_eq_one_of_mem_chartLocalRing hV ha e]⟩) (fun a _ d _ ⟨n, hn⟩ => by
      rcases ((V.valuation_le_one_iff _).2 (sub_mem (hV s hs) (algebraMap_mem_of_Pl pl d))).eq_or_lt with o | o
      · exact ⟨n, by rw [map_mul, o, one_mul, hn]⟩
      · exact ⟨n + 1, by rw [map_mul, value_unique_of_Pl pl o hc, hn, pow_succ']⟩) ha a1
  have t0 : 0 < V.valuation (s - algebraMap _ F c) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact fun o => by simpa [o] using H.un1 (H.unc hu ((H.loc pl hV hs hc).2 hu.2.1))
  refine ⟨sub_mem hu.1 (L.algebraMap_mem c), hc, fun a ha a1 => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨d, d0, -, d1⟩ := H.nrm' ha a0
  obtain ⟨q, hq, h⟩ := H.den (L.smul_mem ha) d1.le
  obtain ⟨m, hm⟩ := k _ (mem_chartLocalRing_of_mem_dsB h) (by rw [map_mul, H.vD hq, d1, mul_one])
  obtain ⟨n, hn⟩ := k _ (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hq)) (H.vD hq)
  rw [map_mul, hn, Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_of_Pl pl (inv_ne_zero d0), one_mul] at hm
  generalize V.valuation (s - algebraMap _ F c) = t at *
  have tn := pow_pos t0 n
  rw [← mul_le_mul_iff_right₀ tn, hm, ← pow_succ]
  refine pow_le_pow_right_of_le_one' hc.le (Nat.succ_le_of_lt (not_le.1 fun o => ?_))
  exact (mul_lt_mul_of_pos_left a1 tn).not_ge (by rw [hm, mul_one]; exact pow_le_pow_right_of_le_one' hc.le o)

theorem dv : D s ≠ 0 ∧ ∀ a ∈ chartLocalRing L y W, (D s)⁻¹ * D a ∈ chartLocalRing L y W := by
  have s1 := H.un1 hu
  have e := (s0_der H.hv H.hc H.sm s hu.1 s1.le).1 ⟨hu.1, s1.le, fun b hb => not_lt.1 fun o => by
    have := W.valuation.map_sub_eq_of_lt_left (valuation_lt_valuation_of_abv_lt_one H.pt o s1)
    rw [sub_sub_cancel, map_pow] at this
    have b1 := hu.2.2 b hb (not_le.1 fun o => hu.2.1.not_ge (this ▸ one_le_pow₀ o))
    exact (pow_lt_self_of_lt_one₀ (H.w0 hu) hu.2.1 hp.out.one_lt).not_ge (this.ge.trans (pow_le_pow_left' b1 p))⟩
  have d0 : 0 < v (D s) := e ▸ v.pos H.sm.2.2.2.1
  have d1 : D s ≠ 0 := fun o => by simp [o] at d0
  refine ⟨d1, ?_⟩
  obtain ⟨G, g1, g2, g3⟩ := H.gen
  obtain ⟨q, hq, h⟩ : ∃ q, isNormOneDenominator p v y q ∧ ∀ g ∈ G, q * (D s)⁻¹ * D g ∈ chartLocalRing L y W := by
    clear g3
    induction G, g1 using Set.Finite.induction_on with
    | empty => exact ⟨1, ⟨1, monic_one, 1, one_mem _, by simp, by simp⟩, by simp⟩
    | @insert g G _ _ ih =>
      obtain ⟨q, hq, h⟩ := ih ((Set.subset_insert _ _).trans g2)
      have hg := g2 (Set.mem_insert _ _)
      have hD := H.sm.2.2.2.2 g (mem_field_of_mem_chartLocalRing hg)
      obtain ⟨r, hr, h'⟩ := H.den (mul_mem (inv_mem (H.sm.2.2.2.2 s hu.1).1) hD.1) (by
        rw [map_mul, map_inv₀, inv_mul_le_iff₀ d0, mul_one, e]; exact hD.2.trans (mul_le_of_le_one_left (v.nonneg _) (H.v1 hg)))
      refine ⟨q * r, H.isNormOneDenominator_mul hq hr, ?_⟩
      rintro x (rfl | hx)
      · convert mul_mem (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hq)) (mem_chartLocalRing_of_mem_dsB h') using 1; ring
      · convert mul_mem (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hr)) (h x hx) using 1; ring
  refine H.fac hs hu (fun q => (∀ a ∈ chartLocalRing L y W, q * (D s)⁻¹ * D a ∈ chartLocalRing L y W) → ∀ a ∈ chartLocalRing L y W, (D s)⁻¹ * D a ∈ chartLocalRing L y W) (fun u u1 u2 k a ha => ?_) (fun r hr c c1 ih k => ih fun a ha => ?_)
    (H.mem_chartLocalRing_of_mem_polynomialRing (mem_integralPolynomialRing_of_isNormOneDenominator hq)) (H.vD hq) fun a ha => ?_
  · have := mul_mem (inv_mem_chartLocalRing u1 u2) (k a ha)
    rwa [mul_assoc, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one₂ u2)] at this
  · obtain ⟨d, b, hb, e⟩ := H.star (sub_mem hs ((chartLocalRing L y W).algebraMap_mem ⟨c, c1.le⟩)) (H.unc hu c1) ha
    change a = algebraMap _ F d.1 + (s - algebraMap _ F c) * b at e
    convert add_mem (mul_mem hr hb) (k b hb) using 1
    rw [e, map_add, D.leibniz, map_sub, D.map_algebraMap, D.map_algebraMap, smul_eq_mul, smul_eq_mul]; field_simp; ring
  · obtain ⟨w, w1, w2, w3⟩ := g3 a ha
    refine mul_derivation_mem_of_mul_mem_closure (chartLocalRing L y W).toSubring _ _ ?_ ?_ ha (Algebra.mem_adjoin_iff.1 w1) (ne_zero_of_valuation_eq_one₂ w2) (inv_mem_chartLocalRing (Algebra.adjoin_le g2 w1) w2) (Algebra.mem_adjoin_iff.1 w3)
    · rintro _ (⟨c, rfl⟩ | o); exacts [Subalgebra.algebraMap_mem _ c, g2 o]
    · rintro _ (⟨c, rfl⟩ | o)
      · exact (congrArg _ (D.map_algebraMap c.1)).trans (mul_zero _) ▸ zero_mem _
      · exact h _ o
end dsW
end ProPGrothendieck.CurveTowers.G
