import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part32

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.T.L (LocalGaloisTower section12_lemma19 section12_lemma24 section12_lemma16)
open AbsoluteGrothendieck.L0 (Qb)
open T.L in
def F2b (q : ℕ) (γ : ℝ) : Prop := T.L.AW fun p _ Y T v D ζ _ => p = q → ∀ (τ : Y.Q →* Multiplicative ℤ_[p]) T₀ e ξ, CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (γ * v ξ) → τ T₀ = ofAdd 1 → CurveTowers.T.L.IsNormCompatibleFamily τ T₀ e →
  (∃ k d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ e k d) → ∃ φ : ℕ → T.KK, ∀ᶠ k in atTop, φ k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ CurveTowers.T.L.IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (e k) (φ k * ξ / p ^ k) (γ * v (φ k * ξ / p ^ k)) ∧ v (φ (k + 1) ^ p - φ k) ≤ γ * v (φ k)
def F2p : Prop := ∀ q : ℕ, ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ F2b q γ
theorem t1h_f2p (h : F2p) : F2 := fun q => let ⟨γ, _, a, b⟩ := h q; ⟨γ, a, b⟩
variable {p : ℕ} [Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s c u : F}
theorem val_prime_eq_inv₂ (h : NormalizedValueCondition p v) : v p = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Qb p) _), h.2, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p]
theorem val_prime_pos_and_lt_one (h : NormalizedValueCondition p v) : 0 < v p ∧ v p < 1 := by
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [val_prime_eq_inv₂ h]
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ this⟩
theorem eventually_val_prime_pow_mul_lt (h : NormalizedValueCondition p v) (a : F) {r : ℝ} (r0 : 0 < r) : ∀ᶠ m in atTop, v (p ^ m * a) < r := by
  simp only [map_mul, map_pow]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) (val_prime_pos_and_lt_one h).2).mul_const (v a)).eventually_lt_const (by simpa)
theorem val_sub_le_max (h : NormalizedValueCondition p v) (a b : F) : v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg, ← v.map_neg b]
  exact h.1 _ _
theorem smooth_smul_derivation (h : CurveTowers.F.IsSmoothWithCoordinate v D L s) (m : c ∈ L) (c0 : c ≠ 0) : CurveTowers.F.IsSmoothWithCoordinate v (c • D) L s :=
  ⟨h.1, h.2.1, h.2.2.1, mul_ne_zero c0 h.2.2.2.1, fun a o => ⟨mul_mem m (h.2.2.2.2 a o).1, by
    show v (c * D a) ≤ v a * v (c * D s)
    rw [map_mul, map_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.2.2.2.2 a o).2 (v.nonneg c)⟩⟩
theorem smooth_of_smul_derivation (h : CurveTowers.F.IsSmoothWithCoordinate v (c • D) L s) (m : c ∈ L) (c0 : c ≠ 0) : CurveTowers.F.IsSmoothWithCoordinate v D L s := by
  simpa only [inv_smul_smul₀ c0] using smooth_smul_derivation h (inv_mem m) (inv_ne_zero c0)
theorem transcendental_of_ne_algebraMap₂ (h : ∀ c, u ≠ algebraMap (Qb p) F c) : Transcendental (Qb p) u := fun a =>
  let ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ u (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral)); h c e.symm
theorem transcendental_of_discValueCondition (h : DiscValueCondition p v u) : Transcendental (Qb p) u := transcendental_of_ne_algebraMap₂ fun c e => by
  obtain ⟨-, r, -, -, r0, l⟩ := h
  simpa [e] using r0.trans_le (l c)
theorem abs_eqOn_adjoin_of_gs_of_gs {w : AbsoluteValue F ℝ} (h : LiesOverDiscBoundary p v u) (h' : LiesOverDiscBoundary p w u) : ∀ a ∈ (Qb p)⟮u⟯, v a = w a := fun a m => by
  have k (f : Polynomial (Qb p)) : v (f.aeval u) = w (f.aeval u) := by
    rw [(IsAlgClosed.splits f).eq_prod_roots, map_mul, map_multiset_prod, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Polynomial.aeval_C, h.1.2, h'.1.2]
    simp only [Multiset.map_map, Function.comp_def, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, h.2, h'.2]
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff _ a).1 m
  rw [map_div₀, map_div₀, k, k]
theorem exists_finset_liesOverDiscBoundary_eqOn (h4 : H4) (t : Transcendental (Qb p) u) (a : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (m : u ∈ L) (f : L.FG) :
    ∃ S : Finset (AbsoluteValue F ℝ), (∀ w ∈ S, LiesOverDiscBoundary p w u) ∧ ∀ w, LiesOverDiscBoundary p w u → ∃ w' ∈ S, ∀ a ∈ L, w a = w' a := by
  by_cases e : ∃ w, LiesOverDiscBoundary p w u
  · obtain ⟨w, g⟩ := e
    obtain ⟨S, s1, s2⟩ := (h4 p F u L t a m f).2.2 w g.1
    exact ⟨S, fun w' o => ⟨s2 _ o, fun c => ((s1 w' (s2 _ o)).2 ⟨w', o, fun _ _ => rfl⟩ _ (sub_mem (mem_adjoin_simple_self _ u) (IntermediateField.algebraMap_mem _ c))).trans (g.2 c)⟩,
      fun w' g' => (s1 w' g'.1).1 (abs_eqOn_adjoin_of_gs_of_gs g' g)⟩
  · exact ⟨∅, by simp, fun w g => absurd ⟨w, g⟩ e⟩
def comapRingAut (v : AbsoluteValue F ℝ) (σ : RingAut F) : AbsoluteValue F ℝ := v.comp (f := (σ : F →+* F)) σ.injective
theorem comapRingAut_apply (σ : RingAut F) (a : F) : comapRingAut v σ a = v (σ a) := rfl
variable {σ : RingAut F} (k : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ _ c)
include k
theorem normalizedValueCondition_comapRingAut (h : NormalizedValueCondition p v) : NormalizedValueCondition p (comapRingAut v σ) := ⟨fun a b => by simpa only [comapRingAut_apply, map_add] using h.1 (σ a) (σ b), fun c => by rw [comapRingAut_apply, k, h.2]⟩
theorem liesOverDiscBoundary_comapRingAut (h : LiesOverDiscBoundary p v (σ u)) : LiesOverDiscBoundary p (comapRingAut v σ) u := ⟨normalizedValueCondition_comapRingAut k h.1, fun c => by rw [comapRingAut_apply, map_sub, k, h.2]⟩
theorem hasNoPoleOverDisc_map_ringAut (e : σ u = u) {a : F} (h : HasNoPoleOverDisc p u a) : HasNoPoleOverDisc p u (σ a) := fun V c pl c1 l => by
  have q (x : F) : (V.comap (σ : F →+* F)).valuation x < 1 ↔ V.valuation (σ x) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, map_eq_zero]
    rfl
  refine h (V.comap (σ : F →+* F)) c ⟨fun o => pl.1 (eq_top_iff.2 fun x _ => ?_), fun x o => ?_⟩ c1 (by rwa [q, map_sub, e, k])
  · simpa using (o.ge (trivial : σ.symm x ∈ ⊤) : σ (σ.symm x) ∈ V)
  · exact pl.2 _ (o.algHom (AlgEquiv.ofRingEquiv (f := σ) k).toAlgHom)
end
section
open T.L
variable {Y : T.L.Su p} (T : LocalGaloisTower (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p)
def Lw : Prop := NormalizedValueCondition p v ∧ (∃ s, CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af ⊤) s) ∧ (∀ d a, v (T.af d a) = v a) ∧ (∀ d, d ∈ LocalGroupSubset T v) ∧ ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
variable {T v D ζ} {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {ξ ξ' c : T.KK} {r r' : ℝ}
theorem leafData_smul_derivation_iff (c0 : c ≠ 0) : CurveTowers.T.L.IsLocalLeadApproximation T v (c • D) ζ e (c * ξ) (v c * r) ↔ CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ r := by
  refine and_congr_right fun _ => eventually_congr (.of_forall fun m => forall₂_congr fun y _ => ?_)
  rw [show p ^ m * (c • D) y / y - c * ξ = c * (p ^ m * D y / y - ξ) by rw [Derivation.smul_apply, smul_eq_mul]; ring, map_mul, mul_lt_mul_iff_right₀ (v.pos c0)]
theorem leafData_mono (h : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ r) (l : r ≤ r') : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ r' := ⟨h.1, h.2.mono fun _ a y b => (a y b).trans_le l⟩
variable (h : Lw T v D ζ)
include h
theorem exists_smul_of_forallMetabelianSurjections {R} (a : CurveTowers.T.L.AW R) : ∃ c ∈ fx (Qb p) T.af ⊤, c ≠ 0 ∧ ∀ V : OpenSubgroup Y.Q, R p Y T v (c • D) ζ V.toSubgroup := by
  obtain ⟨n, ⟨s, b⟩, d, i, z⟩ := h
  have m := inv_mem (b.2.2.2.2 s b.1.1).1
  have c0 := b.2.2.2.1
  exact ⟨_, m, inv_ne_zero c0, fun V => a p Y T v _ s ζ V n.1 n.2 (smooth_smul_derivation b m (inv_ne_zero c0)) (inv_mul_cancel₀ c0) d i z⟩
theorem exists_smooth_fixedField_of_isOpen (o : IsOpen (O : Set Y.Q)) : ∃ s, CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af O) s :=
  let ⟨_, m, c0, a⟩ := exists_smul_of_forallMetabelianSurjections h allLocalLayersSmooth_holds; let ⟨s, b⟩ := (a ⟨O, o⟩).2; ⟨s, smooth_of_smul_derivation b (section12_lemma16 T _ m) c0⟩
theorem exists_kummer_root_of_isOpen (o : IsOpen (O : Set Y.Q)) (ce : Continuous e) (m : ℕ) : ∃ y, Km T ζ e m y :=
  let ⟨_, _, _, a⟩ := exists_smul_of_forallMetabelianSurjections h localKummerRootsExist_holds; (a ⟨O, o⟩ m).1 e ce
theorem leafData_logDeriv_kummer_root (o : IsOpen (O : Set Y.Q)) (ce : Continuous e) {s m y} (b : CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af O) s) (k : Km T ζ e m y) (l : v (p ^ m * D s) < r) : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e (p ^ m * D y / y) r := by
  obtain ⟨c, n, c0, a⟩ := exists_smul_of_forallMetabelianSurjections h localKummerFormExists_holds
  rw [← leafData_smul_derivation_iff c0]
  convert (a ⟨O, o⟩ e s m ce (smooth_smul_derivation b (section12_lemma16 T _ n) c0)).2 (v c * r) y k ?_ using 1
  · rw [Derivation.smul_apply, smul_eq_mul]; ring
  · rwa [Derivation.smul_apply, smul_eq_mul, mul_left_comm, map_mul, mul_lt_mul_iff_right₀ (v.pos c0)]
theorem val_sub_lt_max_of_leafData (o : IsOpen (O : Set Y.Q)) (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ r) (b : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ' r') : 0 < r ∧ v (ξ - ξ') < max r r' := by
  obtain ⟨m, a', b'⟩ := (a.2.and b.2).exists
  obtain ⟨y, k⟩ := exists_kummer_root_of_isOpen h o a.1 m
  refine ⟨(v.nonneg _).trans_lt (a' y k), ?_⟩
  rw [← sub_sub_sub_cancel_left ξ' ξ (p ^ m * D y / y), max_comm]
  exact (val_sub_le_max h.1 _ _).trans_lt (max_lt_max (b' y k) (a' y k))
theorem val_le_max_of_leafData_of_pow_dvd (o : IsOpen (O : Set Y.Q)) {s m} (b : CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af O) s) (k : ∀ d, (p : ℤ_[p]) ^ m ∣ (e d).toAdd) (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e ξ r) : v ξ ≤ max r (v (p ^ m * D s)) :=
  le_of_forall_gt fun x l => by
    have := (val_sub_lt_max_of_leafData h o a (leafData_logDeriv_kummer_root h o a.1 b (y := 1) ⟨one_ne_zero, fun d => by rw [map_one, (CurveTowers.F.g2_c1 (h.2.2.2.2 m).1 _).2 (k d), one_smul]⟩ (max_lt_iff.1 l).2)).2
    rw [D.map_one_eq_zero, mul_zero, zero_div, sub_zero] at this
    exact this.trans_le (max_le (max_lt_iff.1 l).1.le le_rfl)
theorem leafData_div_prime_pow (ce : Continuous e) (j : ℕ) (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (e ^ p ^ j) ξ r) : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ e (ξ / p ^ j) (r / v (p ^ j)) :=
  ⟨ce, ((tendsto_add_atTop_nat j).eventually a.2).mono fun m b y k => by
    have p0 : 0 < v (p ^ j) := by rw [map_pow]; exact pow_pos (val_prime_pos_and_lt_one h.1).1 j
    have := v.pos_iff.1 p0
    rw [lt_div_iff₀ p0, ← map_mul]
    refine (congrArg v ?_).trans_lt (b y (section12_lemma14 h.2.2.2.2 k j))
    rw [sub_mul, div_mul_cancel₀ _ this]
    ring⟩
theorem exists_val_derivation_div_pow_le (f : F1) {τ : Y.Q →* Multiplicative ℤ_[p]} (u : Function.Surjective τ) (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (v ξ)) :
    ∃ C : ℝ, ∀ k s, CurveTowers.F.IsSmoothWithCoordinate v D (fx _ T.af (CyclicTowerLevel₂ τ k)) s → v (p ^ k * D s / ξ) ^ p ^ k ≤ C := by
  obtain ⟨c, n, c0, b⟩ := exists_smul_of_forallMetabelianSurjections h f
  obtain ⟨C, b⟩ := b ⊤ τ (c * ξ) u (by rwa [map_mul, leafData_smul_derivation_iff c0])
  refine ⟨C, fun k s m => ?_⟩
  convert b k s (smooth_smul_derivation m (section12_lemma16 T _ n) c0) using 3
  rw [Derivation.smul_apply, smul_eq_mul, mul_left_comm, mul_div_mul_left _ _ c0]
theorem val_descPochhammer_sum_sub_action_le (f : LastStepIsDerivationSeries) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀) (ct : Continuous τ) (u : τ T₀ = ofAdd 1) : ∀ᶠ k in atTop, ∀ ε > 0, ∀ᶠ N in atTop, ∃ γ > 0, ∀ ω ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)), ∀ θ : Module.End (Qb p) T.KK,
    CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ω (γ * v ω) → (∀ a, θ a = p ^ (k + 1) * D a / ω) → ∀ a ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)),
      v (∑ n ∈ Finset.range N, ((ζ 1 - 1) ^ n / n.factorial) • (descPochhammer ℤ n).aeval θ a - T.af (T₀ ^ p ^ k) a) ≤ ε * v a := by
  obtain ⟨c, n, c0, b⟩ := exists_smul_of_forallMetabelianSurjections h f
  refine (b ⊤ τ T₀ ct u).mono fun k b ε ε0 => (b ε ε0).mono fun N ⟨γ, γ0, b⟩ => ⟨γ, γ0, fun ω m θ l o => b (c * ω) (mul_mem (section12_lemma16 T _ n) m) θ ?_ fun a => ?_⟩
  · rwa [map_mul, mul_left_comm, leafData_smul_derivation_iff c0]
  · rw [o, Derivation.smul_apply, smul_eq_mul, mul_left_comm, mul_div_mul_left _ _ c0]
theorem exists_forms_frobenius_compatible {γ : ℝ} (f : F2b p γ) {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ E} (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (γ * v ξ)) (u : τ T₀ = ofAdd 1) (n : CurveTowers.T.L.IsNormCompatibleFamily τ T₀ E)
    (o : ∃ k d, τ d = 1 ∧ ¬ (p : ℤ_[p]) ∣ E k d) : ∃ φ : ℕ → T.KK, ∀ᶠ k in atTop, φ k ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ CurveTowers.T.L.IsFormNearOnSubgroup₂ T v D ζ (CyclicTowerLevel₂ τ k) (E k) (φ k * ξ / p ^ k) (γ * v (φ k * ξ / p ^ k)) ∧ v (φ (k + 1) ^ p - φ k) ≤ γ * v (φ k) := by
  obtain ⟨c, -, c0, b⟩ := exists_smul_of_forallMetabelianSurjections h f
  obtain ⟨φ, b⟩ := b ⊤ rfl τ T₀ E (c * ξ) (by rwa [map_mul, mul_left_comm, leafData_smul_derivation_iff c0]) u n o
  refine ⟨φ, b.mono fun k ⟨b1, ⟨l, b2, b3⟩, b4⟩ => ⟨b1, ⟨l, b2, ?_⟩, b4⟩⟩
  rwa [mul_left_comm, mul_div_assoc, map_mul, mul_left_comm, leafData_smul_derivation_iff c0] at b3
theorem exists_surjective_pow_eq_of_form_ne_zero {τ : Y.Q →* Multiplicative ℤ_[p]} (a : CurveTowers.T.L.IsLocalLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) ξ (v ξ)) :
    ∃ (j : ℕ) (f : Y.Q →* Multiplicative ℤ_[p]), Continuous f ∧ Function.Surjective f ∧ f ^ p ^ j = τ := by
  classical
  have ct : Continuous τ := a.1.comp (continuous_id.subtype_mk fun _ => Subgroup.mem_top _)
  have n : ∃ j, ¬ ∀ d, (p : ℤ_[p]) ^ (j + 1) ∣ (τ d).toAdd := by
    by_contra! k
    obtain ⟨m, b⟩ := ((tendsto_add_atTop_nat 1).eventually a.2).exists
    simpa using b 1 ⟨one_ne_zero, fun d => by rw [map_one, (CurveTowers.F.g2_c1 (h.2.2.2.2 _).1 _).2 (by exact k m d), one_smul]⟩
  obtain ⟨f, cf, e⟩ := CurveTowers.F.g2_div ct (Nat.find n) fun d => by
    rcases k : Nat.find n with - | i
    · simp
    · exact not_not.1 (Nat.find_min n (k ▸ i.lt_succ_self)) d
  refine ⟨_, f, cf, fun z => ?_, e⟩
  obtain ⟨d, k⟩ := not_forall.1 (Nat.find_spec n)
  rw [← congrArg (fun g => (g d).toAdd) e, add_comm, CurveTowers.F.pow_add_dvd_toAdd_pow_prime_pow_iff, pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, not_not] at k
  obtain ⟨x, rfl⟩ : ∃ x, z = ofAdd (x * (f d).toAdd) := ⟨z.toAdd * ↑k.unit⁻¹, by rw [mul_assoc, k.val_inv_mul, mul_one]; rfl⟩
  exact PadicInt.denseRange_natCast.induction_on x ((isCompact_range cf).isClosed.preimage (continuous_ofAdd.comp (continuous_mul_const _))) fun i => ⟨d ^ i, toAdd.injective (by simp)⟩
end
section
variable (X : Fr p)
theorem transcendental_coordinate : Transcendental (Qb p) X.x := transcendental_of_ne_algebraMap₂ fun c e => by simpa [e] using X.gd.2.2.1
abbrev pullbackTower₂ {Q : Type} [Group Q] [TopologicalSpace Q] (ι : Q →* X.P) (c : Continuous ι) (i : Function.Injective ι) : LocalGaloisTower (Qb p) Q :=
  ⟨X.T.KK, X.T.af.comp ι, ⟨fun _ c => X.T.lin.1 _ c, fun z => (X.T.lin.2 z).preimage c⟩, X.T.inj.comp i, X.x, subset_adjoin _ _ fun _ _ => (tower_mem_fixedField_top_iff X.T _).1 X.gd.2.2.2.1.1.1 _, T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (transcendental_coordinate X)⟩
theorem derivation_action_comm₂ (d : X.P) (a : X.T.KK) : X.D (X.T.af d a) = X.T.af d (X.D a) :=
  T.L.section12_lemma6 (pullbackTower₂ X (.id _) continuous_id Function.injective_id) X.D (fun a m => (X.gd.2.2.2.1.2.2.2.2 a m).1) d a
theorem fg_fixedField_openSubgroup (O : OpenSubgroup X.P) : (fx (Qb p) X.T.af O).FG := by
  obtain ⟨_, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds (Qb p) X.P X.T).2.1 O O.isOpen).1
  have : Algebra.EssFiniteType (Qb p) (RatFunc (Qb p)) := fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  exact essFiniteType_iff.1 (.comp (Qb p) (RatFunc (Qb p)) _)
theorem fixedField_property_of_transcendental {R} (h : ForallFunctionFieldWithSubfield R) (O : OpenSubgroup X.P) {u} (m : u ∈ fx (Qb p) X.T.af O) (t : Transcendental (Qb p) u) : R p X.T.KK u (fx (Qb p) X.T.af O) :=
  h p _ u _ t (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T t) m (fg_fixedField_openSubgroup X O)
variable {X} {ζ : ℕ → Qb p} {O : OpenSubgroup X.P} {w : AbsoluteValue X.T.KK ℝ}
theorem exists_kummer_root_of_isPrimitiveRoot (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {e : O.toSubgroup →* Multiplicative ℤ_[p]} (ce : Continuous e) (m : ℕ) : ∃ y, F.Km X.T ζ e m y := by
  obtain ⟨U, o, k⟩ := CurveTowers.F.g2_op ce m
  exact CurveTowers.F.exists_ne_zero_resolvent_act_eq_smul X.T O ((CurveTowers.F.g2c (z m).1.1).comp e) (Subgroup.isOpen_mono (fun d b => (CurveTowers.F.g2_c1 (z m).1 _).2 ((k d).1 b)) o)
variable (O) in
theorem exists_local_inertia_pullbackTower (sm : InertiaFieldSmooth) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {y} (g : LiesOverDiscBoundary p w y) : ∃ (Y : T.L.Su p) (ι : Y.Q →* O.toSubgroup) (c : _) (i : _),
    (∀ d, d.1 ∈ X.TowerInertiaSet w ↔ d ∈ ι.range) ∧ Lw (pullbackTower₂ X (O.toSubgroup.subtype.comp ι) c i) w X.D ζ := by
  obtain ⟨I, e, cl, pr, de, -, s, -, b⟩ := sm p X w y g
  have : CompactSpace I := isCompact_iff_compactSpace.1 cl.isCompact
  have m (d : I) : d.1 ∈ X.TowerInertiaSet w := e.le d.2
  let V : OpenSubgroup I := O.comap I.subtype continuous_subtype_val
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  let T := pullbackTower₂ X I.subtype continuous_subtype_val Subtype.val_injective
  have h : Lw (Y := ⟨I, fun _ => 2, X.odd, pr, fun _ => le_rfl⟩) T w X.D ζ := ⟨g.1, ⟨s, by
    convert b using 1
    exact SetLike.ext fun a => (section12_lemma24 T a).trans (Subtype.forall.trans (tower_mem_fixedField_iff X.T I a).symm)⟩, fun d => de (m d), m, z⟩
  obtain ⟨s', b'⟩ := exists_smooth_fixedField_of_isOpen h V.isOpen
  refine ⟨⟨V.toSubgroup, fun _ => 2, X.odd, fun U => ?_, fun _ => le_rfl⟩, (I.subtype.comp V.toSubgroup.subtype).codRestrict _ fun d => d.2, (continuous_subtype_val.comp continuous_subtype_val : Continuous fun d : V.toSubgroup => d.1.1),
    fun _ _ o => Subtype.ext (Subtype.ext o), fun d => ⟨fun o => ⟨⟨⟨d, e.ge o⟩, d.2⟩, rfl⟩, ?_⟩, g.1, ⟨s', ?_⟩, fun d => de (m d.1), fun d => m d.1, z⟩
  · obtain ⟨n, k⟩ := pr ⟨U.toSubgroup.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ U.isOpen⟩
    obtain ⟨j, -, o⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ (Subgroup.index_map_subtype _).symm |>.trans k.dvd)
    exact ⟨j, o⟩
  · rintro ⟨a, rfl⟩
    exact m a.1
  · convert b' using 1
    exact SetLike.ext fun a => (section12_lemma24 _ a).trans (Subtype.forall.trans (section12_lemma19 T V.toSubgroup a).symm)
section
variable {Y : T.L.Su p} {ι : Y.Q →* X.P} {c i} {V : Subgroup Y.Q} {e : O.toSubgroup →* Multiplicative ℤ_[p]} {e' : V →* Multiplicative ℤ_[p]} {ξ r} (k : ∀ d : V, ∃ m, e ⟨ι d, m⟩ = e' d)
include k
theorem kummer_root_pullbackTower {m y} (a : F.Km X.T ζ e m y) : T.L.Km (pullbackTower₂ X ι c i) ζ e' m y := ⟨a.1, fun d => let ⟨m, b⟩ := k d; b ▸ a.2 ⟨_, m⟩⟩
theorem leafData_of_pullbackTower (ce : Continuous e) (a : CurveTowers.T.L.IsLocalLeadApproximation (pullbackTower₂ X ι c i) w X.D ζ e' ξ r) : F.IsLeadApproximation X.T w X.D ζ e ξ r := ⟨ce, a.2.mono fun _ b y o => b y (kummer_root_pullbackTower k o)⟩
theorem leafData_pullbackTower (h : Lw (pullbackTower₂ X ι c i) w X.D ζ) (o : IsOpen (V : Set Y.Q)) (a : F.IsLeadApproximation X.T w X.D ζ e ξ r) : CurveTowers.T.L.IsLocalLeadApproximation (pullbackTower₂ X ι c i) w X.D ζ e' ξ r := by
  have ce : Continuous e' := (a.1.comp ((c.comp continuous_subtype_val).subtype_mk fun d => (k d).1)).congr fun d => (k d).2
  obtain ⟨s, b⟩ := exists_smooth_fixedField_of_isOpen h o
  obtain ⟨n, l⟩ := a.2.exists
  obtain ⟨y, q⟩ := exists_kummer_root_of_isPrimitiveRoot h.2.2.2.2 a.1 n
  obtain ⟨m, l1, l2⟩ := (a.2.and (eventually_val_prime_pow_mul_lt h.1 (X.D s) ((w.nonneg _).trans_lt (l y q)))).exists
  obtain ⟨y, q⟩ := exists_kummer_root_of_isPrimitiveRoot h.2.2.2.2 a.1 m
  refine ⟨ce, (leafData_logDeriv_kummer_root h o ce b (kummer_root_pullbackTower k q) l2).2.mono fun n u x j => ?_⟩
  rw [← sub_add_sub_cancel _ (p ^ m * X.D y / y)]
  exact (h.1.1 _ _).trans_lt (max_lt (u x j) (l1 y q))
end
variable {τ : O.toSubgroup →* Multiplicative ℤ_[p]}
theorem mem_level_iff_pow_dvd₂ {G : Type} [Group G] (τ : G →* Multiplicative ℤ_[p]) (k : ℕ) (d : G) : d ∈ CurveTowers.X.E.LevelSubgroupAt τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem isOpen_level₃ {G : Type} [Group G] [TopologicalSpace G] {τ : G →* Multiplicative ℤ_[p]} (c : Continuous τ) (k : ℕ) : IsOpen (CurveTowers.X.E.LevelSubgroupAt τ k : Set G) :=
  let ⟨U, o, b⟩ := CurveTowers.F.g2_op c k; (show U = _ from Subgroup.ext fun d => (b d).trans (mem_level_iff_pow_dvd₂ τ k d).symm) ▸ o
theorem exists_continuous_hom_toAdd_eq_on_level (c : Continuous τ) (k : ℕ) : ∃ U ≤ O, (∀ d : O.toSubgroup, d.1 ∈ U ↔ d ∈ CurveTowers.X.E.LevelSubgroupAt τ k) ∧ (U.toSubgroup.subgroupOf O).Normal ∧ ∀ E : O.toSubgroup → ℤ_[p], ContinuousOn E (CurveTowers.X.E.LevelSubgroupAt τ k) →
    (∀ a ∈ CurveTowers.X.E.LevelSubgroupAt τ k, ∀ b ∈ CurveTowers.X.E.LevelSubgroupAt τ k, E (a * b) = E a + E b) → ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ (d : O.toSubgroup) m, (e ⟨d, m⟩).toAdd = E d := by
  let U : OpenSubgroup X.P := ⟨(CurveTowers.X.E.LevelSubgroupAt τ k).map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ (isOpen_level₃ c k)⟩
  have le : U.toSubgroup ≤ O := Subgroup.map_subtype_le _
  have m (d : O.toSubgroup) : d.1 ∈ U ↔ d ∈ CurveTowers.X.E.LevelSubgroupAt τ k := Subgroup.mem_map_iff_mem Subtype.val_injective
  refine ⟨U, le, m, ?_, fun E cE a => ⟨.mk' (fun d => ofAdd (E ⟨d, le d.2⟩)) fun x y => congrArg ofAdd (a ⟨x, le x.2⟩ ((m _).1 x.2) ⟨y, le y.2⟩ ((m _).1 y.2)),
    continuous_ofAdd.comp (cE.comp_continuous (continuous_subtype_val.subtype_mk _) fun d => (m _).1 d.2), fun _ _ => rfl⟩⟩
  rw [show U.toSubgroup.subgroupOf O = CurveTowers.X.E.LevelSubgroupAt τ k from Subgroup.ext m]
  exact Subgroup.normal_comap _
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
