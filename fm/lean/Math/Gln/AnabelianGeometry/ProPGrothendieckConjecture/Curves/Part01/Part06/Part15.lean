import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial IsUltrametricDist
open ProPGrothendieck.CurveTowers.O (norm_eq_of_norm_sub_lt_norm₂ padicComplex_norm_sub_le_max₄ norm_sub_le_of_hasSum_tail lipschitz_norm_series_sub_linear_part_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [NormedField F] {k : ℕ} {A B ω : F}
theorem exists_rootOfUnity_norm_add_mul_lt_of_odd [IsAlgClosed F] (o : Odd k) (h : ‖A ^ k + B ^ k‖ < ‖B‖ ^ k) : ∃ ω : F, ω ^ k = 1 ∧ ‖A + ω * B‖ < ‖B‖ := by
  have B0 : B ≠ 0 := fun e => by
    rw [e, norm_zero, zero_pow o.pos.ne', zero_pow o.pos.ne'] at h
    exact h.not_ge (norm_nonneg _)
  have b : 0 < ‖B‖ := norm_pos_iff.2 B0
  by_contra! n
  have m := monic_X_pow_sub_C (1 : F) o.pos.ne'
  have e := congrArg norm ((IsAlgClosed.splits (X ^ k - C (1 : F))).eval_eq_prod_roots (-A / B))
  have g : ∀ s : Multiset F, (∀ a ∈ s, a ^ k = 1) → 1 ≤ ‖(s.map (-A / B - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s i =>
      intro h
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      refine one_le_mul_of_one_le_of_one_le ?_ (i fun c m => h c (Multiset.mem_cons_of_mem m))
      rw [show -A / B - a = -((A + a * B) / B) by field_simp; ring, norm_neg, norm_div, one_le_div b]
      exact n a (h a (Multiset.mem_cons_self _ _))
  have := g _ fun a i => by simpa [sub_eq_zero] using (mem_roots m.ne_zero).1 i
  rw [m.leadingCoeff, one_mul] at e
  rw [← e, show eval (-A / B) (X ^ k - C (1 : F)) = -((A ^ k + B ^ k) / B ^ k) by simp only [eval_sub, eval_pow, eval_X, eval_C, div_pow, o.neg_pow]; field_simp; ring,
    norm_neg, norm_div, norm_pow, one_le_div (pow_pos b k)] at this
  exact h.not_ge this
theorem norm_pow_add_pow_mul_eq_of_odd [IsUltrametricDist F] (o : Odd k) (u : ‖(k : F)‖ = 1) (w : ω ^ k = 1) (h : ‖A + ω * B‖ < ‖B‖) : ‖A ^ k + B ^ k‖ * ‖B‖ = ‖B‖ ^ k * ‖A + ω * B‖ := by
  have b : 0 < ‖B‖ := (norm_nonneg _).trans_lt h
  have w1 : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) o.pos.ne').1 (by rw [← norm_pow, w, norm_one])
  obtain ⟨t, rfl⟩ : ∃ t, A = -(t * (ω * B)) := ⟨-A / (ω * B), by rw [div_mul_cancel₀ _ (norm_pos_iff.1 (by rwa [norm_mul, w1, one_mul])), neg_neg]⟩
  have e : ‖-(t * (ω * B)) + ω * B‖ = ‖t - 1‖ * ‖B‖ := by rw [show -(t * (ω * B)) + ω * B = -((t - 1) * (ω * B)) by ring, norm_neg, norm_mul, norm_mul, w1, one_mul]
  rw [e, mul_lt_iff_lt_one_left b] at h
  have t1 : ‖t‖ ≤ 1 := by simpa using (norm_add_le_max (t - 1) 1).trans (max_le h.le norm_one.le)
  have s : ‖∑ i ∈ Finset.range k, t ^ i‖ = 1 := by
    rw [show ∑ i ∈ Finset.range k, t ^ i = k + ∑ i ∈ Finset.range k, (t ^ i - 1 ^ i) by simp, r1_add, u]
    exact (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => r1_pow t1 norm_one.le i).trans_lt (u ▸ h)
  rw [e, o.neg_pow, mul_pow, mul_pow, w, show -(t ^ k * (1 * B ^ k)) + B ^ k = -((t ^ k - 1) * B ^ k) by ring, ← geom_sum_mul, norm_neg, norm_mul, norm_mul, s, norm_pow]
  ring
end
variable {p : ℕ} [Fact p.Prime]
theorem norm_eval_sub_le_max_of_isOrdinaryFormApproximation (pt : OrdinaryDiscPointsLemma) (mx : RemovalOfPoles) (ky : OrdinaryKummerRootsExist) (c3 : C3) : ForAllOrdinaryCyclicData fun p _ Y T v D x ζ τ _ _ W s => ∀ (O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (j k : ℕ) u U, Continuous l → IsOrdinaryLevelParameter T x ζ τ W j u → IsOrdinaryLevelParameter T x ζ τ W (j + k) U →
    (∀ z, IsOrdinaryPointOver T v x W z → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, ‖z (a * D s / (p ^ (j + k) * D U / U))‖ = ‖z a‖) ∧ ∀ z', IsOrdinaryPointOver T v x W z' → ‖z U ^ p ^ k - z' U ^ p ^ k‖ = ‖z u - z' u‖) ∧
    (∃ M > 0, ∀ z, IsOrdinaryDiscPoint T x W z → ∀ a ∈ OrdinaryDiscRegularFunctions T x W, ‖z (th T D U a)‖ ≤ ‖z (D a / D s)‖ * M) ∧ (∀ r > 0, ∃ a, IsOrdinaryFormApproximation T v D x ζ W s l a r) ∧
    ∀ z a r a' r', IsOrdinaryDiscPoint T x W z → IsOrdinaryFormApproximation T v D x ζ W s l a r → IsOrdinaryFormApproximation T v D x ζ W s l a' r' → ‖z a - z a'‖ ≤ max r r' := by
  intro p _ Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm O l j k u U cl uu UU
  obtain ⟨dr, -, pt, pv⟩ := pt p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  obtain ⟨_, -, K, mx⟩ := mx p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz W s co
  replace ky := fun m => (ky p Y T v D x h1 h2 h3 h4 h5 ζ O gd iv hz m).1 l cl
  replace c3 := (c3 p Y T v D x h1 h2 h3 h4 h5 ζ O₀ gd iv hz τ T₀ m oy lg ld t0 t1 W s co wm).2
  obtain ⟨-, u2, u3, u4, -, u5⟩ := (c3 j uu.1).2 u uu
  obtain ⟨U1, U2, U3, -⟩ := (c3 _ UU.1).2 U UU
  have rm : ∀ {a b}, a ∈ OrdinaryDiscRegularFunctions T x W → b ∈ OrdinaryDiscRegularFunctions T x W → a * b ∈ OrdinaryDiscRegularFunctions T x W := fun u w => (pt _).2 fun V h => mul_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rs : ∀ {a b}, a ∈ OrdinaryDiscRegularFunctions T x W → b ∈ OrdinaryDiscRegularFunctions T x W → a - b ∈ OrdinaryDiscRegularFunctions T x W := fun u w => (pt _).2 fun V h => sub_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rp : ∀ {a}, a ∈ OrdinaryDiscRegularFunctions T x W → ∀ n : ℕ, a ^ n ∈ OrdinaryDiscRegularFunctions T x W := fun u n => (pt _).2 fun V h => pow_mem ((pt _).1 u V h) n
  have rc : ∀ c : Qb p, algebraMap _ _ c ∈ OrdinaryDiscRegularFunctions T x W := fun c => (pt _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)
  have r1 : (p : T.KK) ∈ OrdinaryDiscRegularFunctions T x W := by simpa using rc p
  have r2 : (p : T.KK)⁻¹ ∈ OrdinaryDiscRegularFunctions T x W := by simpa using rc (p : Qb p)⁻¹
  have zp : ∀ {u a}, IsOrdinaryDiscPoint T x W u → a ∈ OrdinaryDiscRegularFunctions T x W → ∀ n : ℕ, u (a ^ n) = u a ^ n := fun u w n => by
    induction n with
    | zero => simpa [PadicComplex.coe_eq] using u.1 1
    | succ n i => rw [pow_succ, (u.2.1 _ (rp w n) _ w).2, i, pow_succ]
  have un : ∀ {z a}, IsOrdinaryDiscPoint T x W z → a ∈ OrdinaryDiscRegularFunctions T x W → a⁻¹ ∈ OrdinaryDiscRegularFunctions T x W → v a = 1 → ‖z a‖ = 1 := fun {z a} h i i' e => by
    have := congrArg norm (h.2.1 _ i _ i').2
    rw [mul_inv_cancel₀ (v.ne_zero_iff.1 (e ▸ one_ne_zero)), ← pow_zero a, zp h i, pow_zero, norm_one, norm_mul] at this
    exact le_antisymm (e ▸ (pv z h).1 a i) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (((pv z h).1 _ i').trans_eq (by rw [map_inv₀, e, inv_one]))))
  have s0 : D s ≠ 0 := fun e => by simp [e] at wm
  have s1 : v (D s) = 1 := by
    have a := co.1.1 _ ((W.valuation_le_one_iff _).1 wm.le)
    have b := co.1.1 (m / D s)⁻¹ ((W.valuation_le_one_iff _).1 (by rw [map_inv₀, wm, inv_one]))
    rw [inv_div, map_div₀, lg.1, div_one] at b
    rw [map_div₀, lg.1, div_le_one (v.pos s0)] at a
    exact le_antisymm b a
  obtain ⟨p0, U0⟩ := mul_ne_zero_iff.1 (v.ne_zero_iff.1 (U3 ▸ one_ne_zero))
  replace p0 := ne_zero_pow UU.1 p0
  have u0 := (mul_ne_zero_iff.1 (v.ne_zero_iff.1 (u3 ▸ one_ne_zero))).2
  have V0 := UU.2.1.1
  refine ⟨fun z h => ⟨fun a i => ?_, fun z' h' => ?_⟩, ⟨v (D s / D U * U), v.pos (by simp [s0, U0, V0]), fun z h a i => ?_⟩, fun r r0 => ?_, fun z a r a' r' h i i' => ?_⟩
  · have k1 : D s / (p ^ (j + k) * D U / U) ∈ OrdinaryDiscRegularFunctions T x W := by
      convert rm (rm U2 UU.2.2.1) (rp r2 (j + k)) using 1
      rw [inv_pow]; field_simp
    rw [mul_div_assoc, (h.1.2.1 _ i _ k1).2, norm_mul, un h.1 k1 _ (by rw [map_div₀, map_div₀, s1, U3, U1]; simp), mul_one]
    convert rm (rm (rp r1 (j + k)) (dr _ UU.2.2.1)) UU.2.2.2.1 using 1
    field_simp
  · have f := rp UU.2.2.1 (p ^ k)
    obtain ⟨c, -, c1, -, c2⟩ := u5 _ f fun d i => by
      obtain ⟨e, he⟩ : p ^ j ∣ (τ d).toAdd.appr (j + k) := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff, Int.cast_natCast]
        simpa using dvd_sub (Ideal.mem_span_singleton.1 i.2) ((pow_dvd_pow _ (Nat.le_add_right j k)).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (j + k) (τ d).toAdd)))
      have := UU.2.1.2 ⟨d, trivial⟩
      rw [map_pow, this, _root_.smul_pow, ← pow_mul, show ((τ.comp (⊤ : Subgroup _).subtype) ⟨d, trivial⟩) = τ d from rfl, he, mul_right_comm, ← pow_add, pow_mul, (hz _).1.pow_eq_one, one_pow, one_smul]
    have cb : ∀ n, ‖(c n : ℂ_[p])‖ ≤ 1 := fun n => by
      rw [PadicComplex.norm_extends]; exact (c1.2 ⟨n, rfl⟩).trans_eq (by rw [map_pow, U1, one_pow])
    have e : D (U ^ p ^ k) / D u = U ^ (p ^ k - 1) * (p ^ (j + k) * D U) / (p ^ j * D u) := by
      rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, pow_add]; push_cast; field_simp
    have g := un (a := D (U ^ p ^ k) / D u) h.1 (by convert rm (dr _ f) u2 using 1; field_simp)
      (by convert rm (rm (dr _ uu.2.2.1) U2) (rm (rp r2 k) (rp UU.2.2.2.1 (p ^ k - 1))) using 1; rw [e, inv_pow, inv_pow, pow_add]; field_simp) (by rw [e, map_div₀, map_mul, U3, u3, map_pow, U1]; simp)
    have z1 := (u4 _).2 ⟨z, h, rfl⟩
    have z2 := max_lt z1 ((u4 _).2 ⟨z', h', rfl⟩)
    have c3 := norm_sub_le_of_hasSum_tail (c2 z h).2 (ε := ‖z u - 1‖) fun n => by
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (norm_natCast_le_one _ _) (norm_nonneg _) (cb _))).trans (pow_le_of_le_one (norm_nonneg _) z1.le n.succ_ne_zero)
    have c4 := norm_eq_of_norm_sub_lt_norm₂ ((norm_sub_rev _ _).trans_lt (c3.trans_lt (g ▸ z1)))
    rw [g, zero_add, Nat.cast_one, one_mul] at c4
    have := lipschitz_norm_series_sub_linear_part_le one_pos z2.le (V := 1) (fun n => by simpa using cb n) (le_max_left _ _) (le_max_right _ _) (c2 z h).1 (c2 z' h').1
    rw [zp h.1 UU.2.2.1, zp h'.1 UU.2.2.1, sub_sub_sub_cancel_right, one_mul, one_pow, div_one] at this
    obtain e | e := (norm_nonneg (z u - z' u)).eq_or_lt
    · simpa [norm_eq_zero.1 e.symm] using this
    have n : ‖c 1 * (z u - z' u)‖ = ‖z u - z' u‖ := by rw [norm_mul, c4, one_mul]
    exact (norm_eq_of_norm_sub_lt_norm₂ (this.trans_lt ((mul_lt_of_lt_one_left e z2).trans_eq n.symm))).trans n
  · have k1 := rm U2 UU.2.2.1
    rw [show th T D U a = D a / D s * (D s / D U * U) by unfold th; field_simp, (h.2.1 _ (dr a i) _ k1).2, norm_mul]
    exact mul_le_mul_of_nonneg_left ((pv z h).1 _ k1) (norm_nonneg _)
  · obtain ⟨n, e⟩ := ((tendsto_const_nhds (x := K)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p))).eventually (ge_mem_nhds r0) |>.exists
    obtain ⟨y, hy⟩ := ky n
    obtain ⟨a, i, -⟩ := mx l n y cl hy
    exact ⟨a, i.1, i.2.1, cl, i.2.2.2.mono fun _ o y w => (o y w).trans_le e⟩
  obtain ⟨n, e, e'⟩ := (i.2.2.2.and i'.2.2.2).exists
  obtain ⟨y, hy⟩ := ky n
  have := (h.2.1 _ (rs i.1 i'.1) _ i'.1).1
  rw [sub_add_cancel, ← sub_eq_iff_eq_add] at this
  rw [this]
  refine ((pv z h).1 _ (rs i.1 i'.1)).trans (.trans ?_ ((h2 _ _).trans (max_le_max (v.map_sub _ _ ▸ (e y hy).le) (e' y hy).le)))
  rw [sub_add_sub_cancel, ← sub_mul, map_mul, s1, mul_one]
end ProPGrothendieck.CurveTowers.A.P
