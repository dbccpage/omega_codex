import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial IsUltrametricDist
open ProPGrothendieck.CurveTowers.C (c6_add c6_tr c6_le exists_unique_zero_of_limit)
open ProPGrothendieck.CurveTowers.O (padicComplex_norm_sub_le_max₄ norm_eq_of_norm_sub_lt_norm₂ norm_sub_le_of_hasSum_tail lipschitz_norm_series_sub_linear_part_le)
open AbsoluteGrothendieck.L0 (Qb)
theorem localGaloisTower_mem_fixedField_iff {k Q : Type} [Field k] [Group Q] [TopologicalSpace Q] (T : LocalGaloisTower k Q) (V : Subgroup Q) (z : T.KK) : z ∈ fx k T.af V ↔ ∀ d ∈ V, T.af d z = z := by
  let L : IntermediateField k T.KK :=
    { carrier := {z | ∀ d ∈ V, T.af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d _ => T.lin.1 d c
      inv_mem' := fun a ha d hd => by rw [map_inv₀, ha d hd] }
  have e : fx k T.af V = L := adjoin_self k L
  rw [e]
  rfl
theorem norm_localDiscPoint_formApproximation_sub_le (pt : LocalDiscPointsLemma) (mx : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) (c3 : C3) : ForAllLocalCyclicData fun p _ Y T v D ζ ϱ τ _ _ W s => ∀ (O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]) (j k : ℕ) u U, Continuous l → IsLocalLevelParameter T ζ ϱ τ W j u → IsLocalLevelParameter T ζ ϱ τ W (j + k) U →
    (p : ℝ)⁻¹ ≤ ‖ϱ j‖ ^ p ^ j ∧ (∀ z z' t, IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → 0 ≤ t → (p : ℝ)⁻¹ ≤ ‖ϱ j‖ * t ^ p ^ k → (‖z U - z' U‖ ≤ t ↔ ‖z u - z' u‖ ≤ t ^ p ^ k)) ∧
    (∃ M > 0, ∀ z, IsLocalDiscPoint T W z → ∀ a ∈ LocalDiscRegularFunctions T W, ‖z (th T D U a)‖ ≤ ‖z (D a / D s)‖ * M) ∧ (∀ r > 0, ∃ a, IsLocalFormApproximation T v D ζ W s l a r) ∧
    ∀ z a r a' r', IsLocalDiscPoint T W z → IsLocalFormApproximation T v D ζ W s l a r → IsLocalFormApproximation T v D ζ W s l a' r' → ‖z a - z a'‖ ≤ max r r' := by
  intro p _ Y T v D x ζ O₀ h2 h1 h3 h4 h5 iv hz ϱ τ T₀ m o1 o2 o3 mf lg ld t1 W s co wm O l j k u U cl uu UU
  obtain ⟨dr, -, pt, pv⟩ := pt p Y T v D x ζ O h2 h1 h3 h4 h5 iv hz W s co
  obtain ⟨_, -, K, mx⟩ := mx p Y T v D x ζ O h2 h1 h3 h4 h5 iv hz W s co
  replace ky := fun m => (ky p Y T v D x ζ O h2 h1 h3 h4 h5 iv hz m).1 l cl
  replace c3 := (c3 p Y T v D x ζ O₀ h2 h1 h3 h4 h5 iv hz ϱ τ T₀ m o1 o2 o3 mf lg ld t1 W s co wm).2
  obtain ⟨-, u2, u3, u4, -, u5⟩ := (c3 j uu.1).2 u uu
  obtain ⟨U1, U2, U3, U4, -⟩ := (c3 _ UU.1).2 U UU
  have rm : ∀ {a b}, a ∈ LocalDiscRegularFunctions T W → b ∈ LocalDiscRegularFunctions T W → a * b ∈ LocalDiscRegularFunctions T W := fun u w => (pt _).2 fun V h => mul_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rs : ∀ {a b}, a ∈ LocalDiscRegularFunctions T W → b ∈ LocalDiscRegularFunctions T W → a - b ∈ LocalDiscRegularFunctions T W := fun u w => (pt _).2 fun V h => sub_mem ((pt _).1 u V h) ((pt _).1 w V h)
  have rp : ∀ {a}, a ∈ LocalDiscRegularFunctions T W → ∀ n : ℕ, a ^ n ∈ LocalDiscRegularFunctions T W := fun u n => (pt _).2 fun V h => pow_mem ((pt _).1 u V h) n
  have rc : ∀ c : Qb p, algebraMap _ _ c ∈ LocalDiscRegularFunctions T W := fun c => (pt _).2 fun V h => h.1.2 _ (isAlgebraic_algebraMap c)
  have r1 : (p : T.KK) ∈ LocalDiscRegularFunctions T W := by simpa using rc p
  have r2 : (p : T.KK)⁻¹ ∈ LocalDiscRegularFunctions T W := by simpa using rc (p : Qb p)⁻¹
  have zp : ∀ {u a}, IsLocalDiscPoint T W u → a ∈ LocalDiscRegularFunctions T W → ∀ n : ℕ, u (a ^ n) = u a ^ n := fun u w n => by
    induction n with
    | zero => simpa [PadicComplex.coe_eq] using u.1 1
    | succ n i => rw [pow_succ, (u.2.1 _ (rp w n) _ w).2, i, pow_succ]
  have un : ∀ {z a}, IsLocalDiscPoint T W z → a ∈ LocalDiscRegularFunctions T W → a⁻¹ ∈ LocalDiscRegularFunctions T W → v a = 1 → ‖z a‖ = 1 := fun {z a} h i i' e => by
    have := congrArg norm (h.2.1 _ i _ i').2
    rw [mul_inv_cancel₀ (v.ne_zero_iff.1 (e ▸ one_ne_zero)), ← pow_zero a, zp h i, pow_zero, norm_one, norm_mul] at this
    exact le_antisymm (e ▸ (pv z h).1 a i) (this.trans_le (mul_le_of_le_one_right (norm_nonneg _) (((pv z h).1 _ i').trans_eq (by rw [map_inv₀, e, inv_one]))))
  have s0 : D s ≠ 0 := fun e => by simp [e] at wm
  have s1 : v (D s) = 1 := by
    have a := co.1.1.1 _ ((W.W.valuation_le_one_iff _).1 wm.le)
    have b := co.1.1.1 (m / D s)⁻¹ ((W.W.valuation_le_one_iff _).1 (by rw [map_inv₀, wm, inv_one]))
    rw [inv_div, map_div₀, lg, div_one] at b
    rw [map_div₀, lg, div_le_one (v.pos s0)] at a
    exact le_antisymm b a
  have hp : p.Prime := Fact.out
  have pw : ∀ a i, ϱ (a + i) ^ p ^ i = ϱ a := fun a i => by
    induction i with
    | zero => simp
    | succ i h => rw [pow_succ', pow_mul, ← add_assoc, (o3 _).1, h]
  have q0 : (p : ℝ)⁻¹ ≤ ‖ϱ 0‖ := o2.trans (pow_le_of_le_one (norm_nonneg _) o1 (pow_ne_zero _ hp.ne_zero))
  have q1 : 0 < ‖ϱ 0‖ := (inv_pos.2 (Nat.cast_pos.2 hp.pos)).trans_le q0
  have q2 : ∀ i, ‖ϱ i‖ ^ p ^ i = ‖ϱ 0‖ := fun i => by rw [← norm_pow, ← pw 0 i, zero_add]
  have q3 : ∀ i, ϱ i ≠ 0 := fun i => norm_ne_zero_iff.1 (ne_zero_pow (pow_ne_zero i hp.ne_zero) (q2 i ▸ q1.ne'))
  have q4 : ∀ i, ‖ϱ i‖ ≤ 1 := fun i => (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero i hp.ne_zero)).1 (q2 i ▸ o1)
  have q5 : (p : ℝ)⁻¹ ≤ ‖ϱ j‖ := q0.trans (q2 j ▸ pow_le_of_le_one (norm_nonneg _) (q4 j) (pow_ne_zero _ hp.ne_zero))
  obtain ⟨p0, U0⟩ := mul_ne_zero_iff.1 (v.ne_zero_iff.1 (left_ne_zero_of_mul (U3 ▸ q1.ne')))
  replace p0 := ne_zero_pow UU.1 p0
  have u0 := (mul_ne_zero_iff.1 (v.ne_zero_iff.1 (left_ne_zero_of_mul (u3 ▸ q1.ne')))).2
  have V0 : U ≠ 0 := v.ne_zero_iff.1 (U1 ▸ one_ne_zero)
  have r0 : (1 : T.KK) ∈ LocalDiscRegularFunctions T W := by simpa using rc 1
  have zs : ∀ {z a b}, IsLocalDiscPoint T W z → a ∈ LocalDiscRegularFunctions T W → b ∈ LocalDiscRegularFunctions T W → z (a - b) = z a - z b := fun h i i' => eq_sub_of_add_eq ((h.2.1 _ (rs i i') _ i').1.symm.trans (by rw [sub_add_cancel]))
  have z0 : ∀ {z}, IsLocalDiscPoint T W z → z 1 = 1 := fun h => by simpa [PadicComplex.coe_eq] using h.1 1
  refine ⟨(q2 j).symm ▸ q0, fun z z' t h h' t0 t1 => ?_, ⟨v (D s / D U * U), v.pos (by simp [s0, U0, V0]), fun z h a i => ?_⟩, fun r r0 => ?_, fun z a r a' r' h i i' => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, y = 1 + ϱ (j + k) • (U - 1) := ⟨_, rfl⟩
    have km := hy ▸ UU.2.1.2
    rw [Algebra.smul_def] at hy
    obtain ⟨F, hF⟩ : ∃ F, F = algebraMap _ _ (ϱ j)⁻¹ * (y ^ p ^ k - 1) := ⟨_, rfl⟩
    have n1 := rm (rc (ϱ (j + k))) (rs UU.2.2.1 r0)
    have ry : y ∈ LocalDiscRegularFunctions T W := hy ▸ (pt _).2 fun V h => add_mem (one_mem V) ((pt _).1 n1 V h)
    have f : F ∈ LocalDiscRegularFunctions T W := hF ▸ rm (rc _) (rs (rp ry _) r0)
    have zy : ∀ {z}, IsPointOverUnramifiedTower T v W z → z y = 1 + ϱ (j + k) * (z U - 1) ∧ ‖z y‖ = 1 ∧ z y ^ p ^ k - 1 = ϱ j * z F := fun {z} h => by
      have e : z y = 1 + ϱ (j + k) * (z U - 1) := by rw [hy, (h.1.2.1 _ r0 _ n1).1, (h.1.2.1 _ (rc _) _ (rs UU.2.2.1 r0)).2, h.1.1, zs h.1 UU.2.2.1 r0, z0 h.1]
      refine ⟨e, ?_, ?_⟩
      · rw [e, r1_add, norm_one]
        rw [norm_mul, PadicComplex.norm_extends, norm_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (q4 _)).trans_lt ((U4 _).2 ⟨z, h, rfl⟩)
      · rw [← h.1.1, ← (h.1.2.1 _ (rc _) _ f).2, hF, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (q3 j), map_one, one_mul, zs h.1 (rp ry _) r0, zp h.1 ry, z0 h.1]
    have vF : v F ≤ 1 := by
      let A : Subring T.KK := ⟨⟨⟨⟨{a | v a ≤ 1}, fun a b => (v.map_mul _ _).trans_le (mul_le_one₀ a (v.nonneg _) b)⟩, v.map_one.le⟩, fun a b => (h2 _ _).trans (max_le a b), by simp⟩, fun a => (v.map_neg _).trans_le a⟩
      have a1 : U - 1 ∈ A := sub_mem U1.le (one_mem A)
      obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp (1 : A) (⟨_, (h1 _).trans_le (q4 (j + k))⟩ * ⟨_, a1⟩) k
      have e' : y ^ p ^ k = 1 ^ p ^ k + (algebraMap _ _ (ϱ (j + k)) * (U - 1)) ^ p ^ k + p * 1 * (algebraMap _ _ (ϱ (j + k)) * (U - 1)) * r := hy ▸ congrArg Subtype.val e
      have a2 : algebraMap _ T.KK ((ϱ j)⁻¹ * p) ∈ A := (h1 _).trans_le (by
        rw [norm_mul, norm_inv, ← PadicComplex.norm_extends p (p : Qb p), PadicComplex.coe_natCast, padicComplex_norm_prime₄, inv_mul_le_one₀ (norm_pos_iff.2 (q3 j))]; exact q5)
      have := add_mem (pow_mem a1 (p ^ k)) (mul_mem a2 (mul_mem (mul_mem (show _ ∈ A from (h1 _).trans_le (q4 (j + k))) a1) r.2))
      refine le_of_eq_of_le (congrArg v ?_) this
      have : algebraMap _ T.KK (ϱ j) ≠ 0 := (_root_.map_ne_zero _).2 (q3 j)
      rw [hF, e', mul_pow, ← map_pow, pw, map_mul, map_inv₀, map_natCast]
      field_simp
      ring
    obtain ⟨c, -, c1, -, c2⟩ := u5 _ f fun d i => by
      obtain ⟨e, he⟩ : p ^ j ∣ (τ d).toAdd.appr (j + k) := by
        rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff, Int.cast_natCast]
        simpa using dvd_sub (Ideal.mem_span_singleton.1 i.2) ((pow_dvd_pow _ (Nat.le_add_right j k)).trans (Ideal.mem_span_singleton.1 (PadicInt.appr_spec (j + k) (τ d).toAdd)))
      have := km ⟨d, trivial⟩
      rw [hF, map_mul, map_sub, map_one, T.lin.1, map_pow, this, _root_.smul_pow, ← pow_mul, show ((τ.comp (⊤ : Subgroup _).subtype) ⟨d, trivial⟩) = τ d from rfl, he, mul_right_comm, ← pow_add, pow_mul, (hz _).1.pow_eq_one, one_pow, one_smul]
    have cb : ∀ n, ‖(c n : ℂ_[p])‖ ≤ 1 := fun n => by
      rw [PadicComplex.norm_extends]; exact (c1.2 ⟨n, rfl⟩).trans vF
    have b1 : ∀ i, algebraMap _ T.KK (ϱ i) ≠ 0 := fun i => (_root_.map_ne_zero _).2 (q3 i)
    obtain ⟨G, hG⟩ : ∃ G, G = p ^ (j + k) * D U * algebraMap _ _ (ϱ (j + k)) / (p ^ j * D u * algebraMap _ _ (ϱ j)) := ⟨_, rfl⟩
    have e : D F / D u = y ^ (p ^ k - 1) * G := by
      have := b1 j
      rw [hF, ← Algebra.smul_def, D.map_smul, map_sub, D.map_one_eq_zero, D.leibniz_pow, show D y = ϱ (j + k) • D U by rw [hy, ← Algebra.smul_def]; simp, hG, nsmul_eq_mul, smul_eq_mul, pow_add,
        Algebra.smul_def, Algebra.smul_def, map_inv₀]
      push_cast; field_simp; ring
    have rG : G ∈ LocalDiscRegularFunctions T W := by
      have := b1 j
      convert rm (rm (rm (dr _ UU.2.2.1) u2) (rp r1 k)) (rc (ϱ (j + k) / ϱ j)) using 1
      rw [hG, map_div₀, pow_add]; field_simp
    have g : ‖z (D F / D u)‖ = 1 := by
      rw [e, (h.1.2.1 _ (rp ry _) _ rG).2, zp h.1 ry, norm_mul, norm_pow, (zy h).2.1, one_pow, one_mul]
      refine un h.1 rG ?_ (by rw [hG, map_div₀, map_mul, map_mul v _ (algebraMap _ _ _), h1, h1, U3, u3, div_self q1.ne'])
      have := b1 (j + k)
      convert rm (rm (rm (dr _ uu.2.2.1) U2) (rp r2 k)) (rc (ϱ j / ϱ (j + k))) using 1
      rw [hG, map_div₀, pow_add, inv_pow]; field_simp
    have z1 := (u4 _).2 ⟨z, h, rfl⟩
    have z2 := max_lt z1 ((u4 _).2 ⟨z', h', rfl⟩)
    have c3 := norm_sub_le_of_hasSum_tail (c2 z h).2 (ε := ‖z u - 1‖) fun n => by
      rw [norm_mul, norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ (norm_natCast_le_one _ _) (norm_nonneg _) (cb _))).trans (pow_le_of_le_one (norm_nonneg _) z1.le n.succ_ne_zero)
    have c4 := norm_eq_of_norm_sub_lt_norm₂ ((norm_sub_rev _ _).trans_lt (c3.trans_lt (g ▸ z1)))
    rw [g, zero_add, Nat.cast_one, one_mul] at c4
    have := lipschitz_norm_series_sub_linear_part_le one_pos z2.le (V := 1) (fun n => by simpa using cb n) (le_max_left _ _) (le_max_right _ _) (c2 z h).1 (c2 z' h').1
    rw [sub_sub_sub_cancel_right, one_mul, one_pow, div_one] at this
    have k1 : ‖z F - z' F‖ = ‖z u - z' u‖ := by
      obtain e | e := (norm_nonneg (z u - z' u)).eq_or_lt
      · simpa [norm_eq_zero.1 e.symm] using this
      have n : ‖c 1 * (z u - z' u)‖ = ‖z u - z' u‖ := by rw [norm_mul, c4, one_mul]
      exact (norm_eq_of_norm_sub_lt_norm₂ (this.trans_lt ((mul_lt_of_lt_one_left e z2).trans_eq n.symm))).trans n
    have k2 := c6_le (k := k) (e := (ϱ j : ℂ_[p]) * (z F - z' F)) (t := ‖ϱ (j + k)‖ * t) (zy h).2.1.le (zy h').2.1.le (by positivity) (by rwa [mul_pow, ← norm_pow, pw]) (by
      rw [mul_sub, ← (zy h).2.2, ← (zy h').2.2, sub_sub_sub_cancel_right, sub_self, norm_zero]; positivity)
    rwa [(zy h).1, (zy h').1, add_sub_add_left_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, norm_mul, PadicComplex.norm_extends, PadicComplex.norm_extends, mul_pow, ← norm_pow, pw, k1,
      mul_le_mul_iff_right₀ (norm_pos_iff.2 (q3 _)), mul_le_mul_iff_right₀ (norm_pos_iff.2 (q3 _))] at k2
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
theorem d6_of : AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → C2 → C3 → D6 := by
  intro _ _ pt _ mx ky _ _ c3 p _ Y T v D x ζ O₀ h2 h1 h3 h4 h5 iv hz ϱ τ T₀ m o1 o2 o3 mf lg ld t1 W s co wm N P O l j b c n m' d E u U r K ϖ β c₀ Ψ R a cl le jb c0 uu UU sv ba mo hn hj es ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le jb
  obtain ⟨g0, g1, ⟨M, M0, g2⟩, g3, g4⟩ := norm_localDiscPoint_formApproximation_sub_le pt mx ky c3 p Y T v D x ζ O₀ h2 h1 h3 h4 h5 iv hz ϱ τ T₀ m o1 o2 o3 mf lg ld t1 W s co wm O l j k u U cl uu UU
  obtain ⟨c1, c3⟩ := c3 p Y T v D x ζ O₀ h2 h1 h3 h4 h5 iv hz ϱ τ T₀ m o1 o2 o3 mf lg ld t1 W s co wm
  obtain ⟨-, -, -, u4, -⟩ := (c3 j uu.1).2 u uu
  obtain ⟨-, -, -, U4, U5, -⟩ := (c3 _ UU.1).2 U UU
  obtain ⟨-, q1, q2⟩ := ProPGrothendieck.CurveTowers.R.r1_holds p K E ϖ ⊤ _ m' d β X Ψ R ba ⟨inferInstance, fun _ => ⟨0, by simp⟩⟩ mo
  obtain ⟨cn, cf, s0, s1, -, y1, -, hβ, nE, nd, -, -, hR⟩ := mo
  obtain ⟨r₀, r0, es⟩ := es
  have hp : p.Prime := Fact.out
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
  have p0 : (0 : ℝ) < p := zero_lt_one.trans p1
  have e0 : (0 : ℝ) < E := Nat.cast_pos.2 (Nat.pos_of_ne_zero ba.2.1)
  have m1 : (m' / E : ℝ) < 1 := (div_lt_one e0).2 (Nat.cast_lt.2 (by omega))
  have m0 : (0 : ℝ) ≤ m' / E := by positivity
  have b1 : (1 : ℝ) < p ^ (j + k) := one_lt_pow₀ p1 UU.1
  have b2 : (1 : ℝ) < p ^ c := one_lt_pow₀ p1 cn
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (pow_pos hp.pos (j + k))
  have π1 : ‖π‖ = (p : ℝ) ^ (-(1 / p ^ (j + k)) : ℝ) := (pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero (j + k) hp.ne_zero)).1 (by
    rw [← norm_pow, hπ, padicComplex_norm_prime₄, ← Real.rpow_mul_natCast p0.le, ← Real.rpow_neg_one]; congr 1; push_cast; field_simp)
  have π2 : ∀ (i : ℕ) (e : ℝ), e = i → (p : ℝ) ^ (-(e / p ^ (j + k))) = ‖π‖ ^ i := fun i e h => by rw [π1, h, ← Real.rpow_mul_natCast p0.le]; congr 1; ring
  have π3 : 0 < ‖π‖ := by rw [π1]; positivity
  have π4 : ‖π‖ < 1 := π1 ▸ Real.rpow_lt_one_of_one_lt_of_neg p1 (neg_lt_zero.2 (by positivity))
  have mo : ∀ {i i' : ℕ}, i ≤ i' → ‖π‖ ^ i' ≤ ‖π‖ ^ i := pow_le_pow_of_le_one π3.le π4.le
  have π5 : ∀ t, ‖π‖ ^ (n + 2) ≤ t → (p : ℝ)⁻¹ ≤ t ^ p ^ k := fun t h => by
    refine .trans ?_ (pow_le_pow_left₀ (by positivity) h _)
    rw [← padicComplex_norm_prime₄, ← hπ, norm_pow, ← pow_mul, pow_add]
    exact mo (Nat.mul_le_mul_right _ (by nlinarith [pow_pos hp.pos 2]))
  have π6 : ∀ t, ‖π‖ ^ (n + 2) ≤ t → (p : ℝ)⁻¹ ≤ ‖ϱ j‖ * t ^ p ^ k := fun t h => by
    have : ‖π‖ ^ p ^ k ≤ ‖ϱ j‖ := by
      rwa [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (pow_ne_zero j hp.ne_zero), ← pow_mul, ← pow_add, add_comm, ← norm_pow, hπ, padicComplex_norm_prime₄]
    refine .trans ?_ (mul_le_mul this (pow_le_pow_left₀ (by positivity) h _) (by positivity) (norm_nonneg _))
    rw [← padicComplex_norm_prime₄, ← hπ, norm_pow, ← mul_pow, ← pow_succ', ← pow_mul, pow_add]
    exact mo (Nat.mul_le_mul_right _ (by nlinarith [pow_pos hp.pos 2]))
  unfold HasValuationEq at hβ
  rw [Nat.add_sub_cancel_left] at es ha
  generalize (m' / E : ℝ) = μ at *
  rw [mul_div_right_comm, ← lt_div_iff₀ (by positivity)] at hn
  have w1 : ‖π‖ ^ n < (p : ℝ) ^ (-(μ / (p ^ c - 1))) := π2 n n rfl ▸ (Real.rpow_lt_rpow_left_iff p1).2 (neg_lt_neg hn)
  have w2 : ‖π‖ ^ n ≤ (p : ℝ) ^ (-(μ / p ^ c)) := w1.le.trans ((Real.rpow_le_rpow_left_iff p1).2 (neg_le_neg (div_le_div_of_nonneg_left m0 (by linarith) (by linarith))))
  have w3 : (‖π‖ ^ n) ^ (p ^ c - 1) < ‖β‖ := (pow_lt_pow_left₀ w1 (by positivity) (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow cn hp.one_lt))).trans_eq (by
    rw [hβ, ← Real.rpow_mul_natCast p0.le, Nat.cast_pred (pow_pos hp.pos _), Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by linarith)])
  have w4 : ‖(p : Qb p)‖ < ‖β‖ := by rw [hβ, ← PadicComplex.norm_extends, PadicComplex.coe_natCast, padicComplex_norm_prime₄, ← Real.rpow_neg_one, Real.rpow_lt_rpow_left_iff p1]; linarith
  have B0 : 0 < ‖β‖ := by rw [hβ]; positivity
  replace q2 := fun ρ h => q2 ρ ((n + 3) / p ^ (j + k)) h (hn.trans_le (by gcongr; linarith))
  simp only [ValuationAtLeast₂, HasValuationEq, neg_add, Real.rpow_add p0, π2 (n + 3) (n + 3) (by simp), ← hβ] at es q1 q2
  have C0 := norm_pos_iff.2 c0
  have B1 := mul_pos C0 B0
  replace es : ∀ a z ρ, IsLocalFormApproximation T v D ζ W s l a r₀ → IsPointOverUnramifiedTower T v W z → IsLocalCoordinateRoot T k u z ρ → (‖ρ‖ ≤ (p : ℝ) ^ (-(μ / p ^ c)) → ∃ g : ℂ_[p], ‖g‖ = ‖c₀‖ * ‖(X ^ p ^ c + C β * Ψ).eval ρ‖ ∧ ‖z a - g‖ ≤ ‖c₀‖ * ‖β‖ * ‖π‖ ^ (n + 3)) ∧
      (¬ ‖ρ‖ ≤ (p : ℝ) ^ (-(μ / p ^ c)) → ‖c₀‖ * ‖β‖ < ‖z a‖) := fun a z ρ i h o => by
    refine (es a z ρ i h o).imp (fun e f => ?_) fun e f => ?_
    · obtain ⟨ε, e1, e2⟩ := e f
      have : (c₀ : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (by rwa [PadicComplex.norm_extends])
      refine ⟨(c₀ : ℂ_[p]) * (ε * (((X ^ p ^ c + C β * Ψ).eval ρ : Qb p) : ℂ_[p])), by rw [norm_mul, norm_mul, e1, one_mul, PadicComplex.norm_extends, PadicComplex.norm_extends], ?_⟩
      rw [← mul_div_cancel₀ (z a) this, ← mul_sub, norm_mul, PadicComplex.norm_extends, mul_assoc]
      exact mul_le_mul_of_nonneg_left e2 C0.le
    · have := e f
      rwa [norm_div, PadicComplex.norm_extends, lt_div_iff₀' C0] at this
  have aN : ∀ z w, a z w ↔ IsPointOverUnramifiedTower T v W z ∧ ∀ ρ, IsLocalCoordinateRoot T k u z ρ → ‖ρ - w‖ ≤ ‖π‖ ^ (n + 1) := fun z w => by rw [ha, ← π2 (n + 1) (n + 1) (by simp)]; rfl
  unfold HasLocalSheetsOfRadius at sv
  rw [π2 n n rfl] at sv
  clear ha π1 π2 hβ
  have ex : ∀ z, ∃ ρ, IsLocalCoordinateRoot T k u z ρ := fun z => by
    obtain ⟨c, e⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (z u - 1) (inv_pos.2 p0)
    obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos k)
    rw [dist_eq_norm'] at e
    exact ⟨ρ, .trans_eq' e.le (congrArg (‖· - _‖) (map_pow (algebraMap (Qb p) ℂ_[p]) _ _))⟩
  have ρ1 : ∀ z ρ, IsPointOverUnramifiedTower T v W z → IsLocalCoordinateRoot T k u z ρ → ‖ρ‖ < 1 := fun z ρ h i => by
    have := (c6_add (i.trans (le_max_left _ _)) (le_max_right _ _)).trans_lt (max_lt (inv_lt_one_of_one_lt₀ p1) ((u4 _).2 ⟨z, h, rfl⟩))
    rwa [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero), PadicComplex.norm_extends] at this
  have U1 : ∀ z, IsPointOverUnramifiedTower T v W z → ‖z U‖ = 1 := fun z h => norm_one (α := ℂ_[p]) ▸ norm_eq_of_norm_sub_lt_norm₂ (by simpa using (U4 _).2 ⟨z, h, rfl⟩)
  have LE : ∀ {z z' ρ ρ' t}, IsPointOverUnramifiedTower T v W z → IsPointOverUnramifiedTower T v W z' → IsLocalCoordinateRoot T k u z ρ → IsLocalCoordinateRoot T k u z' ρ' → ‖π‖ ^ (n + 2) ≤ t → (‖ρ - ρ'‖ ≤ t ↔ ‖z U - z' U‖ ≤ t) := fun {z z' ρ ρ' t} h h' i i' e => by
    have t0 := (pow_pos π3 _).le.trans e
    rw [g1 z z' t h h' t0 (π6 t e), ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub]
    exact c6_le (by simpa using (ρ1 _ _ h i).le) (by simpa using (ρ1 _ _ h' i').le) t0 (π5 t e) (le_of_eq_of_le (congrArg norm (by simp only [PadicComplex.coe_eq]; ring)) ((padicComplex_norm_sub_le_max₄ _ _).trans (max_le i i')))
  have tr : ∀ {x y z : Qb p} {t}, ‖x - z‖ ≤ t → ‖y - z‖ ≤ t → ‖x - y‖ ≤ t := fun a b => by simpa using (r1_sub _ _).trans (max_le a b)
  have ex' : ∀ r > 0, ∃ a, IsLocalFormApproximation T v D ζ W s l a r ∧ IsLocalFormApproximation T v D ζ W s l a r₀ := fun r h => (g3 _ (lt_min h r0)).imp fun a i =>
    ⟨⟨i.1, i.2.1, cl, i.2.2.2.mono fun _ o y w => (o y w).trans_le (min_le_left _ _)⟩, i.1, i.2.1, cl, i.2.2.2.mono fun _ o y w => (o y w).trans_le (min_le_right _ _)⟩
  simp only [aN]
  refine ⟨fun z h ze => ?_, fun w hw => ?_⟩
  · obtain ⟨ρ, i⟩ := ex z
    obtain ⟨a, a1, a2⟩ := ex' (‖c₀‖ * ‖β‖ * ‖π‖ ^ (n + 3)) (by positivity)
    have a3 := ze.2.2.1 a _ a1
    obtain ⟨e1, e2⟩ := es a z ρ a2 h i
    obtain ⟨g, e3, e4⟩ := e1 (by_contra fun e => (e2 e).not_ge (a3.trans (mul_le_of_le_one_right B1.le (pow_le_one₀ π3.le π4.le))))
    have := c6_add ((norm_sub_rev _ _).trans_le e4) a3
    obtain ⟨w, ⟨hw, e⟩, -⟩ := q2 ρ (ρ1 z ρ h i) (by rwa [e3, mul_assoc, mul_le_mul_iff_right₀ C0] at this)
    exact ⟨w, hw, h, fun ρ' i' => tr ((LE h h i' i (mo (by omega))).2 (by simp)) ((norm_sub_rev _ _).trans_le (e.trans (mo (by omega))))⟩
  obtain ⟨f0, w0⟩ := hR.le hw
  obtain ⟨o, ho, e⟩ := (u4 (w ^ p ^ k + 1)).1 (by simpa using pow_lt_one₀ (norm_nonneg w) w0 (pow_ne_zero k hp.ne_zero))
  have ro : IsLocalCoordinateRoot T k u o w := by simp [IsLocalCoordinateRoot, e]
  have nr : ∀ z, IsPointOverUnramifiedTower T v W z → ((∀ ρ, IsLocalCoordinateRoot T k u z ρ → ‖ρ - w‖ ≤ ‖π‖ ^ (n + 1)) ↔ ‖z U - o U‖ ≤ ‖π‖ ^ (n + 1)) := fun z h =>
    ⟨fun f => (ex z).elim fun ρ i => (LE h ho i ro (mo (by omega))).1 (f ρ i), fun f ρ i => (LE h ho i ro (mo (by omega))).2 f⟩
  refine ⟨⟨o, ho, (nr o ho).2 (by simp)⟩, fun z ⟨h, f⟩ => ⟨fun w' hw' ⟨_, f'⟩ => by_contra fun e => ?_, fun z' ⟨h', f'⟩ => ?_, ?_⟩⟩
  · obtain ⟨ρ, i⟩ := ex z
    exact w1.not_ge (((q1 w hw).2.2 w' hw' e).ge.trans ((tr ((norm_sub_rev _ _).trans_le (f' ρ i)) ((norm_sub_rev _ _).trans_le (f ρ i))).trans (mo n.le_succ)))
  · obtain ⟨y, y1, y2⟩ := (sv z' h').2.1 (z U) ((c6_tr ((nr z h).1 f) ((nr z' h').1 f')).trans (mo n.le_succ))
    obtain ⟨hy, -, y3, -⟩ := (sv z' h').2.2.2.2 y y1
    obtain ⟨κ, k1, k2⟩ := (U5 z y h hy).2 y2.symm
    exact ⟨κ, k1, y3 _ ((sv y hy).1 _ (((c1 z h.1).2 h κ).2 k1.1) k2)⟩
  replace f := ((nr z h).1 f).trans (mo n.le_succ)
  obtain ⟨-, v1, -, -, v2⟩ := sv z h
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := exists_unique_zero_of_limit (r z) (· U) (fun z a => z a) (fun z a => z (th T D U a)) (IsLocalFormApproximation T v D ζ W s l) (r₀ := r₀) (t := π ^ n) (o := o U) (by rw [norm_pow]; positivity) π3 π4 B1
    (fun c i => v1 c (c6_tr (norm_pow π n ▸ i) f)) (fun y a i m => by
      obtain ⟨hy, i', tt, -⟩ := v2 y i
      obtain ⟨c, k1, -, k2⟩ := (sv y hy).2.2.2.1 a m.1 fun d o1 o2 => (localGaloisTower_mem_fixedField_iff T _ _).1 m.2.1 d (le ⟨o2, o1.2⟩)
      exact ⟨c, k1, fun y' j => k2 y' (((sv y hy).2.2.2.2 z i').2.2.1 y' j)⟩) (fun y a i m => by
      obtain ⟨hy, -, -, i', -⟩ := v2 y i
      obtain ⟨ρ, jj⟩ := ex y
      have k1 := (LE hy ho jj ro (mo (by omega))).2 (c6_tr i' ((norm_sub_rev _ _).trans_le f))
      obtain ⟨g, k0, k2⟩ := (es a y ρ m hy jj).1 (by simpa using (norm_add_le_max _ _).trans (max_le (k1.trans w2) (q1 w hw).1.le))
      replace k2 := k2.trans (mul_le_mul_of_nonneg_left (mo (n + 2).le_succ) B1.le)
      have k3 : ‖g‖ = ‖c₀‖ * ‖β‖ * ‖ρ - w‖ := by
        rw [k0, mul_assoc]
        congr 1
        by_cases e : ρ = w
        · rw [e, f0]; simp
        obtain ⟨A, B, e1, e2, e3⟩ := r1_key hp (fun i => (cf i).2.2.1) (fun i => (cf i).2.2.2) s0 s1 y1 w4 (ρ1 y ρ hy jj) w0 e
        rw [f0, sub_zero] at e1
        rw [e1, add_comm A, r1_add, e3]
        rw [e2, e3, ← pow_sub_one_mul (pow_ne_zero _ hp.ne_zero)]
        exact mul_lt_mul_of_pos_right ((pow_le_pow_left₀ (norm_nonneg _) k1 _).trans_lt w3) (norm_pos_iff.2 (sub_ne_zero.2 e))
      rw [norm_pow, ← pow_add]
      refine ⟨fun e => c6_add k2 (k3.trans_le (mul_le_mul_of_nonneg_left ((LE hy ho jj ro le_rfl).2 e) B1.le)), fun e => ?_⟩
      have k4 := not_le.1 (mt (LE hy ho jj ro le_rfl).1 e.not_ge)
      rw [norm_eq_of_norm_sub_lt_norm₂ (k2.trans_lt ((mul_lt_mul_of_pos_left k4 B1).trans_eq k3.symm)), k3, le_antisymm ((LE hy ho jj ro e.le).2 le_rfl) ((LE hy ho jj ro k4.le).1 le_rfl)])
    ex' fun y a r a' r' i => g4 y a r a' r' (v2 y i).1.1
  have hy := (v2 y y1).1
  rw [norm_pow, ← pow_add] at y2
  refine ⟨y, y1, ⟨hy, (nr y hy).2 (y2.trans (mo (by omega)))⟩, ⟨co, hy.1, y3, ‖c₀‖ * ‖β‖ / M, by positivity, r₀, fun a => ⟨r0, fun i => ?_⟩⟩, fun y' i ze => y5 y' i ze.2.2.1⟩
  rw [div_le_iff₀ M0, ← mul_one (‖c₀‖ * ‖β‖), ← U1 y hy, ← y4 a i]
  exact g2 y hy.1 a i.1
end ProPGrothendieck.CurveTowers.T.L
