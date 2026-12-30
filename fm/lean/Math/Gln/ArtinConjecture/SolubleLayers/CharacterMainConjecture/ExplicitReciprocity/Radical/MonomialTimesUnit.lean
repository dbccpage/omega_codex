import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.PolarParts.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Radical.IntegralDependence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Nullstellensatz
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Filter Topology
open scoped Pointwise
namespace ArtinSoluble.C.Rec.RadicalValuativeCriterion
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {U : Unif p K} {j : ℕ} {ι X : Type} [Fintype ι] {L : Cover p K (Fin 1)} {G : Cover p K (Fin (j + 1))}
  {G' : Cover p K (Fin (j + 2))}

theorem exists_rad [Nonempty ι] (D : Disc p ι X) (x) : ∃ i, D.rad x = ‖D.T x i 1‖ :=
  (Finite.exists_max fun i => ‖D.T x i 1‖).imp fun i h =>
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h).antisymm (Ser.norm_T_le x i)

theorem rad_one (D : Disc p (Fin 1) X) (x) : D.rad x = ‖D.T x 0 1‖ := Fin.exists_fin_one.1 (exists_rad D x)

theorem shift_pow (h : G.IsShift U) (x i b) : G.D.T (U.π ^ (j + 1) • x) i b = G.D.T x i b ^ p ^ U.f := by
  have (k x) (i i' : Fin (j + 1)) (e : i'.1 = i + k) : G.D.T (U.π ^ k • x) i' = G.D.T x i := by
    induction k generalizing i' with
    | zero => rw [pow_zero, one_smul, Fin.ext e]
    | succ k ih =>
      obtain rfl | ⟨i', rfl⟩ := i'.eq_zero_or_eq_succ
      · simp at e
      · rw [pow_succ', mul_smul, h.succ, ih _ (by simp at e ⊢; omega)]
  rw [show U.π ^ (j + 1) = U.π ^ i.1 * (U.π * U.π ^ (j - i)) by rw [← pow_succ', ← pow_add]; congr 1; omega,
    mul_smul, mul_smul, this _ _ 0 i (by simp), h.zero, this _ _ i _ (by simp; omega)]

theorem shift_one (h : L.IsShift U) (n : ℕ) (x i b) : L.D.T (U.π ^ n • x) i b = L.D.T x i b ^ (p ^ U.f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]; simpa using shift_pow h (U.π ^ n • x) i b

theorem exists_pow_le (m : Mul L G G') : ∃ N > 0, ∀ x y, ∀ r ≥ (0 : ℝ), r ≤ L.D.rad x → r ≤ G.D.rad y → r ^ (N : ℕ) ≤ G'.D.rad (m.map x y) := by
  obtain ⟨B, -, hB⟩ := m.size_map
  have n0 : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
  have e0 : 0 < ((j + 2 : ℕ) / Module.finrank ℚ_[p] K : ℝ) := by positivity
  obtain ⟨N, N0, hN⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_rpow_atTop e0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B)).exists
  refine ⟨N, N0, fun x y r r0 hx hy => ?_⟩
  obtain rfl | r0 := r0.le.eq_or_lt
  · rw [zero_pow N0.ne']; exact norm_nonneg _
  have l0 : 0 < -Real.log r := neg_pos.2 (Real.log_neg r0 (hx.trans_lt (rad_lt _ _)))
  have s0 := inv_pos.2 l0
  have sz {k} (G : Cover p K (Fin k)) {x} (h : r ≤ G.D.rad x) : (-Real.log r)⁻¹ ^ (k / Module.finrank ℚ_[p] K : ℝ) ≤ G.size x := by
    rw [Cover.size, Fintype.card_fin]
    exact Real.rpow_le_rpow s0.le (inv_anti₀ (neg_pos.2 (Real.log_neg (r0.trans_le h) (rad_lt _ _)))
      (neg_le_neg (Real.log_le_log r0 h))) (by positivity)
  have h := (mul_le_mul (sz L hx) (sz G hy) (by positivity) (le_trans (by positivity) (sz L hx))).trans (hB x y).1
  rw [← Real.rpow_add s0, ← add_div, ← Nat.cast_add, show 1 + (j + 1) = j + 2 by omega, Cover.size, Fintype.card_fin] at h
  have w0 : 0 ≤ G'.D.rad (m.map x y) := norm_nonneg _
  have w1 := inv_nonneg.2 (neg_nonneg.2 (Real.log_nonpos w0 (rad_lt _ _).le))
  generalize G'.D.rad (m.map x y) = w at h w0 w1
  replace h := h.trans (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg w1 _))
  rw [Function.comp_apply, ← Real.mul_rpow N.cast_nonneg w1, Real.rpow_le_rpow_iff s0.le (by positivity) e0] at h
  have w2 := inv_pos.1 (pos_of_mul_pos_right (s0.trans_le h) N.cast_nonneg)
  rw [le_mul_inv_iff₀ w2, inv_mul_le_iff₀ l0] at h
  rw [← Real.log_le_log_iff (by positivity) (w0.lt_of_ne (by rintro rfl; simp at w2)), Real.log_pow]
  linarith

theorem radical_of_le {D : Disc p ι X} {R : Subring ℂ_[p]} [IsRingOfIntegersOfClosed R] {σ κ : Type} [Finite σ] [Finite κ] {s : Set (D.holIn R)}
    (hs : s.Finite) (φ : RingAut (D.holIn R)) (fix : ∀ g ∈ s, φ g = g) {x : σ → D.holIn R} {y : κ → D.holIn R} {a b N : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hx : ∀ i, x i ∈ D.defIdeal R ∧ φ (x i) = x i ^ a) (hy : ∀ i, y i ∈ D.defIdeal R ∧ φ⁻¹ (y i) = y i ^ b)
    (op : D.defIdeal R ≤ .span s ⊔ (.span (Set.range x) ⊔ .span (Set.range y)))
    (h : ∀ i k z, ∃ g ∈ s, ‖(x i).1 z * (y k).1 z‖ ^ N ≤ ‖g.1 z‖) (i k) : x i * y k ∈ (Ideal.span s).radical := by
  have fg : (Ideal.span s).FG := Submodule.fg_span hs
  refine mem_radical (N := N) fg φ ((Ideal.map_span _ _).trans (congrArg _ (Set.EqOn.image_eq_self fix))) ha hb hx hy
    (fun i k M => pow_mem_of_val fun V _ _ _ ψ => ?_) i k
  set n := Ideal.span (Set.range x) ⊔ .span (Set.range y)
  obtain ⟨r, g, hg : Ideal.span _ = _⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.FG.sup fg
    (Submodule.FG.pow (M := n) ((Submodule.fg_span (Set.finite_range x)).sup (Submodule.fg_span (Set.finite_range y))) M))
  refine (exists_dvd_of_norm_le ((x i * y k) ^ N) (Fin.cons 0 g : Fin (r + 1) → D.holIn R) ?_ (fun z => ?_) ψ).elim
    fun l h => ⟨_, ?_, h⟩
  · rw [Fin.range_cons, Ideal.span_insert_zero, hg]
    exact op.trans (sup_le (le_sup_left.trans Ideal.le_radical) fun f h => ⟨M, Ideal.mem_sup_right (Ideal.pow_mem_pow h M)⟩)
  · obtain ⟨f, hf, le⟩ := h i k z
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hg.ge (Ideal.mem_sup_left (Ideal.subset_span hf)))
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => ‖((Fin.cons 0 g : Fin (r + 1) → D.holIn R) l).1 z‖
    refine ⟨l, (norm_pow _ N).trans_le (le.trans ?_)⟩
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ =>
      (norm_mul_le_of_le ((mem_int.1 (Ser.coe_int (c i))).2 z) (hl i.succ)).trans (one_mul _).le
  · cases l using Fin.cases
    exacts [zero_mem _, hg.le (Ideal.subset_span ⟨_, rfl⟩)]

theorem mul_radical (m : Mul L G G') (hL : L.IsShift U) (hG : G.IsShift U) (i k) :
    (L.D.prod G.D).var (CompletedUnramifiedIntegers p K) (.inl i) 1 * (L.D.prod G.D).var (CompletedUnramifiedIntegers p K) (.inr k) 1 ∈
      ((G'.D.defIdeal (CompletedUnramifiedIntegers p K)).map m.mor.hom).radical := by
  have Q := Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt
  have ne := pow_ne_zero (j + 1) U.ne
  obtain ⟨N, -, hN⟩ := exists_pow_le m
  obtain ⟨φ, h1, h2⟩ : ∃ φ : RingAut ((L.D.prod G.D).holIn (CompletedUnramifiedIntegers p K)),
      (∀ f z, (φ f).1 z = f.1 (U.π ^ (j + 1) • z.1, (U.π ^ (j + 1))⁻¹ • z.2)) ∧
      ∀ f z, (φ⁻¹ f).1 z = f.1 ((U.π ^ (j + 1))⁻¹ • z.1, U.π ^ (j + 1) • z.2) := by
    have mor (a b : K) : (L.D.prod G.D).IsMor (L.D.prod G.D) (CompletedUnramifiedIntegers p K) fun z => (a • z.1, b • z.2) :=
      ((L.smul_mor a).comp isMor_fst).prod ((G.smul_mor b).comp isMor_snd)
    refine ⟨.ofRingHom (mor (U.π ^ (j + 1)) (U.π ^ (j + 1))⁻¹).hom (mor (U.π ^ (j + 1))⁻¹ (U.π ^ (j + 1))).hom ?_ ?_,
      fun _ _ => rfl, fun _ _ => rfl⟩ <;> ext f z <;> exact congrArg f.1 (by simp only [inv_smul_smul₀ ne, smul_inv_smul₀ ne])
  rw [defIdeal, Ideal.map_span]
  refine radical_of_le (N := N) (x := fun i => (L.D.prod G.D).var (CompletedUnramifiedIntegers p K) (.inl i) 1)
    (y := fun i => (L.D.prod G.D).var (CompletedUnramifiedIntegers p K) (.inr i) 1) (Set.toFinite _) φ ?_ (Nat.one_lt_pow j.succ_ne_zero Q) Q
    (fun i => ⟨Ideal.subset_span (.inr ⟨_, rfl⟩), Subtype.ext (funext fun z => (h1 _ z).trans (shift_one hL _ _ _ _))⟩)
    (fun i => ⟨Ideal.subset_span (.inr ⟨_, rfl⟩), Subtype.ext (funext fun z => (h2 _ z).trans (shift_pow hG _ _ _))⟩)
    (Ideal.span_le.2 ?_) (fun i k z => ?_) i k
  · rintro _ ⟨f, -, rfl⟩
    ext z; rw [h1]
    exact congrArg f.1 (by simp only [map_smul, LinearMap.smul_apply, inv_smul_smul₀ ne])
  · rintro _ (rfl | ⟨i | i, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨_, .inl rfl, map_natCast _ p⟩)
    · exact Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    · exact Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  · obtain ⟨l, hl⟩ := exists_rad G'.D (m.map z.1 z.2)
    exact ⟨_, ⟨_, .inr ⟨l, rfl⟩, rfl⟩, (hN z.1 z.2 _ (norm_nonneg _)
      ((norm_mul_le_of_le (Ser.norm_T_le (D := L.D) z.1 i) (G.D.lt z.2 k).le).trans (mul_one _).le)
      ((norm_mul_le_of_le (L.D.lt z.1 i).le (Ser.norm_T_le (D := G.D) z.2 k)).trans (one_mul _).le)).trans hl.le⟩

theorem isShift (h : G.IsStd U) (sep : ∀ x, (∀ τ, G.q τ x = 0) → x = 0) : G.IsShift U := by
  have (x : G.X) : G.D.T (U.π • x) = Fin.cons (G.D.T x (Fin.last j) ^ p ^ U.f) fun i => G.D.T x i.castSucc := by
    obtain ⟨y, hy⟩ := G.D.surj (Fin.cons (G.D.T x (Fin.last j) ^ p ^ U.f) fun i => G.D.T x i.castSucc)
      (Fin.cases (by simpa using pow_lt_one₀ (norm_nonneg _) (G.D.lt x _) (pow_ne_zero U.f hp.out.ne_zero)) fun i => G.D.lt x _)
    rwa [sub_eq_zero.1 (sep (U.π • x - y) fun τ => ?_)]
    rw [← add_left_inj (G.q τ y), ← G.q_add, sub_add_cancel, zero_add, G.q_smul, ← sub_eq_zero]
    have π0 : τ U.π ≠ 0 := (map_ne_zero τ).2 U.ne
    let g (i : ℤ) := τ U.π ^ ((1 - i) * (j + 1 : ℕ)) * G.D.T x (Fin.last j) (ppow p (U.d τ + U.f * i))
    have hg (i : ℤ) : g (i + 1) = τ U.π ^ ((0 : ℕ) - i * (j + 1 : ℕ)) * G.D.T y 0 (ppow p (U.d τ + U.f * i)) := by
      rw [hy, Fin.cons_zero, AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow]
      refine congrArg₂ (· * ·) (congrArg _ (by push_cast; ring)) (congrArg _ (Subtype.ext ?_))
      simp [ppow, Ser.coe_nat, zpow_add₀, hp.out.ne_zero, mul_add]; ring
    obtain ⟨s, hs⟩ : Summable fun i => g (i + 1) := by
      obtain ⟨w, hw⟩ := G.D.surj (Fin.cons (G.D.T y 0) fun _ => G.D.T 0 0) (Fin.cases (G.D.lt _ _) fun _ => G.D.lt _ _)
      have (l : ℤ) : G.D.T 0 0 (ppow p l) = 0 := by
        rw [← norm_eq_zero, norm_addChar, ((Ser.norm_T_le _ _).trans G.rad_zero.le).antisymm (norm_nonneg _),
          Real.zero_rpow (Null.ppow_pos l).ne']
      exact (h τ w).summable.congr fun i => by simp [hg, Fin.sum_univ_succ, hw, this]
    refine (((h τ x).mul_left (τ U.π)).sub (h τ y)).unique ?_
    rw [← sub_self s]
    refine (((Equiv.addRight 1).hasSum_iff (f := g).1 hs).sub hs).congr_fun fun i => ?_
    rw [Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_succ, hg]
    simp only [hy, Fin.cons_succ, ← mul_assoc, ← zpow_one_add₀ π0, g, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero]
    have e1 (c : ℕ) : 1 + (c - i * (j + 1 : ℕ)) = (c + 1 : ℕ) - i * (j + 1 : ℕ) := by push_cast; ring
    simp only [e1, sub_mul, one_mul]; ring
  exact ⟨fun x b => by simp [this], fun x i => by simp [this]⟩

theorem exists_slope {D : Disc p (Fin 1) X} {F : X → ℂ_[p]} (hF : F ∈ D.holIn (CompletedUnramifiedIntegers p K)) (big : ∀ c < 1, ∃ x, c < ‖F x‖) :
    ∃ c l : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x, 0 < D.rad x → c < D.rad x ^ l → ‖F x‖ = D.rad x ^ l := by
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible (CompletedUnramifiedIntegers p K)
  have c1 : ‖ϖ.1‖ < 1 := not_le.1 (Null.unit_iff.not.1 irr.not_isUnit)
  have S := isSeries_coeff (mem_hol hF)
  have dis (a) (h : ‖D.coeff F a‖ ≠ 1) : ‖D.coeff F a‖ ≤ ‖ϖ.1‖ := by
    have m := coeff_mem IsRingOfIntegersOfClosed.closed hF a
    obtain ⟨b, e⟩ : ϖ ∣ ⟨_, m⟩ := Ideal.mem_span_singleton.1
      (irr.maximalIdeal_eq.le fun u => h (le_antisymm m.2 (Null.unit_iff.1 u)))
    exact congr(‖($e).1‖).trans_le ((norm_mul_le_of_le le_rfl b.2.2).trans (mul_one _).le)
  obtain ⟨a₀, h₀⟩ : ∃ a, ‖D.coeff F a‖ = 1 := by
    by_contra! h
    obtain ⟨x, hx⟩ := big _ c1
    exact hx.not_ge ((Disc.norm_le_iff (mem_hol hF)).2 (fun a => dis a (h a)) x)
  obtain ⟨a, ⟨h1, h2⟩, min⟩ := Set.exists_min_image {a | ‖D.coeff F a‖ = 1 ∧ deg a ≤ deg a₀} deg
    ((eventually_cofinite.1 ((S.conv _ one_half_pos one_half_lt_one).eventually_lt_const
      (Real.rpow_pos_of_pos one_half_pos (deg a₀)))).subset fun a h => not_lt.2 (by
        rw [h.1, one_mul]; exact Real.rpow_le_rpow_of_exponent_ge one_half_pos one_half_lt_one.le h.2)) ⟨a₀, h₀, le_rfl⟩
  refine ⟨_, deg a, norm_nonneg _, c1, fun x x0 hx => ?_⟩
  have nm (b) : ‖D.mon b x‖ = D.rad x ^ deg b := by rw [mon, Fin.prod_univ_one, norm_addChar, rad_one, deg, Fin.sum_univ_one]
  have e : ‖D.coeff F a * D.mon a x‖ = D.rad x ^ deg a := by rw [norm_mul, h1, one_mul, nm]
  have := Ser.hasSum_norm_lt (ε := D.rad x ^ deg a) (hasSum_ite_sub_hasSum (S.sum x) a) fun b => by
    split_ifs with ne
    · rw [norm_zero]; positivity
    rw [norm_mul, nm]
    by_cases hb : ‖D.coeff F b‖ = 1
    · rw [hb, one_mul]
      refine Real.rpow_lt_rpow_of_exponent_gt x0 (rad_lt _ _) (not_le.1 fun le => ne ?_)
      simpa [deg, funext_iff] using le.antisymm (min b ⟨hb, le.trans h2⟩)
    · exact ((mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one x0.le (rad_lt _ _).le
        (Finset.sum_nonneg fun _ _ => Ser.exponent_nonneg₂ _))).trans (dis b hb)).trans_lt hx
  rw [← e] at this ⊢
  simpa only [sub_add_cancel, max_eq_right this.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne

theorem rad_unit (h : L.IsShift U) {u : K} (hu : ‖u‖ = 1) (x) : L.D.rad (u • x) = L.D.rad x := by
  have Q := Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt
  have nn (x) : 0 ≤ L.D.rad x := norm_nonneg _
  have fr (n x) : L.D.rad (U.π ^ n • x) = L.D.rad x ^ (p ^ U.f) ^ n := by rw [rad_one, shift_one h, norm_pow, rad_one]
  have big (c) (hc : c < (1 : ℝ)) : ∃ x, c < L.D.rad x := by
    obtain ⟨r, h0, h1⟩ := exists_between (max_lt one_pos hc)
    obtain ⟨x, -, hx⟩ := Ser.exists_pt L.D (max_lt_iff.1 h0).1 h1 le_rfl
    exact ⟨x, (max_lt_iff.1 h0).2.trans_le (by simpa [deg, mon, rad_one] using hx 1)⟩
  have key {u : K} (hu : ‖u‖ = 1) {x} (x0 : 0 < L.D.rad x) : 0 < L.D.rad (u • x) ∧ L.D.rad (u • x) ≤ L.D.rad x := by
    obtain ⟨c, l, c0, c1, H⟩ := exists_slope (L.smul_mor u 0 1) fun c hc => (big c hc).elim fun x hx =>
      ⟨u⁻¹ • x, by rwa [← rad_one, show (u • ·) (u⁻¹ • x) = x from smul_inv_smul₀ (by rintro rfl; simp at hu) x]⟩
    simp only [← rad_one] at H
    replace H (x) (x0 : 0 < L.D.rad x) : L.D.rad (u • x) = L.D.rad x ^ l := by
      obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).comp
        (tendsto_pow_atTop_atTop_of_one_lt Q)).eventually_lt_const (Real.rpow_pos_of_pos x0 l)).exists
      obtain ⟨x, rfl⟩ : ∃ y, U.π ^ n • y = x := ⟨_, smul_inv_smul₀ (pow_ne_zero _ U.ne) x⟩
      rw [fr, ← Real.rpow_pow_comm (nn _)] at hn ⊢
      rw [smul_comm, fr, H x ((nn x).lt_of_ne fun e => by simp [fr, ← e, hp.out.ne_zero] at x0)
        (lt_of_pow_lt_pow_left₀ _ (Real.rpow_nonneg (nn _) _) hn)]
    rw [H x x0]
    refine ⟨by positivity, Real.rpow_le_self_of_le_one (nn _) (rad_lt _ _).le (not_lt.1 fun l1 => ?_)⟩
    have Hk (k : ℕ) (x) (x0 : 0 < L.D.rad x) : L.D.rad (u ^ k • x) = L.D.rad x ^ l ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, H _ (by rw [ih]; positivity), ih, ← Real.rpow_mul (nn _), pow_succ]
    have Q0 : (0 : ℝ) < (p ^ U.f : ℕ) := Nat.cast_pos.2 (by omega)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 Q0) l1
    have (n : ℕ) : L.D.rad x ≤ L.D.rad ((U.π ^ 1 * u ^ k) ^ n • x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' _ n, mul_smul, mul_smul, fr, Hk _ _ (x0.trans_le ih), ← Real.rpow_mul_natCast (nn _), pow_one (p ^ U.f)]
        exact ih.trans (Real.self_le_rpow_of_le_one (nn _) (rad_lt _ _).le ((le_div_iff₀ Q0).1 hk.le))
    obtain ⟨n, hn⟩ := L.contract (U.π ^ 1 * u ^ k) (by simpa [hu] using U.lt)
    nlinarith [this n, hn x, L.D.rad_lt x]
  have a := @key u hu x
  have b := @key u⁻¹ (by simp [hu]) (u • x)
  rw [inv_smul_smul₀ (by rintro rfl; simp at hu)] at b
  have c := nn x; have d := nn (u • x)
  clear * - a b c d; grind

end ArtinSoluble.C.Rec.RadicalValuativeCriterion
