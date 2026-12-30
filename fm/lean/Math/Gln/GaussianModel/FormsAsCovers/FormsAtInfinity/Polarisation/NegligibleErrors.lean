import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Chart

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Grand.Limit hiding Tame
open Filter Topology Set

variable {n : ℕ} {P : Type} [Divisors P]

theorem Family.mono {X} {V : X → P → ℝ} {S S'} (h : Family V S) (l : S ≤ S') : Family V S' := ⟨h.1, fun x => (h.2 x).mono l, h.3⟩

theorem Family.select {X I : Type} {V : I → X → P → ℝ} {S} (h : ∀ i, Family (V i) S) (f : X → I) (fin : (range f).Finite) : Family (fun x => V (f x) x) S := by
  refine ⟨fun x => (h _).1 x, fun x => (h _).2 x, fun ε p => ?_⟩
  choose J _ j near using fun i => (h i).3 ε p
  have := fin.to_subtype
  refine ⟨range f × ∀ i : range f, J i, inferInstance, fun x => (⟨f x, x, rfl⟩, (j · x)), fun x y e => ?_⟩
  rw [← show f x = f y from congrArg (·.1.1) e]
  exact near _ x y (congrArg (·.2 ⟨f x, x, rfl⟩) e)

namespace Labels

variable (L : Labels n P)

theorem exists_parabolas : ∃ C ≥ 0, ∀ {H B S M κ v F}, L.Chart H B M κ v F → 1 ≤ B → B ^ 2 ≤ S → SizeLE H S → ∀ {X : Type} (w : X → ℝ × Invariants n)
    (ℓ : X → ℝ × Invariants n →L[ℝ] ℝ), (∀ a, ‖w a‖ ≤ B) → (∀ a, ‖ℓ a‖ ≤ 1) → ∃ V : X → P → ℝ, Family V (2 * C * C * B ^ 2 * S) ∧ ∀ a p, 0 < L.z p →
      V a p ≤ C * B ^ 2 * H p - L.z p * (ℓ a (F p - w a) + ‖F p - w a‖ ^ 2) ∧ (F p = w a → V a p = C * B ^ 2 * H p) := by
  obtain ⟨d, e, K, K1, one, span, low⟩ : ∃ (d : ℕ) (e : Fin d → ℝ × Invariants n →L[ℝ] ℝ), ∃ K ≥ 1, (∀ i, ‖e i‖ ≤ 1) ∧
      (∀ ℓ : ℝ × Invariants n →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∃ c : Fin d → ℝ, (∀ i, |c i| ≤ K) ∧ ∀ w, ℓ w = ∑ i, c i * e i w) ∧ ∀ w, ‖w‖ ^ 2 ≤ K * ∑ i, e i w ^ 2 := by
    let b := Module.finBasis ℝ (ℝ × Invariants n)
    obtain ⟨A, A0, a⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop ‖(b.coord i).toContinuousLinearMap‖)).exists
    let e (i) := A⁻¹ • (b.coord i).toContinuousLinearMap
    have sum (w) : w = ∑ i, e i w • A • b i := (b.sum_repr w).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [smul_smul]; congr 1; show _ = A⁻¹ * b.repr w i * A; field_simp)
    obtain ⟨K, K1, k, k'⟩ := ((eventually_ge_atTop 1).and ((eventually_all.2 fun i => eventually_ge_atTop ‖A • b i‖).and
      (eventually_ge_atTop (∑ i, ‖A • b i‖ ^ 2)))).exists
    refine ⟨_, e, K, K1, fun i => ContinuousLinearMap.opNorm_smul_le .. |>.trans (by grw [a]; simp [abs_of_pos A0, A0.ne']), fun ℓ l =>
      ⟨fun i => ℓ (A • b i), fun i => (ℓ.le_of_opNorm_le_of_le l (k i)).trans_eq (one_mul K), fun w => (congrArg ℓ (sum w)).trans ?_⟩, fun w => ?_⟩
    · rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    grw [← k', mul_comm, (congrArg norm (sum w)).trans_le (norm_sum_le_of_le _ fun _ _ => norm_smul_le ..), Finset.sum_mul_sq_le_sq_mul_sq]
    simp only [Real.norm_eq_abs, sq_abs, le_refl]
  obtain ⟨ζ, unit, eζ⟩ := L.exists_unit
  obtain ⟨Z, Z1, Zd, sz, sζ⟩ : ∃ Z ≥ 1, 3 * d * (3 * K) * 2 ≤ Z ∧ SizeLE L.z Z ∧ SizeLE ζ Z := ((eventually_ge_atTop 1).and ((eventually_ge_atTop _).and
    (((eventually_ge_atTop _).mono fun _ => L.convex_z.exists_size.choose_spec.mono).and
      ((eventually_ge_atTop _).mono fun _ => (IsConvex.of_unit unit).exists_size.choose_spec.mono)))).exists
  refine ⟨2 * Z, by positivity, fun {H B S M κ v F} ch B1 BS sH X w ℓ wB l1 => ?_⟩
  choose c cK eq using fun a => span _ (l1 a)
  have S0 := sH.nonneg
  have BB : B ≤ B ^ 2 := le_self_pow₀ B1 two_ne_zero
  have le (i) {w} (h : ‖w‖ ≤ B) : |e i w| ≤ B := ((e i).le_of_opNorm_le_of_le (one i) h).trans_eq (one_mul B)
  have size {f : P → ℝ} (h : ∀ p, |f p| ≤ B ^ 2) : SizeLE (fun p => L.z p * f p) (Z * S) := fun p =>
    (norm_mul_le_of_le (sz p) ((h p).trans BS)).trans_eq (mul_right_comm ..)
  have sH' := sH.mono (le_mul_of_one_le_left S0 Z1)
  have cH := (ch.dom 0 (by simp)).1.convex
  have fam := (Family.sum .univ fun i => ((Family.of_dominates (c := 3 * K * B ^ 2) (a := fun _ : X => -K) (ch.dom _ (one i)).2 sH'
    (size fun p => by grw [abs_pow, le i (ch.le p)]) fun _ => by rw [abs_neg, abs_of_pos (by linarith)]; nlinarith).add
    (.of_dominates (c := 3 * K * B ^ 2) (a := fun a => 2 * K * e i (w a) - c a i) (ch.dom _ (one i)).1 sH' (size fun p => (le i (ch.le p)).trans BB) fun a => by
      grw [abs_sub, abs_mul, le i (wB a), cK, abs_of_pos (by positivity)]; nlinarith)).add
    (.of_dominates (c := 3 * K * B ^ 2) (a := fun a => c a i * e i (w a) - K * e i (w a) ^ 2) (cH.dominates_unit unit) sH'
      (sζ.mono (le_mul_of_one_le_right (by linarith) (by linarith))) fun a => by
      grw [abs_sub, abs_mul, abs_mul, abs_pow, le i (wB a), cK, abs_of_pos (by linarith)]; nlinarith)).add
    (.of_dominates (c := (2 * Z - 3 * d * (3 * K)) * B ^ 2) (a := fun _ => 0) cH.dominates sH sH fun _ => abs_zero.trans_le (mul_nonneg (by linarith) (sq_nonneg B)))
  refine ⟨_, fam.mono ?_, fun a p z => ?_⟩
  · have := mul_le_mul_of_nonneg_right Zd (show 0 ≤ Z * B ^ 2 * S by positivity)
    have := mul_le_mul_of_nonneg_right Z1 (show 0 ≤ Z * B ^ 2 * S by positivity)
    rw [Finset.card_fin]; linarith [show 0 ≤ d * K * B ^ 2 * S by positivity, show 0 ≤ Z * B ^ 2 * S by positivity]
  suffices h : _ = 2 * Z * B ^ 2 * H p - L.z p * (ℓ a (F p - w a) + K * ∑ i, e i (F p - w a) ^ 2) from
    ⟨h.trans_le (by grw [low]), fun q => h.trans (by simp only [q, sub_self, map_zero]; simp)⟩
  rw [← eq_sub_iff_add_eq, sub_right_comm, show 2 * Z * B ^ 2 * H p - ((2 * Z - 3 * d * (3 * K)) * B ^ 2 * H p + 0 * H p) = ∑ _ : Fin d, 9 * K * B ^ 2 * H p by simp; ring,
    eq, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [eζ p z, map_sub]; ring

structure Touches {X : Type} (R y₀ ε : ℝ) (M : ℕ) (κ : L.Cell) (p : X → P) (x : X → Point n) (U : X → P → ℝ) (G : X → ℝ) : Prop where
  on (a) : L.HasLabelModulo M κ (p a) (x a)
  within (a) : ∃ y, invar y = invar (x a) ∧ Within R y ∧ ‖yAt y‖ ≤ y₀
  unique (a b y) : L.HasLabelModulo M κ (p b) y → ‖invar y - invar (x a)‖ ≤ R⁻¹ → invar y = invar (x b)
  eq (a) : U a (p a) = G a
  far (a b) : U a (p b) ≤ G b + L.z (p b) * ε
  near (a) : ∃ ℓ : Invariants n →L[ℝ] ℝ, ‖ℓ‖ ≤ ε ∧ ∀ b, ‖invar (x b) - invar (x a)‖ ≤ R⁻¹ →
    U a (p b) ≤ G b + L.z (p b) * (ℓ (invar (x b) - invar (x a)) + ε * ‖invar (x b) - invar (x a)‖ ^ 2)

theorem exists_peaks [NeZero n] : ∃ y₀ > 0, ∃ C : ℕ, ∀ R ≥ (2 : ℝ), ∃ H : P → ℝ, ∀ {X ε S M κ p x U G}, 0 < ε → 0 ≤ S → M ≠ 0 → (M : ℕ) ≤ R → Family U S →
    L.Touches (X := X) R y₀ ε M κ p x U G → ∃ V, IsConvex V ∧ SizeLE V (S + ε * R ^ C) ∧ ∀ a, V (p a) = ε * H (p a) + G a := by
  classical
  obtain ⟨y₀, y0, C₁, charts⟩ := L.exists_charts
  obtain ⟨A, A0, par⟩ := L.exists_parabolas
  obtain ⟨C, hC⟩ := pol fun R => 2 * (8 * (R ^ C₁) ^ 2) ^ 2 * (2 * A * A * (R ^ C₁) ^ 2 * (R ^ C₁) ^ 2)
  refine ⟨y₀, y0, C, fun R R2 => ?_⟩
  obtain ⟨H, -, sH, B, RB, BR, chart⟩ := charts R R2
  have B1 : 1 ≤ B := by linarith
  refine ⟨fun p => 2 * (8 * B ^ 2) ^ 2 * (A * B ^ 2 * H p), fun {X ε S M κ p x U G} ε0 S0 z MR fam t => ?_⟩
  obtain h | h := isEmpty_or_nonempty X
  · exact ⟨_, .zero, .zero (by positivity), isEmptyElim⟩
  have : Nonempty L.Cell := ⟨κ⟩
  choose M' z' dvd F ch using fun a => show ∃ M' ≠ 0, M ∣ M' ∧ ∀ κ, ∃ F, L.Chart H B M' κ (invar (x a)) F from
    let ⟨y, e, w, s⟩ := t.within a; e ▸ chart y M w s z MR
  choose ν lab key using t.on
  have wB (a) : ‖((1 : ℝ), invar (x a))‖ ≤ B := (ch a (ν a)).near ⟨_, lab a, rfl⟩ (by simp; linarith) ▸ (ch a _).le _
  obtain ⟨s, -, net⟩ := (exists_net _).choose_spec (2 * B) (by linarith) (fun a => invar (x a)) fun a => ((norm_snd_le _).trans (wB a)).trans (by linarith)
  choose c mem close using net
  choose ℓ lε near using t.near
  obtain ⟨k, hk⟩ : ∃ k, k = ε * (2 * (8 * B ^ 2) ^ 2) := ⟨_, rfl⟩
  have B8 : 1 ≤ 8 * B ^ 2 := by nlinarith
  have εk : ε ≤ k := hk ▸ le_mul_of_one_le_right ε0.le (by nlinarith only [B8])
  have k0 := ε0.trans_le εk
  choose V fV hV using fun i : X × ℕ => par (ch i.1 (Function.invFun (L.key (M' i.1)) i.2)) B1 (pow_le_pow_left₀ (by linarith) BR 2)
    (sH.mono (le_self_pow₀ (B1.trans BR) two_ne_zero)) _ (fun a => k⁻¹ • (ℓ a ∘L .snd ℝ ℝ _)) wB fun a =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => show ‖k⁻¹ * ℓ a w.2‖ ≤ _ by
        grw [norm_mul, (ℓ a).le_of_opNorm_le_of_le ((lε a).trans εk) (norm_snd_le w)]; simp [abs_of_pos k0, k0.ne']
  obtain ⟨D, lt⟩ := L.key_lt
  have sel := Family.select fV (fun a => (c a, L.key (M' (c a)) (ν a))) ((s ×ˢ Finset.range (s.sup (M' · ^ D))).finite_toSet.subset
    (range_subset_iff.2 fun a => Finset.mem_product.2 ⟨mem a, Finset.mem_range.2 ((lt _ (z' _) _).trans_le (Finset.le_sup (f := (M' · ^ D)) (mem a)))⟩))
  obtain ⟨w, cw, sw, top⟩ := (fam.add ⟨fun a => (sel.1 a).const_mul k0.le, fun a => (sel.2 a).const_mul k0.le, fun η q =>
    let ⟨I, f, i, h⟩ := sel.3 _ (div_pos q k0)
    ⟨I, f, i, fun a b e => (((h a b e).const_mul k0.le).mono (mul_div_cancel₀ _ k0.ne').le).congr fun _ => mul_sub ..⟩⟩).exists_sup
  have inv (a) := Function.invFun_eq (f := L.key (M' (c a))) ⟨ν a, rfl⟩
  refine ⟨w, cw, sw.mono (by grw [hk, mul_assoc ε, ← hC R R2]; gcongr), fun b => (top _).unique (IsGreatest.isLUB ⟨⟨b, ?_⟩, forall_mem_range.2 fun a => ?_⟩)⟩
  · simp only [t.eq, (hV (c b, _) b _ (t.on b).pos).2 ((ch ..).near ⟨_, lab b, (inv b).symm⟩ ((close b).trans (by gcongr; linarith))), hk]; ring
  have z0 := (t.on b).pos
  have le := mul_le_mul_of_nonneg_left (hV (c a, L.key (M' (c a)) (ν a)) a _ z0).1 k0.le
  have ch := ch (c a) (Function.invFun (L.key (M' (c a))) (L.key (M' (c a)) (ν a)))
  generalize F (c a) _ = F at ch le
  suffices U a (p b) ≤ G b + L.z (p b) * (ℓ a (F (p b) - (1, invar (x a))).2 + k * ‖F (p b) - (1, invar (x a))‖ ^ 2) by
    have e : k * (k⁻¹ • (ℓ a ∘L .snd ℝ ℝ _)) (F (p b) - (1, invar (x a))) = ℓ a (F (p b) - (1, invar (x a))).2 := mul_inv_cancel_left₀ k0.ne' _
    rw [← mul_assoc ε, ← hk]; rw [← e] at this; linarith
  obtain far | small := le_or_gt 1 (8 * B ^ 2 * ‖F (p b) - (1, invar (x a))‖)
  · have := (abs_le.1 ((ℓ a).le_of_opNorm_le_of_le (lε a) ((norm_snd_le (F (p b) - (1, invar (x a)))).trans (le_mul_of_one_le_left (norm_nonneg _) B8)))).1
    refine (t.far a b).trans (by gcongr; rw [hk]; nlinarith only [this, mul_le_mul_of_nonneg_left far ε0.le, far, ε0])
  have quarter : ‖F (p b) - (1, invar (x a))‖ ≤ 2⁻¹ := by nlinarith only [small, one_le_pow₀ (n := 2) B1, norm_nonneg (F (p b) - (1, invar (x a)))]
  obtain ⟨y, on, r, e⟩ := (ch.far (p b)).resolve_left fun e => absurd ((norm_fst_le _).trans quarter) (by norm_num [e])
  have half : ‖invar y - invar (x a)‖ ≤ (2 * B)⁻¹ := by
    have r₁ : |r - 1| ≤ ‖F (p b) - (1, invar (x a))‖ := le_of_eq_of_le (by simp [e]) (norm_fst_le _)
    have r₂ : 2⁻¹ ≤ |r| := by linarith [abs_le.1 r₁, le_abs_self r]
    have : 2⁻¹ * ‖invar y - invar (x a)‖ ≤ ‖F (p b) - (1, invar (x a))‖ * B + ‖F (p b) - (1, invar (x a))‖ * B := by
      grw [r₂, ← Real.norm_eq_abs, ← norm_smul, show r • (invar y - invar (x a)) = (F (p b) - (1, invar (x a))).2 - (r - 1) • invar (x a) by
        simp only [e, Prod.snd_sub, Prod.smul_snd]; module]
      exact norm_sub_le_of_le ((norm_snd_le _).trans (le_mul_of_one_le_right (norm_nonneg _) B1))
        ((norm_smul_le ..).trans (mul_le_mul r₁ ((norm_snd_le _).trans (wB a)) (norm_nonneg _) (norm_nonneg _)))
    rw [← one_div, le_div_iff₀ (by positivity)]; nlinarith only [this, small, B1]
  have halfR := half.trans (inv_anti₀ (b := R) (by linarith) (by linarith))
  obtain ⟨μ, lab', e'⟩ := id on
  have same := t.unique a b y ⟨μ, lab', (L.key_dvd (dvd _) (z' _) (e'.trans (inv a))).trans (key a)⟩ halfR
  rw [ch.near on (((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add half (close a))).trans_eq (by ring)), same]
  exact (near a b (same ▸ halfR)).trans (by gcongr _ + _ * (_ + ?_ * ?_ ^ 2); exact norm_snd_le ((1, invar (x b)) - ((1 : ℝ), invar (x a))))

end Labels

end FormsAsCovers.Infinity.Polar
