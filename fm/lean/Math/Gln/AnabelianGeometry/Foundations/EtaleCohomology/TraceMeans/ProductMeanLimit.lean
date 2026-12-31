import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.UnramifiedFunctions
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.ProductMeanLimit
open PadicSections.G.FunctionFieldLanglands HE ComplexPowerSumRoots FrobeniusMeanData MonodromyRankBound ContinuousUnramifiedFunctions LocalSystemEquidistribution FrobeniusDegreeDensity FrobeniusElementExistence₄
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
variable (ka kb) in
def fc (a : A) (io : PadicAlgCl l →+* ℂ) (F : FractionFieldGaloisGroup A) (D c : ℕ) : FrobeniusMeanData₂ (PadicAlgCl l) (FractionFieldGaloisGroup A) :=
  { fm ka kb a io F D with av := fun n => (c : ℂ)⁻¹ • (fm ka kb a io F D).av (c * n) }
variable {a : A} {io : PadicAlgCl l →+* ℂ} {F : FractionFieldGaloisGroup A} {D c : ℕ}
theorem av2 (n f) : (fc ka kb a io F D c).av n f = (c * ((Nat.card ka : ℂ) ^ (c * n)) ^ D)⁻¹ * ∑ z ∈ fs ka kb a (c * n), f (fr (c * n) z) := by
  rw [mul_inv, mul_assoc, ← frobeniusMean_eq_inv_mul_sum (io := io) (F := F)]; rfl
theorem de2 (hF : Deg ka F c) {n g} (h : Deg ka g (c * n)) : MonodromyRootsOfUnity.HasFrobeniusDegree₄ (fc ka kb a io F D c) n g :=
  ⟨_, geo_of (deg_pow hF n) h, (mul_inv_cancel_left _ _).symm⟩
variable (hp : Pts) (hb : Base ka kb l) (h : Nice ka A a)
include hb in
theorem tp2 (c0 : 1 ≤ c) (hc : ∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) (hF : Deg ka F c) : MonodromyRootsOfUnity.ContinuityAndFrobeniusDensity (fc ka kb a io F D c) := by
  have := hb.1
  refine ⟨fun f hf => hf.1, (dense c0 hF).mono ?_⟩
  rintro g ⟨n, hg⟩
  obtain ⟨k, rfl⟩ : c ∣ n := (Nat.eq_zero_or_pos n).elim (fun e => e ▸ dvd_zero c) fun e => (hc n e).2 ⟨g, hg⟩
  exact ⟨k, de2 hF hg⟩
include hp hb h
theorem tendsto_trace_mean_sub_powerSum (hM : Mean) (c0 : 1 ≤ c) (hc : ∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) (hF : Deg ka F c) (hD : Algebra.trdeg ka A = D) {d : ℕ} (Θ : FractionFieldGaloisGroup A →* Matrix (Fin d) (Fin d) (PadicAlgCl l)) (hΘ : (fc ka kb a io F D c).Good Θ)
    (W : Submodule (PadicAlgCl l) (Fin d → PadicAlgCl l)) (hW : ∀ v, v ∈ W ↔ ∀ g ∈ G0 A, Θ g *ᵥ v = v) : ∃ B : Multiset (PadicAlgCl l), B.card = Module.finrank (PadicAlgCl l) W ∧
      (∀ x ∈ B, ‖io x‖ = 1) ∧ (∀ μ, μ ∈ B ↔ ∃ v ∈ W, v ≠ 0 ∧ Θ F *ᵥ v = μ • v) ∧ Tendsto (fun n => (fc ka kb a io F D c).av n (fun g => io (Θ g).trace) - psm (B.map io) n) atTop (𝓝 0) := by
  let P : LadicGaloisSystem l A := ⟨d, (du Θ).toHomUnits, fun x y => (entry_inv_mem_of_entry_mem hΘ.1 y x).1, by
    obtain ⟨K, k1, k2⟩ := common (fun (x : Fin d × Fin d) g => Θ g x.1 x.2) fun x => (hΘ.1 _ _).2.1
    exact ⟨K, k1, fun g x y => k2 (y, x) _⟩⟩
  have hP : ∀ g, (P.ρ g⁻¹).val = (Θ g)ᵀ := fun g => congrArg (fun x => (Θ x)ᵀ) (inv_inv g)
  have hU : P.Unr kb ka a := fun z hz g hg => Units.ext ((congrArg transpose (map_inv_eq_one_of_frobenius_degree_zero hΘ.1 z hz g hg)).trans transpose_one)
  obtain ⟨c', r, U, C, de, c2, c1, hde, u1, u2, u3⟩ := hM ka kb l A a D P io hb h hD hU (fun n hn z hz x hx => by
    by_cases e : ∃ g, Frb z n g
    · obtain ⟨g, hg⟩ := e
      rw [ev_eq hp hb h hU hz hg, hP, charpoly_transpose] at hx
      rw [show ‖io x‖ = 1 from hΘ.2 g ⟨n, hn, z, hz, hg⟩ _ (Multiset.mem_map_of_mem _ hx)]; simp
    · simp [LadicGaloisSystem.ev, e] at hx)
  obtain rfl : c = c' := Nat.dvd_antisymm ((hc _ c2).2 ((c1 _ c2).1 dvd_rfl)) ((c1 c c0).2 ⟨F, hF⟩)
  change Matrix (Fin r) (Fin d) _ at U
  have u4 : Submodule.span (PadicAlgCl l) (Set.range U.row) = W := by
    refine u2.trans (Submodule.ext fun v => ?_)
    simp only [LadicGaloisSystem.cofix, Submodule.mem_iInf, hW]
    exact ⟨fun e g hg => (vecMul_transpose _ _).symm.trans (hP g ▸ e g⁻¹ ((G0 A).inv_mem hg)), fun e g hg => (vecMul_transpose _ _).trans (e g⁻¹ ((G0 A).inv_mem hg))⟩
  have u5 : ∀ v, v ∈ W ↔ ∃ w, w ᵥ* U = v := fun v => by rw [← u4, ← range_vecMulLinear]; rfl
  have u6 : Function.Injective (· ᵥ* U) := vecMul_injective_iff.2 u1
  have hst : ∀ v ∈ W, Θ F *ᵥ v ∈ W := fun v hv => (hW _).2 fun g hg => by
    rw [← (hW v).1 hv _ (Subgroup.Normal.conj_mem' inferInstance _ hg F), mulVec_mulVec, ← map_mul]
    conv_lhs => rw [(hW v).1 hv _ (Subgroup.Normal.conj_mem' inferInstance _ hg F)]
    rw [mulVec_mulVec, ← map_mul]; simp [mul_assoc]
  choose M hM1 using fun i => (u5 _).1 (hst (U i) (u4 ▸ Submodule.subset_span ⟨i, rfl⟩))
  let M₁ : Matrix (Fin r) (Fin r) (PadicAlgCl l) := Matrix.of M
  have m1 : M₁ * U = U * (Θ F)ᵀ := by ext1 i j; exact congrFun ((hM1 i).trans (vecMul_transpose _ _).symm) j
  have mn : ∀ n, M₁ ^ n * U = U * (Θ (F ^ n))ᵀ := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, m1, pow_succ, map_mul, transpose_mul, Matrix.mul_assoc]
  refine ⟨M₁.charpoly.roots, ?_, (u3 c F M₁ c0 hF (hP F ▸ m1)).1, fun μ => ?_, ?_⟩
  · rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, ← u4]; exact (finrank_span_eq_card u1).symm
  · rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_vecMul_eq_zero_iff]
    have e : ∀ w, (w ᵥ* (scalar (Fin r) μ - M₁)) ᵥ* U = μ • (w ᵥ* U) - Θ F *ᵥ (w ᵥ* U) := fun w => by
      rw [← vecMul_transpose, vecMul_vecMul, vecMul_vecMul, ← m1, Matrix.sub_mul, vecMul_sub, scalar_apply, ← smul_eq_diagonal_mul, vecMul_smul]
    constructor
    · rintro ⟨w, w0, hw⟩
      exact ⟨_, (u5 _).2 ⟨w, rfl⟩, fun e' => w0 (u6 (e'.trans (zero_vecMul U).symm)), (sub_eq_zero.1 (by rw [← e, hw, zero_vecMul])).symm⟩
    · rintro ⟨v, hv, v0, e'⟩
      obtain ⟨w, rfl⟩ := (u5 v).1 hv
      exact ⟨w, fun e0 => v0 (by rw [e0, zero_vecMul]), u6 ((e w).trans (by rw [e', sub_self]; exact (zero_vecMul U).symm))⟩
  · have := hb.1
    have hq : (1 : ℝ) < Nat.card ka := by exact_mod_cast Finite.one_lt_card
    refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_rpow_neg_atTop hde).comp ((tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_id.const_mul_atTop' c0))).const_mul (C / c))
    filter_upwards [eventually_ge_atTop 1] with n hn0
    have hn : 1 ≤ c * n := Nat.mul_pos c0 hn0
    have hc0 : (0 : ℝ) < c := Nat.cast_pos.2 c0
    have h1 := (u3 _ (F ^ n) (M₁ ^ n) hn (deg_pow hF n) (hP _ ▸ mn n)).2
    have hQ : (0 : ℝ) < (Nat.card ka : ℝ) ^ (c * n) := by positivity
    have hQ' : c * ((Nat.card ka : ℂ) ^ (c * n)) ^ D ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')))
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_PQ hp hb h hD hn), sub_eq_add_neg (D : ℝ), Real.rpow_add hQ, Real.rpow_natCast,
      Finset.sum_congr rfl fun z hz => by rw [tr_eq hp hb h hU ((Set.Finite.mem_toFinset _).1 hz).1 (fr_spec hp hb h ((Set.Finite.mem_toFinset _).1 hz)), hP, trace_transpose]] at h1
    rw [av2, fs, dif_pos (finite_PQ hp hb h hD hn), show psm (M₁.charpoly.roots.map io) n = _ from powerSum_roots_eq_trace_pow io M₁ hn0, ← inv_mul_cancel_left₀ hQ' (io _), ← mul_sub, norm_mul, norm_inv, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h1.trans_eq (by field_simp)

theorem mn2 (hM : Mean) (c0 : 1 ≤ c) (hc : ∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) (hF : Deg ka F c) (hD : Algebra.trdeg ka A = D) : (fc ka kb a io F D c).MeanEqIntertwinerTrace := by
  intro ι κ _ _ _ _ Φ Ψ hΦ hΨ
  let q := (Fintype.equivFin (κ × ι)).symm
  let v : Matrix κ ι (PadicAlgCl l) ≃ₗ[PadicAlgCl l] (Fin _ → PadicAlgCl l) :=
    { toFun := fun X i => X (q i).1 (q i).2, invFun := fun w => Matrix.of fun x y => w (q.symm (x, y)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun X => by ext; simp, right_inv := fun w => by ext; simp }
  let t : FractionFieldGaloisGroup A → Matrix _ _ (PadicAlgCl l) := fun g => Matrix.of fun i j => Ψ g (q i).1 (q j).1 * Φ g⁻¹ (q j).2 (q i).2
  have ht : ∀ g X, t g *ᵥ v X = v (Ψ g * X * Φ g⁻¹) := fun g X => by
    ext i
    refine (Equiv.sum_comp q fun y => Ψ g (q i).1 y.1 * Φ g⁻¹ y.2 (q i).2 * X y.1 y.2).trans ?_
    show _ = (Ψ g * X * Φ g⁻¹) (q i).1 (q i).2
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let Θ : FractionFieldGaloisGroup A →* Matrix _ _ (PadicAlgCl l) :=
    { toFun := t
      map_one' := Matrix.mulVec_injective (funext fun w => by obtain ⟨X, rfl⟩ := v.surjective w; rw [ht]; simp)
      map_mul' := fun g g' => Matrix.mulVec_injective (funext fun w => by obtain ⟨X, rfl⟩ := v.surjective w; rw [← mulVec_mulVec, ht, ht, ht]; simp [Matrix.mul_assoc]) }
  have tr : ∀ g, (Θ g).trace = (Ψ g).trace * (Φ g⁻¹).trace := fun g =>
    (Equiv.sum_comp q fun y => Ψ g y.1 y.1 * Φ g⁻¹ y.2 y.2).trans (by rw [Fintype.sum_prod_type, trace, trace, Finset.sum_mul_sum]; rfl)
  have iff : ∀ g (X Y : Matrix κ ι (PadicAlgCl l)), Ψ g * X * Φ g⁻¹ = Y ↔ Ψ g * X = Y * Φ g := fun g X Y =>
    ⟨fun e => by rw [← e, Matrix.mul_assoc, ← map_mul]; simp, fun e => by rw [e, Matrix.mul_assoc, ← map_mul]; simp⟩
  obtain ⟨B, b1, b2, b3, b4⟩ := tendsto_trace_mean_sub_powerSum hp hb h hM c0 hc hF hD Θ ⟨fun i j => mul_mem (hΨ.1 _ _) (entry_inv_mem_of_entry_mem hΦ.1 _ _), fun g hg => unitEigenvalues_of_trace_pow_bounded Θ (Fintype.card κ * Fintype.card ι) fun n hn => by
      simp only [tr, map_mul, norm_mul, ← inv_pow, inv_inv]
      simp only [map_pow]
      exact ⟨mul_le_mul (norm_trace_pow_le_card (hΨ.2 g hg) hn) (norm_trace_pow_le_card (unitEigenvalues_inv _ (hΦ.2 g hg)) hn) (norm_nonneg _) (Nat.cast_nonneg _),
        mul_le_mul (norm_trace_pow_le_card (unitEigenvalues_inv _ (hΨ.2 g hg)) hn) (norm_trace_pow_le_card (hΦ.2 g hg) hn) (norm_nonneg _) (Nat.cast_nonneg _)⟩⟩
    ((SubgroupIntertwiners (G0 A) Φ Ψ).map v.toLinearMap) fun w => by
      obtain ⟨X, rfl⟩ := v.surjective w
      rw [Submodule.mem_map_equiv, v.symm_apply_apply]
      exact forall₂_congr fun g _ => (iff g X X).symm.trans (v.injective.eq_iff.symm.trans (by rw [← ht]; rfl))
  refine ⟨B, b1.trans (v.finrank_map_eq _), b2, fun μ => (b3 μ).trans ?_, b4.congr' ?_⟩
  · rw [v.surjective.exists]
    refine exists_congr fun X => ?_
    rw [Submodule.mem_map_equiv, v.symm_apply_apply, v.map_ne_zero_iff, show Θ F *ᵥ v X = _ from ht F X, ← map_smul, v.injective.eq_iff, iff, Matrix.smul_mul]; rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [av2, av2]
    congr 2
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [tr, map_mul, trace_inv_eq_star_trace_of_unitEigenvalues (io := io) Φ (hΦ.2 _ ⟨_, Nat.mul_pos c0 hn, z, (of_fs hz).1, fr_spec hp hb h (of_fs hz)⟩)]; rfl

theorem pr (hM : Mean) (c0 : 1 ≤ c) (hc : ∀ n, 1 ≤ n → (c ∣ n ↔ ∃ g : FractionFieldGaloisGroup A, Deg ka g n)) (hD : Algebra.trdeg ka A = D) {ι : Type} (R : ι → LadicGaloisSystem l A) (hR : ∀ i, (R i).IsNormalizedPureSystem ka kb a) (i j : ι) :
    ∃ B : Multiset (PadicAlgCl l), (∀ x ∈ B, ‖io x‖ = 1) ∧ (i = j → 1 ∈ B) ∧ (∀ μ ∈ B, ∀ k, ∀ z ∈ RationalPointsOfBasicOpen ka kb a (c * k), (R i).tr (c * k) z = μ ^ k * (R j).tr (c * k) z) ∧
      Tendsto (fun k => (c * ((Nat.card ka : ℂ) ^ (c * k)) ^ D)⁻¹ * ∑ z ∈ fs ka kb a (c * k), io ((R i).tr (c * k) z) * star (io ((R j).tr (c * k) z)) - psm (B.map io) k) atTop (𝓝 0) := by
  obtain ⟨F, hF⟩ := (hc c c0).1 dvd_rfl
  have g : ∀ i, (fc ka kb a io F D c).Good (ofS (R i)) := fun i => good_ofSystem_of_pure_weight_zero (F := F) (D := D) hp hb h (hR i).2.2.1 ((hR i).2.2.2 io)
  obtain ⟨B, -, b1, b2, b3⟩ := mn2 hp hb h hM c0 hc hF hD _ _ _ _ (g j) (g i)
  refine ⟨B, b1, ?_, fun μ hμ k z hz => ?_, b3.congr fun k => ?_⟩
  · rintro rfl
    have := (simple_ofSystem (hR i).1).1
    exact (b2 1).2 ⟨1, fun _ _ => by simp, one_ne_zero, by simp⟩
  · obtain ⟨X, x1, x2, x3⟩ := (b2 μ).1 hμ
    have f := fr_spec hp hb h hz
    rw [tr_eq_trace_ofSystem hp hb h (hR i).2.2.1 hz.1 f, tr_eq_trace_ofSystem hp hb h (hR j).2.2.1 hz.1 f]
    exact MonodromyRootsOfUnity.tr_eq (tp2 hb c0 hc hF) (g j) (simple_ofSystem (hR j).1) (g i) (simple_ofSystem (hR i).1) x1 x2 (by rintro rfl; simpa using b1 _ hμ) x3 (de2 hF (deg_of hp hb h hz.1 f))
  · rw [av2]
    congr 2
    refine Finset.sum_congr rfl fun z hz => ?_
    have f := fr_spec hp hb h (of_fs hz)
    rw [tr_eq_trace_ofSystem hp hb h (hR i).2.2.1 (of_fs hz).1 f, tr_eq_trace_ofSystem hp hb h (hR j).2.2.1 (of_fs hz).1 f]; rfl
end PadicSections.G.ProductMeanLimit
