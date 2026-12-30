import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Equivariance
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem near_mul {a b : ℂ} {A B : ℝ} (ha : ‖a - 1‖ ≤ Real.exp A - 1) (hb : ‖b - 1‖ ≤ Real.exp B - 1) :
    ‖a * b - 1‖ ≤ Real.exp (A + B) - 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  have := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [e, Real.exp_add]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul]; nlinarith
theorem norm_multiset_prod_sub_one_le (s : Multiset ℂ) {A : ℝ} (h : ∀ a ∈ s, ‖a - 1‖ ≤ Real.exp A - 1) :
    ‖s.prod - 1‖ ≤ Real.exp (s.card * A) - 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact near_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem poly_near {Q : Polynomial ℂ} {d : ℕ} {x : ℂ} {y : ℝ} (h0 : Q.eval 0 = 1) (hd : Q.natDegree ≤ d)
    (hy0 : 0 ≤ y) (hy : y < 1) (hr : ∀ r, Q.eval r = 0 → ‖x‖ ≤ y * ‖r‖) :
    Q.eval x ≠ 0 ∧ ‖Q.eval x - 1‖ ≤ Real.exp (d * y) - 1 := by
  have hr0 : ∀ r ∈ Q.roots, Q.eval r = 0 ∧ r ≠ 0 := fun r h =>
    ⟨Polynomial.isRoot_of_mem_roots h, fun e => by
      have : Q.eval r = 0 := Polynomial.isRoot_of_mem_roots h
      rw [e, h0] at this; exact one_ne_zero this⟩
  constructor
  · intro h
    have : x = 0 := norm_eq_zero.1 (by nlinarith [hr x h, norm_nonneg x])
    rw [this, h0] at h; exact one_ne_zero h
  have e : Q.eval x = (Q.roots.map fun r => 1 - x / r).prod := by
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots] at h0 ⊢
    refine Eq.trans ?_ ((congrArg (· * (Q.roots.map fun r => 1 - x / r).prod) h0).trans (one_mul _))
    rw [mul_assoc, ← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun r h => ?_
    have := (hr0 r h).2
    field_simp; ring
  rw [e]
  refine (norm_multiset_prod_sub_one_le _ (A := y) fun a ha => ?_).trans ?_
  · obtain ⟨r, h, rfl⟩ := Multiset.mem_map.1 ha
    rw [sub_sub_cancel_left, norm_neg, norm_div]
    exact (div_le_of_le_mul₀ (norm_nonneg _) hy0 (hr r (hr0 r h).1)).trans
      (by linarith [Real.add_one_le_exp y])
  · have : ((Q.roots.map fun r => 1 - x / r).card : ℝ) ≤ d := by
      rw [Multiset.card_map]; exact_mod_cast Q.card_roots'.trans hd
    gcongr
theorem hasProd_inv {V : Type} {a : V → ℂ} {u : V → ℝ} (hu : Summable u) (h : ∀ v, ‖a v - 1‖ ≤ u v)
    (h0 : ∀ v, a v ≠ 0) : Multipliable a ∧ ∏' v, a v ≠ 0 ∧ HasProd (fun v => (a v)⁻¹) (∏' v, a v)⁻¹ := by
  have hs : Summable fun v => ‖a v - 1‖ := hu.of_nonneg_of_le (fun _ => norm_nonneg _) h
  have h1 : Multipliable a := by simpa using multipliable_one_add_of_summable hs
  have h2 : ∏' v, a v ≠ 0 := by
    simpa using tprod_one_add_ne_zero_of_summable (f := fun v => a v - 1) (by simpa using h0) hs
  refine ⟨h1, h2, ?_⟩
  have := Filter.Tendsto.inv₀ h1.hasProd h2
  simpa only [HasProd, Finset.prod_inv_distrib] using this
theorem summable_residueCard_rpow_neg_two : Summable fun v : Pf F S0 => qv v.1 ^ (-2 : ℝ) :=
  summable_residueCard_rpow_neg_subtype (fun v => v ∉ S0) one_lt_two
theorem euler_poly {r : Pf F S0 → ℕ} (hr : ∀ v, r v ≤ n) {d : ℕ} {Q : ∀ v, Fin (r v) → Polynomial ℂ}
    {z : ∀ v, Fin (r v) → ℂ} (hz : ∀ v i, 5 / 2 ≤ (z v i).re) (hQ : ∀ v i, ∃ θ : ℝ, θ < 1 / 2 ∧
      (Q v i).eval 0 = 1 ∧ (Q v i).natDegree ≤ d ∧ ∀ x, (Q v i).eval x = 0 → qv v.1 ^ (-θ) ≤ ‖x‖) :
    (∀ v, ∏ i, (Q v i).eval ((qv v.1 : ℂ) ^ (-z v i)) ≠ 0) ∧
      Multipliable fun v => (∏ i, (Q v i).eval ((qv v.1 : ℂ) ^ (-z v i)))⁻¹ := by
  have hy : ∀ v : Pf F S0, 0 ≤ qv v.1 ^ (-2 : ℝ) ∧ qv v.1 ^ (-2 : ℝ) < 1 := fun v =>
    ⟨(Real.rpow_pos_of_pos (residueCard_pos₃ _) _).le, Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₇ _) (by norm_num)⟩
  have h1 := fun v i => (hQ v i).elim fun θ h => poly_near (x := (qv v.1 : ℂ) ^ (-z v i)) h.2.1 h.2.2.1
    (hy v).1 (hy v).2 fun x hx => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2.2.2 x hx) (hy v).1)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), ← Real.rpow_add (residueCard_pos₃ _), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ _).le (by linarith [h.1, hz v i])
  have h2 := fun v => Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h1 v i).1
  refine ⟨h2, (hasProd_inv (summable_residueCard_rpow_neg_two.mul_left (n * d * Real.exp (n * d))) (fun v => ?_) h2).2.2.multipliable⟩
  refine (norm_multiset_prod_sub_one_le _ (A := d * qv v.1 ^ (-2 : ℝ)) fun a ha => ?_).trans ?_
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact (h1 v i).2
  obtain ⟨y0, y1⟩ := hy v
  generalize qv v.1 ^ (-2 : ℝ) = y at y0 y1
  have : (r v : ℝ) ≤ n := by exact_mod_cast hr v
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have t0 : 0 ≤ (n : ℝ) * d * y := by positivity
  have t1 : Real.exp (r v * (d * y)) ≤ Real.exp (n * d * y) := by rw [mul_assoc]; gcongr
  have t2 : Real.exp (n * d * y) ≤ Real.exp (n * d) :=
    Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) y1.le)
  have t3 := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (n * d * y)) (Real.exp_pos (n * d * y)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at t3
  nlinarith [mul_le_mul_of_nonneg_left t2 t0]
variable {T : Finset (Pf F S0)} {b0 ς : ℝ} {sg : ℤ} {ℓ : Pf F S0 → ℂ → ℂ}
theorem ell_inv (h : SymFac T b0 sg ℓ) {s : ℂ} (hs : b0 + 1 < sg * s.re) :
    (∀ v, ℓ v s ≠ 0) ∧ ∏' v, ℓ v s ≠ 0 ∧ HasProd (fun v => (ℓ v s)⁻¹) (∏' v, ℓ v s)⁻¹ := by
  obtain ⟨C, hC⟩ := h.2.2
  exact ⟨fun v => (hC v s hs).1, (hasProd_inv (summable_residueCard_rpow_neg_two.mul_left C) (fun v => (hC v s hs).2)
    fun v => (hC v s hs).1).2⟩
theorem ell_line (h : SymFac T b0 sg ℓ) (hsg : sg = 1 ∨ sg = -1) (hς : b0 + 1 < ς) :
    Measurable (fun τ : ℝ => ∏' v, ℓ v (sg * ς + τ * Complex.I)) ∧
      ∃ K, ∀ τ : ℝ, ‖∏' v, ℓ v (sg * ς + τ * Complex.I)‖ ≤ K := by
  obtain ⟨C, hC⟩ := h.2.2
  have hl : ∀ τ : ℝ, b0 + 1 < (sg : ℝ) * ((sg : ℂ) * ς + τ * Complex.I).re := fun τ => by
    rwa [line_re hsg]
  have hp := fun τ => (hasProd_inv (summable_residueCard_rpow_neg_two.mul_left C) (fun v => (hC v _ (hl τ)).2)
    fun v => (hC v _ (hl τ)).1).1.hasProd
  constructor
  · refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Pf F S0)))
      (f := fun S (τ : ℝ) => ∏ v ∈ S, ℓ v (sg * ς + τ * Complex.I)) (fun S => Continuous.measurable
        (continuous_finsetProd _ fun v _ => (h.2.1 v).continuousOn.comp_continuous (by fun_prop) hl))
      (tendsto_pi_nhds.2 hp)
  · obtain ⟨K, hK⟩ := prod_bdd (B := fun v : Pf F S0 => 1 + |C * qv v.1 ^ (-2 : ℝ)|)
      (fun v => by positivity) (summable_residueCard_rpow_neg_two.mul_left C).abs (.of_forall fun _ => le_rfl)
    refine ⟨K, fun τ => le_of_tendsto' (Filter.Tendsto.norm (hp τ)) fun S => ?_⟩
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_).trans (hK S)
    have := norm_add_le (1 : ℂ) (ℓ v (sg * ς + τ * Complex.I) - 1)
    rw [add_sub_cancel, norm_one] at this
    linarith [(hC v _ (hl τ)).2, le_abs_self (C * qv v.1 ^ (-2 : ℝ))]
theorem gauss_int (x : ℝ) {u : ℝ} (hu : 0 < u) {g : ℝ → ℂ} (hg : Measurable g) {C k : ℝ}
    (h : ∀ τ, ‖g τ‖ ≤ C * (1 + |τ|) ^ k) : Integrable fun τ : ℝ =>
      Complex.exp ((x + τ * Complex.I) ^ 2) * (u : ℂ) ^ (x + τ * Complex.I : ℂ) * g τ := by
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (u ^ x * (|C| * Real.exp (x ^ 2 + k ^ 2 / 2)))).mono' ((Continuous.measurable
      (Continuous.mul (by fun_prop) (Continuous.const_cpow (by fun_prop) (Or.inl hu')))).mul
      hg).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
  have h1 : (1 + |τ|) ^ k ≤ Real.exp (|τ| * |k|) := by
    rw [Real.exp_mul]
    exact (Real.rpow_le_rpow_of_exponent_le (by simp) (le_abs_self k)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |τ|]) (abs_nonneg k))
  have h2 : ‖g τ‖ ≤ |C| * Real.exp (|τ| * |k|) :=
    (h τ).trans (mul_le_mul (le_abs_self C) h1 (by positivity) (abs_nonneg C))
  have h3 : Real.exp (x ^ 2 - τ ^ 2) * Real.exp (|τ| * |k|) ≤
      Real.exp (x ^ 2 + k ^ 2 / 2) * Real.exp (-(1 / 2) * τ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (|τ| - |k|), sq_abs τ, sq_abs k])
  have h4 : (((x : ℂ) + τ * Complex.I) ^ 2).re = x ^ 2 - τ ^ 2 := by simp [sq]
  rw [norm_mul, norm_mul, Complex.norm_exp, h4, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  calc _ ≤ Real.exp (x ^ 2 - τ ^ 2) * u ^ x * (|C| * Real.exp (|τ| * |k|)) := by gcongr
    _ = u ^ x * |C| * (Real.exp (x ^ 2 - τ ^ 2) * Real.exp (|τ| * |k|)) := by ring
    _ ≤ u ^ x * |C| * (Real.exp (x ^ 2 + k ^ 2 / 2) * Real.exp (-(1 / 2) * τ ^ 2)) := by gcongr
    _ = _ := by ring
end SymplecticTransfer.AbstractUnfolding
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {ℒ : LT S0 n}
  {φ : Datum F S0 n b0} {M : Mps ψ n}
theorem reg_mono {L : LocalFactorsTheory.LocalLFactorData} {x y : ℝ} (h : L.Reg x) (hxy : x ≤ y) : L.Reg y :=
  ⟨fun j => by linarith [h.1 j], fun j => ⟨(h.2 j).1,
    (h.2 j).2.trans_le (Real.rpow_le_rpow_of_exponent_le (h.2 j).1.le hxy)⟩⟩
theorem iL_euler_product (hL : LBasic ψ m σ0 ℒ) {σ 𝒲} (hT : InT ψ m σ0 σ) (hC : IsComp ψ m σ 𝒲) {s : ℂ}
    (hs : b0 + 5 / 2 ≤ s.re) :
    ((∀ v, iL ℒ (𝒲 v) (φ.fam v) (fun i => s + φ.z v i) ≠ 0) ∧
      Multipliable fun v => (iL ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i)⁻¹) ∧
    (∀ v, iLd ℒ (𝒲 v) (φ.fam v) (fun i => s - φ.z v i) ≠ 0) ∧
      Multipliable fun v => (iLd ℒ (𝒲 v) (φ.fam v) fun i => s - φ.z v i)⁻¹ := by
  have hr : ∀ v, (φ.fam v).β.r ≤ n := fun v => by
    simpa using Fintype.card_le_of_surjective _ (φ.fam v).β.surj
  have hd : ∀ v i, (2 * n + 1) * Fintype.card ((φ.fam v).β.B i) ≤ (2 * n + 1) * n := fun v i =>
    Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
  constructor
  · refine euler_poly hr (d := (2 * n + 1) * n) (fun v i => ?_) fun v i => ?_
    · rw [Complex.add_re]; linarith [(abs_le.1 (φ.bd v i)).1]
    · obtain ⟨θ, h1, h2⟩ := hL σ 𝒲 hT hC v
      obtain ⟨a, b, c⟩ := (h2 _ i ((φ.fam v).δ i)).2.1 _ (Or.inl rfl)
      exact ⟨θ, h1, a, b.trans (hd v i), c⟩
  · refine euler_poly hr (d := (2 * n + 1) * n) (fun v i => ?_) fun v i => ?_
    · rw [Complex.sub_re]; linarith [(abs_le.1 (φ.bd v i)).2]
    · obtain ⟨θ, h1, h2⟩ := hL σ 𝒲 hT hC v
      obtain ⟨a, b, c⟩ := (h2 _ i ((φ.fam v).δ i)).2.1 _ (Or.inr rfl)
      exact ⟨θ, h1, a, b.trans (hd v i), c⟩
theorem eps_one (hL : LBasic ψ m σ0 ℒ) {σ 𝒲} (hT : InT ψ m σ0 σ) (hC : IsComp ψ m σ 𝒲)
    (ho : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v)) :
    ∀ᶠ v in cofinite, ∀ z, eps ℒ (𝒲 v) (φ.fam v) z = 1 := by
  filter_upwards [ho, hC.2.1, φ.unr] with v h1 h2 h3 z
  obtain ⟨θ, -, h⟩ := hL σ 𝒲 hT hC v
  refine Finset.prod_eq_one fun i _ => ?_
  obtain ⟨a, ha⟩ := (φ.fam v).β.surj i
  obtain ⟨e1, e2⟩ := (h _ i ((φ.fam v).δ i)).2.2 h1.2 h1.1 h2 (Fintype.card_eq_one_iff.2
    ⟨⟨a, ha⟩, fun b => Subtype.ext (h3.1 (b.2.trans ha.symm))⟩) (h3.2 i)
  simp [e1, e2]
theorem exists_fin {V : Type} {p : V → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ S : Finset V, ∀ v ∉ S, p v :=
  ⟨(eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩
theorem pure36 (pk : LocalPack ψ m σ0 ℒ φ M) (hn : 1 ≤ n) (hb : 0 ≤ b0) (hL : LBasic ψ m σ0 ℒ)
    (hN : Nice ψ m σ0 ℒ φ) {σ 𝒲} (hT : InT ψ m σ0 σ) (hC : IsComp ψ m σ 𝒲)
    (ho : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v)) {ς u : ℝ} (hς : b0 + n + 1 < ς) (hu : 0 < u)
    {ZA ZB R : Pf F S0 → ℂ → ℂ} (hR : ∀ v, LocalFactorsTheory.IsLaurentPolynomialInPower (qv v.1) (R v)) (hR1 : ∀ᶠ v in cofinite, R v = 1)
    (hA : ∀ v (s : ℂ), b0 + 1 < s.re → pk.ℓA v s * ZA v s *
      iL ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) = R v s)
    (hB : ∀ v (s : ℂ), b0 + 1 < -s.re → pk.ℓB v s * ZB v s *
      iLd ℒ (𝒲 v) (φ.fam v) (fun i => 1 / 2 - s - φ.z v i) =
      pk.c 𝒲 v * eps ℒ (𝒲 v) (φ.fam v) (fun i => s + 1 / 2 + φ.z v i) * R v s) :
    ∫ τ : ℝ, Complex.exp ((ς + τ * Complex.I) ^ 2) * (u : ℂ) ^ (ς + τ * Complex.I : ℂ) *
      (∏' v, pk.ℓA v (ς + τ * Complex.I)) * ∏' v, ZA v (ς + τ * Complex.I) =
    ∫ τ : ℝ, Complex.exp ((-ς + τ * Complex.I) ^ 2) * (u : ℂ) ^ (-ς + τ * Complex.I : ℂ) *
      LocalFactorsTheory.localGammaFactorProduct φ.LR φ.LRd φ.eR (-ς + τ * Complex.I + 1 / 2) * (∏' v, pk.ℓB v (-ς + τ * Complex.I)) *
      ∏' v, ZB v (-ς + τ * Complex.I) := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨Λ, Λd, h1, h2, h3⟩ := hN σ 𝒲 hT hC
  obtain ⟨c1, c2⟩ := pk.hc σ 𝒲 hT hC
  have hfin := ((eps_one (φ := φ) hL hT hC ho).and c1).and hR1
  obtain ⟨S, off⟩ := exists_fin hfin
  let P0 : Pf F S0 → ℂ → ℂ := fun v s => iL ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i
  let P : Pf F S0 → ℂ → ℂ := fun v s => if P0 v s = 0 then 1 else P0 v s
  let Pd : Pf F S0 → ℂ → ℂ := fun v s => iLd ℒ (𝒲 v) (φ.fam v) fun i => s - φ.z v i
  let ε : Pf F S0 → ℂ → ℂ := fun v s => eps ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i
  have Pne : ∀ v s, P v s ≠ 0 := fun v s => by
    by_cases h : P0 v s = 0 <;> simp [P, h]
  have eu := fun (s : ℂ) (hs : s.re = ς + 1 / 2) => iL_euler_product (φ := φ) hL hT hC (s := s) (by linarith)
  have Peq : ∀ s : ℂ, s.re = ς + 1 / 2 → ∀ v, P v s = P0 v s := fun s hs v => if_neg ((eu s hs).1.1 v)
  have hq : ∀ j, 1 < φ.LR.q j := fun j => (φ.reg.1.2 j).1
  have lR := fun v : Pf F S0 => LocalFactorsTheory.laurentEntire (qv v.1) (R v) (one_lt_residueCard₇ v.1) (hR v)
  have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  obtain ⟨A, B, -, -, E⟩ := LocalFactorsTheory.contourShiftIdentity_holds (Pf F S0) ς S P Pd ε R (fun v s => R v s * (P v (s + 1 / 2))⁻¹)
    (fun v s => pk.c 𝒲 v * ε v (s + 1 / 2) * (Pd v (1 - (s + 1 / 2)))⁻¹ * R v s) (pk.c 𝒲) φ.LR φ.LRd φ.eR Λ
    (fun s => ∏' v, (P0 v s)⁻¹) (fun s => ∏' v, (Pd v s)⁻¹) (fun s => Complex.exp (s ^ 2) * (u : ℂ) ^ s)
    (fun s => Complex.exp (s ^ 2) * (u : ℂ) ^ s * (Λ (s + 1 / 2) * φ.LR.inv (s + 1 / 2)) * ∏ v ∈ S, R v s)
    { pos := by linarith
      reg := reg_mono φ.reg.1 (by linarith)
      euler := fun s hs => ⟨fun v => Pne v s, by simpa only [Peq s hs] using (eu s hs).1.2.hasProd⟩
      euler_product_dual := fun s hs => (eu s hs).2.2.hasProd
      entire := h1
      bdd := h2
      defΛ := fun s hs => (((h3 s).1 (by linarith)).1).trans (mul_comm _ _)
      fe := fun s hs => by
        rw [(h3 s).2, ((h3 (1 - s)).1 (by rw [Complex.sub_re, hs, Complex.one_re]; linarith)).2,
          finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
            by_contra hc; exact hv ((off v hc).1.1 _), mul_comm (φ.LRd.inv _)⁻¹]
      off := fun v hv => ⟨funext fun s => (off v hv).1.1 _, (off v hv).1.2, (off v hv).2⟩
      cprod := by
        rw [← c2, finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by
          by_contra hc; exact hv (off v hc).1.2]
      RemainderEntire := fun v => (lR v).1
      R_periodic := fun v => ⟨_, div_pos (by positivity) (Real.log_pos (one_lt_residueCard₇ v.1)), (lR v).2.1⟩
      defR := fun v => Set.countable_empty.mono fun s hs => hs
        (mul_div_cancel_right₀ _ (inv_ne_zero (Pne v _))).symm
      zetaIdentity := fun v => Set.countable_empty.mono fun s hs => hs (by
        rw [div_inv_eq_mul, mul_comm (R v s), mul_assoc, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
          mul_inv_cancel_left₀ (Pne v _)])
      H_entire := ((Differentiable.mul (by fun_prop) (Differentiable.const_cpow differentiable_id
        (Or.inl hu'))).mul ((h1.comp (by fun_prop)).mul ((φ.LR.inv_diff hq).comp (by fun_prop)))).mul
        (Differentiable.fun_finsetProd fun v _ => (lR v).1)
      defH := ⟨∅, fun _ _ => rfl⟩
      hbd := LocalFactorsTheory.h_main ς u hu }
  refine (integral_congr_ae (A.mono fun τ h => ?_)).trans (E.trans (integral_congr_ae (B.mono fun τ h => ?_)))
  · set s : ℂ := ς + τ * Complex.I with hs
    have hre : s.re = ς := by simp [hs]
    have hre' : (s + 1 / 2).re = ς + 1 / 2 := by simp [hs]
    obtain ⟨l1, l2, l3⟩ := ell_inv pk.hA (s := s) (by rw [hre]; push_cast; linarith)
    have e : (fun v => ZA v s) = fun v => (pk.ℓA v s)⁻¹ * (R v s * (P v (s + 1 / 2))⁻¹) := funext fun v => by
      rw [Peq _ hre', ← hA v s (by linarith), mul_inv_cancel_right₀ ((eu _ hre').1.1 v),
        inv_mul_cancel_left₀ (l1 v)]
    show _ * _ * _ * ∏' v, ZA v s = _ * _ * _
    rw [e, (l3.mul h.1.hasProd).tprod_eq, mul_assoc, mul_inv_cancel_left₀ l2]
  · set s : ℂ := -ς + τ * Complex.I with hs
    have hre : s.re = -ς := by simp [hs]
    have e0 : 1 - (s + 1 / 2) = 1 / 2 - s := by ring
    have hre' : (1 / 2 - s).re = ς + 1 / 2 := by simp [hs]; ring
    obtain ⟨l1, l2, l3⟩ := ell_inv pk.hB (s := s) (by rw [hre]; push_cast; linarith)
    have e : (fun v => ZB v s) = fun v => (pk.ℓB v s)⁻¹ *
        (pk.c 𝒲 v * ε v (s + 1 / 2) * (Pd v (1 - (s + 1 / 2)))⁻¹ * R v s) := funext fun v => by
      rw [e0, mul_right_comm (_ * ε v _), ← hB v s (by linarith), mul_inv_cancel_right₀ ((eu _ hre').2.1 v),
        inv_mul_cancel_left₀ (l1 v)]
    show _ * _ * _ * _ = _ * _ * _ * _ * ∏' v, ZB v s
    rw [e, (l3.mul h.1.hasProd).tprod_eq, mul_assoc _ (∏' v, pk.ℓB v s), mul_inv_cancel_left₀ l2]
end SymplecticTransfer.AbstractUnfolding
end
end
