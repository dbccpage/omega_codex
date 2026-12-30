import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.IdentityTheorem
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  {δ δ' : Kˣ →ₜ* Rˣ} {m : Emb p K → ℤ} {k : Emb p K → ℕ}

def ord (u : Kˣ) : ℤ := (Algebra.norm ℚ_[p] (u : K)).valuation
theorem ord_mul (a b : Kˣ) : ord (a * b) = ord a + ord b := by
  rw [ord, Units.val_mul, map_mul]; exact Padic.valuation_mul (by simp) (by simp)
theorem ord_recip (w : weil K) : ord (recip w) = deg w.1 := neg_injective (zpow_right_injective₀ (one_pos.trans (one_lt_p p)) (one_lt_p p).ne' (by
  beta_reduce; rw [ord, ← Padic.norm_eq_zpow_neg_valuation (by simp), algNorm_recip]; simp))
theorem ord_eq_zero {u : Kˣ} : ord u = 0 ↔ ‖(u : K)‖ = 1 := by
  obtain ⟨w, rfl⟩ := recip_surjective u
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne', norm_recip, ord_recip,
    zpow_eq_one_iff_right₀ (by simp) (one_lt_p p).ne', neg_eq_zero]

variable (K) in
def P : Kˣ := .mk0 p (NeZero.ne _)
@[simp] theorem P_val : (P K : K) = p := rfl
theorem ord_P : ord (P K) = Module.finrank ℚ_[p] K := by rw [ord, P_val, ← map_natCast (algebraMap ℚ_[p] K), Algebra.norm_algebraMap]; simp
theorem ord_pow (u : Kˣ) (n : ℕ) : ord (u ^ n) = n * ord u := by simp [ord]

variable (K) in
structure Val where
  ϖ : Kˣ
  v : Kˣ → ℤ
  pos : 0 < ord ϖ
  one : v ϖ = 1
  mul : ∀ a b, v (a * b) = v a + v b
  near : ∀ᶠ a in 𝓝 1, v a = 0
  unit : ∀ a, ‖(a / ϖ ^ v a).1‖ = 1

instance : Nonempty (Val K) := by
  obtain ⟨Φ, pos, h⟩ := exists_isFrob K
  simp only [← ord_recip] at pos h
  choose v hv using (recip_surjective.forall (p := fun u : Kˣ => ord (recip Φ) ∣ ord u)).2 h
  refine ⟨_, v, pos, mul_left_cancel₀ pos.ne' (by rw [← hv, mul_one]), fun a b => mul_left_cancel₀ pos.ne' (by rw [mul_add, ← hv, ← hv, ← hv, ord_mul]),
    (LocalCharacterWeights.eventually_norm p K).mono fun a h => mul_left_cancel₀ pos.ne' (by rw [← hv, ord_eq_zero.2 h, mul_zero]), fun a => ord_eq_zero.1 ?_⟩
  have e := ord_mul (a / recip Φ ^ v a) (recip Φ ^ v a)
  have z : ord (recip Φ ^ v a) = v a * ord (recip Φ) := map_zsmul (AddMonoidHom.mk' (fun u : Additive Kˣ => ord u.toMul) fun _ _ => ord_mul _ _) (v a) (.ofMul (recip Φ))
  rw [div_mul_cancel] at e; linarith [hv a]

variable (R) in
irreducible_def X (m : Emb p K → ℤ) : Kˣ →ₜ* Rˣ := ∏ σ, LocalCharacterWeights.char R σ ^ m σ
theorem X_val (u) : (X R m u : R) = algebraMap _ R (mono m u) := by let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) R; rw [X_def]; exact LocalCharacterWeights.coe_prod_char m u
theorem X_add (m') : X R (m + m') = X R m * X R m' := by simp only [X_def, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
theorem X_sub (m') : X R (m - m') = X R m / X R m' := by rw [eq_div_iff_mul_eq', ← X_add, sub_add_cancel]
theorem X_P : (X C m (P K) : C) = p ^ ∑ σ, m σ := by
  simp only [X_val, mono, P_val, map_natCast, map_prod, map_zpow₀]
  induction (Finset.univ : Finset (Emb p K)) using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (norm_ne_zero_iff.1 (by simp [norm_p, NeZero.ne]))]

variable (K R) in
theorem exists_abs : ∃ δ : Kˣ →ₜ* Rˣ, ∀ u, (δ u : R) = algebraMap _ R (absK u) := by
  let f : Kˣ →* (PadicAlgCl p)ˣ := .mk' (fun u => .mk0 (p : PadicAlgCl p) (NeZero.ne _) ^ (-ord u)) fun a b => by rw [ord_mul, neg_add, zpow_add]
  have c := continuous_of_continuousAt_one f (EventuallyEq.continuousAt (y := 1) ((LocalCharacterWeights.eventually_norm p K).mono fun u h => by simp [f, ord_eq_zero.2 h]))
  exact ⟨push _ (continuous_algebraMap (PadicAlgCl p) R) ⟨f, c⟩, fun u => congrArg (algebraMap _ R) (Units.val_zpow_eq_zpow_val _ _)⟩
variable (K R) in
def Abs : Kˣ →ₜ* Rˣ := (exists_abs K R).choose
theorem Abs_val (u) : (Abs K R u : R) = algebraMap _ R (absK u) := (exists_abs K R).choose_spec u
theorem wt_Abs (σ : Emb p K) : wt (Abs K R) σ = 0 := wt_of_unramified (fun u h => Units.ext (by rw [Abs_val, absK, ← ord, ord_eq_zero.2 h]; simp)) σ
theorem wt_X (σ) : wt (X R m) σ = m σ := by let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) R; rw [X_def]; exact wt_prod_char m σ
theorem wt_mul' (σ : Emb p K) : wt ⇑(δ * δ') σ = wt δ σ + wt δ' σ := letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) R; wt_mul δ δ' σ
theorem mul_val (u) : ((δ * δ') u : R) = δ u * δ' u := rfl

theorem shift_iff : Shift k δ' δ ↔ δ' = δ * X R (k ·) := by simp only [Shift, DFunLike.ext_iff, Units.ext_iff, mul_val, X_val, mono, zpow_natCast]
theorem exists_down (δ : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) : ∃ δ', Shift k δ δ' := ⟨_, shift_iff.2 (div_mul_cancel _ _).symm⟩
theorem exists_up (δ : Kˣ →ₜ* Rˣ) (k : Emb p K → ℕ) : ∃ δ', Shift k δ' δ := ⟨_, shift_iff.2 rfl⟩

variable {δ δ' : Kˣ →ₜ* Cˣ}
theorem shift_P (h : Shift k δ' δ) : (δ' (P K) : C) = δ (P K) * p ^ ∑ σ, k σ := by rw [h]; simp [Finset.prod_pow_eq_pow_sum]
theorem avoids0 : Avoids δ (mono m) ↔ δ ≠ X C m := by simp [avoids_iff, DFunLike.ext_iff, Units.ext_iff, X_val, sub_eq_zero]
theorem avoids2 : Avoids δ (mono m * absK) ↔ δ ≠ X C m * Abs K C := by simp [avoids_iff, DFunLike.ext_iff, Units.ext_iff, X_val, Abs_val, sub_eq_zero]

theorem pos_iff {σ : Emb p K} {n : ℤ} (h : wt δ σ = n) : Pos δ σ ↔ 0 < n := by
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective
  simp only [Pos, h, ← Int.cast_natCast (R := C), Int.cast_inj]
  exact ⟨by omega, fun _ => ⟨n.toNat, by omega⟩⟩
theorem pos_iff_exponent_pos {σ} (h : δ = X C m) : Pos δ σ ↔ 0 < m σ := pos_iff (by rw [h, wt_X])
theorem pos2 {σ} (h : δ = X C m * Abs K C) : Pos δ σ ↔ 0 < m σ := pos_iff (by rw [h, wt_mul', wt_X, wt_Abs, add_zero])

theorem exists_pow_mem {u : K} (h : ‖u‖ = 1) {s : Set K} (hs : s ∈ 𝓝 1) : ∃ n > 0, u ^ n ∈ s := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨n, h1, h2⟩ := (((mapClusterPt_one_atTop_pow (⟨u, by simpa using h⟩ : Metric.sphere (0 : K) 1)).frequently
    (continuous_subtype_val.continuousAt.eventually_mem hs)).and_eventually (eventually_gt_atTop 0)).exists
  exact ⟨n, h2, h1⟩

theorem val_mem_bot (w : ∀ σ, wt δ σ = m σ) {u : Kˣ} (h : ‖(u : K)‖ = 1) : (δ u : C) ∈ (⊥ : Subalgebra (PadicAlgCl p) C) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have e := (wt_eq_int_iff δ m).1 w
  rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at e
  obtain ⟨n, n0, hn⟩ := exists_pow_mem h e
  have i : IsIntegral (PadicAlgCl p) (δ u : C) := .of_pow n0 (by rw [← Units.val_pow_eq_pow_val, ← map_pow, hn (u ^ n) rfl]; exact isIntegral_algebraMap)
  exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))

variable (C) in
def U1 : Subgroup Cˣ where
  carrier := {u | ‖(u : C) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' {a b} (h : ‖(a : C) - 1‖ < 1) (k : _ < (1 : ℝ)) := by
    change ‖(a : C) * b - 1‖ < 1
    rw [show (a : C) * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_mul]; nlinarith [norm_nonneg ((a : C) - 1)])
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)))
  inv_mem' {a} (h : ‖(a : C) - 1‖ < 1) := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq (norm_one (α := C)).symm).ne
    rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
    change _ < (1 : ℝ); rwa [← mul_one ‖_‖, ← this, ← norm_mul, sub_mul, a.inv_mul, one_mul, norm_sub_rev, this]

variable (p C) in
def Close : Subgroup Cˣ := U1 C ⊔ (Units.map (algebraMap (PadicAlgCl p) C).toMonoidHom).range

theorem mem_close {β : Cˣ} {c : PadicAlgCl p} (h : ‖β + algebraMap _ C c‖ < ‖(β : C)‖) : β ∈ Close p C := by
  have c0 : -c ≠ 0 := neg_ne_zero.2 fun e => by simp [e] at h
  refine Subgroup.mem_sup.2 ⟨_, inv_mem_iff.1 ?_, _, ⟨.mk0 _ c0, rfl⟩, div_mul_cancel _ _⟩
  change _ < (1 : ℝ)
  rw [← div_lt_one (by simp), ← norm_div, ← norm_neg] at h
  refine lt_of_eq_of_lt (congrArg norm ?_) h; simp; field_simp; ring

theorem close_pow {β : Cˣ} (h : β ∈ Close p C) : ∃ n > 0, ∀ d, n ∣ d → ∃ j : ℤ, ‖(β : C) ^ d / p ^ j - 1‖ < 1 := by
  obtain ⟨u, hu, _, ⟨c, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 h
  obtain ⟨K, _, x, e⟩ : ∃ (K : PField p) (_ : FiniteDimensional ℚ_[p] K) (x : Kˣ), x.1.1 = c :=
    ⟨_, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c.1), .mk0 (IntermediateField.AdjoinSimple.gen _ _)
      fun h => c.ne_zero (congrArg Subtype.val h), rfl⟩
  have o := ord_mul (x ^ Module.finrank ℚ_[p] K / P K ^ ord x) (P K ^ ord x)
  have z : ord (P K ^ ord x) = ord x * ord (P K) := map_zsmul (AddMonoidHom.mk' (fun u : Additive Kˣ => ord u.toMul) fun _ _ => ord_mul _ _) (ord x) (.ofMul (P K))
  rw [div_mul_cancel, ord_pow, z, ord_P, mul_comm, right_eq_add] at o
  obtain ⟨n, n0, hn⟩ := exists_pow_mem (ord_eq_zero.1 o) (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨f, f1, f2⟩ : ∃ f : K →+* C, (∀ a, ‖f a‖ = ‖a‖) ∧ f x = algebraMap _ C c.1 :=
    ⟨(algebraMap (PadicAlgCl p) C).comp K.val, fun a => norm_algebraMap' C a.1, congrArg (algebraMap _ C) e⟩
  rw [mem_ball_iff_norm, ← f1, map_sub, map_one] at hn
  refine ⟨_, mul_pos (Module.finrank_pos (R := ℚ_[p]) (M := K)) n0, fun d ⟨r, hr⟩ => ⟨ord x * n * r, ?_⟩⟩
  have : _ < (1 : ℝ) := (U1 C).mul_mem (pow_mem hu d) ((U1 C).pow_mem (x := .map f.toMonoidHom ((x ^ Module.finrank ℚ_[p] K / P K ^ ord x) ^ n)) hn r)
  simpa [hr, f2, pow_mul, zpow_mul, mul_pow, div_pow, mul_div_assoc] using this

variable (K) in
theorem exists_ext {n : ℕ} (n0 : 0 < n) : ∃ (K' : PField p) (_ : FiniteDimensional ℚ_[p] K'), K ≤ K' ∧ Module.finrank ℚ_[p] K * n ∣ Module.finrank ℚ_[p] K' := by
  have N0 := mul_pos (Module.finrank_pos (R := ℚ_[p]) (M := K)) n0
  generalize _ * n = N at *
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) N0
  obtain ⟨K', _, le, m⟩ : ∃ (K' : PField p) (_ : FiniteDimensional ℚ_[p] K'), K ≤ K' ∧ x ∈ K' :=
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
    ⟨K ⊔ .adjoin _ {x}, inferInstance, le_sup_left, le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self _ x)⟩
  refine ⟨K', ‹_›, le, ?_⟩
  rw [← Int.natCast_dvd_natCast, ← ord_P, ord, P_val, ← show (⟨x, m⟩ : K') ^ N = p from Subtype.ext hx, map_pow, Padic.valuation_pow]
  exact dvd_mul_right _ _

theorem card_emb : Fintype.card (Emb p K) = Module.finrank ℚ_[p] K := AlgHom.card _ _ _

theorem exists_two [HasQuad K] : ∃ σ τ : Emb p K, τ ≠ σ := by
  obtain ⟨w, e⟩ := recip_surjective (P K)
  obtain ⟨r, h⟩ := even_deg w
  rw [← ord_recip, e, ord_P] at h
  have := Module.finrank_pos (R := ℚ_[p]) (M := K)
  exact exists_comm.1 (Fintype.exists_pair_of_one_lt_card (by rw [card_emb]; omega))

end ArtinSoluble.L.Blk.BlockBundleRank
