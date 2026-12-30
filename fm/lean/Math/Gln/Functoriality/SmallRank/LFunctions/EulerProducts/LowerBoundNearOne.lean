import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.FamiliesAndTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
section
open Filter Topology
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer (iSym)
def SymmetricSquareLowerBound₂ {ι : Type} {n : ℕ} (q : ι → ℝ) (y : ι → Fin n → ℂ) : Prop := ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1,
  s - 1 ≤ δ * ‖∏' v, (iSym (y v) ((q v : ℂ) ^ (-(s : ℂ))))⁻¹‖
abbrev SymmetricIndexPair (n : ℕ) := (i : Fin n) × {j : Fin n // j ∈ Finset.Ici i}
theorem iSym_eq_prod_symmetricIndexPair {n} (y : Fin n → ℂ) (x : ℂ) : iSym y x = ∏ p : SymmetricIndexPair n, (1 - y p.1 * y p.2.1 * x) := by
  rw [iSym, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_coe_sort (Finset.Ici i) fun j => 1 - y i * y j * x).symm
theorem iSym_sq {n} (y : Fin n → ℂ) (x : ℂ) : iSym y x ^ 2 =
    (∏ i, ∏ j, (1 - y i * y j * x)) * ∏ i, (1 - y i * y i * x) := by
  have a : iSym y x = ∏ i, ∏ j ∈ Finset.Iic i, (1 - y i * y j * x) := by
    rw [iSym, Finset.prod_comm' (t' := Finset.univ) (s' := fun j => Finset.Iic j) (by simp)]
    simp only [mul_comm (y _) (y _)]
  rw [sq]
  nth_rewrite 1 [a]
  rw [iSym, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_union_inter, show Finset.Iic i ∪ Finset.Ici i = Finset.univ by ext j; simpa using le_total j i,
    show Finset.Iic i ∩ Finset.Ici i = {i} by ext j; simpa using le_antisymm_iff.symm, Finset.prod_singleton]
theorem iSym_norm {n} {y y' : Fin n → ℂ} (h : Finset.univ.val.map y = Finset.univ.val.map y') (x : ℂ) :
    ‖iSym y x‖ = ‖iSym y' x‖ := by
  have k : ∀ y : Fin n → ℂ, iSym y x ^ 2 = ((Finset.univ.val.map y).map fun a => ((Finset.univ.val.map y).map
      fun b => 1 - a * b * x).prod).prod * ((Finset.univ.val.map y).map fun a => 1 - a * a * x).prod := fun y => by
    simp only [iSym_sq, Multiset.map_map]; rfl
  have := congrArg norm ((k y).trans (h ▸ (k y').symm))
  rwa [norm_pow, norm_pow, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at this
theorem x_le {q s : ℝ} (hq : 2 ≤ q) (hs : 1 < s) : q ^ (-s) ≤ 1 / 2 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : -s ≤ -1)).trans ?_
  rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos hq
theorem iSym_bd {n} {y : Fin n → ℂ} (hy : ∀ i, ‖y i‖ = 1) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    (2 ^ Fintype.card (SymmetricIndexPair n))⁻¹ ≤ ‖(iSym y x)⁻¹‖ ∧ ‖(iSym y x)⁻¹‖ ≤ 2 ^ Fintype.card (SymmetricIndexPair n) := by
  have b : ∀ p : SymmetricIndexPair n, 2⁻¹ ≤ ‖1 - y p.1 * y p.2.1 * x‖ ∧ ‖1 - y p.1 * y p.2.1 * x‖ ≤ 2 := fun p => by
    have e : ‖y p.1 * y p.2.1 * x‖ = ‖x‖ := by simp [hy]
    have := norm_sub_norm_le 1 (y p.1 * y p.2.1 * x)
    have := norm_sub_le 1 (y p.1 * y p.2.1 * x)
    simp only [norm_one, e] at *
    constructor <;> linarith
  have l := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by norm_num) fun p _ => (b p).1
  have u := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) fun p _ => (b p).2
  simp only [Finset.prod_const, Finset.card_univ] at l u
  rw [norm_inv, iSym_eq_prod_symmetricIndexPair, norm_prod]
  refine ⟨inv_anti₀ (lt_of_lt_of_le (by positivity) l) u, (inv_anti₀ (by positivity) l).trans_eq (by simp)⟩
theorem nq {q : ℝ} (hq : 2 ≤ q) (s : ℝ) : ‖(q : ℂ) ^ (-(s : ℂ))‖ = q ^ (-s) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp
theorem multipliable_inv_iSym {ι : Type} {n} {q : ι → ℝ} {y : ι → Fin n → ℂ} (hq : ∀ v, 2 ≤ q v) (hy : ∀ v i, ‖y v i‖ = 1) {s : ℝ}
    (h : 1 < s) (hs : Summable fun v => q v ^ (-s)) :
    Multipliable fun v => (iSym (y v) ((q v : ℂ) ^ (-(s : ℂ))))⁻¹ := by
  simp only [iSym_eq_prod_symmetricIndexPair, ← Finset.prod_inv_distrib]
  refine multipliable_prod fun p _ => ?_
  have := multipliable_one_add_of_summable ((hs.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun v => (neg_log_norm_one_sub_bounds (a := y v p.1 * y v p.2.1 * (q v : ℂ) ^ (-(s : ℂ))) (by simp [hy, nq (hq v)]) (x_le (hq v) h)).2.2.2)
  simpa using this
theorem SymmetricSquareLowerBound₂.trans {ι ι' : Type} {n} {q : ι → ℝ} {y : ι → Fin n → ℂ} {y' : ι' → Fin n → ℂ} (hq : ∀ v, 2 ≤ q v)
    (hs : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) (hy : ∀ v i, ‖y v i‖ = 1) (hy' : ∀ v i, ‖y' v i‖ = 1)
    {j : ι' → ι} (ji : Function.Injective j) (jr : (Set.range j)ᶜ.Finite)
    (e : ∀ᶠ v in cofinite, Finset.univ.val.map (y' v) = Finset.univ.val.map (y (j v))) (h : SymmetricSquareLowerBound₂ q y) :
    SymmetricSquareLowerBound₂ (q ∘ j) y' := by
  classical
  intro δ d0
  let V := (jr.union (Set.Finite.image j e)).toFinset
  set M : ℝ := 2 ^ Fintype.card (SymmetricIndexPair n)
  have M1 : 1 ≤ M := one_le_pow₀ one_le_two
  refine ((h (δ / (M * M) ^ V.card) (by positivity)).and_eventually self_mem_nhdsWithin).mono fun s ⟨a, s1⟩ => ?_
  refine a.trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  have xb : ∀ v, ‖(q v : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / 2 := fun v => nq (hq v) s ▸ x_le (hq v) s1
  have p := (multipliable_inv_iSym hq hy s1 (hs s s1)).hasProd.norm
  have p' := (multipliable_inv_iSym (q := q ∘ j) (fun v => hq _) hy' s1 ((hs s s1).comp_injective ji)).hasProd.norm
  set a := fun v => ‖(iSym (y v) ((q v : ℂ) ^ (-(s : ℂ))))⁻¹‖
  set a' := fun v => ‖(iSym (y' v) (((q ∘ j) v : ℂ) ^ (-(s : ℂ))))⁻¹‖
  have b : ∀ v, M⁻¹ ≤ Function.extend j a' 1 v := fun v => by
    by_cases c : ∃ w, j w = v
    · obtain ⟨w, rfl⟩ := c
      rw [ji.extend_apply]; exact (iSym_bd (hy' w) (xb _)).1
    · rw [Function.extend_apply' _ _ _ c]; exact inv_le_one_of_one_le₀ M1
  have b0 : ∀ v, 0 < Function.extend j a' 1 v := fun v => lt_of_lt_of_le (by positivity) (b v)
  have r : HasProd (fun v => a v / Function.extend j a' 1 v) (∏ v ∈ V, a v / Function.extend j a' 1 v) :=
    hasProd_prod_of_ne_finset_one fun v hv => by
      simp only [V, Set.Finite.mem_toFinset, Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hv
      obtain ⟨⟨w, rfl⟩, c⟩ := hv
      rw [div_eq_one_iff_eq (b0 _).ne', ji.extend_apply]
      simp only [a, a', norm_inv]
      rw [iSym_norm (not_not.1 fun k => c ⟨w, k, rfl⟩).symm]; rfl
  have t := ((hasProd_extend_one ji).2 p').mul r
  simp only [fun v => mul_div_cancel₀ (a v) (b0 v).ne'] at t
  rw [p.unique t]
  gcongr
  refine (Finset.prod_le_prod₀ (g := fun _ => M * M) (fun v _ => div_nonneg (norm_nonneg _) (b0 v).le)
    fun v _ => ?_).trans_eq (by simp)
  rw [div_le_iff₀ (b0 v)]
  calc a v ≤ M := (iSym_bd (hy v) (xb v)).2
    _ = M * M * M⁻¹ := by field_simp
    _ ≤ _ := by gcongr; exact b v
theorem isSat_uniq {F : Type} [Field F] [NumberField F] {v : Pl F} {n} {𝔣 : SymplecticTransfer.Fam n v} {χ χ'} (h : 𝔣.IsSat χ)
    (h' : 𝔣.IsSat χ') : χ = χ' := funext fun i => by
  classical
  obtain ⟨b⟩ := AutomorphicComparison.nonempty_B 𝔣.β i
  have d : (Matrix.diagonal (Pi.mulSingle b (SymplecticTransfer.unif v).val : 𝔣.β.B i → _)).det = (SymplecticTransfer.unif v).val := by
    rw [Matrix.det_diagonal, Finset.prod_pi_mulSingle']; simp
  have := (𝔣.δ i).irr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : (𝔣.δ i).V)
  have e := (h i (Matrix.GeneralLinearGroup.mkOfDetNeZero _ (d.symm ▸ (SymplecticTransfer.unif v).ne_zero)) d).symm.trans (h' i _ d)
  exact smul_left_injective ℂ hy (DFunLike.congr_fun e y)
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.FamiliesAndTraces in
theorem first {K : TotallyRealSubfield} {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {w : TotallyRealFieldFinitePlace K → ℂ} (hw : ∀ v, ‖w v‖ ≤ 1) (S : Finset (SymmetricPowerDeduction.Pl K))
    (hc : ∀ v, Sum.inl v ∉ S → (∀ k, ‖c v k‖ ≤ 1) ∧ c v 1 = w v) : ∃ C, ∀ s : ℝ, 1 < s → ∀ L, HasPartialEulerProduct c S s L →
    ∑' v, (w v).re * (qv v : ℝ) ^ (-s) ≤ Real.log ‖L‖ + C := by
  classical
  let U : Finset (TotallyRealFieldFinitePlace K) := S.preimage Sum.inl Sum.inl_injective.injOn
  have sm : ∀ s : ℝ, 1 < s → Summable fun v : TotallyRealFieldFinitePlace K => (qv v : ℝ) ^ (-s) := fun s h =>
    (Equiv.subtypeUnivEquiv (p := fun v : TotallyRealFieldFinitePlace K => Sum.inl v ∉ (∅ : Finset (SymmetricPowerDeduction.Pl K))) (by simp)).symm.summable_iff.2
      ((places_out (K := K) ∅).2.1 s h)
  have s2 := ((places_out S).2.1 2 one_lt_two).mul_left 2
  refine ⟨U.card + ∑' v : Out S, 2 * (qv v.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  rintro s h _ ⟨y, hy, rfl⟩
  have xp : ∀ v : TotallyRealFieldFinitePlace K, 0 < (qv v : ℝ) ^ (-s) := fun v => Real.rpow_pos_of_pos (by linarith [two_le_residueCard_real v]) _
  have wr : ∀ v, |(w v).re * (qv v : ℝ) ^ (-s)| ≤ (qv v : ℝ) ^ (-s) := fun v => by
    rw [abs_mul, abs_of_pos (xp v)]
    exact mul_le_of_le_one_left (xp v).le ((Complex.abs_re_le_norm _).trans (hw v))
  have sw : Summable fun v => (w v).re * (qv v : ℝ) ^ (-s) := (sm s h).of_norm_bounded wr
  have e : (fun v : TotallyRealFieldFinitePlace K => v ∈ (↑U : Set (TotallyRealFieldFinitePlace K))ᶜ) = fun v => Sum.inl v ∉ S := by ext v; simp [U]
  have o : ∑' v : ↑(↑U : Set (TotallyRealFieldFinitePlace K))ᶜ, (w v).re * (qv v.1 : ℝ) ^ (-s) = ∑' v : Out S, (w v).re * (qv v.1 : ℝ) ^ (-s) :=
    ((Equiv.subtypeEquivProp e).symm.tsum_eq _).symm
  rw [← sw.sum_add_tsum_compl (s := U), o, Complex.norm_exp, Real.log_exp]
  have a1 : ∑ v ∈ U, (w v).re * (qv v : ℝ) ^ (-s) ≤ U.card := by
    simpa using Finset.sum_le_card_nsmul U _ 1 fun v _ => ((le_abs_self _).trans (wr v)).trans
      ((x_le (two_le_residueCard_real v) h).trans (by norm_num))
  have fb := fun v => (hy.summable.prod_factor v).hasSum
  have a2 := hasSum_le (f := fun v : Out S => (w v).re * (qv v.1 : ℝ) ^ (-s)) (fun v => ?_)
    (sw.subtype _).hasSum ((Complex.hasSum_re (hy.prod_fiberwise fb)).add s2.hasSum)
  · simp only [Function.comp_def] at a2
    linarith
  have q2 := two_le_residueCard_real v.1
  set x := (qv v.1 : ℝ) ^ (-s) with hx
  have x1 : x ≤ 1 / 2 := x_le q2 h
  have x0 := xp v.1
  have nt : ∀ k : ℕ, ‖term c S s (v, k + 1)‖ ≤ x ^ 2 * (1 / 2) ^ k := fun k => by
    have : ‖term c S s (v, k + 1)‖ ≤ x ^ (k + 2) := by
      simp only [term, norm_div, norm_mul]
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (by linarith : (0 : ℝ) < qv v.1)), hx,
        ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      refine (div_le_self (by positivity) ?_).trans ((mul_le_of_le_one_left (by positivity)
        ((hc _ v.2).1 _)).trans_eq (by congr 1; simp; ring))
      rw [show (((k + 1 : ℕ) : ℂ) + 1) = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast (by omega)
    refine this.trans ?_
    rw [pow_add, mul_comm]; gcongr
  have t0 : (term c S s (v, 0)).re = (w v).re * x := by
    simp only [term, zero_add, Nat.cast_zero, one_mul, div_one, (hc _ v.2).2]
    rw [show (qv v.1 : ℂ) ^ (-(s : ℂ)) = (x : ℂ) by
      rw [hx, Complex.ofReal_cpow (by linarith)]; push_cast; rfl, Complex.re_mul_ofReal]
  have tl := tsum_of_norm_bounded (hasSum_geometric_two.mul_left (x ^ 2)) nt
  rw [(hy.summable.prod_factor v).tsum_eq_zero_add, Complex.add_re, t0]
  have := (Complex.abs_re_le_norm _).trans tl
  have x2 : x ^ 2 ≤ (qv v.1 : ℝ) ^ (-(2 : ℝ)) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  linarith [(abs_le.1 this).1]
end RankinSelbergTheory
end
end
section
open Filter Topology
noncomputable section
namespace RankinSelbergTheory
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
def HasUnitarySatakeLowerBound {W : AutomorphicData} {K : TotallyRealSubfield} (n : ℕ) (φ : W.Fam K) : Prop := ∃ y : TotallyRealFieldFinitePlace K → Fin n → ℂ, (∀ v i, ‖y v i‖ = 1) ∧
  (∀ᶠ v in cofinite, sat (φ (.inl v)) = Finset.univ.val.map (y v)) ∧ SymmetricSquareLowerBound₂ (fun v => (qv v : ℝ)) y
def PartialLFunctionContinuation (W : AutomorphicData) : Prop := ∀ {K} (ρ : W.Cusp K), ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∃ (L : ℂ → ℂ) (x₀ : ℝ),
  DifferentiableOn ℂ L {s | 1 < s.re} ∧ ∀ s : ℂ, x₀ < s.re →
    HasPartialEulerProduct (fun v k => (tr (W.par ρ) v k ^ 2 + tr (W.par ρ) v (2 * k)) / 2) S s (L s)
def TemperedRankLeThree (W : AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (π : W.Cusp K), W.rank π ≤ 3 → ∀ v, IsTemperedAt π v
def FamilyLFunctionLowerBound {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)} {n : ℕ} {b0 : ℝ} (ψ : SymplecticTransfer.GlobalAddCharacter F S0)
    (φ : SymplecticTransfer.Datum F S0 n b0) : Prop := ∀ (T : Finset (SymplecticTransfer.Pf F S0)) (χ : ∀ v, (φ.fam v).Z),
  (∀ v ∉ T, (φ.fam v).Good (ψ.loc v) ∧ (φ.fam v).IsSat (χ v) ∧ ∀ i, ‖χ v i‖ = 1) →
  SymmetricSquareLowerBound₂ (fun v : {v // v ∉ T} => SymplecticTransfer.qv v.1.1) fun v => (φ.fam v.1).y (χ v.1) (φ.z v.1)
theorem ex_fin {M : Multiset ℂ} {n} (h : M.card = n) : ∃ y : Fin n → ℂ, M = Finset.univ.val.map y := by
  subst h
  induction M using Quot.ind with | _ l => exact ⟨l.get, ((Fin.univ_val_map _).trans (congrArg _ l.ofFn_get)).symm⟩
theorem summable_qv_rpow_neg {K : TotallyRealSubfield} (s : ℝ) (h : 1 < s) : Summable fun v : TotallyRealFieldFinitePlace K => (qv v : ℝ) ^ (-s) :=
  (Equiv.subtypeUnivEquiv (p := fun v : TotallyRealFieldFinitePlace K => Sum.inl v ∉ (∅ : Finset (SymmetricPowerDeduction.Pl K))) (by simp)).symm.summable_iff.2
    ((FamiliesAndTraces.places_out (K := K) ∅).2.1 s h)
theorem tend_re : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
  tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 1 1 rfl).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun s (h : 1 < s) e => h.ne' (Complex.ofReal_eq_one.1 e)⟩
theorem dens_of {ι : Type} {q : ι → ℝ} {z : ι → ℂ} {l : ℕ} (hl : 0 < l) (q0 : ∀ v, 0 < q v) (hz : ∀ v, z v ^ l = 1)
    (hs : ∀ s : ℝ, 1 < s → Summable fun v => q v ^ (-s)) (h : ∀ j, ∃ C, j < l → ∀ᶠ s : ℝ in 𝓝[>] 1,
      ∑' v, (z v ^ j).re * q v ^ (-s) ≤ (if j = 0 then Real.log (s - 1)⁻¹ else 0) + C) :
    ∃ C, ∀ᶠ s : ℝ in 𝓝[>] 1, ∑' v : {v // z v = 1}, q v ^ (-s) ≤ (l : ℝ)⁻¹ * Real.log (s - 1)⁻¹ + C := by
  classical
  choose C hC using h
  have lp : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨(l : ℝ)⁻¹ * ∑ j ∈ Finset.range l, C j, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset (Finset.range l)).2 fun j hj =>
    hC j (Finset.mem_range.1 hj)] with s h e
  have e := Finset.sum_le_sum e
  have sw : ∀ j, Summable fun v => (z v ^ j).re * q v ^ (-s) := fun j => (hs s h).of_norm_bounded fun v => by
    have x := Real.rpow_pos_of_pos (q0 v) (-s)
    rw [norm_mul, Real.norm_of_nonneg x.le]
    refine mul_le_of_le_one_left x.le ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (hz v) hl.ne', one_pow]
  rw [← Summable.tsum_finsetSum fun j _ => sw j, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hl)] at e
  rw [← mul_add, le_inv_mul_iff₀ lp]
  refine le_trans (le_of_eq ?_) e
  rw [show ∑' v : {v // z v = 1}, q v ^ (-s) = _ from tsum_subtype {v | z v = 1} fun v => q v ^ (-s), ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← Finset.sum_mul, ← Complex.re_sum, Set.indicator_apply]
  split_ifs with c
  · simp [show z v = 1 from c]
  · rw [geom_sum_eq c, hz]; simp
end RankinSelbergTheory
end
end
