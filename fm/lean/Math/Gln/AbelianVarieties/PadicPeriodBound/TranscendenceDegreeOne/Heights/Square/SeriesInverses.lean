import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.JetsToValues.SeriesTranslation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Reduction

open Filter Topology Finset NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.Ic
open MumfordTateTateForms.LG MvPolynomial Lg MumfordTateTateForms.LU.S Classical
open MumfordTateTateForms.AS (hd)
variable {p n : ℕ} [Fact p.Prime] {Ax σ : Type}
abbrev P (p n : ℕ) [Fact p.Prime] := MvPowerSeries (Fin n) ℂ_[p]
def IsSmallUpToOrder (M : ℕ) (ε : ℝ) (f : P p n) : Prop := ∀ β : Fin n →₀ ℕ, β.degree ≤ M → ‖MvPowerSeries.coeff β f‖ ≤ ε
def IsSmallPolynomial₂ (d M : ℕ) (ε : ℝ) {V : Type} (a : MvPolynomial V (P p n)) : Prop := ∀ α : V →₀ ℕ, α.degree < d → IsSmallUpToOrder M ε (a.coeff α)
variable {M d : ℕ} {ε ε' : ℝ} {f g : P p n} {V : Type} {a b : MvPolynomial V (P p n)}
theorem IsSmallUpToOrder.nn (h : IsSmallUpToOrder M ε f) : 0 ≤ ε := (norm_nonneg _).trans (h 0 (by simp))
theorem IsSmallUpToOrder.mono (h : IsSmallUpToOrder M ε f) (l : ε ≤ ε') : IsSmallUpToOrder M ε' f := fun β u => (h β u).trans l
theorem IsSmallUpToOrder.add (h : IsSmallUpToOrder M ε f) (h' : IsSmallUpToOrder M ε g) : IsSmallUpToOrder M ε (f + g) := fun β u => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h β u) (h' β u))
theorem IsSmallUpToOrder.sum {I : Type} (s : Finset I) {f : I → P p n} (z : 0 ≤ ε) (h : ∀ i ∈ s, IsSmallUpToOrder M ε (f i)) : IsSmallUpToOrder M ε (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => IsSmallUpToOrder.add) (fun _ _ => by simpa using z) h
theorem IsSmallUpToOrder.mul (h : IsSmallUpToOrder M ε f) (h' : IsSmallUpToOrder M ε' g) : IsSmallUpToOrder M (ε * ε') (f * g) := fun β u => by
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nn h'.nn) fun x m => ?_
  have := congrArg Finsupp.degree (mem_antidiagonal.1 m)
  rw [map_add] at this
  exact (norm_mul _ _).trans_le (mul_le_mul (h _ (by omega)) (h' _ (by omega)) (norm_nonneg _) h.nn)
theorem IsSmallPolynomial₂.mono (h : IsSmallPolynomial₂ d M ε a) (l : ε ≤ ε') : IsSmallPolynomial₂ d M ε' a := fun α u => (h α u).mono l
theorem IsSmallPolynomial₂.add (h : IsSmallPolynomial₂ d M ε a) (h' : IsSmallPolynomial₂ d M ε b) : IsSmallPolynomial₂ d M ε (a + b) := fun α u => by rw [MvPolynomial.coeff_add]; exact (h α u).add (h' α u)
theorem IsSmallPolynomial₂.sum {I : Type} (s : Finset I) {f : I → MvPolynomial V (P p n)} (z : 0 ≤ ε) (h : ∀ i ∈ s, IsSmallPolynomial₂ d M ε (f i)) : IsSmallPolynomial₂ d M ε (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => IsSmallPolynomial₂.add) (fun _ _ _ _ => by simpa using z) h
theorem IsSmallPolynomial₂.mul (h : IsSmallPolynomial₂ d M ε a) (h' : IsSmallPolynomial₂ d M ε' b) : IsSmallPolynomial₂ d M (ε * ε') (a * b) := fun α u => by
  rw [coeff_mul]
  refine IsSmallUpToOrder.sum _ (mul_nonneg (h α u).nn (h' α u).nn) fun x m => ?_
  have := congrArg Finsupp.degree (mem_antidiagonal.1 m)
  rw [map_add] at this
  exact (h _ (by omega)).mul (h' _ (by omega))

variable (Ax) in
def ee : MvPolynomial (Fin n) ℂ_[p] →+* MvPolynomial (Fin n ⊕ Ax) (P p n) :=
  (rename Sum.inl).toRingHom.comp ((Lg.sh fun i => MvPowerSeries.X i).toRingHom.comp (map MvPowerSeries.C))
theorem coeff_coeff_taylor_expansion_eq_choose_mul [DecidableEq Ax] (T : MvPolynomial (Fin n) ℂ_[p]) (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β) : MvPowerSeries.coeff β ((ee Ax T).coeff (γ.sumElim γ')) =
    if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * T.coeff (β + γ) else 0 := by
  show MvPowerSeries.coeff β ((rename Sum.inl (Lg.sh (fun i => MvPowerSeries.X i) (map MvPowerSeries.C T))).coeff _) = _
  split_ifs with z
  swap
  · rw [coeff_rename_eq_zero _ _ _ fun u e => absurd (Finsupp.ext fun i => ?_) z, map_zero]
    have := DFunLike.congr_fun e (.inr i)
    rw [Finsupp.mapDomain_notin_range _ _ (by simp)] at this
    exact this.symm
  rw [z, Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, add_zero, coeff_rename_mapDomain _ Sum.inl_injective, ← coeff_coe, ← ev_coe, coeff_ev, map_sum]
  have k : ∀ a : Fin n →₀ ℕ, ch (fun i => (MvPowerSeries.X i : P p n)) a γ = .monomial (a - γ) (∏ i, (a i).choose (γ i) : ℕ) := fun a => by
    rw [ch, ← Finsupp.univ_sum_single (a - γ), Nat.cast_prod, ← MvPowerSeries.prod_monomial]
    refine prod_congr rfl fun i _ => ?_
    rw [MvPowerSeries.X_pow_eq, ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])), ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]; rfl
  simp only [k, coeff_map, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
  rw [sum_eq_single (β + γ) (fun a _ l => ?_) fun l => ?_]
  · simp [mul_comm]
  · split_ifs with e
    · obtain ⟨i, l⟩ := not_forall.1 (mt (fun u : γ ≤ a => (tsub_add_cancel_of_le u).symm) (e ▸ l))
      rw [prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (not_le.1 l))]; simp
    · simp
  · have := notMem_support_iff.1 l
    rw [coeff_map, map_eq_zero] at this
    simp [this]
theorem split (α : Fin n ⊕ Ax →₀ ℕ) : ∃ (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ), α = γ.sumElim γ' ∧ α.degree = γ.degree + γ'.degree := by
  obtain ⟨⟨γ, γ'⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective α
  refine ⟨γ, γ', rfl, ?_⟩
  show (γ.sumElim γ').degree = _
  rw [Finsupp.sumElim_eq_add, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]
theorem sm_ee {T : MvPolynomial (Fin n) ℂ_[p]} (h : IsSmallUpToOrder (M + d) ε (T : P p n)) : IsSmallPolynomial₂ d M ε (ee Ax T) := fun α u β v => by
  obtain ⟨γ, γ', rfl, e⟩ := split α
  rw [coeff_coeff_taylor_expansion_eq_choose_mul]
  split_ifs
  · exact (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      (coeff_coe T _ ▸ h _ (by rw [map_add]; omega)))
  · simpa using h.nn
theorem ex_pol {R : Type} [CommRing R] (M : ℕ) (c : (Fin n →₀ ℕ) → R) : ∃ T : MvPolynomial (Fin n) R, T.totalDegree ≤ M ∧ ∀ β, T.coeff β = if β.degree ≤ M then c β else 0 := by
  have f := Finsupp.finite_of_degree_le (σ := Fin n) M
  refine ⟨∑ β ∈ f.toFinset, monomial β (c β), totalDegree_finsetSum_le fun β m => (totalDegree_monomial_le _ _).trans (f.mem_toFinset.1 m), fun β => ?_⟩
  simp [coeff_sum, coeff_monomial]
theorem tiny [DecidableEq Ax] [Fintype σ] [DecidableEq σ] {L : ℝ} {H F : Matrix σ σ (P p n)} (e : H * F = 1) (hF : ∀ x y, IsSmallUpToOrder (M + d) L (F x y)) {T : Matrix σ σ (MvPolynomial (Fin n) ℂ_[p])}
    (hT : ∀ x y, IsSmallUpToOrder (M + d) L (T x y : P p n) ∧ IsSmallUpToOrder (M + d) ε ((T x y : P p n) - H x y)) {A B : σ → σ → MvPolynomial (Fin n ⊕ Ax) (P p n)}
    (hA : ∀ x y α, α.degree < d → (A x y - ee Ax (T x y)).coeff α = 0) (hB : ∀ x y (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < d → β.degree ≤ M →
      ‖MvPowerSeries.coeff β ((B x y).coeff (γ.sumElim γ')) - if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) (F x y) else 0‖ ≤ ε) (x y) :
    IsSmallPolynomial₂ d M (L * ε) (∑ t, A x t * B t y - if x = y then 1 else 0) := by
  choose Q _ hQ using fun x y => ex_pol (M + d) fun β => MvPowerSeries.coeff β (F x y)
  have z := mul_nonneg (hT x y).1.nn (hT x y).2.nn
  have q : ∀ x y, IsSmallUpToOrder (M + d) ε ((Q x y : P p n) - F x y) := fun x y β u => by simpa [hQ, u] using (hT x y).2.nn
  have b : ∀ x y, IsSmallPolynomial₂ d M ε (B x y - ee Ax (Q x y)) := fun x y α u β v => by
    obtain ⟨γ, γ', rfl, e⟩ := split α
    rw [MvPolynomial.coeff_sub, map_sub, coeff_coeff_taylor_expansion_eq_choose_mul, hQ, if_pos (show (β + γ).degree ≤ M + d by rw [map_add]; omega)]
    exact hB x y _ _ _ (e ▸ u) v
  have i : (∑ t, A x t * B t y - if x = y then 1 else 0) = ∑ t, ((A x t - ee Ax (T x t)) * B t y + ee Ax (T x t) * (B t y - ee Ax (Q t y))) + ee Ax (∑ t, T x t * Q t y - (1 : Matrix σ σ _) x y) := by
    simp only [Matrix.one_apply, map_sub, map_sum, map_mul, apply_ite (ee Ax), map_one, map_zero, ← add_sub_assoc, ← sum_add_distrib]
    congr 2; funext t; ring
  rw [i]
  refine (IsSmallPolynomial₂.sum _ z fun t _ => IsSmallPolynomial₂.add (fun α u β _ => ?_) ((sm_ee (hT x t).1).mul (b t y))).add (sm_ee ?_)
  · rw [(MumfordTateTateForms.LU.mem_jetOrderIdeal_iff _ _).1 (Ideal.mul_mem_right _ (MumfordTateTateForms.LU.jetOrderIdeal _ _ d) (hA x t)) α u]; simpa using z
  have : ((∑ t, T x t * Q t y - (1 : Matrix σ σ _) x y : MvPolynomial (Fin n) ℂ_[p]) : P p n) = ∑ t, ((T x t : P p n) * ((Q t y : P p n) - F t y) + F t y * ((T x t : P p n) - H x t)) := by
    have := congrFun (congrFun e x) y
    rw [← coeToMvPowerSeries.ringHom_apply]
    simp only [Matrix.mul_apply, Matrix.one_apply, map_sub, map_sum, map_mul, apply_ite coeToMvPowerSeries.ringHom, map_one, map_zero, coeToMvPowerSeries.ringHom_apply] at this ⊢
    rw [← this, ← sum_sub_distrib]
    congr 1; funext t; ring
  rw [this]
  exact IsSmallUpToOrder.sum _ z fun t _ => ((hT x t).1.mul (q t y)).add ((hF t y).mul (hT x t).2)

theorem shows {K J : Type} [Field K] (io : K →+* ℂ_[p]) {z : Fin n → K} {w : J → MvPolynomial (Fin n) K} {G T} (h : Shows d z w ∅ (zi K G) T) (ι : J → Ax)
    {ω : Ax → P p n} (e : ∀ a, ω (ι a) = (map io (w a) : MvPolynomial _ _)) (α) (u : α.degree < d) :
    (jt (Sum.elim (fun i => .C (io (z i)) + .X i) ω) (rename (Sum.map id ι) G) - ee Ax (map io T)).coeff α = 0 := by
  letI : Algebra K (MvPolynomial (Fin n ⊕ Ax) (P p n)) := (C.comp (MvPowerSeries.C.comp io)).toAlgebra
  have m : ∀ r, algebraMap K (MvPolynomial (Fin n ⊕ Ax) (P p n)) r = C (.C (io r)) := fun _ => rfl
  have E : ∀ T : MvPolynomial (Fin n) K, aeval (fun i => (C (.X i) + X (.inl i) : MvPolynomial (Fin n ⊕ Ax) (P p n))) T = ee Ax (map io T) ∧
      constantCoeff (ee Ax (map io T)) = (map io T : MvPolynomial _ _) := fun T => by
    induction T using MvPolynomial.induction_on with
    | C a => simp [ee, Lg.sh, m]
    | add _ _ a b => simp [a.1, a.2, b.1, b.2]
    | mul_X _ i a => simp only [map_mul, a.1, a.2]; simp [ee, Lg.sh]
  have q := h (MvPolynomial (Fin n ⊕ Ax) (P p n)) (RingHom.ker constantCoeff) (fun i => (C (.X i) + X (.inl i) : MvPolynomial (Fin n ⊕ Ax) (P p n))) (fun a => C (ω (ι a)) + X (.inr (ι a))) (by simp)
    fun a => by simp [RingHom.mem_ker, (E _).1, (E _).2, e]
  rw [(E _).1] at q
  rw [← (MumfordTateTateForms.LU.mem_jetOrderIdeal_iff _ _).1 (MumfordTateTateForms.LU.ker_constantCoeff_pow_jetOrder _ _ _ q) α u]
  congr 2
  clear h q
  induction G using MvPolynomial.induction_on with
  | C a => simp [jt]
  | add p q a b => simp_all [jt]
  | mul_X p u b => rcases u with u | u <;> simp_all [jt, add_assoc]

theorem inv_mem' [Fintype σ] [DecidableEq σ] (k : Subfield ℂ_[p]) {H F : Matrix σ σ (P p n)} (e : H * F = 1) (h : ∀ x y β, MvPowerSeries.coeff β (F x y) ∈ k) (x y β) :
    MvPowerSeries.coeff β (H x y) ∈ k := by
  let F₀ : Matrix σ σ (MvPowerSeries (Fin n) k) := fun x y β => ⟨_, h x y β⟩
  have a : (MvPowerSeries.map k.subtype).mapMatrix F₀ = F := rfl
  have u : IsUnit F₀.det := by
    have := (Matrix.isUnit_det_of_left_inverse e).map MvPowerSeries.constantCoeff
    rw [← a, ← RingHom.map_det, MvPowerSeries.constantCoeff_map] at this
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit fun z => this.ne_zero (by rw [z, map_zero]))
  have : H = (MvPowerSeries.map k.subtype).mapMatrix F₀⁻¹ := by
    rw [← mul_one H, ← map_one (MvPowerSeries.map k.subtype).mapMatrix, ← Matrix.mul_nonsing_inv _ u, map_mul, a, ← mul_assoc, e, one_mul]
  rw [this]; exact Subtype.prop _
theorem ex_basis [Fintype σ] [DecidableEq σ] {F J : Type} [Field F] (v : J → σ → F) (h : Submodule.span F (Set.range v) = ⊤) : ∃ i : σ → J, IsUnit (Matrix.of fun x y => v (i y) x) := by
  obtain ⟨κ, a, -, s, l⟩ := exists_linearIndependent' F v
  let e := (Pi.basisFun F σ).indexEquiv (.mk l (s.trans h).ge)
  exact ⟨a ∘ e, Matrix.linearIndependent_cols_iff_isUnit.1 (l.comp e e.injective)⟩
theorem np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
theorem exists_polynomial_approx_series (h : GeneratorAndPrimePowerElement) {K : Type} [Field K] [NumberField K] (io : K →+* ℂ_[p]) : ∃ c : ℕ, ∀ (M L R : ℕ) (J : Type) (H : J → P p n),
    (∀ i, IsSmallUpToOrder M (p ^ L) (H i) ∧ ∀ β, MvPowerSeries.coeff β (H i) ∈ io.fieldRange.topologicalClosure) → ∃ T : J → MvPolynomial (Fin n) K,
      Bd io (c * (R + L + 1) + M) L T ∧ ∀ i, IsSmallUpToOrder M ((p : ℝ) ^ R)⁻¹ (((map io (T i) : MvPolynomial _ _) : P p n) - H i) := by
  obtain ⟨-, -, -, c, -, -, -, -, -, -, -, o, -, -, h⟩ := h K p io
  refine ⟨c + p, fun M L R J H b => ?_⟩
  have q : (0 : ℝ) < p := one_pos.trans_le one_p
  have q' : (p : K) ^ L ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have q'' : (p : ℂ_[p]) ^ L ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  choose! y hy using fun i (β : Fin n →₀ ℕ) (u : β.degree ≤ M) => h (p ^ L * MvPowerSeries.coeff β (H i)) (mul_mem (pow_mem (natCast_mem _ p) L) ((b i).2 β))
    (by rw [norm_mul, norm_pow, np, inv_pow]; exact inv_mul_le_one_of_le₀ ((b i).1 β u) (by positivity)) (R + L)
  choose T dT hT using fun i => ex_pol M fun β => (y i β : K) / p ^ L
  refine ⟨T, ⟨p ^ L, pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), fun s => ?_, fun i => ⟨(dT i).trans (Nat.le_add_left _ _), fun β => ?_⟩⟩, fun i β u => ?_⟩
  · simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
    exact_mod_cast (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := p)).le L).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (c * (R + L + 1)), Nat.zero_le (p * R)]))
  · rw [hT]; split_ifs with u
    · refine ⟨?_, y i β, fun s => ((hy i β u).1 s).trans (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (p * (R + L + 1))])), ?_⟩
      · rw [map_div₀, norm_div, map_pow, map_natCast, norm_pow, np, inv_pow, div_inv_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (o _)
      · simp only [map_pow, map_natCast]; field_simp
    · exact ⟨by simp, 0, fun s => by simp, by simp⟩
  · rw [map_sub, coeff_coe, coeff_map, hT, if_pos u, map_div₀, map_pow, map_natCast, div_sub' q'', norm_div, norm_pow, np, inv_pow, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hy i β u).2 (by positivity)).trans_eq (by rw [pow_add]; field_simp)
theorem off {V' : Type} {u : V'} {G : MvPolynomial V ℤ} {f : V → MvPolynomial V' ℤ} (h : ∀ v, G.degreeOf v ≠ 0 → f v ∈ supported ℤ ({u}ᶜ : Set V')) :
    aeval f G ∈ supported ℤ ({u}ᶜ : Set V') := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m a => mul_mem (algebraMap_mem _ _) (prod_mem fun v b => pow_mem
    (h v fun z => Finsupp.mem_support_iff.1 b (Nat.le_zero.1 (z ▸ monomial_le_degreeOf v a))) _)
theorem off' {u : V} {G : MvPolynomial V ℤ} (h : G ∈ supported ℤ ({u}ᶜ : Set V)) : G.degreeOf u = 0 :=
  Nat.le_zero.1 (degreeOf_le_iff.2 fun m a => Nat.le_zero.2 (by_contra fun z => mem_supported.1 h ((mem_vars u).2 ⟨m, a, Finsupp.mem_support_iff.2 z⟩) rfl))
theorem coeff_jet_eq_aeval_hasseDeriv₂ (w : V → P p n) (G : MvPolynomial V ℤ) (α) : (jt w G).coeff α = aeval w (hd α G) := by
  rw [SA.coeff_jet_eq_aeval_hasseDeriv, Subsingleton.elim (Ring.toIntAlgebra (P p n)) MvPowerSeries.instAlgebra]
theorem low_mono {s s' : ℕ} {G : MvPolynomial V ℤ} (h : Low s G) (l : s ≤ s') : Low s' G := ⟨h.1.trans l, fun μ => (h.2 μ).trans (pow_le_pow_right₀ one_le_two l)⟩
theorem low_neg {s : ℕ} {G : MvPolynomial V ℤ} (h : Low s G) : Low s (-G) := ⟨by simpa using h.1, fun μ => by simpa using h.2 μ⟩

end TranscendenceDegreeOne.E.Ic
