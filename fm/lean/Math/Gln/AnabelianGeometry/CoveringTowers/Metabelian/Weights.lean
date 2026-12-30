import Gln.AnabelianGeometry.CoveringTowers.Algebra.Factorial
import Gln.AnabelianGeometry.CoveringTowers.Algebra.PowerSeries
import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Defs
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Vanishing

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle

open MvPowerSeries

open scoped Matrix Kronecker

section Leading

variable {ι R : Type} [Fintype ι] [CommRing R] {j k : ℕ} {e : ι → R} {F G : MvPowerSeries ι R}

def lead (j : ℕ) (e : ι → R) : MvPowerSeries ι R →+ R :=
  (MvPolynomial.eval e).toAddMonoidHom.comp (truncTotal (j + 1)).toAddMonoidHom

theorem lead_apply : lead j e F = MvPolynomial.eval e (truncTotal (j + 1) F) := rfl

theorem coe_truncTotal_succ (h : F ∈ orderIdeal ι R j) :
    (truncTotal (j + 1) F : MvPolynomial ι R) = homogeneousComponent j F := by
  ext d
  rw [MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  split_ifs with h₁ h₂ h₂
  exacts [rfl, mem_orderIdeal.1 h d (by omega), by omega, rfl]

theorem degree_eq_of_mem_support (h : F ∈ orderIdeal ι R j) {d : ι →₀ ℕ}
    (hd : d ∈ (truncTotal (j + 1) F).support) : ∑ i, d i = j := by
  rw [MvPolynomial.mem_support_iff, ← MvPolynomial.coeff_coe, coe_truncTotal_succ h,
    coeff_homogeneousComponent] at hd
  exact (Finsupp.degree_eq_sum d).symm.trans (ite_ne_right_iff.1 hd).1

theorem truncTotal_eq_zero_iff : truncTotal j F = 0 ↔ F ∈ orderIdeal ι R j := by
  simp [MvPolynomial.ext_iff, coeff_truncTotal_eq_ite, mem_orderIdeal]

theorem lead_eq_zero (h : F ∈ orderIdeal ι R (j + 1)) : lead j e F = 0 := by
  rw [lead_apply, truncTotal_eq_zero_iff.2 h, map_zero]

theorem lead_smul (h : F ∈ orderIdeal ι R j) (c : R) : lead j (c • e) F = c ^ j * lead j e F := by
  simp only [lead_apply, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    degree_eq_of_mem_support h hd]
  ring

theorem lead_zero_left : lead 0 e F = constantCoeff F := by
  classical
  have : truncTotal 1 F = MvPolynomial.C (constantCoeff F) := by
    ext d
    by_cases h : d = 0 <;> simp [coeff_truncTotal_eq_ite, Finsupp.degree_eq_zero_iff, h, eq_comm (b := d)]
  rw [lead_apply, this, MvPolynomial.eval_C]

theorem lead_mul (hF : F ∈ orderIdeal ι R j) (hG : G ∈ orderIdeal ι R k) :
    lead (j + k) e (F * G) = lead j e F * lead k e G := by
  simp only [lead_apply, ← map_mul]
  congr 1
  apply MvPolynomial.coe_injective
  rw [MvPolynomial.coe_mul, coe_truncTotal_succ hF, coe_truncTotal_succ hG,
    coe_truncTotal_succ (mul_mem_orderIdeal hF hG), homogeneousComponent_mul_of_le_order hF hG]

theorem lead_mul_right (hF : F ∈ orderIdeal ι R j) (G : MvPowerSeries ι R) :
    lead j e (F * G) = lead j e F * constantCoeff G := by
  simpa only [lead_zero_left, add_zero] using lead_mul (e := e) hF (mem_orderIdeal_zero G)

theorem lead_prod {κ : Type} (t : Finset κ) {m : κ → ℕ} {F : κ → MvPowerSeries ι R}
    (h : ∀ i, F i ∈ orderIdeal ι R (m i)) (e : ι → R) :
    ∏ i ∈ t, F i ∈ orderIdeal ι R (∑ i ∈ t, m i) ∧
      lead (∑ i ∈ t, m i) e (∏ i ∈ t, F i) = ∏ i ∈ t, lead (m i) e (F i) := by
  induction t using Finset.cons_induction with
  | empty => simp [mem_orderIdeal_zero, lead_zero_left]
  | cons i t hi ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    exact ⟨mul_mem_orderIdeal (h i) ih.1, by rw [lead_mul (h i) ih.1, ih.2]⟩

theorem lead_one_left (h : constantCoeff F = 0) : lead 1 e F = ∑ i, e i * coeff (.single i 1) F := by
  classical
  have : truncTotal 2 F = ∑ i, MvPolynomial.monomial (.single i 1) (coeff (.single i 1) F) := by
    ext d
    rw [← MvPolynomial.coeff_coe, coe_truncTotal_succ (mem_orderIdeal_one.2 h), coeff_homogeneousComponent,
      MvPolynomial.coeff_sum]
    split_ifs with hd
    · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 hd
      simp [Finsupp.single_left_inj]
    · refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      rintro rfl
      simp at hd
  simp [lead_apply, this, MvPolynomial.eval_monomial, mul_comm]

theorem lead_subst {s : ι → MvPowerSeries ι R} (hs : ∀ i, constantCoeff (s i) = 0)
    (h : F ∈ orderIdeal ι R j) : lead j e (subst s F) = lead j (fun i => lead 1 e (s i)) F := by
  have rest : F - (truncTotal (j + 1) F : MvPolynomial ι R) ∈ orderIdeal ι R (j + 1) :=
    mem_orderIdeal.2 fun d hd => by rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self]
  have := lead_eq_zero (e := e) (subst_mem_orderIdeal hs rest)
  rw [subst_sub (hasSubst_of_constantCoeff_zero hs), map_sub, sub_eq_zero] at this
  rw [this, subst_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, lead_apply,
    MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  have pow (i) : s i ^ d i ∈ orderIdeal ι R (d i) ∧ lead (d i) e (s i ^ d i) = lead 1 e (s i) ^ d i := by
    simpa using lead_prod (.range (d i)) (fun _ => mem_orderIdeal_one.2 (hs i)) e
  have prod := lead_prod .univ (fun i => (pow i).1) e
  rw [degree_eq_of_mem_support h hd] at prod
  rw [mul_comm, lead_mul_right prod.1, prod.2, mul_comm]
  simp [(pow _).2, MvPowerSeries.algebraMap_apply]

end Leading

variable {p n : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ] {j : ℕ}

def IsEquivariant (R : Matrix (Index n) (Index n) ℤ_[p] → Matrix κ κ ℤ_[p]) (j : ℕ)
    (D : Matrix κ κ (Transverse p n)) : Prop :=
  ∀ A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p], ∃ (s : Index n → Transverse p n)
    (g g' : Matrix κ κ (Transverse p n)), HasLinearPart s A ∧ g.map constantCoeff = R A ∧
      g'.map constantCoeff = R A ∧ Vanishes (j + 1) (D * g - g' * D.map (subst s))

theorem isUnit_of_symplectic {A : Matrix (Index n) (Index n) ℤ_[p]}
    (h : A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p]) : IsUnit A :=
  A.isUnit_iff_isUnit_det.2 (SymplecticGroup.symplectic_det h)

theorem IsEquivariant.vanishes_of_diagonal {R : Matrix (Index n) (Index n) ℤ_[p] → Matrix κ κ ℤ_[p]}
    {D : Matrix κ κ (Transverse p n)} (h : IsEquivariant R j D) (hD : Vanishes j D)
    (hR : ∀ A, IsUnit A → IsUnit (R A)) {t : Index n → ℤ_[p]} (ht : ∀ i, t (.inl i) * t (.inr i) = 1)
    {c : κ → ℤ_[p]} (hc : R (.diagonal t) = .diagonal c) (o : Index n)
    (hw : ∀ a b, c b = c a * t o ^ j → D a b = 0) : Vanishes (j + 1) D := by
  have equi (A) (hA : A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p]) (e) :
      D.map (lead j e) * R A = R A * D.map (lead j (e ᵥ* A)) := by
    obtain ⟨s, g, g', hs, hg, hg', h⟩ := h A hA
    have s0 := fun i => (hs i).1
    have lin : (fun i => lead 1 e (s i)) = e ᵥ* A := funext fun i => by
      simp only [lead_one_left (s0 i), (hs i).2]; rfl
    nth_rw 1 [← hg]
    rw [← hg']
    ext a b
    have := lead_eq_zero (e := e) (h a b)
    simp only [Matrix.sub_apply, map_sub, sub_eq_zero, Matrix.mul_apply, map_sum, Matrix.map_apply,
      lead_mul_right (hD _ _)] at this ⊢
    refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [mul_comm, lead_mul_right (subst_mem_orderIdeal s0 (hD _ _)), lead_subst s0 (hD _ _), lin, mul_comm]
  have base : D.map (lead j (Pi.single o 1)) = 0 := by
    have mem : Matrix.diagonal t ∈ Matrix.symplecticGroup (Fin n) ℤ_[p] := by
      rw [SymplecticGroup.mem_iff]
      ext (a | a) (b | b) <;> by_cases h : a = b <;> simp [Matrix.J, h, ht, mul_comm (t (.inr _))]
    have e := equi _ mem (Pi.single o 1)
    rw [hc, Matrix.single_vecMul_diagonal, mul_comm 1, ← smul_eq_mul (t o), Pi.single_smul] at e
    ext a b
    have e := congrFun₂ e a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, lead_smul (hD a b)] at e
    by_contra ne
    exact ne (by simp [hw a b (mul_left_cancel₀ ne (e.trans (by rw [Matrix.map_apply]; ring)))])
  have units : {x : ℤ_[p] | IsUnit x}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((1 + p * k : ℕ) : ℤ_[p]))
      (fun a b h => by simpa [(Fact.out : p.Prime).ne_zero] using h)
      fun k => PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  refine fun a b => truncTotal_eq_zero_iff.1 (MvPolynomial.funext_set _ (fun _ => units) fun e he => ?_)
  obtain ⟨A, hA, rfl⟩ := Symplectic.exists_mulVec_eq (v := Pi.single o 1) (w := e) ⟨o, by simp⟩
    ⟨o, he o trivial⟩
  have hA := SymplecticGroup.transpose_mem hA
  have e := (equi _ hA (Pi.single o 1)).symm
  rw [base, zero_mul, (hR _ (isUnit_of_symplectic hA)).mul_right_eq_zero, Matrix.vecMul_transpose] at e
  rw [map_zero]
  exact congrFun₂ e a b

def weight (o : Fin n) : Index n → ℤ := Sum.elim (Pi.single o 1) (-Pi.single o 1)

theorem weight_cases (o : Fin n) (a : Index n) :
    weight o a = 0 ∨ (a = .inl o ∧ weight o a = 1) ∨ (a = .inr o ∧ weight o a = -1) := by
  rcases a with a | a <;> by_cases h : a = o <;> simp [weight, h]

theorem exists_injective_addChar (hp : p ≠ 2) : ∃ ψ : AddChar ℤ ℤ_[p], Function.Injective ψ := by
  obtain ⟨u, hu⟩ := isUnit_two hp
  refine ⟨⟨fun k => (u ^ k : ℤ_[p]ˣ), by simp, by simp [zpow_add]⟩,
    Units.val_injective.comp (injective_zpow_iff_not_isOfFinOrder.2 fun h => ?_)⟩
  obtain ⟨k, hk, h⟩ := h.exists_pow_eq_one
  have : ((2 ^ k : ℕ) : ℤ_[p]) = (1 : ℕ) := by simpa [hu] using congrArg Units.val h
  exact (Nat.one_lt_two_pow hk.ne').ne' (Nat.cast_injective this)

theorem IsEquivariant.vanishes {D : Matrix (Index n) (Index n) (Transverse p n)} (h : IsEquivariant id j D)
    (hp : p ≠ 2) (hD : Vanishes j D) (hj : j = 1 ∨ 3 ≤ j) : Vanishes (j + 1) D := by
  intro a
  let o : Fin n := a.elim id id
  rcases hj with rfl | hj
  · exact h.vanishes_of_diagonal hD (fun _ => id) (t := -1) (by simp) rfl a (by norm_num) a
  obtain ⟨ψ, hψ⟩ := exists_injective_addChar hp
  refine h.vanishes_of_diagonal hD (fun _ => id) (t := fun a => ψ (weight o a))
    (fun i => by simp [← ψ.map_add_eq_mul, weight]) rfl (.inl o) (fun a b e => ?_) a
  rw [← ψ.map_nsmul_eq_pow, ← ψ.map_add_eq_mul, hψ.eq_iff, show weight o (.inl o) = 1 by simp [weight],
    nsmul_one] at e
  have := weight_cases o a
  have := weight_cases o b
  grind

def IsCovariant (μ : Matrix (Index n) (Index n) (Transverse p n)) : Prop :=
  ∀ A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p], ∃ (s : Index n → Transverse p n)
    (g g' : Matrix (Index n) (Index n) (Transverse p n)), HasLinearPart s A ∧ g.map constantCoeff = A ∧
      g'.map constantCoeff = A ∧ μ * g = g' * μ.map (subst s)

def minors {R : Type} [CommRing R] (M : Matrix κ κ R) : Matrix (κ × κ) (κ × κ) R :=
  .of fun a b => M a.1 b.1 * M a.2 b.2 - M a.1 b.2 * M a.2 b.1

omit [DecidableEq κ] in
theorem minors_mul {R : Type} [CommRing R] (M N : Matrix κ κ R) :
    minors M * N ⊗ₖ N = minors (M * N) ∧ M ⊗ₖ M * minors N = minors (M * N) := by
  constructor <;> ext a b <;> simp only [minors, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum] <;> congr 1
  on_goal 2 => rw [Finset.sum_comm]
  all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {μ : Matrix (Index n) (Index n) (Transverse p n)}

theorem IsCovariant.minors_eq_zero (h : IsCovariant μ) (hp : p ≠ 2) (o : Fin n) (h2 : Vanishes 2 μ) :
    minors μ = 0 := by
  have equi (j) : IsEquivariant (fun A => A ⊗ₖ A) j (minors μ) := fun A hA => by
    obtain ⟨s, g, g', hs, hg, hg', e⟩ := h A hA
    have s0 := hasSubst_of_constantCoeff_zero fun i => (hs i).1
    have : (minors μ).map (subst s) = minors (μ.map (subst s)) :=
      Matrix.ext fun a b => by simp [minors, subst_sub s0, subst_mul s0]
    refine ⟨s, g ⊗ₖ g, g' ⊗ₖ g', hs, by ext; simp [← hg], by ext; simp [← hg'], Vanishes.zero.of_eq ?_⟩
    rw [this, (minors_mul _ _).1, (minors_mul _ _).2, e, sub_self]
  refine eq_zero_of_vanishes 4 fun j => ?_
  induction j with
  | zero =>
    refine fun a b => sub_mem ?_ ?_ <;> exact mul_mem_orderIdeal (j := 2) (k := 2) (h2 _ _) (h2 _ _)
  | succ j ih =>
    obtain ⟨ψ, hψ⟩ := exists_injective_addChar hp
    refine (equi _).vanishes_of_diagonal ih (fun A hA => ?_) (t := fun a => ψ (weight o a))
      (fun i => by simp [← ψ.map_add_eq_mul, weight]) (Matrix.diagonal_kronecker_diagonal _ _) (.inl o)
      fun a b e => ?_
    · rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
      rw [Matrix.det_kronecker]
      exact (hA.pow _).mul (hA.pow _)
    simp only [← ψ.map_nsmul_eq_pow, ← ψ.map_add_eq_mul, hψ.eq_iff,
      show weight o (.inl o) = 1 by simp [weight], nsmul_one] at e
    have : b.1 = b.2 := by
      have := weight_cases o a.1
      have := weight_cases o a.2
      have := weight_cases o b.1
      have := weight_cases o b.2
      grind
    simp [minors, this]

omit [DecidableEq κ] in
theorem exists_eq_vecMulVec {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {M : Matrix κ κ R} (h : minors M = 0) {i k : κ} (h0 : M i k ≠ 0) :
    ∃ a b : κ → R, M = Matrix.vecMulVec a b ∧ ∀ d, (∀ l, d ∣ b l) → IsUnit d := by
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨b, hb, h1⟩ := Finset.extract_gcd (s := .univ) (M i) ⟨k, Finset.mem_univ k⟩
  generalize Finset.univ.gcd (M i) = c at hb
  simp only [Finset.mem_univ, forall_const] at hb
  obtain ⟨c0, b0⟩ := mul_ne_zero_iff.1 (hb k ▸ h0)
  have e (m l) : M m k * b l = b k * M m l := mul_left_cancel₀ c0 <| by
    have : M i k * M m l - M i l * M m k = 0 := congrFun₂ h (i, m) (k, l)
    rw [hb, hb] at this
    linear_combination -this
  have (m : κ) : b k ∣ M m k := by
    have := Finset.dvd_gcd (s := .univ) fun l _ => Dvd.intro _ (e m l).symm
    simpa [h1] using this.trans (Finset.gcd_mul_left' _ _ _).dvd
  choose a ha using this
  exact ⟨a, b, Matrix.ext fun m l => mul_left_cancel₀ b0 (by rw [← e, ha, mul_assoc]; rfl),
    fun d hd => isUnit_of_dvd_one (h1 ▸ Finset.dvd_gcd fun l _ => hd l)⟩

theorem eq_zero_of_forall_parallel {v : Index n → ℤ_[p]}
    (h : ∀ A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p], ∀ k l, (A *ᵥ v) k * v l = (A *ᵥ v) l * v k) (k) :
    v k = 0 := by
  rcases k with k | k
  · have := h (.fromBlocks 1 0 1 1) (by
      simp [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply])
      (.inl k) (.inr k)
    simp [Matrix.fromBlocks_mulVec] at this
    exact mul_self_eq_zero.1 (by linear_combination -this)
  · have := h (.fromBlocks 1 1 0 1) (by
      simp [SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply])
      (.inl k) (.inr k)
    simp [Matrix.fromBlocks_mulVec] at this
    exact mul_self_eq_zero.1 (by linear_combination this)

theorem IsCovariant.exists_factors (h : IsCovariant μ) (hp : p ≠ 2) (h2 : Vanishes 2 μ) (sq : μ * μ = 0) :
    ∃ a b : Index n → Transverse p n, μ = Matrix.vecMulVec a b ∧ b ⬝ᵥ a = 0 ∧
      (∀ i, constantCoeff (a i) = 0 ∧ constantCoeff (b i) = 0) ∧
      (a ≠ 0 → ∀ d, (∀ i, d ∣ b i) → IsUnit d) := by
  by_cases! h0 : ∀ i k, μ i k = 0
  · exact ⟨0, 0, Matrix.ext (by simpa using h0), by simp, by simp, by simp⟩
  obtain ⟨i, k, h0⟩ := h0
  have := RegularLocal.mvPowerSeries ℤ_[p] (Index n)
  have := RegularLocal.isDomain (Transverse p n)
  have := RegularLocal.uniqueFactorizationMonoid (Transverse p n)
  obtain ⟨a, b, rfl, prim⟩ := exists_eq_vecMulVec (h.minors_eq_zero hp (i.elim id id) h2) h0
  obtain ⟨a0, b0⟩ := mul_ne_zero_iff.1 (show a i * b k ≠ 0 from h0)
  have parallel (A) (hA : A ∈ Matrix.symplecticGroup (Fin n) ℤ_[p]) (l m) :
      (A *ᵥ constantCoeff ∘ a) l * constantCoeff (a m) = (A *ᵥ constantCoeff ∘ a) m * constantCoeff (a l) ∧
      (constantCoeff ∘ b ᵥ* A) l * constantCoeff (b m) = (constantCoeff ∘ b ᵥ* A) m * constantCoeff (b l) := by
    obtain ⟨s, g, g', hs, hg, hg', e⟩ := h A hA
    have s0 := fun i => (hs i).1
    have : (Matrix.vecMulVec a b).map (subst s) = Matrix.vecMulVec (subst s ∘ a) (subst s ∘ b) :=
      Matrix.ext fun _ _ => subst_mul (hasSubst_of_constantCoeff_zero s0) _ _
    rw [this, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec] at e
    have e (l m) : a l * (b ᵥ* g) m = (g' *ᵥ subst s ∘ a) l * subst s (b m) := congrFun₂ e l m
    constructor
    · have det : g.det ≠ 0 := fun z => (SymplecticGroup.symplectic_det hA).ne_zero <| by
        rw [← hg, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]
      obtain ⟨q, hq⟩ := Function.ne_iff.1 fun z : b ᵥ* g = 0 =>
        b0 (congrFun (Matrix.eq_zero_of_vecMul_eq_zero det z) k)
      have : (g' *ᵥ subst s ∘ a) l * a m = (g' *ᵥ subst s ∘ a) m * a l := mul_left_cancel₀ hq <| by
        linear_combination (g' *ᵥ subst s ∘ a) l * e m q - (g' *ᵥ subst s ∘ a) m * e l q
      simpa only [map_mul, RingHom.map_mulVec, hg', Function.comp_def, constantCoeff_subst_eq s0] using
        congrArg constantCoeff this
    · have : (b ᵥ* g) l * subst s (b m) = (b ᵥ* g) m * subst s (b l) := mul_left_cancel₀ a0 <| by
        linear_combination subst s (b m) * e i l - subst s (b l) * e i m
      simpa only [map_mul, RingHom.map_vecMul, hg, constantCoeff_subst_eq s0] using
        congrArg constantCoeff this
  refine ⟨a, b, rfl, ?_, fun l => ⟨?_, ?_⟩, fun _ => prim⟩
  · rw [Matrix.vecMulVec_mul_vecMulVec] at sq
    simpa [Matrix.vecMulVec_apply, a0, b0] using congrFun₂ sq i k
  · exact eq_zero_of_forall_parallel (v := constantCoeff ∘ a) (fun A hA l m => (parallel A hA l m).1) l
  · refine eq_zero_of_forall_parallel (v := constantCoeff ∘ b) (fun A hA l m => ?_) l
    rw [← Matrix.vecMul_transpose]
    exact (parallel _ (SymplecticGroup.transpose_mem hA) l m).2

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Bundle
