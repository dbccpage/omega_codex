import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.IteratedDerivatives

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
variable {N : ℕ}

theorem Tow.an' (X : Tow Φ K N) (h : Φ.Fam l) : X.S ≤ AnalyticFunctionRing h := fun f hf => X.an f hf
theorem Tow.D_zero (X : Tow Φ K N) (h : Φ.Fam l) (f) : X.D 0 f = f := Subtype.ext (coordDeriv_index_zero h f.1)
theorem Tow.D_D (X : Tow Φ K N) (h : Φ.Fam l) (β β' f) : X.D β (X.D β' f) = X.D (β + β') f :=
  Subtype.ext (coordinateDeriv_coordinateDeriv h β β' (X.an' h f.2))
theorem Tow.D_add (X : Tow Φ K N) (h : Φ.Fam l) (β f f') : X.D β (f + f') = X.D β f + X.D β f' :=
  Subtype.ext (by
    show dy Φ β (f.1 + f'.1) = dy Φ β f.1 + dy Φ β f'.1
    exact coordDeriv_add h β (X.an' h f.2) (X.an' h f'.2))
theorem Tow.D_mul (X : Tow Φ K N) (h : Φ.Fam l) (β f f') : X.D β (f * f') =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β, (∏ i, (β i).choose (x.1 i)) • (X.D x.1 f * X.D x.2 f') := by
  apply Subtype.ext
  show dy Φ β (f.1 * f'.1) = _
  rw [coordDeriv_mul_leibniz h β (X.an' h f.2) (X.an' h f'.2)]
  simp [Tow.D]

theorem mem_tower_of_mem_polynomialSubring (X : Tow Φ K N) {x : BaseFunction Φ} (hx : x ∈ Pol Φ K) : x ∈ X.S := X.le (pol_le hx)

theorem exists_invariant_integral_denominator (X : Tow Φ K N) (h : Std Φ K l) : ∃ e : X.S, e.1 = bd Φ ∧ IsIntegral (Pol Φ K) e.1 ∧
    (∀ σ : X.G, σ.1 e = e) ∧ ∀ φ : X.S →+* ℂ, ‖φ e‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ (cc Φ ^ 2 - 1) := by
  obtain ⟨D', hD, hj⟩ := bd_pol h
  have hP : ∀ x, pol Φ K x ∈ Pol Φ K := fun x => by rw [← pol_range]; exact RingHom.mem_range_self _ x
  have hbd : bd Φ ∈ Pol Φ K := hD ▸ hP _
  refine ⟨⟨bd Φ, mem_tower_of_mem_polynomialSubring X hbd⟩, rfl, ?_, ?_, ?_⟩
  · exact isIntegral_algebraMap (R := Pol Φ K) (A := BaseFunction Φ) (x := ⟨bd Φ, hbd⟩)
  · intro σ
    exact (X.fixed _).2 (pol_le hbd) σ.1 σ.2
  · intro φ
    let ι : MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1) →+* X.S := (pol Φ K).codRestrict X.S (fun x => mem_tower_of_mem_polynomialSubring X (hP x))
    have h1 := hj (φ.comp ι)
    have q1 : (φ.comp ι) (Φ.b * D') = φ ⟨bd Φ, mem_tower_of_mem_polynomialSubring X hbd⟩ := by
      show φ ⟨pol Φ K (Φ.b * D'), _⟩ = _
      congr 1; exact Subtype.ext hD
    have q2 : (fun i => (φ.comp ι) (MvPolynomial.X i)) = fun i => φ (X.y i) := by
      funext i
      show φ ⟨pol Φ K (MvPolynomial.X i), _⟩ = φ (X.y i)
      congr 1; apply Subtype.ext; simp [pol, Tow.y]
    rw [q1, q2] at h1; exact h1

theorem size_iff_isIntegral_and_norm_le (X : Tow Φ K N) {e : X.S} (he : e.1 = bd Φ) {s : ℕ} {f : X.S} :
    X.HasIntegralSize s f ↔ IsIntegral (Pol Φ K) (e ^ s * f).1 ∧
      ∀ φ : X.S →+* ℂ, ‖φ (e ^ s * f)‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ ((cc Φ ^ 2 + 1) * s) := by
  have hv : (e ^ s * f).1 = bd Φ ^ s * f.1 := by simp [he]
  constructor
  · rintro ⟨h', h1, h2, h3⟩
    have : h' = e ^ s * f := Subtype.ext (h1.trans hv.symm)
    subst this; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨_, hv, h2, h3⟩

theorem norm_mul_le_pow_of_add_le {x y : ℂ} {B : ℝ} (hB : 1 ≤ B) {p q r : ℕ} (hx : ‖x‖ ≤ B ^ p) (hy : ‖y‖ ≤ B ^ q)
    (hr : p + q ≤ r) : ‖x * y‖ ≤ B ^ r := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ B ^ p * B ^ q := mul_le_mul hx hy (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ = B ^ (p + q) := (pow_add B p q).symm
    _ ≤ B ^ r := pow_le_pow_right₀ hB hr

theorem norm_sum_zsmul_le_two_pow_mul {J : Type} (A : Finset J) (c : J → ℤ) (z : J → ℂ) {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (hz : ∀ j ∈ A, ‖z j‖ ≤ M) (hc : ∑ j ∈ A, |c j| ≤ 2 ^ k) : ‖∑ j ∈ A, c j • z j‖ ≤ 2 ^ k * M := by
  calc ‖∑ j ∈ A, c j • z j‖ ≤ ∑ j ∈ A, ‖c j • z j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ A, |(c j : ℝ)| * M := Finset.sum_le_sum fun j hj => by
        rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
        exact mul_le_mul_of_nonneg_left (hz j hj) (abs_nonneg _)
    _ = ((∑ j ∈ A, |c j| : ℤ) : ℝ) * M := by push_cast; rw [Finset.sum_mul]
    _ ≤ 2 ^ k * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM

theorem isIntegral_tower_aut_apply (X : Tow Φ K N) (σ : X.G) (x : X.S) (hx : IsIntegral (Pol Φ K) x.1) :
    IsIntegral (Pol Φ K) (σ.1 x).1 := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p, hm, ?_⟩
  let ι : Pol Φ K →+* X.S := Subring.inclusion (pol_le.trans X.le)
  have hfix : σ.1.toRingHom.comp ι = ι := RingHom.ext fun q => (X.fixed (ι q)).2 (pol_le q.2) σ.1 σ.2
  have hc : X.S.subtype.comp ι = algebraMap (Pol Φ K) (BaseFunction Φ) := RingHom.ext fun _ => rfl
  have key : ∀ y : X.S, Polynomial.eval₂ (algebraMap (Pol Φ K) (BaseFunction Φ)) y.1 p = X.S.subtype (Polynomial.eval₂ ι y p) := by
    intro y; rw [Polynomial.hom_eval₂, hc]; rfl
  rw [key] at hp ⊢
  have h0 : Polynomial.eval₂ ι x p = 0 := X.S.subtype_injective (by rw [hp, map_zero])
  have h2 := Polynomial.hom_eval₂ p ι σ.1.toRingHom x
  rw [hfix] at h2
  have h3 : Polynomial.eval₂ ι (σ.1 x) p = σ.1 (Polynomial.eval₂ ι x p) := h2.symm
  rw [h3, h0, map_zero, map_zero]

theorem sum_antidiagonal_prod_choose {n : ℕ} (β : Fin n →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β, ∏ i, (β i).choose (x.1 i) = 2 ^ β.degree := by
  have h1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β, ∏ i, (β i).choose (x.1 i) =
      ∑ γ ∈ Fintype.piFinset (fun i => Finset.range (β i + 1)), ∏ i, (β i).choose (γ i) := by
    refine Finset.sum_nbij' (fun x => ⇑x.1)
      (fun γ => (Finsupp.equivFunOnFinite.symm γ, β - Finsupp.equivFunOnFinite.symm γ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x.1 + x.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have := congrArg (fun u => u i) hx'
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      omega
    · intro γ hγ
      rw [Fintype.mem_piFinset] at hγ
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext i
      have := Finset.mem_range.1 (hγ i)
      simp
      omega
    · intro x hx
      have hx' : x.1 + x.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      refine Prod.ext (by simp) ?_
      simp [← hx']
    · intro γ _
      ext i; simp
    · intro x _; rfl
  rw [h1, ← Finset.prod_univ_sum]
  simp only [Nat.sum_range_choose]
  rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

theorem Tow.isSz (X : Tow Φ K N) (h : Std Φ K l) : IsSz X.HasIntegralSize := by
  obtain ⟨e, he, hei, -, heb⟩ := exists_invariant_integral_denominator X h
  have hB : ∀ φ : X.S →+* ℂ, (2:ℝ) ≤ 2 + ‖fun i => φ (X.y i)‖ := fun φ => by
    linarith [norm_nonneg (fun i => φ (X.y i))]
  have hep : ∀ (φ : X.S →+* ℂ) (k : ℕ), ‖φ (e ^ k)‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ ((cc Φ ^ 2 - 1) * k) := by
    intro φ k; rw [map_pow, norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (heb φ) k
  have hI : ∀ k, IsIntegral (Pol Φ K) (e ^ k).1 := fun k => by
    rw [SubmonoidClass.coe_pow]; exact hei.pow k
  have hc : cc Φ ^ 2 - 1 + 1 ≤ cc Φ ^ 2 + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s s' f hf hs
    rw [size_iff_isIntegral_and_norm_le X he] at hf ⊢
    obtain ⟨h1, h2⟩ := hf
    have q : e ^ s' * f = e ^ (s' - s) * (e ^ s * f) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
    rw [q]
    refine ⟨?_, fun φ => ?_⟩
    · show IsIntegral _ ((e ^ (s' - s)).1 * (e ^ s * f).1)
      exact (hI _).mul h1
    · rw [map_mul]
      have a1 : (cc Φ ^ 2 - 1) * (s' - s) ≤ (cc Φ ^ 2 + 1) * (s' - s) := Nat.mul_le_mul_right _ (by omega)
      have a2 : (cc Φ ^ 2 + 1) * (s' - s) + (cc Φ ^ 2 + 1) * s = (cc Φ ^ 2 + 1) * s' := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hs]
      exact norm_mul_le_pow_of_add_le (by linarith [hB φ]) (hep φ _) (h2 φ) (by linarith)
  · intro s s' f f' hf hf'
    rw [size_iff_isIntegral_and_norm_le X he] at hf hf' ⊢
    have q : e ^ (s + s') * (f * f') = (e ^ s * f) * (e ^ s' * f') := by ring
    rw [q]
    refine ⟨?_, fun φ => ?_⟩
    · show IsIntegral _ ((e ^ s * f).1 * (e ^ s' * f').1)
      exact hf.1.mul hf'.1
    · rw [map_mul]
      exact norm_mul_le_pow_of_add_le (by linarith [hB φ]) (hf.2 φ) (hf'.2 φ) (le_of_eq (Nat.mul_add _ _ _).symm)
  · rw [size_iff_isIntegral_and_norm_le X he]
    refine ⟨?_, fun φ => by simp⟩
    simp only [pow_zero, mul_one, OneMemClass.coe_one]
    exact isIntegral_one
  · intro J A c f s k hf hck
    simp only [size_iff_isIntegral_and_norm_le X he] at hf ⊢
    have q : e ^ (s + k) * ∑ j ∈ A, c j • f j = e ^ k * ∑ j ∈ A, c j • (e ^ s * f j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_add, add_comm k s]
    rw [q]
    have a1 : (cc Φ ^ 2 - 1) * k + k ≤ (cc Φ ^ 2 + 1) * k := by
      calc (cc Φ ^ 2 - 1) * k + k = (cc Φ ^ 2 - 1 + 1) * k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    refine ⟨?_, fun φ => ?_⟩
    · show IsIntegral _ (X.S.subtype (e ^ k) * X.S.subtype (∑ j ∈ A, c j • (e ^ s * f j)))
      refine (hI k).mul ?_
      rw [map_sum]
      simp only [map_zsmul]
      exact IsIntegral.sum _ fun j hj => (hf j hj).1.zsmul (c j)
    · rw [map_mul]
      have hs : ‖φ (∑ j ∈ A, c j • (e ^ s * f j))‖ ≤
          (2 + ‖fun i => φ (X.y i)‖) ^ (k + (cc Φ ^ 2 + 1) * s) := by
        rw [map_sum]; simp only [map_zsmul]
        refine (norm_sum_zsmul_le_two_pow_mul A c (fun j => φ (e ^ s * f j)) (pow_nonneg (by linarith [hB φ]) _)
          (fun j hj => (hf j hj).2 φ) hck).trans ?_
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hB φ) k)
          (pow_nonneg (by linarith [hB φ]) _)
      exact norm_mul_le_pow_of_add_le (by linarith [hB φ]) (hep φ k) hs (by linarith)

theorem Tow.HasIntegralSize.smul {X : Tow Φ K N} (h : Std Φ K l) {s f} (hf : X.HasIntegralSize s f) (σ : X.G) : X.HasIntegralSize s (σ.1 f) := by
  obtain ⟨e, he, -, hσ, -⟩ := exists_invariant_integral_denominator X h
  rw [size_iff_isIntegral_and_norm_le X he] at hf ⊢
  have q : e ^ s * σ.1 f = σ.1 (e ^ s * f) := by rw [map_mul, map_pow, hσ]
  rw [q]
  refine ⟨isIntegral_tower_aut_apply X σ _ hf.1, fun φ => ?_⟩
  have h1 := hf.2 (φ.comp σ.1.toRingHom)
  have hy : ∀ i, σ.1 (X.y i) = X.y i := fun i =>
    (X.fixed (X.y i)).2 (pol_le (Subring.subset_closure (Or.inr ⟨i, rfl⟩))) σ.1 σ.2
  have q2 : (fun i => (φ.comp σ.1.toRingHom) (X.y i)) = fun i => φ (X.y i) := by
    funext i; show φ (σ.1 (X.y i)) = _; rw [hy]
  rw [q2] at h1
  exact h1
theorem Tow.Nice.sz {X : Tow Φ K N} (h : Std Φ K l) {t s f} (hf : X.Nice t s f) : X.HasIntegralSize s f := by
  simpa [X.D_zero h.fam] using hf 0
theorem Tow.Nice.smul {X : Tow Φ K N} (h : Std Φ K l) {t s f} (hf : X.Nice t s f) (σ : X.G) : X.Nice t s (σ.1 f) := by
  intro β
  have q : X.D β (σ.1 f) = σ.1 (X.D β f) := Subtype.ext (X.comm σ β f).symm
  rw [q]; exact Tow.HasIntegralSize.smul h (hf β) σ
theorem Tow.Nice.mono {X : Tow Φ K N} (h : Std Φ K l) {t s t' s' f} (hf : X.Nice t s f) (ht : t ≤ t') (hs : s ≤ s') :
    X.Nice t' s' f := by
  intro β
  exact (X.isSz h).mono (hf β) (by gcongr)
theorem Tow.Nice.sum {X : Tow Φ K N} (h : Std Φ K l) {J : Type} (A : Finset J) (c : J → ℤ) (f : J → X.S) (t s k : ℕ)
    (hf : ∀ j ∈ A, X.Nice t s (f j)) (hc : ∑ j ∈ A, |c j| ≤ 2 ^ k) : X.Nice t (s + k) (∑ j ∈ A, c j • f j) := by
  intro β
  let Dβ : X.S →+ X.S := AddMonoidHom.mk' (X.D β) (X.D_add h.fam β)
  have q : X.D β (∑ j ∈ A, c j • f j) = ∑ j ∈ A, c j • X.D β (f j) :=
    (map_sum Dβ _ _).trans (Finset.sum_congr rfl fun j _ => map_zsmul Dβ (c j) (f j))
  rw [q]
  exact (X.isSz h).mono ((X.isSz h).sum A c (fun j => X.D β (f j))
    (s + t * β.degree * Nat.log 2 (β.degree + 2)) k (fun j hj => hf j hj β) hc) (le_of_eq (by ring))

theorem derivSizeBound_one (X : Tow Φ K N) (h : Std Φ K l) (t : ℕ) : X.Nice t 0 1 := by
  intro β
  by_cases hβ : β = 0
  · subst hβ; simpa [X.D_zero h.fam] using (X.isSz h).one
  · have : X.D β 1 = 0 := Subtype.ext (by
      show dy Φ β 1 = 0
      rw [← map_one (cst Φ)]; exact coordDeriv_const_of_ne_zero h.fam hβ 1)
    rw [this]; exact IsSz.zero (X.isSz h) _

theorem mul_log_two_superadditive (T a b : ℕ) : T * a * Nat.log 2 (a + 2) + T * b * Nat.log 2 (b + 2) ≤
    T * (a + b) * Nat.log 2 (a + b + 2) := by
  have m1 := Nat.mul_le_mul_left (T * a) (Nat.log_mono_right (b := 2) (show a + 2 ≤ a + b + 2 by omega))
  have m2 := Nat.mul_le_mul_left (T * b) (Nat.log_mono_right (b := 2) (show b + 2 ≤ a + b + 2 by omega))
  calc _ ≤ T * a * Nat.log 2 (a + b + 2) + T * b * Nat.log 2 (a + b + 2) := Nat.add_le_add m1 m2
    _ = _ := by ring

theorem mul_log_two_add_le_succ (T d : ℕ) : T * d * Nat.log 2 (d + 2) + d ≤ (T + 1) * d * Nat.log 2 (d + 2) := by
  have hL : 1 ≤ Nat.log 2 (d + 2) := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
  have a1 : d ≤ d * Nat.log 2 (d + 2) := by simpa using Nat.mul_le_mul_left d hL
  calc _ ≤ T * d * Nat.log 2 (d + 2) + d * Nat.log 2 (d + 2) := Nat.add_le_add_left a1 _
    _ = _ := by ring

theorem sum_antidiagonal_abs_prod_choose_le {n : ℕ} (β : Fin n →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β, |((∏ i, (β i).choose (x.1 i) : ℕ) : ℤ)| ≤ 2 ^ β.degree := by
  simp only [Nat.abs_cast]
  exact_mod_cast (sum_antidiagonal_prod_choose β).le

theorem tower_deriv_mul_leibniz (X : Tow Φ K N) (h : Φ.Fam l) (β f f') : X.D β (f * f') =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β,
      ((∏ i, (β i).choose (x.1 i) : ℕ) : ℤ) • (X.D x.1 f * X.D x.2 f') := by
  rw [X.D_mul h]
  exact Finset.sum_congr rfl fun x _ => (natCast_zsmul _ _).symm

theorem derivSizeBound_mul (X : Tow Φ K N) (h : Std Φ K l) {T s₁ s₂ : ℕ} {f₁ f₂ : X.S} (h₁ : X.Nice T s₁ f₁)
    (h₂ : X.Nice T s₂ f₂) : X.Nice (T + 1) (s₁ + s₂) (f₁ * f₂) := by
  intro β
  rw [tower_deriv_mul_leibniz X h.fam]
  refine (X.isSz h).mono ((X.isSz h).sum (Finset.HasAntidiagonal.antidiagonal β)
    (fun x => ((∏ i, (β i).choose (x.1 i) : ℕ) : ℤ)) (fun x => X.D x.1 f₁ * X.D x.2 f₂)
    (s₁ + s₂ + T * β.degree * Nat.log 2 (β.degree + 2)) β.degree ?_ (sum_antidiagonal_abs_prod_choose_le β)) ?_
  · intro x hx
    have hx' : x.1 + x.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have hdx : x.1.degree + x.2.degree = β.degree := by rw [← hx', map_add]
    refine (X.isSz h).mono ((X.isSz h).mul (h₁ x.1) (h₂ x.2)) ?_
    have a := mul_log_two_superadditive T x.1.degree x.2.degree
    rw [hdx] at a
    calc _ = s₁ + s₂ + (T * x.1.degree * Nat.log 2 (x.1.degree + 2) +
          T * x.2.degree * Nat.log 2 (x.2.degree + 2)) := by ring
      _ ≤ _ := Nat.add_le_add_left a _
  · calc _ = s₁ + s₂ + (T * β.degree * Nat.log 2 (β.degree + 2) + β.degree) := by ring
      _ ≤ _ := Nat.add_le_add_left (mul_log_two_add_le_succ T _) _

theorem Tow.Nice.prod {X : Tow Φ K N} (h : Std Φ K l) {J : Type} (A : Finset J) (s : J → ℕ) (f : J → X.S) (t k : ℕ)
    (hf : ∀ j ∈ A, X.Nice t (s j) (f j)) (hk : A.card ≤ 2 ^ k) : X.Nice (t + k) (∑ j ∈ A, s j) (∏ j ∈ A, f j) := by
  classical
  induction k generalizing A with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simpa using derivSizeBound_one X h t
    · have hA : A = {a} := Finset.eq_singleton_iff_unique_mem.2
        ⟨ha, fun b hb => Finset.card_le_one.1 (by simpa using hk) b hb a ha⟩
      subst hA
      simpa using hf a (Finset.mem_singleton_self a)
  | succ k ih =>
    obtain ⟨A₁, hA₁, hc₁⟩ := Finset.exists_subset_card_eq (s := A) (n := min A.card (2 ^ k)) (min_le_left _ _)
    have hc₂ : (A \ A₁).card ≤ 2 ^ k := by
      rw [Finset.card_sdiff_of_subset hA₁, hc₁]; rw [pow_succ] at hk; omega
    have h₁ := ih A₁ (fun j hj => hf j (hA₁ hj)) (by rw [hc₁]; exact min_le_right _ _)
    have h₂ := ih (A \ A₁) (fun j hj => hf j (Finset.sdiff_subset hj)) hc₂
    rw [← Finset.prod_sdiff hA₁, ← Finset.sum_sdiff hA₁]
    have := derivSizeBound_mul X h h₂ h₁
    convert this using 2
theorem Tow.Nice.cst_mul {X : Tow Φ K N} (h : Std Φ K l) {t s s' f} (hf : X.Nice t s f) {c : ℂ} (hc : cst Φ c ∈ X.S)
    (hs : X.HasIntegralSize s' ⟨_, hc⟩) : X.Nice t (s' + s) (⟨_, hc⟩ * f) := by
  intro β
  have q : X.D β (⟨_, hc⟩ * f) = ⟨_, hc⟩ * X.D β f := Subtype.ext (coordDeriv_const_mul h.fam β c f.1)
  rw [q, add_assoc]
  exact (X.isSz h).mul hs (hf β)
theorem Tow.sz_root (X : Tow Φ K N) {f : X.S} {m : ℕ} (hm : m ≠ 0) (hf : f ^ m = 1) : X.HasIntegralSize 0 f := by
  have h1 : f.1 ^ m = 1 := by simpa using congrArg Subtype.val hf
  refine ⟨f, by simp, ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hm, by simp [h1]⟩,
    fun φ => ?_⟩
  have : ‖φ f‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1
    (by rw [← norm_pow, ← map_pow, hf, map_one, norm_one])
  simp [this]

end MumfordTateTateForms.LG
