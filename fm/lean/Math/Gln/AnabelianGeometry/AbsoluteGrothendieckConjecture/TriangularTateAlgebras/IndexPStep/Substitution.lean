import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.CoordinatesAndLaws

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] {g : ℕ}

theorem st_hs {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ K}
    (h : ∀ i, constantCoeff (a i) = 0) : HasSubst a := hasSubst_of_constantCoeff_zero h

theorem st_hsL : HasSubst (fun i : Fin g =>
    (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K)) := st_hs (fun i => by simp)

theorem hasSubst_X_inr₂ : HasSubst (fun i : Fin g =>
    (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) := st_hs (fun i => by simp)

theorem st_hsA : HasSubst (fun i : Fin g =>
    (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) := st_hs (fun i => by simp)

theorem st_subst_one {σ τ : Type} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries σ K) = 1 := by
  rw [← substAlgHom_apply ha, map_one]

theorem subst_C_mul {σ τ : Type} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (c : K)
    (f : MvPowerSeries σ K) : subst a (C c * f) = C c * subst a f := by
  rw [subst_mul ha, subst_C]

theorem inL_mul₂ (a b : MvPowerSeries (Fin g) K) : inL (a * b) = inL a * inL b :=
  subst_mul st_hsL a b
theorem inL_add₂ (a b : MvPowerSeries (Fin g) K) : inL (a + b) = inL a + inL b :=
  subst_add st_hsL a b
theorem inL_sub₂ (a b : MvPowerSeries (Fin g) K) : inL (a - b) = inL a - inL b :=
  subst_sub st_hsL a b
theorem inL_pow₂ (a : MvPowerSeries (Fin g) K) (n : ℕ) : inL (a ^ n) = inL a ^ n :=
  subst_pow st_hsL a n
theorem inL_one₂ : inL (1 : MvPowerSeries (Fin g) K) = 1 := st_subst_one st_hsL
theorem inL_C (c : K) : inL (C c : MvPowerSeries (Fin g) K) = C c := subst_C c

theorem st_inR_mul (a b : MvPowerSeries (Fin g) K) : inR (a * b) = inR a * inR b :=
  subst_mul hasSubst_X_inr₂ a b
theorem st_inR_add (a b : MvPowerSeries (Fin g) K) : inR (a + b) = inR a + inR b :=
  subst_add hasSubst_X_inr₂ a b
theorem st_inR_sub (a b : MvPowerSeries (Fin g) K) : inR (a - b) = inR a - inR b :=
  subst_sub hasSubst_X_inr₂ a b
theorem st_inR_pow (a : MvPowerSeries (Fin g) K) (n : ℕ) : inR (a ^ n) = inR a ^ n :=
  subst_pow hasSubst_X_inr₂ a n
theorem st_inR_one : inR (1 : MvPowerSeries (Fin g) K) = 1 := st_subst_one hasSubst_X_inr₂
theorem st_inR_C (c : K) : inR (C c : MvPowerSeries (Fin g) K) = C c := subst_C c

theorem addV_mul (a b : MvPowerSeries (Fin g) K) : addV (a * b) = addV a * addV b :=
  subst_mul st_hsA a b
theorem addV_add (a b : MvPowerSeries (Fin g) K) : addV (a + b) = addV a + addV b :=
  subst_add st_hsA a b
theorem addV_sub (a b : MvPowerSeries (Fin g) K) : addV (a - b) = addV a - addV b :=
  subst_sub st_hsA a b
theorem addV_pow (a : MvPowerSeries (Fin g) K) (n : ℕ) : addV (a ^ n) = addV a ^ n :=
  subst_pow st_hsA a n
theorem addV_one : addV (1 : MvPowerSeries (Fin g) K) = 1 := st_subst_one st_hsA
theorem addV_C (c : K) : addV (C c : MvPowerSeries (Fin g) K) = C c := subst_C c

theorem st_eq_one_of_pow [CharZero K] {σ : Type} {n : ℕ} (hn : n ≠ 0) {w : MvPowerSeries σ K}
    (h1 : constantCoeff w = 1) (hw : w ^ n = 1) : w = 1 := by
  have hu : IsUnit (∑ i ∈ Finset.range n, w ^ i) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn)
  have h := mul_geom_sum w n
  rw [hw, sub_self] at h
  exact sub_eq_zero.1 (hu.mul_left_eq_zero.1 h)

theorem st_bind_supp {σ τ k : Type} [CommRing k] {s : Set σ} {t : Set τ}
    (f : σ → MvPolynomial τ k) {φ : MvPolynomial σ k} (hφ : φ ∈ MvPolynomial.supported k s)
    (hf : ∀ i ∈ s, f i ∈ MvPolynomial.supported k t) :
    MvPolynomial.bind₁ f φ ∈ MvPolynomial.supported k t := by
  classical
  rw [MvPolynomial.mem_supported] at hφ ⊢
  intro x hx
  obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.1 (MvPolynomial.vars_bind₁ f φ hx)
  exact MvPolynomial.mem_supported.1 (hf i (hφ hi)) hx'

theorem st_bind_fix {σ k : Type} [CommRing k] {s : Set σ} (f : σ → MvPolynomial σ k)
    {φ : MvPolynomial σ k} (hφ : φ ∈ MvPolynomial.supported k s)
    (hf : ∀ i ∈ s, f i = MvPolynomial.X i) : MvPolynomial.bind₁ f φ = φ := by
  rw [MvPolynomial.supported_eq_range_rename, AlgHom.mem_range] at hφ
  obtain ⟨ψ, rfl⟩ := hφ
  rw [MvPolynomial.bind₁_rename]
  have : f ∘ ((↑) : s → σ) = MvPolynomial.X ∘ ((↑) : s → σ) := funext fun i => hf i i.2
  rw [this, MvPolynomial.rename_eq_aeval]
  rfl

theorem st_bind_X_comp {σ τ k : Type} [CommRing k] (e : σ → τ) (φ : MvPolynomial σ k) :
    MvPolynomial.bind₁ (fun i => (MvPolynomial.X (e i) : MvPolynomial τ k)) φ =
      MvPolynomial.rename e φ := by
  rw [MvPolynomial.rename_eq_aeval]; rfl

end

end AbsoluteGrothendieck.UltrametricPolydiscs
