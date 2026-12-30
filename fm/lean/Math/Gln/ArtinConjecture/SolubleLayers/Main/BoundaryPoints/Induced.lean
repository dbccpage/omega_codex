import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open Classical
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {G H n m A : Type} [Group G] [Group H] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing A]

theorem exists_conj (r : G →* Matrix n n A) (π : G →* H) (U : Subgroup H) (b : H → A) (hb : ∀ x ∈ U, ∀ y ∈ U, b (x * y) = b x * b y)
    (o : n) (hr : ∀ g, r g o o = if π g ∈ U then b (π g) else 0) (s : m → H) (hs : ∀ x y, (s x)⁻¹ * s y ∈ U → x = y)
    (ht : ∀ x, ∃ t, ∃ u ∈ U, s x = π t * u) : ∃ (P : Matrix m n A) (Q : Matrix n m A), P * Q = 1 ∧
      ∀ g x y, (P * r g * Q) x y = if (s x)⁻¹ * π g * s y ∈ U then b ((s x)⁻¹ * π g * s y) else 0 := by
  choose t u hu e using ht
  obtain ⟨P, Q, h⟩ : ∃ (P : Matrix m n A) (Q : Matrix n m A),
      ∀ g x y, (P * r g * Q) x y = if (s x)⁻¹ * π g * s y ∈ U then b ((s x)⁻¹ * π g * s y) else 0 := by
    refine ⟨.of fun x j => b (u x)⁻¹ * r (t x)⁻¹ o j, .of fun j y => r (t y) j o * b (u y), fun g x y => ?_⟩
    trans b (u x)⁻¹ * r ((t x)⁻¹ * g * t y) o o * b (u y)
    · simp only [map_mul, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]; simp only [mul_assoc]
    rw [show (s x)⁻¹ * π g * s y = (u x)⁻¹ * π ((t x)⁻¹ * g * t y) * u y by simp [e, mul_assoc], hr]
    generalize π _ = z
    simp only [U.mul_mem_cancel_right (hu y), U.mul_mem_cancel_left (inv_mem (hu x))]
    split_ifs with k
    · rw [hb _ (mul_mem (inv_mem (hu x)) k) _ (hu y), hb _ (inv_mem (hu x)) _ k]
    · simp
  refine ⟨P, Q, Matrix.ext fun x y => ?_, h⟩
  have b1 : b 1 = 1 := by simpa using (hr 1).symm
  by_cases k : x = y
  · subst k; simpa [b1] using h 1 x x
  · simpa [k, mt (hs x y) k] using h 1 x y

theorem regAt {T A₀ ι : Type} [CommRing T] [CommRing A₀] [IsDomain A] [Fintype ι] {ρ : Det G n T} {f : T →+* A} {r : G →* Matrix n n A}
    (h : ρ.map f = .of r) {j : A₀ →+* A} (hj : Function.Injective j) (N : G → Matrix m m A₀) {P : Matrix m n A} {Q : Matrix n m A}
    (hc : Fintype.card m = Fintype.card n) (pq : P * Q = 1) (hN : ∀ g, (N g).map j = P * r g * Q) {U : Subgroup G} {g : ι → G}
    (hg : ∀ i, g i ∈ U) (hi : LinearIndependent A₀ fun i => N (g i)) (hι : Fintype.card ι = Fintype.card n * Fintype.card n)
    {φ : G} (hφ : (N φ).charpoly.rootMultiplicity 1 = 1) : D.FamilyExistence₇.RegAt ρ U φ (RingHom.ker f) := by
  obtain ⟨κ, _, k, hk⟩ : ∃ (κ : Type) (_ : Field κ) (k : A →+* κ), Function.Injective k := ⟨_, _, _, IsFractionRing.injective A (FractionRing A)⟩
  rw [← RingHom.ker_comp_of_injective f hk]
  refine .of_rep (r := k.mapMatrix.toMonoidHom.comp r) (by rw [← Det.map_map, h, Det.map_of]) hg ?_ hι ?_
  · let _ := (k.comp j).toAlgebra
    have := (faithfulSMul_iff_algebraMap_injective A₀ κ).2 (hk.comp hj)
    have h1 := (linearIndependent_algebraMap_comp_iff (S := κ) (v := fun i (x : m × m) => N (g i) x.1 x.2)).2
      (.of_comp (LinearEquiv.curry A₀ A₀ m m).toLinearMap hi)
    refine .of_comp (M' := m × m → κ) ⟨⟨fun X x => (P.map k * X * Q.map k) x.1 x.2, fun _ _ => by ext; simp [Matrix.mul_add, Matrix.add_mul]⟩,
      fun _ _ => by ext; simp⟩ ?_
    refine (congrArg (fun v : ι → m × m → κ => LinearIndependent κ v) (funext₂ fun i x => ?_)).mpr h1
    change (P.map k * (r (g i)).map k * Q.map k) x.1 x.2 = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← hN]; rfl
  · rwa [Polynomial.eq_rootMultiplicity_map hj, ← Matrix.charpoly_map, hN, Matrix.charpoly_mul_comm_of_le _ _ hc.ge, ← Matrix.mul_assoc,
      (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc)).1 pq, hc, Nat.sub_self, pow_zero, one_mul, one_mul,
      Polynomial.eq_rootMultiplicity_map hk, ← Matrix.charpoly_map, map_one, map_one] at hφ
end

open Polynomial in
theorem choose_add {e k : ℕ} (h : e < p ^ k) (n m : ℕ) : ((n + p ^ k * m).choose e : ZMod p) = n.choose e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, mul_add_one, ← add_assoc, ← coeff_X_add_one_pow, pow_add, add_pow_char_pow, one_pow, mul_add, mul_one, coeff_add,
      coeff_mul_X_pow', if_neg h.not_ge, zero_add, coeff_X_add_one_pow]

open MvPowerSeries in
theorem universalCharacterModP_eq (S : R.Setting p) (a : GQ → Fin S.d → ℤ_[p]) (g : GQ) : ArtinGalois.Data.universalCharacterModP a g = S.θ₀ (.ofAdd (a g)) := by
  refine MvPowerSeries.ext fun e => ?_
  change ∏ i, ArtinGalois.Data.padicBinomModP (a g i) (e i) = _
  generalize a g = x
  have lt : ∀ k, k < p ^ (k + 1) := fun k => k.lt_succ_self.trans (Nat.lt_pow_self hp.out.one_lt)
  obtain ⟨n, y, hx, hn⟩ : ∃ (n : Fin S.d → ℕ) (y : Fin S.d → ℤ_[p]), x = ∑ i, n i • Pi.single i 1 + p ^ (e.degree + 1) • y ∧
      ∀ i, ArtinGalois.Data.padicBinomModP (x i) (e i) = (n i).choose (e i) := by
    choose y hy using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec (e.degree + 1) (x i))
    refine ⟨fun i => (x i).appr (e.degree + 1), y, funext fun i => by simp [Pi.single_apply, ← hy], fun i => ?_⟩
    have le : e i + 1 ≤ e.degree + 1 := Nat.succ_le_succ (e.le_degree i)
    obtain ⟨m, hm⟩ := PadicInt.dvd_appr_sub_appr (x i) _ _ le
    rw [ArtinGalois.Data.padicBinomModP, ← choose_add (lt (e i)) _ m, ← hm, Nat.add_sub_cancel' (PadicInt.appr_mono _ le)]
  have : CharP (MvPowerSeries (Fin S.d) (ZMod p)) p := charP_of_injective_ringHom (C (σ := Fin S.d) (R := ZMod p)).injective p
  obtain ⟨z, z0, hz⟩ : ∃ z, constantCoeff z = 0 ∧ (S.θ₀ (.ofAdd y)).1 = 1 + z :=
    ⟨(S.θ₀ (.ofAdd y)).1 - 1, by simp [S.constantCoeff_θ₀], by ring⟩
  simp only [hn]
  simp only [hx, ofAdd_add, ofAdd_sum, ofAdd_nsmul, map_mul, map_prod, map_pow, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, S.θ₀_single]
  rw [hz, add_pow_char_pow, one_pow, mul_add, mul_one, map_add, coeff_of_lt_order (f := _ * z ^ _)
    ((Nat.cast_lt.2 (lt _)).trans_le ((le_order_pow_of_constantCoeff_eq_zero _ z0).trans (le_add_self.trans le_order_mul))), add_zero]
  have k : ∀ i, (1 + X i : MvPowerSeries (Fin S.d) (ZMod p)) ^ n i = ∑ k ∈ Finset.range (n i + 1), monomial (.single i k) ((n i).choose k : ZMod p) :=
    fun i => by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one, ← nsmul_eq_mul', X_pow_eq, ← map_nsmul, nsmul_one]
  simp only [k, Finset.prod_univ_sum, prod_monomial, map_sum]
  rw [Finset.sum_eq_single ⇑e (fun b _ h => coeff_monomial_ne (fun k => h (by rw [k]; ext; simp [Finsupp.single_apply])) _)]
  · simp
  · intro h
    obtain ⟨i, h⟩ : ∃ i, n i < e i := by simpa using h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt h])]; simp

end ArtinSoluble.Main.CrystallineBoundaryPoints
