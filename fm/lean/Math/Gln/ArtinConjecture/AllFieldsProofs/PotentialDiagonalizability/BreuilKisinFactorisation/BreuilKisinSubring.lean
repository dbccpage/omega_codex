import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreuilKisinMatrixChain
open PadicHodge
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem pow_period {R : Type} [CommRing R] {x : R} {f : ℕ} (h : x ^ p ^ f = x) (k : ℕ) :
    x ^ p ^ (f * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

def R0 (K : PadicCoeffField p) : Subring (Fl p) where
  carrier := {x | (∃ f, 0 < f ∧ x ^ p ^ f = x) ∧ ∀ g ∈ K.fixingSubgroup, σF g x = x}
  mul_mem' := by
    rintro x y ⟨⟨f, f0, hf⟩, gx⟩ ⟨⟨e, e0, he⟩, gy⟩
    refine ⟨⟨f * e, Nat.mul_pos f0 e0, ?_⟩, fun g hg => by rw [map_mul, gx g hg, gy g hg]⟩
    rw [mul_pow, pow_period hf, mul_comm f e, pow_period he]
  one_mem' := ⟨⟨1, one_pos, one_pow _⟩, fun g _ => map_one _⟩
  add_mem' := by
    rintro x y ⟨⟨f, f0, hf⟩, gx⟩ ⟨⟨e, e0, he⟩, gy⟩
    refine ⟨⟨f * e, Nat.mul_pos f0 e0, ?_⟩, fun g hg => by rw [map_add, gx g hg, gy g hg]⟩
    rw [add_pow_char_pow, pow_period hf, mul_comm f e, pow_period he]
  zero_mem' := ⟨⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩, fun g _ => map_zero _⟩
  neg_mem' := by
    rintro x ⟨⟨f, f0, hf⟩, gx⟩
    refine ⟨⟨f, f0, ?_⟩, fun g hg => by rw [map_neg, gx g hg]⟩
    rw [neg_eq_zero_sub, sub_pow_char_pow, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), hf]

theorem mem_wittSubring_iff_coeff {K : PadicCoeffField p} (a : Ainf p) : a ∈ WittResidueFieldSet K ↔ ∀ i, a.coeff i ∈ R0 K := Iff.rfl

def WkS (K : PadicCoeffField p) : Subring (Ainf p) := (WittVector.map (R0 K).subtype).range

theorem mem_wittSubring_bundled_iff {K : PadicCoeffField p} (a : Ainf p) : a ∈ WkS K ↔ a ∈ WittResidueFieldSet K := by
  rw [mem_wittSubring_iff_coeff]
  constructor
  · rintro ⟨b, rfl⟩ i
    rw [WittVector.map_coeff]
    exact (b.coeff i).2
  · intro h
    exact ⟨WittVector.mk p fun i => ⟨a.coeff i, h i⟩, WittVector.ext fun i => by
      rw [WittVector.map_coeff]; rfl⟩

theorem mul_mem_wittSubring {K : PadicCoeffField p} {a b : Ainf p} (ha : a ∈ WittResidueFieldSet K) (hb : b ∈ WittResidueFieldSet K) : a * b ∈ WittResidueFieldSet K :=
  (mem_wittSubring_bundled_iff _).1 (mul_mem ((mem_wittSubring_bundled_iff _).2 ha) ((mem_wittSubring_bundled_iff _).2 hb))

def BreuilKisinSubring (K : PadicCoeffField p) (u : Fl p) : Subring (Ainf p) where
  carrier := Sfr K u
  mul_mem' := by
    rintro x y ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    let c : ℕ → Ainf p := fun k => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, a q.1 * b q.2
    refine ⟨c, fun k => (mem_wittSubring_bundled_iff _).1 (sum_mem fun q _ =>
      mul_mem ((mem_wittSubring_bundled_iff _).2 (a1 q.1)) ((mem_wittSubring_bundled_iff _).2 (b1 q.2))), fun N => ?_⟩
    let P : Polynomial (Ainf p) := ∑ i ∈ Finset.range N, Polynomial.monomial i (a i)
    let Q : Polynomial (Ainf p) := ∑ i ∈ Finset.range N, Polynomial.monomial i (b i)
    let R : Polynomial (Ainf p) := ∑ i ∈ Finset.range N, Polynomial.monomial i (c i)
    have cP : ∀ i, P.coeff i = if i < N then a i else 0 := fun i => by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range]
    have cQ : ∀ i, Q.coeff i = if i < N then b i else 0 := fun i => by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range]
    have cR : ∀ i, R.coeff i = if i < N then c i else 0 := fun i => by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
        Finset.mem_range]
    have dv : Polynomial.X ^ N ∣ P * Q - R := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul, cR, if_pos hd, sub_eq_zero]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := (Finset.HasAntidiagonal.mem_antidiagonal).1 hq
      rw [cP, cQ, if_pos (by omega), if_pos (by omega)]
    have ev : ∀ (F : ℕ → Ainf p), Polynomial.eval (tm u) (∑ i ∈ Finset.range N, Polynomial.monomial i (F i)) =
        ∑ i ∈ Finset.range N, F i * tm u ^ i := fun F => by
      simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    obtain ⟨D, hD⟩ := dv
    have e1 : tm u ^ N ∣ (∑ i ∈ Finset.range N, a i * tm u ^ i) * (∑ i ∈ Finset.range N, b i * tm u ^ i) -
        ∑ i ∈ Finset.range N, c i * tm u ^ i :=
      ⟨Polynomial.eval (tm u) D, by
        rw [← ev a, ← ev b, ← ev c, ← Polynomial.eval_mul, ← Polynomial.eval_sub]
        change Polynomial.eval (tm u) (P * Q - R) = _
        rw [hD, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]⟩
    have e2 : x * y - ∑ i ∈ Finset.range N, c i * tm u ^ i =
        (x - ∑ i ∈ Finset.range N, a i * tm u ^ i) * y +
        (∑ i ∈ Finset.range N, a i * tm u ^ i) * (y - ∑ i ∈ Finset.range N, b i * tm u ^ i) +
        ((∑ i ∈ Finset.range N, a i * tm u ^ i) * (∑ i ∈ Finset.range N, b i * tm u ^ i) -
          ∑ i ∈ Finset.range N, c i * tm u ^ i) := by ring
    rw [e2]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (a2 N) _) (dvd_mul_of_dvd_right (b2 N) _)) e1
  one_mem' := ⟨fun i => if i = 0 then 1 else 0, fun i => by
      show (if i = 0 then (1 : Ainf p) else 0) ∈ WittResidueFieldSet K
      split_ifs
      · exact (mem_wittSubring_bundled_iff _).1 (one_mem _)
      · exact (mem_wittSubring_bundled_iff _).1 (zero_mem _), fun N => by
      rcases N with _ | N
      · simp
      · rw [Finset.sum_range_succ']
        simp⟩
  add_mem' := by
    rintro x y ⟨a, a1, a2⟩ ⟨b, b1, b2⟩
    refine ⟨fun i => a i + b i, fun i => (mem_wittSubring_bundled_iff _).1 (add_mem ((mem_wittSubring_bundled_iff _).2 (a1 i))
      ((mem_wittSubring_bundled_iff _).2 (b1 i))), fun N => ?_⟩
    have : x + y - ∑ i ∈ Finset.range N, (a i + b i) * tm u ^ i =
        (x - ∑ i ∈ Finset.range N, a i * tm u ^ i) + (y - ∑ i ∈ Finset.range N, b i * tm u ^ i) := by
      simp only [add_mul, Finset.sum_add_distrib]; ring
    rw [this]; exact dvd_add (a2 N) (b2 N)
  zero_mem' := ⟨fun _ => 0, fun _ => (mem_wittSubring_bundled_iff _).1 (zero_mem _), fun N => by simp⟩
  neg_mem' := by
    rintro x ⟨a, a1, a2⟩
    refine ⟨fun i => -a i, fun i => (mem_wittSubring_bundled_iff _).1 (neg_mem ((mem_wittSubring_bundled_iff _).2 (a1 i))), fun N => ?_⟩
    have : -x - ∑ i ∈ Finset.range N, -a i * tm u ^ i = -(x - ∑ i ∈ Finset.range N, a i * tm u ^ i) := by
      simp only [neg_mul, Finset.sum_neg_distrib]; ring
    rw [this]; exact (dvd_neg).2 (a2 N)

theorem mem_breuilKisinSubring {K : PadicCoeffField p} {u : Fl p} (x : Ainf p) : x ∈ BreuilKisinSubring K u ↔ x ∈ Sfr K u := Iff.rfl

theorem breuilKisinCoeffSubmodule_mul₂ {K E : PadicCoeffField p} {u : Fl p} {r s : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u) (hs : s ∈ BreuilKisinCoeffSubmodule K E u) :
    r * s ∈ BreuilKisinCoeffSubmodule K E u := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hx
      obtain ⟨y, hy, rfl⟩ := hy
      have e : ((1 : OE E) ⊗ₜ[ℤ_[p]] x) * ((1 : OE E) ⊗ₜ[ℤ_[p]] y) = (1 : OE E) ⊗ₜ[ℤ_[p]] (x * y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul (R := ℤ_[p]) (A := OE E) (B := Ainf p), one_mul]
      have m : (1 : OE E) ⊗ₜ[ℤ_[p]] (x * y) ∈ BreuilKisinCoeffSubmodule K E u :=
        Submodule.subset_span ⟨x * y, (BreuilKisinSubring K u).mul_mem hx hy, rfl⟩
      rw [← e] at m
      exact m
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul o a _ ha => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ o ha
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul o a _ ha => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ o ha

theorem one_mem_breuilKisinCoeffSubmodule {K E : PadicCoeffField p} {u : Fl p} : (1 : IntegersTensorAinf E) ∈ BreuilKisinCoeffSubmodule K E u :=
  Submodule.subset_span ⟨1, (BreuilKisinSubring K u).one_mem, rfl⟩

theorem const_mem_breuilKisinCoeffSubmodule {K E : PadicCoeffField p} {u : Fl p} (a : OE E) :
    algebraMap (OE E) (IntegersTensorAinf E) a ∈ BreuilKisinCoeffSubmodule K E u := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a one_mem_breuilKisinCoeffSubmodule

def BreuilKisinSubalgebra (K E : PadicCoeffField p) (u : Fl p) : Subalgebra (OE E) (IntegersTensorAinf E) where
  carrier := BreuilKisinCoeffSubmodule K E u
  mul_mem' := breuilKisinCoeffSubmodule_mul₂
  add_mem' := add_mem
  algebraMap_mem' := const_mem_breuilKisinCoeffSubmodule

theorem mem_breuilKisinSubalgebra {K E : PadicCoeffField p} {u : Fl p} (r : IntegersTensorAinf E) : r ∈ BreuilKisinSubalgebra K E u ↔ r ∈ BreuilKisinCoeffSubmodule K E u := Iff.rfl

end ArtinAllFieldsProofs.BreuilKisinMatrixChain
