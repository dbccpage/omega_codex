import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.Reduction
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a

theorem addChar_map_sum_eq_prod₂ {A ι : Type} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem addChar_apply_ne_zero {A : Type} [AddCommGroup A] (ψ : AddChar A ℂ) (a : A) : ψ a ≠ 0 := by
  have : ψ a * ψ (-a) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact left_ne_zero_of_mul_eq_one this

theorem dual_of_inj {R : Type} [CommRing R] [Finite R] (Ψ : AddChar R ℂ)
    (hinj : ∀ b : R, (∀ y, Ψ (b * y) = 1) → b = 0) (μ : AddChar R ℂ) : ∃ b : R, ∀ y, μ y = Ψ (b * y) := by
  let _ : Fintype R := Fintype.ofFinite R
  have inj : Function.Injective fun b : R => Ψ.mulShift b := by
    intro b b' e
    have h : ∀ y, Ψ ((b - b') * y) = 1 := fun y => by
      have := DFunLike.congr_fun e y
      simp only [AddChar.mulShift_apply] at this
      rw [sub_mul, AddChar.map_sub_eq_div, this, div_self (addChar_apply_ne_zero Ψ _)]
    exact sub_eq_zero.1 (hinj _ h)
  have bij : Function.Bijective fun b : R => Ψ.mulShift b :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, (AddChar.card_eq).symm⟩
  obtain ⟨b, hb⟩ := bij.2 μ
  exact ⟨b, fun y => by rw [← hb]; rfl⟩

theorem dual_mat {R : Type} [CommRing R] {n : ℕ} (Ψ : AddChar R ℂ) (T : R → Prop)
    (hd : ∀ μ : AddChar R ℂ, (∀ y, T y → μ y = 1) → ∃ b : R, ∀ y, μ y = Ψ (b * y))
    (Λ : AddChar (Matrix (Fin n) (Fin n) R) ℂ) (hΛ : ∀ i j y, T y → Λ (Matrix.single i j y) = 1) :
    ∃ B : Matrix (Fin n) (Fin n) R, ∀ X, Λ X = Ψ (trace (B * X)) := by
  have hμ : ∀ i j : Fin n, ∃ b : R, ∀ y, Λ (Matrix.single i j y) = Ψ (b * y) := fun i j =>
    hd { toFun := fun y => Λ (Matrix.single i j y)
         map_zero_eq_one' := by simp
         map_add_eq_mul' := fun a b => by rw [Matrix.single_add, AddChar.map_add_eq_mul] } (hΛ i j)
  choose b hb using hμ
  refine ⟨Matrix.of fun a c => b c a, fun X => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [addChar_map_sum_eq_prod₂]
  simp_rw [addChar_map_sum_eq_prod₂, hb]
  rw [trace, addChar_map_sum_eq_prod₂]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.of_apply, addChar_map_sum_eq_prod₂]
  exact Finset.prod_comm

theorem tr_sep {R : Type} [CommRing R] {n : ℕ} (ψ : AddChar R ℂ) (hs : ∀ b : R, (∀ y, ψ (b * y) = 1) → b = 0)
    (Z : Matrix (Fin n) (Fin n) R) (h : ∀ Y, ψ (trace (Z * Y)) = 1) : Z = 0 := by
  ext i j
  refine hs _ fun t => ?_
  have := h (Matrix.single j i t)
  have e : trace (Z * Matrix.single j i t) = Z i j * t := by
    rw [trace, Finset.sum_eq_single i]
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · intro a _ ha; simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm ha]
    · simp
  rwa [e] at this

section Odual
variable {x : LocalCorrespondence.LF} {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1))

def quotientAddChar (I : Ideal (O x)) (μ : AddChar (O x) ℂ) (h : ∀ y ∈ I, μ y = 1) : AddChar (O x ⧸ I) ℂ where
  toFun r := Quotient.liftOn' r (fun a => μ a) (fun a b hab => by
      have hI : a - b ∈ I := (Submodule.quotientRel_def I).1 hab
      calc μ a = μ (b + (a - b)) := congrArg μ (by abel)
        _ = μ b := by rw [AddChar.map_add_eq_mul, h _ hI, mul_one])
  map_zero_eq_one' := μ.map_zero_eq_one
  map_add_eq_mul' := fun r s => Quotient.inductionOn₂' r s fun a b => μ.map_add_eq_mul a b

theorem quotientAddChar_mk (I : Ideal (O x)) (μ : AddChar (O x) ℂ) (h : ∀ y ∈ I, μ y = 1) (a : O x) :
    quotientAddChar I μ h (Ideal.Quotient.mk I a) = μ a := rfl

theorem disc_gt (z : WithZero (Multiplicative ℤ)) (k : ℤ) (h : WithZero.exp k < z) : WithZero.exp (k + 1) ≤ z := by
  have hz : z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [← WithZero.exp_log hz] at h ⊢
  rw [WithZero.exp_lt_exp] at h
  exact WithZero.exp_le_exp.2 (by omega)

include hp

theorem v_pow (j : ℕ) : Valued.v ((p ^ j : O x) : x.K) = WithZero.exp (-(j : ℤ)) := by
  rw [SubmonoidClass.coe_pow, map_pow, hp, ← WithZero.exp_nsmul]
  congr 1
  simp

theorem dvd_pred {m : ℕ} (hm : 1 ≤ m) {b : O x} (hb : ¬ p ^ m ∣ b) : b ∣ p ^ (m - 1) := by
  have b0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hlt : Valued.v ((p ^ m : O x) : x.K) < Valued.v (b : x.K) :=
    lt_of_not_ge fun hle => hb (dvd_of_v (pow_ne_zero _ (p_ne hp)) hle)
  rw [v_pow hp] at hlt
  refine dvd_of_v b0 ?_
  rw [v_pow hp]
  have := disc_gt _ _ hlt
  convert this using 2
  omega

theorem not_dvd_pred {m : ℕ} (hm : 1 ≤ m) : ¬ p ^ m ∣ p ^ (m - 1) := by
  rintro ⟨c, hc⟩
  have e : p ^ (m - 1) * 1 = p ^ (m - 1) * (p * c) := by
    rw [mul_one, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]; exact hc
  have := mul_left_cancel₀ (pow_ne_zero _ (p_ne hp)) e
  exact p_nonunit hp (isUnit_iff_exists_inv.2 ⟨c, this.symm⟩)

theorem dual_O (m : ℕ) (hm : 1 ≤ m) : ∃ Ψ : AddChar (O x) ℂ, (∀ y, p ^ m ∣ y → Ψ y = 1) ∧ Ψ (p ^ (m - 1)) ≠ 1 ∧
    ∀ μ : AddChar (O x) ℂ, (∀ y, p ^ m ∣ y → μ y = 1) → ∃ b : O x, ∀ y, μ y = Ψ (b * y) := by
  let I := UniformiserPowerIdeal p m
  have : Finite (O x ⧸ I) := Nat.finite_of_card_ne_zero (by rw [card_quot hp]; exact pow_ne_zero _ q_ne)
  have a0 : Ideal.Quotient.mk I (p ^ (m - 1)) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact not_dvd_pred hp hm
  obtain ⟨Ψb, hΨb⟩ := (AddChar.exists_apply_ne_zero).2 a0
  let Ψ : AddChar (O x) ℂ := Ψb.compAddMonoidHom (Ideal.Quotient.mk I).toAddMonoidHom
  have hΨ : ∀ y, Ψ y = Ψb (Ideal.Quotient.mk I y) := fun y => rfl
  refine ⟨Ψ, fun y hy => ?_, by rw [hΨ]; exact hΨb, fun μ hμ => ?_⟩
  · rw [hΨ, (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.mem_span_singleton.2 hy), AddChar.map_zero_eq_one]
  · have hinj : ∀ b : O x ⧸ I, (∀ y, Ψb (b * y) = 1) → b = 0 := by
      intro b hb
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      by_contra hnd
      obtain ⟨c, hc⟩ := dvd_pred hp hm hnd
      apply hΨb
      have := hb (Ideal.Quotient.mk I c)
      rwa [← map_mul, ← hc] at this
    let μb := quotientAddChar I μ (fun y hy => hμ y (Ideal.mem_span_singleton.1 hy))
    obtain ⟨b, hb⟩ := dual_of_inj Ψb hinj μb
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨b, fun y => ?_⟩
    have := hb (Ideal.Quotient.mk I y)
    rw [quotientAddChar_mk, ← map_mul] at this
    exact this

end Odual

end ArtinGaloisProofs.InducingDimensionUpperBound
