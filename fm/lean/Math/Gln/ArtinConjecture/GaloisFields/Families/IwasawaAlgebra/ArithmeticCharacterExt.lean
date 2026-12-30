import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ArithmeticPoints
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
set_option autoImplicit false
open Filter ArtinGalois.Fam NumberField IsDedekindDomain
open DworkFamily.St (Fld Qb Zb Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S

theorem sum_eq_of_prod_eq {ι K : Type} [Fintype ι] [Field K] [CharZero K] (A C : ι → ℕ) (s : ι → K) {q : ℕ} (hq : q ≠ 0)
    (h : ∀ j : ℕ, ∏ i, (1 + (q * j : ℕ) * s i) ^ A i = ∏ i, (1 + (q * j : ℕ) * s i) ^ C i) :
    ∑ i, (A i : K) * s i = ∑ i, (C i : K) * s i := by
  let P : (ι → ℕ) → Polynomial K := fun A => ∏ i, (1 + Polynomial.X * Polynomial.C (s i)) ^ A i
  have hev : ∀ A t, (P A).eval t = ∏ i, (1 + t * s i) ^ A i := fun A t => by simp [P, Polynomial.eval_prod, mul_comm t]
  have hd : ∀ A, (Polynomial.derivative (P A)).eval 0 = ∑ i, (A i : K) * s i := fun A => by
    simp [P, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.derivative_pow]
  have : P A = P C := Polynomial.eq_of_infinite_eval_eq _ _ <|
    Set.Infinite.mono (s := Set.range fun j : ℕ => ((q * j : ℕ) : K))
      (by rintro _ ⟨j, rfl⟩; simpa [hev] using h j)
      (Set.infinite_range_of_injective fun a b e => mul_left_cancel₀ hq (Nat.cast_injective e))
  rw [← hd, ← hd, this]

variable {B : Base} {D : Datum B}

theorem res_inj {v : RamanujanSelberg.Pl D.F} : Function.Injective (Emb.res (D := D) (v := v)) := fun σ τ h =>
  Subtype.ext (DFunLike.coe_injective ((HeightOneSpectrum.denseRange_algebraMap D.F v).equalizer σ.2 τ.2
    (funext fun a => DFunLike.congr_fun h a)))

theorem finite_emb (v : RamanujanSelberg.Pl D.F) : Finite (Emb (D := D) v) := Finite.of_injective _ res_inj

theorem exists_res {v : RamanujanSelberg.Pl D.F} {τ : D.F →+* Ql B.p} (h : Ind τ v) : ∃ σ : Emb (D := D) v, σ.res = τ := by
  obtain ⟨v', τ', h'⟩ := WeilDeligneTheory.R.exists_ellAdicCharacterLocal τ
  obtain rfl : v' = v :=
    HeightOneSpectrum.ext (v'.isMaximal.eq_of_le v.isPrime.ne_top fun a ha => (h a).2 (h'.lt ha))
  exact ⟨⟨τ', h'.1⟩, h'.2⟩

theorem exists_unit (v : RamanujanSelberg.Pl D.F) {y : 𝓞 D.F} (hy : y ∉ v.asIdeal) :
    ∃ x : (v.adicCompletionIntegers D.F)ˣ, (x : v.adicCompletion D.F) = algebraMap D.F _ (y : D.F) := by
  have h1 : Valued.v (algebraMap D.F (v.adicCompletion D.F) (y : D.F)) = 1 := by
    rw [WeilDeligneTheory.F.val_alg]
    exact le_antisymm (v.valuation_le_one y) (not_lt.1 (mt (v.valuation_lt_one_iff_mem y).1 hy))
  have hne : algebraMap D.F (v.adicCompletion D.F) (y : D.F) ≠ 0 := fun e => by simp [e] at h1
  refine ⟨⟨⟨algebraMap D.F _ (y : D.F), le_of_eq h1⟩, ⟨(algebraMap D.F _ (y : D.F))⁻¹, ?_⟩,
    Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩
  exact le_of_eq (show Valued.v (algebraMap D.F (v.adicCompletion D.F) (y : D.F))⁻¹ = 1 by rw [map_inv₀, h1, inv_one])

theorem m_eq {χ χ' : Arith D} (hμ : χ.μ = χ'.μ) (v : D.P) (σ : Emb (D := D) v.1) : χ.m σ.res = χ'.m σ.res := by
  have := finite_emb (D := D) v.1
  have := Fintype.ofFinite (Emb (D := D) v.1)
  obtain ⟨N₁, hN₁, h₁⟩ := isOfFinOrder_iff_pow_eq_one.1 (χ.fχ v)
  obtain ⟨N₂, hN₂, h₂⟩ := isOfFinOrder_iff_pow_eq_one.1 (χ'.fχ v)
  have key : ∀ x : (v.1.adicCompletionIntegers D.F)ˣ,
      ∏ τ : Emb (D := D) v.1, τ.1 (x : v.1.adicCompletion D.F) ^ (χ.m τ.res * (N₁ * N₂)) =
        ∏ τ : Emb (D := D) v.1, τ.1 (x : v.1.adicCompletion D.F) ^ (χ'.m τ.res * (N₁ * N₂)) := by
    intro x
    have e := χ.eq v x
    rw [hμ, χ'.eq v x, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype] at e
    have e1 : (χ.χ v x : Ql B.p) ^ (N₁ * N₂) = 1 := by
      rw [pow_mul, ← Units.val_pow_eq_pow_val, show χ.χ v x ^ N₁ = 1 from DFunLike.congr_fun h₁ x, Units.val_one, one_pow]
    have e2 : (χ'.χ v x : Ql B.p) ^ (N₁ * N₂) = 1 := by
      rw [mul_comm N₁, pow_mul, ← Units.val_pow_eq_pow_val, show χ'.χ v x ^ N₂ = 1 from DFunLike.congr_fun h₂ x,
        Units.val_one, one_pow]
    have := congrArg (fun z => z ^ (N₁ * N₂)) e
    simp only [mul_pow, e1, e2, one_mul, zpow_neg, zpow_natCast, Finset.prod_inv_distrib, inv_pow, inv_inj,
      ← Finset.prod_pow, ← pow_mul] at this
    exact this.symm
  have hsum : ∀ a : 𝓞 D.F, ∑ τ : Emb (D := D) v.1, ((χ.m τ.res * (N₁ * N₂) : ℕ) : Ql B.p) * τ.res (a : D.F) =
      ∑ τ : Emb (D := D) v.1, ((χ'.m τ.res * (N₁ * N₂) : ℕ) : Ql B.p) * τ.res (a : D.F) := fun a => by
    refine sum_eq_of_prod_eq _ _ _ B.fp.out.ne_zero fun j => ?_
    have hy : (1 + ((B.p * j : ℕ) : 𝓞 D.F) * a) ∉ v.1.asIdeal := fun hy => by
      refine v.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have := sub_mem hy (Ideal.mul_mem_right a _ (show ((B.p * j : ℕ) : 𝓞 D.F) ∈ v.1.asIdeal by
        rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (p_mem D v.2)))
      simpa using this
    obtain ⟨x, hx⟩ := exists_unit v.1 hy
    have := key x
    rw [hx] at this
    simpa [Emb.res] using this
  have hlin := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (𝓞 D.F) (Ql B.p)).comp
    (fun τ : Emb (D := D) v.1 => (τ.res.comp (algebraMap (𝓞 D.F) D.F)).toMonoidHom) fun σ τ h => res_inj
      (IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 D.F)) (RingHom.ext fun a => DFunLike.congr_fun h a)))
    (fun τ => ((χ.m τ.res * (N₁ * N₂) : ℕ) : Ql B.p) - ((χ'.m τ.res * (N₁ * N₂) : ℕ) : Ql B.p))
    (funext fun a => by
      simpa [sub_mul, Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_apply] using hsum a) σ
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hN₁ hN₂) (Nat.cast_injective (sub_eq_zero.1 hlin))

theorem arith_ext {χ χ' : Arith D} (hμ : χ.μ = χ'.μ) (hδ : χ.δ = χ'.δ) : χ = χ' := by
  have hm : χ.m = χ'.m := funext fun τ => by
    by_cases h : ∃ v ∈ D.P, Ind τ v
    · obtain ⟨v, hv, hi⟩ := h
      obtain ⟨σ, rfl⟩ := exists_res hi
      exact m_eq hμ ⟨v, hv⟩ σ
    · rw [χ.m0 τ fun v hv hi => h ⟨v, hv, hi⟩, χ'.m0 τ fun v hv hi => h ⟨v, hv, hi⟩]
  have hχ : χ.χ = χ'.χ := funext fun v => MonoidHom.ext fun x => Units.ext <| by
    have := finite_emb (D := D) v.1
    have := Fintype.ofFinite (Emb (D := D) v.1)
    have e := χ.eq v x
    rw [hμ, χ'.eq v x, hm, finprod_eq_prod_of_fintype] at e
    refine (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ ?_) e).symm
    rw [map_ne_zero]
    exact fun h0 => x.ne_zero (Subtype.ext h0)
  cases χ; cases χ'
  simp only [Arith.mk.injEq]
  exact ⟨hμ, hδ, hχ, hm⟩

end ArtinGaloisProofs.F8R_S
