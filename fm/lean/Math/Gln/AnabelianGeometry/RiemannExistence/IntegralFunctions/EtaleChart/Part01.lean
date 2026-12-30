import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace NonPolarizableAndCovers.ChartAux

open Polynomial

variable {n : ℕ}

def sub {S : Type} [CommRing S] [Algebra ℂ S] (α β : Fin n → S) (z₀ : ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) →+* Polynomial S :=
  Polynomial.eval₂RingHom
    (MvPolynomial.eval₂Hom ((Polynomial.C : S →+* S[X]).comp (algebraMap ℂ S))
      (fun i => Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X))
    (Polynomial.C (algebraMap ℂ S z₀) + Polynomial.X)

section basic
variable {S : Type} [CommRing S] [Algebra ℂ S] (α β : Fin n → S) (z₀ : ℂ)

@[simp] theorem sub_CC (c : ℂ) :
    sub α β z₀ (Polynomial.C (MvPolynomial.C c)) = Polynomial.C (algebraMap ℂ S c) := by
  simp [sub]

@[simp] theorem etaleChart_lemma14 (i : Fin n) :
    sub α β z₀ (Polynomial.C (MvPolynomial.X i)) = Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X := by
  simp [sub]

@[simp] theorem sub_X : sub α β z₀ Polynomial.X = Polynomial.C (algebraMap ℂ S z₀) + Polynomial.X := by
  simp [sub]

theorem sub_XsubC : sub α β z₀ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) = Polynomial.X := by
  simp

end basic

theorem map_sub' {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']
    (ψ : S →ₐ[ℂ] S') (α β : Fin n → S) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (sub α β z₀ F).map (ψ : S →+* S') = sub (fun i => ψ (α i)) (fun i => ψ (β i)) z₀ F := by
  have key : (Polynomial.mapRingHom (ψ : S →+* S')).comp (sub α β z₀) =
      sub (fun i => ψ (α i)) (fun i => ψ (β i)) z₀ := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : ((Polynomial.mapRingHom (ψ : S →+* S')).comp (sub α β z₀)).comp Polynomial.C =
          (sub (fun i => ψ (α i)) (fun i => ψ (β i)) z₀).comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      exact RingHom.congr_fun h2 r
    · simp
  exact RingHom.congr_fun key F

def evp (a : Fin n → ℂ) (z₀ : ℂ) : Polynomial (MvPolynomial (Fin n) ℂ) →+* ℂ :=
  Polynomial.eval₂RingHom (MvPolynomial.eval a) z₀

theorem eval_sub (α β : Fin n → ℂ) (z₀ s : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (sub α β z₀ F).eval s = evp (fun i => α i + β i * s) (z₀ + s) F := by
  have key : (Polynomial.evalRingHom s).comp (sub α β z₀) = evp (fun i => α i + β i * s) (z₀ + s) := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : ((Polynomial.evalRingHom s).comp (sub α β z₀)).comp Polynomial.C =
          (evp (fun i => α i + β i * s) (z₀ + s)).comp Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evp]
        · intro i; simp [evp]
      exact RingHom.congr_fun h2 r
    · simp [evp]
  exact RingHom.congr_fun key F

theorem eq_zero_of_evp {F : Polynomial (MvPolynomial (Fin n) ℂ)}
    (h : ∀ (w : Fin n → ℂ) (x : ℂ), evp w x F = 0) : F = 0 := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply MvPolynomial.funext
  intro w
  have hm : F.map (MvPolynomial.eval w) = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_map, Polynomial.eval_zero]
    exact h w x
  have := congrArg (fun p => p.coeff k) hm
  simpa [Polynomial.coeff_map] using this


def bl (a : Fin n → ℂ) (z₀ : ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) →+* Polynomial (MvPolynomial (Fin n) ℂ) :=
  sub (fun i => MvPolynomial.C (a i)) MvPolynomial.X z₀

theorem etaleChart_lemma1 (a : Fin n → ℂ) (z₀ : ℂ) :
    bl a z₀ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) = Polynomial.X :=
  sub_XsubC _ _ _

theorem etaleChart_lemma6 (a : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (k : ℕ) (G : Polynomial (MvPolynomial (Fin n) ℂ)), bl a z₀ G = Polynomial.X ^ k * F := by
  set T : Polynomial (MvPolynomial (Fin n) ℂ) := Polynomial.X - Polynomial.C (MvPolynomial.C z₀) with hT
  have hTb : bl a z₀ T = Polynomial.X := etaleChart_lemma1 a z₀
  let P : Polynomial (MvPolynomial (Fin n) ℂ) → Prop :=
    fun F => ∃ (k : ℕ) (G : Polynomial (MvPolynomial (Fin n) ℂ)), bl a z₀ G = Polynomial.X ^ k * F
  have hmul : ∀ F₁ F₂, P F₁ → P F₂ → P (F₁ * F₂) := by
    rintro F₁ F₂ ⟨k, G, hG⟩ ⟨l, H, hH⟩
    exact ⟨k + l, G * H, by rw [map_mul, hG, hH]; ring⟩
  have hadd : ∀ F₁ F₂, P F₁ → P F₂ → P (F₁ + F₂) := by
    rintro F₁ F₂ ⟨k, G, hG⟩ ⟨l, H, hH⟩
    refine ⟨k + l, G * T ^ l + H * T ^ k, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hG, hH, hTb]; ring
  have hC : ∀ r : MvPolynomial (Fin n) ℂ, P (Polynomial.C r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c => exact ⟨0, Polynomial.C (MvPolynomial.C c), by simp [bl]⟩
    | add p q hp hq => rw [Polynomial.C_add]; exact hadd _ _ hp hq
    | mul_X p i hp =>
      rw [Polynomial.C_mul]
      refine hmul _ _ hp ⟨1, Polynomial.C (MvPolynomial.X i) - Polynomial.C (MvPolynomial.C (a i)), ?_⟩
      simp [bl]
  have hX : P Polynomial.X := ⟨0, T, by rw [hTb]; ring⟩
  induction F using Polynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => exact hadd _ _ hp hq
  | monomial k r hk =>
    rw [pow_succ, ← mul_assoc]
    exact hmul _ _ hk hX

theorem etaleChart_lemma3 (a : Fin n → ℂ) (z₀ : ℂ) (lam : Fin n → ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (bl a z₀ F).map (MvPolynomial.aeval lam : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom =
      sub a lam z₀ F := by
  have := map_sub' (MvPolynomial.aeval lam : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
    (fun i => MvPolynomial.C (a i)) MvPolynomial.X z₀ F
  simpa [bl] using this

theorem etaleChart_lemma5 (a : Fin n → ℂ) (z₀ : ℂ) : Function.Injective (bl a z₀) := by
  rw [injective_iff_map_eq_zero]
  intro G hG
  have hprod : (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) * G = 0 := by
    apply eq_zero_of_evp
    intro w x
    rw [map_mul]
    by_cases hx : x = z₀
    · simp [evp, hx]
    · apply mul_eq_zero_of_right
      set s := x - z₀
      have hs : s ≠ 0 := sub_ne_zero.2 hx
      set lam : Fin n → ℂ := fun i => (w i - a i) / s
      have h1 := etaleChart_lemma3 a z₀ lam G
      rw [hG, Polynomial.map_zero] at h1
      have h2 := eval_sub (fun i => a i) lam z₀ s G
      rw [← h1, Polynomial.eval_zero] at h2
      have hw : (fun i => a i + lam i * s) = w := by
        funext i; simp only [lam]; field_simp; ring
      have hxx : z₀ + s = x := by simp [s]
      rw [hw, hxx] at h2
      exact h2.symm
  rcases mul_eq_zero.1 hprod with h | h
  · exact absurd h (Polynomial.X_sub_C_ne_zero _)
  · exact h

theorem etaleChart_lemma2 (a : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (bl a z₀ F).coeff 0 = MvPolynomial.C (evp a z₀ F) := by
  apply MvPolynomial.funext
  intro lam
  have h1 := congrArg (fun p => p.coeff 0) (etaleChart_lemma3 a z₀ lam F)
  simp only [Polynomial.coeff_map] at h1
  rw [MvPolynomial.eval_C]
  have h2 : (MvPolynomial.aeval lam : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom ((bl a z₀ F).coeff 0) =
      MvPolynomial.eval lam ((bl a z₀ F).coeff 0) := by
    simp [MvPolynomial.coe_aeval_eq_eval]
  rw [← h2, h1, Polynomial.coeff_zero_eq_eval_zero, eval_sub]
  simp


theorem etaleChart_lemma4 (a : Fin n → ℂ) (z₀ : ℂ) (lam : Fin n → ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (bl a z₀ F).map (MvPolynomial.eval lam) = sub a lam z₀ F := by
  have h : (MvPolynomial.aeval lam : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ).toRingHom = MvPolynomial.eval lam := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  rw [← h]; exact etaleChart_lemma3 a z₀ lam F

theorem dvd_of_dvd_X_pow_mul {ψ : Polynomial (MvPolynomial (Fin n) ℂ)} (hψ : ψ.coeff 0 ≠ 0) :
    ∀ (k : ℕ) {A : Polynomial (MvPolynomial (Fin n) ℂ)}, ψ ∣ Polynomial.X ^ k * A → ψ ∣ A := by
  intro k
  induction k with
  | zero => intro A h; simpa using h
  | succ k ih =>
    intro A h
    rw [pow_succ, mul_assoc] at h
    obtain ⟨M, hM⟩ := ih h
    have hXd : (Polynomial.X : Polynomial (MvPolynomial (Fin n) ℂ)) ∣ ψ * M := ⟨A, hM.symm⟩
    rcases Polynomial.prime_X.dvd_or_dvd hXd with h2 | h2
    · exact absurd (Polynomial.X_dvd_iff.1 h2) hψ
    · obtain ⟨M', rfl⟩ := h2
      refine ⟨M', ?_⟩
      have : Polynomial.X * A = Polynomial.X * (ψ * M') := by rw [hM]; ring
      exact mul_left_cancel₀ Polynomial.X_ne_zero this

theorem etaleChart_lemma12 (a : Fin n → ℂ) (z₀ : ℂ) {q M : Polynomial (MvPolynomial (Fin n) ℂ)}
    (h : bl a z₀ q ∣ bl a z₀ M) :
    ∃ j : ℕ, q ∣ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) ^ j * M := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨j, K₀, hK₀⟩ := etaleChart_lemma6 a z₀ K
  refine ⟨j, K₀, etaleChart_lemma5 a z₀ ?_⟩
  simp only [map_mul, map_pow, etaleChart_lemma1, hK, hK₀]; ring

theorem etaleChart_lemma11 {a : Fin n → ℂ} {z₀ : ℂ} {q ψ : Polynomial (MvPolynomial (Fin n) ℂ)} (hq : Prime q)
    (hqX : ¬ q ∣ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)))
    (hψ : bl a z₀ q = Polynomial.X * ψ) (hψ0 : ψ.coeff 0 ≠ 0) (hψu : ¬ IsUnit ψ) : Prime ψ := by
  have hne : ψ ≠ 0 := by rintro rfl; exact hψ0 (by simp)
  refine ⟨hne, hψu, ?_⟩
  intro A B hAB
  obtain ⟨k, A₀, hA₀⟩ := etaleChart_lemma6 a z₀ A
  obtain ⟨l, B₀, hB₀⟩ := etaleChart_lemma6 a z₀ B
  have hdiv : bl a z₀ q ∣ bl a z₀ ((Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) * (A₀ * B₀)) := by
    rw [hψ]
    simp only [map_mul, etaleChart_lemma1, hA₀, hB₀]
    obtain ⟨E, hE⟩ := hAB
    refine ⟨Polynomial.X ^ k * Polynomial.X ^ l * E, ?_⟩
    linear_combination (Polynomial.X * Polynomial.X ^ k * Polynomial.X ^ l) * hE
  obtain ⟨j, hj⟩ := etaleChart_lemma12 a z₀ hdiv
  have hj' : q ∣ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) ^ (j + 1) * (A₀ * B₀) := by
    rw [pow_succ, mul_assoc]; exact hj
  rcases hq.dvd_or_dvd hj' with h | h
  · exact absurd (hq.dvd_of_dvd_pow h) hqX
  · rcases hq.dvd_or_dvd h with h | h
    · left
      obtain ⟨E, rfl⟩ := h
      apply dvd_of_dvd_X_pow_mul hψ0 k
      rw [← hA₀, map_mul, hψ]
      exact ⟨Polynomial.X * bl a z₀ E, by ring⟩
    · right
      obtain ⟨E, rfl⟩ := h
      apply dvd_of_dvd_X_pow_mul hψ0 l
      rw [← hB₀, map_mul, hψ]
      exact ⟨Polynomial.X * bl a z₀ E, by ring⟩

theorem etaleChart_lemma13 {a : Fin n → ℂ} {z₀ : ℂ} {q ψ G : Polynomial (MvPolynomial (Fin n) ℂ)} (hq : Prime q)
    (hqX : ¬ q ∣ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)))
    (hψ : bl a z₀ q = Polynomial.X * ψ) (h : ψ ∣ bl a z₀ G) : q ∣ G := by
  have hdiv : bl a z₀ q ∣ bl a z₀ ((Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) * G) := by
    rw [hψ, map_mul, etaleChart_lemma1]; exact mul_dvd_mul_left Polynomial.X h
  obtain ⟨j, hj⟩ := etaleChart_lemma12 a z₀ hdiv
  have hj' : q ∣ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) ^ (j + 1) * G := by
    rw [pow_succ, mul_assoc]; exact hj
  rcases hq.dvd_or_dvd hj' with h | h
  · exact absurd (hq.dvd_of_dvd_pow h) hqX
  · exact h

theorem sub_zero_dir (a : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    sub a 0 z₀ F = Polynomial.taylor z₀ (F.map (MvPolynomial.eval a)) := by
  apply Polynomial.funext
  intro s
  rw [eval_sub, Polynomial.taylor_eval, Polynomial.eval_map]
  simp [evp, add_comm]

theorem exists_dir (a : Fin n → ℂ) (z₀ : ℂ) {q G : Polynomial (MvPolynomial (Fin n) ℂ)} (hq : Prime q)
    (hq0 : evp a z₀ q = 0) (hq1 : evp a z₀ (Polynomial.derivative q) ≠ 0) (hG : evp a z₀ G ≠ 0) :
    ∃ lam : Fin n → ℂ, MvPolynomial.eval lam (bl a z₀ q).leadingCoeff ≠ 0 ∧
      ∀ r ∈ (sub a lam z₀ q).roots,
        (Polynomial.derivative (sub a lam z₀ q)).eval r ≠ 0 ∧ (sub a lam z₀ G).eval r ≠ 0 := by
  classical
  set φ := bl a z₀ q with hφdef
  set Γ := bl a z₀ G with hΓdef
  have hφ0 : φ.coeff 0 = 0 := by rw [hφdef, etaleChart_lemma2, hq0, map_zero]
  obtain ⟨ψ, hψ⟩ : (Polynomial.X : Polynomial (MvPolynomial (Fin n) ℂ)) ∣ φ := Polynomial.X_dvd_iff.2 hφ0
  have hφ1 : MvPolynomial.eval 0 (φ.coeff 1) = evp a z₀ (Polynomial.derivative q) := by
    have h1 := congrArg (fun p => p.coeff 1) (etaleChart_lemma4 a z₀ 0 q)
    simp only [Polynomial.coeff_map] at h1
    rw [h1, sub_zero_dir, Polynomial.taylor_coeff_one, Polynomial.derivative_map, Polynomial.eval_map]
    rfl
  have hψ0 : ψ.coeff 0 ≠ 0 := by
    intro h0
    apply hq1
    rw [← hφ1, hψ, Polynomial.coeff_X_mul, h0, map_zero]
  have hψne : ψ ≠ 0 := by rintro rfl; exact hψ0 (by simp)
  have hφne : φ ≠ 0 := by rw [hψ]; exact mul_ne_zero Polynomial.X_ne_zero hψne
  let K := FractionRing (MvPolynomial (Fin n) ℂ)
  let ι := algebraMap (MvPolynomial (Fin n) ℂ) K
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hΓ0 : Γ.coeff 0 ≠ 0 := by
    rw [hΓdef, etaleChart_lemma2]; exact fun h => hG (by simpa using h)
  have hXψ : IsCoprime (Polynomial.X : K[X]) (ψ.map ι) := by
    refine (Irreducible.coprime_iff_not_dvd Polynomial.irreducible_X).2 ?_
    intro h
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map] at h
    exact hψ0 (hι (by rw [h, map_zero]))
  have hXΓ : IsCoprime (Polynomial.X : K[X]) (Γ.map ι) := by
    refine (Irreducible.coprime_iff_not_dvd Polynomial.irreducible_X).2 ?_
    intro h
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map] at h
    exact hΓ0 (hι (by rw [h, map_zero]))
  have hψK : (ψ.map ι).Separable ∧ IsCoprime (ψ.map ι) (Γ.map ι) := by
    by_cases hd : ψ.natDegree = 0
    · have hc : ι (ψ.coeff 0) ≠ 0 := fun h => hψ0 (hι (by rw [h, map_zero]))
      have hm : ψ.map ι = Polynomial.C (ι (ψ.coeff 0)) := by
        conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
        rw [Polynomial.map_C]
      have hu : IsUnit (ψ.map ι) := by rw [hm]; exact Polynomial.isUnit_C.2 (IsUnit.mk0 _ hc)
      refine ⟨by rw [hm]; exact (Polynomial.separable_C _).2 (IsUnit.mk0 _ hc), ?_⟩
      exact ⟨((hu.unit⁻¹ : K[X]ˣ) : K[X]), 0, by rw [zero_mul, add_zero]; exact hu.val_inv_mul⟩
    · have hnu : ¬ IsUnit ψ := fun h => hd (Polynomial.natDegree_eq_zero_of_isUnit h)
      have hqX : ¬ q ∣ (Polynomial.X - Polynomial.C (MvPolynomial.C z₀)) := by
        rintro ⟨M, hM⟩
        have h1 := congrArg (bl a z₀) hM
        rw [etaleChart_lemma1, map_mul, ← hφdef, hψ] at h1
        have h2 : Polynomial.X * (ψ * bl a z₀ M) = Polynomial.X * 1 := by
          calc Polynomial.X * (ψ * bl a z₀ M) = Polynomial.X * ψ * bl a z₀ M := by ring
            _ = Polynomial.X := h1.symm
            _ = Polynomial.X * 1 := (mul_one _).symm
        exact hnu (isUnit_iff_exists_inv.2 ⟨_, mul_left_cancel₀ Polynomial.X_ne_zero h2⟩)
      have hpr : Prime ψ := etaleChart_lemma11 hq hqX (by rw [← hφdef, hψ]) hψ0 hnu
      have hprim : ψ.IsPrimitive := by
        intro r hr
        obtain ⟨M, hM⟩ := hr
        rcases hpr.irreducible.isUnit_or_isUnit hM with h | h
        · exact Polynomial.isUnit_C.1 h
        · exfalso; apply hd
          rw [hM]
          refine Nat.eq_zero_of_le_zero (le_trans (Polynomial.natDegree_mul_le) ?_)
          rw [Polynomial.natDegree_C, Polynomial.natDegree_eq_zero_of_isUnit h]
      have hirr : Irreducible (ψ.map ι) :=
        (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hpr.irreducible
      refine ⟨hirr.separable, (Irreducible.coprime_iff_not_dvd hirr).2 ?_⟩
      intro h
      have h2 : ψ ∣ Γ := hprim.dvd_of_fraction_map_dvd_fraction_map (K := K) h
      obtain ⟨M, hM⟩ := etaleChart_lemma13 hq hqX (by rw [← hφdef, hψ]) h2
      exact hG (by rw [hM, map_mul, hq0, zero_mul])
  have hφK : φ.map ι = Polynomial.X * ψ.map ι := by rw [hψ, Polynomial.map_mul, Polynomial.map_X]
  have hsep : IsCoprime (φ.map ι) (Polynomial.derivative (φ.map ι)) := by
    have := Polynomial.Separable.mul Polynomial.separable_X hψK.1 hXψ
    rw [hφK]; exact this
  have hcop : IsCoprime (φ.map ι) (Γ.map ι) := by
    rw [hφK]; exact IsCoprime.mul_left hXΓ hψK.2
  have hρ₁ : φ.resultant (Polynomial.derivative φ) ≠ 0 := by
    have h := Polynomial.resultant_ne_zero _ _ hsep
    rw [Polynomial.derivative_map] at h
    simp only [Polynomial.natDegree_map_eq_of_injective hι] at h
    rw [Polynomial.resultant_map_map] at h
    exact fun h0 => h (by rw [h0, map_zero])
  have hρ₂ : φ.resultant Γ ≠ 0 := by
    have h := Polynomial.resultant_ne_zero _ _ hcop
    simp only [Polynomial.natDegree_map_eq_of_injective hι] at h
    rw [Polynomial.resultant_map_map] at h
    exact fun h0 => h (by rw [h0, map_zero])
  have hΦ : φ.leadingCoeff * φ.resultant (Polynomial.derivative φ) * φ.resultant Γ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hφne) hρ₁) hρ₂
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin n → ℂ,
      MvPolynomial.eval lam (φ.leadingCoeff * φ.resultant (Polynomial.derivative φ) * φ.resultant Γ) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hΦ (MvPolynomial.funext (fun x => by simpa using hall x))
  simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hlam
  obtain ⟨⟨hlc, hr1⟩, hr2⟩ := hlam
  refine ⟨lam, hlc, ?_⟩
  set ev := MvPolynomial.eval lam with hev
  have hφL : φ.map ev = sub a lam z₀ q := etaleChart_lemma4 a z₀ lam q
  have hΓL : Γ.map ev = sub a lam z₀ G := etaleChart_lemma4 a z₀ lam G
  have hdeg : (φ.map ev).natDegree = φ.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
  have e1 : (φ.map ev).resultant (Polynomial.derivative (φ.map ev)) (φ.map ev).natDegree
      (Polynomial.derivative φ).natDegree = ev (φ.resultant (Polynomial.derivative φ)) := by
    rw [Polynomial.derivative_map, hdeg]; exact Polynomial.resultant_map_map _ _ _ _ _
  rw [Polynomial.resultant_eq_prod_eval _ _ _ (by rw [Polynomial.derivative_map]; exact Polynomial.natDegree_map_le)
    (IsAlgClosed.splits _)] at e1
  have e2 : (φ.map ev).resultant (Γ.map ev) (φ.map ev).natDegree Γ.natDegree = ev (φ.resultant Γ) := by
    rw [hdeg]; exact Polynomial.resultant_map_map _ _ _ _ _
  rw [Polynomial.resultant_eq_prod_eval _ _ _ Polynomial.natDegree_map_le (IsAlgClosed.splits _)] at e2
  intro r hr
  rw [← hφL] at hr
  constructor
  · intro h0
    apply hr1
    show ev (φ.resultant (Polynomial.derivative φ)) = 0
    rw [← e1]
    apply mul_eq_zero_of_right
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨r, hr, by rw [← hφL] at h0; exact h0⟩)
  · intro h0
    apply hr2
    show ev (φ.resultant Γ) = 0
    rw [← e2]
    apply mul_eq_zero_of_right
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨r, hr, by rw [← hΓL] at h0; exact h0⟩)

def kap : Polynomial (MvPolynomial (Fin n) ℂ) →+* Polynomial (MvPolynomial (Fin n) ℂ) :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom ((Polynomial.C).comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)) Polynomial.X

@[simp] theorem kap_CC (c : ℂ) :
    kap (Polynomial.C (MvPolynomial.C c) : Polynomial (MvPolynomial (Fin n) ℂ)) = Polynomial.C (MvPolynomial.C c) := by
  simp [kap]

@[simp] theorem etaleChart_lemma9 (i : Fin n) :
    kap (Polynomial.C (MvPolynomial.X i) : Polynomial (MvPolynomial (Fin n) ℂ)) =
      Polynomial.C (MvPolynomial.X i) * Polynomial.X := by
  simp [kap]

@[simp] theorem kap_X : kap (Polynomial.X : Polynomial (MvPolynomial (Fin n) ℂ)) = Polynomial.X := by
  simp [kap]

theorem kap_C_monomial (v : Fin n →₀ ℕ) (c : ℂ) :
    kap (Polynomial.C (MvPolynomial.monomial v c)) =
      Polynomial.C (MvPolynomial.monomial v c) * Polynomial.X ^ (Finsupp.degree v) := by
  have h1 : (Polynomial.C (MvPolynomial.monomial v c) : Polynomial (MvPolynomial (Fin n) ℂ)) =
      Polynomial.C (MvPolynomial.C c) * ∏ i ∈ v.support, Polynomial.C (MvPolynomial.X i) ^ v i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod, Polynomial.C_mul, map_prod]
    simp only [map_pow]
  rw [h1, map_mul, map_prod]
  simp only [map_pow, kap_CC, etaleChart_lemma9]
  have h2 : Finsupp.degree v = ∑ i ∈ v.support, v i := rfl
  rw [h2, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow]

theorem kap_C_coeff (P : MvPolynomial (Fin n) ℂ) (j : ℕ) :
    (kap (Polynomial.C P)).coeff j = MvPolynomial.homogeneousComponent j P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial v c =>
    rw [kap_C_monomial, Polynomial.coeff_C_mul_X_pow]
    ext d
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, CompatibilityTheory.MvPolynomial.coeff_monomial]
    by_cases hj : j = Finsupp.degree v
    · subst hj
      rw [if_pos rfl]
      by_cases hvd : v = d
      · subst hvd; simp [CompatibilityTheory.MvPolynomial.coeff_monomial]
      · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hvd]; split_ifs <;> rfl
    · rw [if_neg hj]
      by_cases hvd : v = d
      · subst hvd; rw [if_neg (fun h => hj h.symm)]; simp
      · rw [if_neg hvd]; split_ifs <;> simp
  | add p q hp hq =>
    rw [Polynomial.C_add, map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem kap_coeff (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (m : ℕ) :
    (kap Q).coeff m = ∑ k ∈ Finset.range (m + 1), MvPolynomial.homogeneousComponent (m - k) (Q.coeff k) := by
  classical
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.coeff_add, map_add]
  | monomial k P =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, kap_X, Polynomial.coeff_mul_X_pow']
    simp only [Polynomial.coeff_C_mul_X_pow]
    have : ∀ x ∈ Finset.range (m + 1), MvPolynomial.homogeneousComponent (m - x) (if x = k then P else 0) =
        if k = x then MvPolynomial.homogeneousComponent (m - k) P else 0 := by
      intro x _
      by_cases hx : x = k
      · subst hx; simp
      · rw [if_neg hx, if_neg (Ne.symm hx), map_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    by_cases hkm : k ≤ m
    · rw [if_pos hkm, if_pos (Finset.mem_range.2 (by omega)), kap_C_coeff]
    · rw [if_neg hkm, if_neg (fun h => hkm (by have := Finset.mem_range.1 h; omega))]

theorem coeff_of_kap {Q : Polynomial (MvPolynomial (Fin n) ℂ)} {D : ℕ} (h : (kap Q).natDegree ≤ D) :
    (∀ k, D < k → Q.coeff k = 0) ∧ Q.coeff D = MvPolynomial.C (MvPolynomial.coeff 0 (Q.coeff D)) := by
  classical
  have key : ∀ m, D < m → ∀ j, j ≤ m → MvPolynomial.homogeneousComponent j (Q.coeff (m - j)) = 0 := by
    intro m hm j hj
    have h0 : (kap Q).coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [kap_coeff] at h0
    have h1 := congrArg (MvPolynomial.homogeneousComponent j) h0
    rw [map_sum, map_zero] at h1
    rw [Finset.sum_eq_single (m - j)] at h1
    · rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.homogeneousComponent_isHomogeneous _ _)),
        if_pos (by omega)] at h1
      rw [← h1, show m - (m - j) = j by omega]
    · intro k hk hne
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.homogeneousComponent_isHomogeneous _ _))]
      have := Finset.mem_range.1 hk
      rw [if_neg (by omega)]
    · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [← MvPolynomial.sum_homogeneousComponent (Q.coeff k)]
    apply Finset.sum_eq_zero
    intro j _
    have := key (k + j) (by omega) j (by omega)
    rwa [show k + j - j = k by omega] at this
  · rw [← CompatibilityTheory.MvPolynomial.homogeneousComponent_zero]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (Q.coeff D)]
    rw [Finset.sum_eq_single 0]
    · intro j _ hj
      have := key (D + j) (by omega) j (by omega)
      rwa [show D + j - j = D by omega] at this
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

def chg (a lam : Fin n → ℂ) (z₀ : ℂ) :
    Polynomial (MvPolynomial (Fin n) ℂ) →+* Polynomial (MvPolynomial (Fin n) ℂ) :=
  sub (fun i => MvPolynomial.C (a i) + MvPolynomial.X i) (fun i => MvPolynomial.C (lam i)) z₀

theorem kap_chg (a lam : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    kap (chg a lam z₀ F) =
      sub (fun i => MvPolynomial.C (a i)) (fun i => MvPolynomial.X i + MvPolynomial.C (lam i)) z₀ F := by
  have key : kap.comp (chg a lam z₀) =
      sub (fun i => MvPolynomial.C (a i)) (fun i => MvPolynomial.X i + MvPolynomial.C (lam i)) z₀ := by
    apply Polynomial.ringHom_ext
    · intro r
      have h2 : (kap.comp (chg a lam z₀)).comp Polynomial.C =
          (sub (fun i => MvPolynomial.C (a i)) (fun i => MvPolynomial.X i + MvPolynomial.C (lam i)) z₀).comp
            Polynomial.C := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [chg]
        · intro i; simp [chg] <;> ring
      exact RingHom.congr_fun h2 r
    · simp [chg]
  exact RingHom.congr_fun key F

theorem bl_shift (a lam : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (bl a z₀ F).map ((MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (lam i)) :
        MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ) =
      sub (fun i => MvPolynomial.C (a i)) (fun i => MvPolynomial.X i + MvPolynomial.C (lam i)) z₀ F := by
  have := map_sub' (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (lam i)) :
        MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (fun i => MvPolynomial.C (a i)) MvPolynomial.X z₀ F
  simpa [bl] using this

theorem chg_map_eval0 (a lam : Fin n → ℂ) (z₀ : ℂ) (F : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (chg a lam z₀ F).map (MvPolynomial.eval 0) = sub a lam z₀ F := by
  have := map_sub' (MvPolynomial.aeval (0 : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
    (fun i => MvPolynomial.C (a i) + MvPolynomial.X i) (fun i => MvPolynomial.C (lam i)) z₀ F
  have h : ((MvPolynomial.aeval (0 : Fin n → ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) :
      MvPolynomial (Fin n) ℂ →+* ℂ) = MvPolynomial.eval 0 := by
    apply MvPolynomial.ringHom_ext <;> intros <;> simp
  rw [h] at this
  simpa [chg] using this

theorem chg_deg (a lam : Fin n → ℂ) (z₀ : ℂ) (q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (chg a lam z₀ q).natDegree ≤ (bl a z₀ q).natDegree ∧
    (chg a lam z₀ q).coeff (bl a z₀ q).natDegree =
      MvPolynomial.C (MvPolynomial.eval lam (bl a z₀ q).leadingCoeff) := by
  set D := (bl a z₀ q).natDegree with hD
  have hk : (kap (chg a lam z₀ q)).natDegree ≤ D := by
    rw [kap_chg, ← bl_shift]; exact Polynomial.natDegree_map_le
  obtain ⟨h1, h2⟩ := coeff_of_kap hk
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 h1, ?_⟩
  rw [h2]
  congr 1
  have e : MvPolynomial.coeff 0 ((chg a lam z₀ q).coeff D) = MvPolynomial.eval 0 ((chg a lam z₀ q).coeff D) := by
    rw [MvPolynomial.eval_zero]; rfl
  rw [e, ← Polynomial.coeff_map, chg_map_eval0, ← etaleChart_lemma4, Polynomial.coeff_map]
  rfl

end NonPolarizableAndCovers.ChartAux
