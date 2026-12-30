import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.SharpConditions

open Matrix MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG

theorem orOnto {F : Type} [Field F] [IsAlgClosed F] (w : Fin 3 → F) (h1 : w 2 ≠ 0) (h2 : w 0 * w 2 - w 1 ^ 2 ≠ 0) :
    ∃ t u v : F, w = t • ![(1 + u * v) ^ 2 + u ^ 2, (1 + u * v) * v + u, v ^ 2 + 1] := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (w 0 * w 2 - w 1 ^ 2) two_pos
  have t0 : t ≠ 0 := fun e => h2 (by rw [← ht, e]; ring)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (w 2 / t - 1) two_pos
  have hv' : w 2 = t * (v ^ 2 + 1) := by rw [hv]; field_simp; ring
  obtain ⟨u, hu⟩ : ∃ u, w 1 = v * t + u * w 2 := ⟨(w 1 - v * t) / w 2, by field_simp; ring⟩
  refine ⟨t, u, v, funext fun s => ?_⟩
  fin_cases s
  · refine mul_right_cancel₀ h1 ((eq_add_of_sub_eq ht.symm).trans ?_)
    rw [hu, hv']; simp; ring
  · refine hu.trans ?_
    rw [hv']; simp; ring
  · exact hv'

theorem orDense {R : Type} [CommRing R] [IsDomain R] [CharZero R] (N : ℤ) (hN : N ≠ 0) (f : MvPolynomial (Fin 3) R) (i : ℕ)
    (hf : f.IsHomogeneous i) (h : ∀ a b : ℕ, let u : R := a * N; let v : R := b * N
      eval ![(1 + u * v) ^ 2 + u ^ 2, (1 + u * v) * v + u, v ^ 2 + 1] f = 0) : f = 0 := by
  let F := AlgebraicClosure (FractionRing R)
  have inj : Function.Injective (algebraMap R F) := 
    (algebraMap (FractionRing R) F).injective.comp (IsFractionRing.injective R _)
  have : CharZero F := algebraRat.charZero F
  let q : Fin 3 → MvPolynomial (Fin 2) F := ![(1 + X 0 * X 1) ^ 2 + X 0 ^ 2, (1 + X 0 * X 1) * X 1 + X 0, X 1 ^ 2 + 1]
  let f' := map (algebraMap R F) f
  have ev : ∀ w : Fin 2 → F, eval w (bind₁ q f') =
      eval ![(1 + w 0 * w 1) ^ 2 + w 0 ^ 2, (1 + w 0 * w 1) * w 1 + w 0, w 1 ^ 2 + 1] f' := fun w => by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, aeval_bind₁]
    congr 2; funext t; fin_cases t <;> simp [q]
  have z : bind₁ q f' = 0 := by
    refine funext_set (fun _ => Set.range fun a : ℕ => (a * N : F)) (fun _ => Set.infinite_range_of_injective fun a b e =>
      Nat.cast_injective (mul_right_cancel₀ (Int.cast_ne_zero.2 hN) e)) fun w hw => ?_
    obtain ⟨a, ha⟩ := hw 0 trivial
    obtain ⟨b, hb⟩ := hw 1 trivial
    have := congrArg (algebraMap R F) (h a b)
    rw [map_eval, map_zero] at this
    rw [ev, map_zero, ← this, ← ha, ← hb]
    congr 2; funext t; fin_cases t <;> simp
  have : f' * (X 2 * (X 0 * X 2 - X 1 ^ 2)) = 0 := MvPolynomial.funext fun w => by
    simp only [map_mul, map_sub, map_pow, eval_X, map_zero, mul_eq_zero]
    by_contra! ⟨h0, h1, h2⟩
    obtain ⟨t, u, v, e2⟩ := orOnto w h1 h2
    have e := ev ![u, v]
    rw [z, map_zero] at e
    apply h0
    have hh := hf.map (algebraMap R F)
    rw [e2, eval_eq']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    rw [eval_eq'] at e
    rw [← mul_zero (t ^ i), e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := hh (mem_support_iff.1 hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp; ring
  refine map_injective _ inj (((mul_eq_zero.1 this).resolve_right fun e => ?_).trans (map_zero _).symm)
  simpa using congrArg (eval ![1, 0, 1]) e

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g}
theorem deck_one : Φ.Deck 1 := ⟨id, Set.bijOn_id _, fun τ _ => by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
  exact ⟨rfl, rfl, fun _ => rfl, (Matrix.mul_one _).symm, (Matrix.mul_one _).symm⟩⟩
theorem Raw.Deck.mul {γ γ' : Mx g ℤ} (h : Φ.Deck γ) (h' : Φ.Deck γ') : Φ.Deck (γ * γ') := by
  obtain ⟨φ, b, e⟩ := h
  obtain ⟨φ', b', e'⟩ := h'
  refine ⟨φ' ∘ φ, b'.comp b, fun τ t => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := e τ t
  obtain ⟨c1, c2, c3, c4, c5⟩ := e' _ (b.1 t)
  have : (γ * γ').map ((↑) : ℤ → ℂ) = γ.map (↑) * γ'.map (↑) := Matrix.map_mul (f := Int.castRingHom ℂ)
  exact ⟨c1.trans a1, c2.trans a2, fun i => (c3 i).trans (a3 i), c4.trans (by rw [a4, this]; exact Matrix.mul_assoc ..),
    c5.trans (by rw [a5, this]; exact Matrix.mul_assoc ..)⟩
theorem deck_upper_mul_lower_unipotent {Φ : Raw K₀ n 1} {N : ℤ} (h : Φ.Deck !![1, N; 0, 1]) (h' : Φ.Deck !![1, 0; N, 1]) (a b : ℕ) :
    Φ.Deck !![1 + a * N * (b * N), a * N; b * N, 1] := by
  have m : ∀ {a b c d a' b' c' d' : ℤ}, Φ.Deck !![a, b; c, d] → Φ.Deck !![a', b'; c', d'] →
      Φ.Deck !![a * a' + b * c', a * b' + b * d'; c * a' + d * c', c * b' + d * d'] := fun h h' => by
    rw [← Matrix.mul_fin_two]; exact h.mul h'
  have o : Φ.Deck !![1, 0; 0, 1] := by rw [← Matrix.one_fin_two]; exact deck_one
  have u : Φ.Deck !![1, a * N; 0, 1] := by
    induction a with
    | zero => simpa using o
    | succ a ih => simpa [add_mul, add_comm] using m h ih
  have v : Φ.Deck !![1, 0; b * N, 1] := by
    induction b with
    | zero => simpa using o
    | succ a ih => simpa [add_mul, add_comm] using m ih h'
  simpa using m u v

end MumfordTateTateForms.LG
