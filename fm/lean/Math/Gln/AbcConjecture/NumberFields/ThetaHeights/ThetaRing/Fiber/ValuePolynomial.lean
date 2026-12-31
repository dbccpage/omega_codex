module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Fiber.ValueSet
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.PolynomialExtension
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private def evalAt (x : baseOpen g) : BaseRing g →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : baseOpen g => ℂ) x).comp (BaseRing g).val

private theorem evalAt_comp_aeval {M : ℕ} (N : ThetaNormalization g M) (x : baseOpen g) :
    (evalAt x).toRingHom.comp (MvPolynomial.aeval N.form).toRingHom =
      MvPolynomial.eval fun i => (N.form i).1 x := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp [evalAt]

private theorem evalAt_eval₂ {M : ℕ} (N : ThetaNormalization g M) (x : baseOpen g) (y : BaseRing g)
    (ν : Polynomial (MvPolynomial (BaseIndex g) ℂ)) :
    (Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν).1 x =
      (ν.map (MvPolynomial.eval fun i => (N.form i).1 x)).eval (y.1 x) := by
  have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval N.form).toRingHom (evalAt x).toRingHom y
  rw [evalAt_comp_aeval] at this
  rw [Polynomial.eval_map]
  exact this

theorem ThetaNormalization.exists_valuePolynomial_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∀ (N : ThetaNormalization g M) (y : BaseRing g), y ∈ modularRingC g M →
      ∃ (ν : Polynomial (MvPolynomial (BaseIndex g) ℂ)) (δ : MvPolynomial (BaseIndex g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : baseOpen g, (∀ i, (N.form i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  classical
  intro N y hy
  obtain ⟨δ, K, hδ, hcard, hdiff, hbound⟩ := ThetaNormalization.exists_valueSet_of_levelGood hL N y hy
  have hex : ∀ j, ∃ q : MvPolynomial (BaseIndex g) ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 →
      N.valueEsymm y j w = MvPolynomial.eval w q := fun j => by
    obtain ⟨C, D, hb⟩ := hbound j
    exact exists_mvPolynomial_of_norm_le hδ (hdiff j) hb
  choose p hp using hex
  let q : ℕ → MvPolynomial (BaseIndex g) ℂ := fun j => if j = 0 then 1 else p j
  have hq : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ (hf : (N.valueSet y w).Finite) (j : ℕ),
      MvPolynomial.eval w (q j) = hf.toFinset.val.esymm j := by
    intro w hw hf j
    by_cases hj : j = 0
    · subst hj; simp [q, Multiset.esymm]
    · simp [q, hj, ← hp j w hw, ThetaNormalization.valueEsymm, hf]
  let ν : Polynomial (MvPolynomial (BaseIndex g) ℂ) :=
    ∑ j ∈ Finset.range (K + 1), Polynomial.C ((-1) ^ j * q j) * Polynomial.X ^ (K - j)
  have hν : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ hf : (N.valueSet y w).Finite, hf.toFinset.card = K →
      ν.map (MvPolynomial.eval w) = (hf.toFinset.val.map fun t => Polynomial.X - Polynomial.C t).prod := by
    intro w hw hf hK
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.card_val, hK]
    simp only [ν, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hq w hw hf j, mul_assoc]
  refine ⟨ν, δ, ?_, hδ, ?_, ?_⟩
  · have h0 : Polynomial.C ((-1 : MvPolynomial (BaseIndex g) ℂ) ^ 0 * q 0) * Polynomial.X ^ (K - 0) =
        Polynomial.X ^ K := by simp [q]
    simp only [ν]
    rw [Finset.sum_range_succ', h0, add_comm]
    refine (Polynomial.monic_X_pow K).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).2 fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  ·
    have hD : MvPolynomial.aeval N.form δ ≠ 0 := fun h0 =>
      hδ (algebraicIndependent_iff_injective_aeval.1 N.algebraicIndependent (h0.trans (map_zero _).symm))
    have hmul : Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν * MvPolynomial.aeval N.form δ = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      show (Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν).1 x * (MvPolynomial.aeval N.form δ).1 x = 0
      have hDx := RingHom.congr_fun (evalAt_comp_aeval N x) δ
      change (MvPolynomial.aeval N.form δ).1 x = _ at hDx
      rw [hDx, evalAt_eval₂]
      by_cases hw : MvPolynomial.eval (fun i => (N.form i).1 x) δ = 0
      · rw [hw, mul_zero]
      obtain ⟨hf, hK⟩ := hcard _ hw
      rw [hν _ hw hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_mul]
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨y.1 x, hf.mem_toFinset.2 ⟨x, fun i => rfl, rfl⟩, by simp⟩
    exact (mul_eq_zero.1 hmul).resolve_right hD
  · intro w₀ hw₀ y₀ hy₀
    obtain ⟨hf, hK⟩ := hcard w₀ hw₀
    rw [hν w₀ hw₀ hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at hy₀
    obtain ⟨v, hv, hv0⟩ := hy₀
    have hyv : y₀ = v := by simpa [sub_eq_zero] using hv0
    obtain ⟨x, hx, hxv⟩ := hf.mem_toFinset.1 (Finset.mem_def.2 hv)
    exact ⟨x, hx, hxv.trans hyv.symm⟩

theorem ThetaNormalization.exists_valuePolynomial (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    0 < M → 4 ∣ M → ∀ (N : ThetaNormalization g M) (y : BaseRing g), y ∈ modularRingC g M →
      ∃ (ν : Polynomial (MvPolynomial (BaseIndex g) ℂ)) (δ : MvPolynomial (BaseIndex g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.form).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : baseOpen g, (∀ i, (N.form i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 hM4 => ThetaNormalization.exists_valuePolynomial_of_levelGood (hM₀ M hM hM0 hM4)⟩

end AbcNumberFields.ThetaHeights
