import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Complex Matrix

namespace MumfordTateTateForms

section
variable {S J : Type} [Field S] [Fintype J] [DecidableEq J] {N : ℕ}

theorem tensorDerivation_diagonal₂ (d : Fin N → S) (w : Ten S J N) :
    der (diagonal d) w = fun I => (∑ s, d (I s)) * w I := by
  funext I
  simp only [der, diagonal_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (I s)]
  · simp [Function.update_eq_self, mul_comm]
  · intro a _ ha
    simp [ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem tensorEval_derivation_pow {X V : Mat S N} {c : Fin N → S} (hX : V * diagonal c = X * V)
    (L : Ten S J N →ₗ[S] Ten S J N) (hL : ∀ w, L w = der X w) (k : ℕ) (w : Ten S J N) :
    ev ((L ^ k) w) V = fun I => (∑ s, c (I s)) ^ k * ev w V I := by
  induction k with
  | zero => funext I; simp
  | succ k ih =>
    rw [pow_succ']
    change ev (L ((L ^ k) w)) V = _
    rw [hL, ← der_ev hX, tensorDerivation_diagonal₂, ih]
    funext I
    ring

theorem tensorEval_aeval_derivation {X V : Mat S N} {c : Fin N → S} (hX : V * diagonal c = X * V)
    (L : Ten S J N →ₗ[S] Ten S J N) (hL : ∀ w, L w = der X w) (p : Polynomial S)
    (w : Ten S J N) :
    ev (Polynomial.aeval L p w) V = fun I => p.eval (∑ s, c (I s)) * ev w V I := by
  obtain ⟨E, hE⟩ := exists_evLin (J := J) V
  rw [← hE, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  funext I
  rw [Polynomial.eval_eq_sum_range, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_smul, hE, tensorEval_derivation_pow hX L hL, Pi.smul_apply, smul_eq_mul]
  ring

theorem aeval_apply_mem_of_invariant_submodule₂ {M : Type} [AddCommGroup M] [Module S M] (L : Module.End S M)
    (W : Submodule S M) (hW : ∀ w ∈ W, L w ∈ W) (p : Polynomial S) :
    ∀ w ∈ W, Polynomial.aeval L p w ∈ W := by
  intro w hw
  have hk : ∀ k : ℕ, (L ^ k) w ∈ W := by
    intro k
    induction k with
    | zero => simpa using hw
    | succ k ih => rw [pow_succ']; exact hW _ ih
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => by
    rw [LinearMap.smul_apply]; exact Submodule.smul_mem _ _ (hk i)

theorem tensorDerivation_mem_of_interpolation {X Y V V' : Mat S N} {c c' : Fin N → S} (hV : V * V' = 1)
    (hX : V * diagonal c = X * V) (hY : V * diagonal c' = Y * V) (p : Polynomial S)
    (hp : ∀ I : J → Fin N, p.eval (∑ s, c (I s)) = ∑ s, c' (I s))
    (W : Submodule S (Ten S J N)) (hW : ∀ w ∈ W, der X w ∈ W) : ∀ w ∈ W, der Y w ∈ W := by
  obtain ⟨D, hD⟩ := exists_derLin (S := S) (J := J) (n := N)
  intro w hw
  have key : der Y w = Polynomial.aeval (D X) p w := by
    have h1 : ev (der Y w) V = ev (Polynomial.aeval (D X) p w) V := by
      rw [tensorEval_aeval_derivation hX (D X) (hD X) p w, ← der_ev hY, tensorDerivation_diagonal₂]
      funext I
      simp only [hp]
    have h2 := congrArg (fun u => ev u V') h1
    simpa only [ev_mul, hV, ev_one] using h2
  rw [key]
  exact aeval_apply_mem_of_invariant_submodule₂ (D X) W (fun u hu => by rw [hD]; exact hW u hu) p w hw

end

theorem exists_polynomial_eval_eq_of_compatible {F ι : Type} [Field F] [Fintype ι] (u v : ι → F)
    (h : ∀ i j, u i = u j → v i = v j) : ∃ p : Polynomial F, ∀ i, p.eval (u i) = v i := by
  classical
  let r : F → F := fun z => if hz : ∃ i, u i = z then v hz.choose else 0
  refine ⟨Lagrange.interpolate (Finset.univ.image u) id r, fun i => ?_⟩
  have e := Lagrange.eval_interpolate_at_node (s := Finset.univ.image u) (v := id) (r := r)
    (i := u i) (Set.injOn_id _) (Finset.mem_image_of_mem u (Finset.mem_univ i))
  refine e.trans ?_
  have hz : ∃ j, u j = u i := ⟨i, rfl⟩
  simp only [r, dif_pos hz]
  exact h _ _ hz.choose_spec

end MumfordTateTateForms
