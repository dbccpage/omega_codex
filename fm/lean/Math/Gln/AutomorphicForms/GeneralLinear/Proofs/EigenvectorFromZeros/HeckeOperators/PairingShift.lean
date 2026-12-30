import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AnnihilationStep
open GeneralLinearForms.EigenvectorFromZeros

section
variable {X ι : Type} (e : ι → (X → ℂ) → X → ℂ) (C : (X → ℂ) → Prop) (B : (X → ℂ) → ℝ → ℝ → ℂ) (w : ι → ℕ) (x : ι → ℂ) (ρ : ℂ) (τ : ℝ)

def PairingShiftProperty : Prop := ∀ j F, C F → C (e j F) ∧ ∀ a b, B (e j F) a b = ρ ^ (w j) * x j * B F (a + w j * τ) (b + w j * τ)

variable {e C B w x ρ τ}

theorem it (h : PairingShiftProperty e C B w x ρ τ) (j : ι) (F : X → ℂ) (hF : C F) (t : ℕ) : C ((e j)^[t] F) ∧ ∀ a b, B ((e j)^[t] F) a b =
    (ρ ^ (w j) * x j) ^ t * B F (a + (t * w j : ℕ) * τ) (b + (t * w j : ℕ) * τ) := by
  induction t with
  | zero => exact ⟨hF, fun a b => by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(h j _ ih.1).1, fun a b => ?_⟩
    rw [(h j _ ih.1).2, ih.2]
    have e1 : ∀ a : ℝ, a + w j * τ + ((t * w j : ℕ) : ℝ) * τ = a + (((t + 1) * w j : ℕ) : ℝ) * τ := fun a => by push_cast; ring
    rw [e1, e1]; ring

theorem fo (h : PairingShiftProperty e C B w x ρ τ) (n : ι → ℕ) (F : X → ℂ) (hF : C F) (L : List ι) : C (L.foldr (fun i G => (e i)^[n i] G) F) ∧
    ∀ a b, B (L.foldr (fun i G => (e i)^[n i] G) F) a b = (L.map fun j => (ρ ^ (w j) * x j) ^ (n j)).prod *
      B F (a + ((L.map fun j => n j * w j).sum : ℕ) * τ) (b + ((L.map fun j => n j * w j).sum : ℕ) * τ) := by
  induction L with
  | nil => exact ⟨hF, fun a b => by simp⟩
  | cons j L ih =>
    rw [List.foldr_cons]
    refine ⟨(it h j _ ih.1 _).1, fun a b => ?_⟩
    rw [(it h j _ ih.1 _).2, ih.2, List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    have e1 : ∀ a : ℝ, a + ((n j * w j : ℕ) : ℝ) * τ + (((L.map fun j => n j * w j).sum : ℕ) : ℝ) * τ =
      a + ((n j * w j + (L.map fun j => n j * w j).sum : ℕ) : ℝ) * τ := fun a => by push_cast; ring
    rw [e1, e1]; ring

theorem abs [Fintype ι] (h : PairingShiftProperty e C B w x ρ τ) (L : List ι) (hLp : ∀ g : ι → ℂ, (L.map g).prod = ∏ j, g j) (hLs : ∀ g : ι → ℕ, (L.map g).sum = ∑ j, g j)
    (lin : ∀ (s : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → ℂ) (Gs : (ι →₀ ℕ) → X → ℂ), (∀ n ∈ s, C (Gs n)) → ∀ a b,
      B (fun g => ∑ n ∈ s, c n * Gs n g) a b = ∑ n ∈ s, c n * B (Gs n) a b)
    (P : MvPolynomial ι ℂ) (d : ℕ) (hP : MvPolynomial.IsWeightedHomogeneous w P d) (F : X → ℂ) (hF : C F) (a b : ℝ) :
    B (peL L e P F) a b = ρ ^ d * MvPolynomial.eval x P * B F (a + d * τ) (b + d * τ) := by
  show B (fun g => ∑ n ∈ P.support, P.coeff n * L.foldr (fun i G => (e i)^[n i] G) F g) a b = _
  rw [lin _ _ (fun n => L.foldr (fun i G => (e i)^[n i] G) F) (fun n _ => (fo h _ F hF L).1), MvPolynomial.eval_eq', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hw : ∑ j, n j * w j = d := by
    have := hP (MvPolynomial.mem_support_iff.1 hn)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun i => by simp)] at this
    simpa using this
  rw [(fo h _ F hF L).2, hLp, hLs, hw]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, show ∑ j, w j * n j = d by rw [← hw]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  ring
end

theorem fr_prod {M : Type} [CommMonoid M] (m : ℕ) (g : Fin m → M) : ((List.finRange m).map g).prod = ∏ j, g j := by
  rw [← List.ofFn_eq_map, List.prod_ofFn]

theorem fr_sum {M : Type} [AddCommMonoid M] (m : ℕ) (g : Fin m → M) : ((List.finRange m).map g).sum = ∑ j, g j := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

theorem l2_prod {M : Type} [CommMonoid M] (m : ℕ) (g : Fin m ⊕ Fin m → M) : ((L2 m).map g).prod = ∏ j, g j := by
  rw [L2, List.map_append, List.prod_append, List.map_map, List.map_map, fr_prod, fr_prod, Fintype.prod_sum_type]; rfl

theorem l2_sum {M : Type} [AddCommMonoid M] (m : ℕ) (g : Fin m ⊕ Fin m → M) : ((L2 m).map g).sum = ∑ j, g j := by
  rw [L2, List.map_append, List.sum_append, List.map_map, List.map_map, fr_sum, fr_sum, Fintype.sum_sum_type]; rfl

end GeneralLinearForms.Proofs₂.AnnihilationStep
