import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PresentationPart01

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG (Low)

theorem eval2_C_eq_C_aeval {V K : Type} [Field K] (ψ : ℤ →+* MvPolynomial V K) (p : Polynomial ℤ) (θ : K) :
    p.eval₂ ψ (C θ) = C (p.aeval θ) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _

theorem map_intCast_eq_aeval_X {V K : Type} [Field K] [iS : Algebra ℤ (MvPolynomial V K)] (g : MvPolynomial V ℤ) :
    map (Int.castRingHom K) g = aeval (fun u => (X u : MvPolynomial V K)) g := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact RingHom.congr_fun (RingHom.ext_int ((C : K →+* MvPolynomial V K).comp (Int.castRingHom K))
      (algebraMap ℤ (MvPolynomial V K))) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mul_geom_sum_eq_of_pow_eq_zero {R : Type*} [CommRing R] (y n m : R) (d : ℕ) (hm : m * n = 1)
    (hq : (1 - n * y) ^ d = 0) : y * ∑ k ∈ Finset.range d, (1 - n * y) ^ k = m := by
  have h := mul_neg_geom_sum (1 - n * y) d
  rw [hq, sub_sub_cancel, sub_zero] at h
  calc y * ∑ k ∈ Finset.range d, (1 - n * y) ^ k
      = (m * n) * (y * ∑ k ∈ Finset.range d, (1 - n * y) ^ k) := by rw [hm, one_mul]
    _ = m * (n * y * ∑ k ∈ Finset.range d, (1 - n * y) ^ k) := by ring
    _ = m := by rw [h, mul_one]

section
variable {V P : Type} [Fintype P] {B : ℕ} (W : Fin ((Fintype.card P + 2) * (B + 1) + 3) ↪ V)

def IsPresentationAssignment {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) (w' : V → MvPolynomial P K) : Prop :=
  ∀ j : PresentationIndex P B, w' (PresentationVariable W (some j)) = PresentationAssignmentValue θ N f1 κ (some j)

theorem isPresentationAssignment_presentationValue {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) (a : V → MvPolynomial P K) :
    IsPresentationAssignment W θ N f1 κ (PresentationValue W θ N f1 κ a) := fun j => presentationValue_presentationVariable W θ N f1 κ a (some j)

theorem isPresentationAssignment_update [DecidableEq V] {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) (a : V → MvPolynomial P K)
    (t : MvPolynomial P K) :
    IsPresentationAssignment W θ N f1 κ (Function.update (PresentationValue W θ N f1 κ a) (PresentationVariable W none) t) := by
  intro j
  rw [Function.update_of_ne (fun h => Option.some_ne_none _ (presentationVariable_injective W h)), presentationValue_presentationVariable]

def PresentationRootPolynomial (Fn : MvPolynomial (Empty ⊕ Bool) ℤ) : MvPolynomial V ℤ :=
  aeval (Sum.elim (fun e : Empty => e.elim) (fun c => cond c (X (PresentationVariable W (some (Sum.inr (Sum.inl true)))))
    (X (PresentationVariable W (some (Sum.inr (Sum.inl false))))))) Fn

def PresentationSubstitution (Fn : MvPolynomial (Empty ⊕ Bool) ℤ) :
    Option P ⊕ Option (Option P) × Fin B → MvPolynomial V ℤ :=
  Sum.elim (fun v => v.elim (PresentationRootPolynomial W Fn) (fun ν => X (PresentationVariable W (some (Sum.inl ν)))))
    (fun p => X (PresentationVariable W (some (Sum.inr (Sum.inr (Sum.inl p))))))

def PresentationVariableInclusion (K : Type) [Field K] : MvPolynomial P K →ₐ[K] MvPolynomial V K :=
  rename (fun ν => PresentationVariable W (some (Sum.inl ν)))

theorem presentationVariableInclusion_C (K : Type) [Field K] (c : K) : PresentationVariableInclusion (P := P) W K (C c) = C c := rename_C _ _

theorem presentationVariableInclusion_X (K : Type) [Field K] (ν : P) : PresentationVariableInclusion W K (X ν) = X (PresentationVariable W (some (Sum.inl ν))) :=
  rename_X _ _

theorem aeval_presentationVariableInclusion {K : Type} [Field K] {θ N f1 : K} {κ : ℕ} {w' : V → MvPolynomial P K}
    (hw : IsPresentationAssignment W θ N f1 κ w') (p : MvPolynomial P K) : aeval w' (PresentationVariableInclusion W K p) = p := by
  rw [PresentationVariableInclusion, aeval_rename]
  have : (w' ∘ fun ν => PresentationVariable W (some (Sum.inl ν))) = X := funext fun ν => hw (Sum.inl ν)
  rw [this, aeval_X_left_apply]

theorem newton_sub_C_mem_ker_aeval {K : Type} [Field K] {θ N f1 : K} {κ : ℕ} {w' : V → MvPolynomial P K}
    (f : Polynomial ℤ) (d : ℕ) (hw : IsPresentationAssignment W θ N f1 κ w') (hf : f.aeval θ = 0)
    (hf1 : f.derivative.aeval θ = f1) (hf1' : f1 ≠ 0) (Fn : MvPolynomial (Empty ⊕ Bool) ℤ)
    (hFn : ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (w : Empty → A) (a o o' : A),
      (f.map (C : ℤ →+* MvPolynomial Empty ℤ)).eval₂ (aeval w).toRingHom a ∈ 𝔪 ^ d → o - a ∈ 𝔪 →
      o' * (f.map (C : ℤ →+* MvPolynomial Empty ℤ)).derivative.eval₂ (aeval w).toRingHom a - 1 ∈ 𝔪 →
      aeval (Sum.elim w fun c => cond c o o') Fn - a ∈ 𝔪 ^ d) :
    map (Int.castRingHom K) (PresentationRootPolynomial W Fn) - C θ ∈ RingHom.ker (aeval (R := K) w').toRingHom ^ d := by
  have hθ : w' (PresentationVariable W (some (Sum.inr (Sum.inl true)))) = C θ := hw (Sum.inr (Sum.inl true))
  have hθ' : w' (PresentationVariable W (some (Sum.inr (Sum.inl false)))) = C f1⁻¹ := hw (Sum.inr (Sum.inl false))
  have h := hFn (MvPolynomial V K) (RingHom.ker (aeval (R := K) w').toRingHom) (fun e => e.elim) (C θ)
    (X (PresentationVariable W (some (Sum.inr (Sum.inl true))))) (X (PresentationVariable W (some (Sum.inr (Sum.inl false))))) ?_ ?_ ?_
  · convert h using 2
    rw [PresentationRootPolynomial]
    exact ringHom_map_aeval_int_of_eq _ _ _ (fun i => by
      rcases i with e | c
      · exact e.elim
      · cases c <;> simp) Fn
  · rw [Polynomial.eval₂_map, eval2_C_eq_C_aeval, hf, C_0]; exact Ideal.zero_mem _
  · rw [RingHom.mem_ker]; simp [hθ]
  · rw [Polynomial.derivative_map, Polynomial.eval₂_map, eval2_C_eq_C_aeval, hf1, RingHom.mem_ker]
    simp [hθ', ← C_mul, inv_mul_cancel₀ hf1']

theorem tower_relation_mem_ker_aeval {K : Type} [Field K] {θ N f1 : K} {κ : ℕ} {w' : V → MvPolynomial P K}
    (hw : IsPresentationAssignment W θ N f1 κ w') (t : MvPolynomial V K) (ht1 : aeval w' t = C θ)
    (v : Option (Option P)) (u : Fin B) :
    X (PresentationVariable W (some (Sum.inr (Sum.inr (Sum.inl (v, u)))))) -
      v.elim 2 (fun v => v.elim t (fun ν => X (PresentationVariable W (some (Sum.inl ν))))) ^ κ ^ (u + 1 : ℕ)
      ∈ RingHom.ker (aeval (R := K) w').toRingHom := by
  rw [RingHom.mem_ker]
  have ht : w' (PresentationVariable W (some (Sum.inr (Sum.inr (Sum.inl (v, u)))))) =
      v.elim 2 (fun v => v.elim (C θ) X) ^ κ ^ (u.1 + 1) := hw _
  have hz : ∀ ν, w' (PresentationVariable W (some (Sum.inl ν))) = X ν := fun ν => hw (Sum.inl ν)
  rcases v with _ | _ | ν
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, ht, Option.elim_none,
      map_ofNat, sub_self]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, ht, Option.elim_none,
      Option.elim_some, ht1, sub_self]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, aeval_X, ht, Option.elim_some,
      hz, sub_self]

theorem presentation_of_rootPolynomial_sub_mem {K : Type} [Field K] {θ N f1 : K} {κ d : ℕ} {w' : V → MvPolynomial P K} (hd : 1 ≤ d)
    (hw : IsPresentationAssignment W θ N f1 κ w') (Fn : MvPolynomial (Empty ⊕ Bool) ℤ)
    (hth : map (Int.castRingHom K) (PresentationRootPolynomial W Fn) - C θ ∈ RingHom.ker (aeval (R := K) w').toRingHom ^ d)
    (F : MvPolynomial (Option P) ℤ) (F' : MvPolynomial (Option P ⊕ Option (Option P) × Fin B) ℤ)
    (hF' : ∀ (A : Type) [CommRing A] (𝔪 : Ideal A) (w : Option P → A) (o : Option (Option P) × Fin B → A),
      (∀ v u, o (v, u) - v.elim 2 w ^ κ ^ (u + 1 : ℕ) ∈ 𝔪) → aeval (Sum.elim w o) F' - aeval w F ∈ 𝔪 ^ d) :
    map (Int.castRingHom K) (aeval (PresentationSubstitution W Fn) F') - PresentationVariableInclusion W K (aeval (fun v : Option P => v.elim (C θ) X) F)
      ∈ RingHom.ker (aeval (R := K) w').toRingHom ^ d := by
  have hth1 : aeval w' (map (Int.castRingHom K) (PresentationRootPolynomial W Fn)) = C θ := by
    have := Ideal.pow_le_self (by omega : d ≠ 0) hth
    rw [RingHom.mem_ker] at this
    simpa [sub_eq_zero] using this
  have hz : ∀ ν, w' (PresentationVariable W (some (Sum.inl ν))) = X ν := fun ν => hw (Sum.inl ν)
  set wA : Option P → MvPolynomial V K := fun v => v.elim (map (Int.castRingHom K) (PresentationRootPolynomial W Fn))
    (fun ν => X (PresentationVariable W (some (Sum.inl ν)))) with hwA
  set oA : Option (Option P) × Fin B → MvPolynomial V K :=
    fun p => X (PresentationVariable W (some (Sum.inr (Sum.inr (Sum.inl p))))) with hoA
  have h1 := hF' (MvPolynomial V K) (RingHom.ker (aeval (R := K) w').toRingHom) wA oA ?_
  · rw [← Ideal.Quotient.eq]
    set π := Ideal.Quotient.mk (RingHom.ker (aeval (R := K) w').toRingHom ^ d) with hπ
    have h1' := Ideal.Quotient.eq.mpr h1
    rw [ringHom_map_aeval_int₄, ringHom_map_aeval_int₄] at h1'
    rw [ringHom_map_aeval_int₄ (map (Int.castRingHom K)), ringHom_map_aeval_int₄, algHom_map_aeval_int, ringHom_map_aeval_int₄]
    have hL : ∀ i, π (map (Int.castRingHom K) (PresentationSubstitution W Fn i)) = π (Sum.elim wA oA i) := by
      rintro ((_ | ν) | p) <;> simp [PresentationSubstitution, wA, oA]
    have hR : ∀ v : Option P, π (wA v) = π (PresentationVariableInclusion W K (v.elim (C θ) X)) := by
      rintro (_ | ν)
      · rw [Option.elim_none, presentationVariableInclusion_C]; exact Ideal.Quotient.eq.mpr hth
      · rw [Option.elim_some, presentationVariableInclusion_X]; simp [wA]
    exact (aeval_int_congr _ _ F' hL).trans (h1'.trans (aeval_int_congr _ _ F hR))
  · intro v u
    exact tower_relation_mem_ker_aeval W hw _ hth1 v u
end

end MumfordTateTateForms.LU
