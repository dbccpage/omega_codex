import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
import Mathlib.RingTheory.Polynomial.Vieta
set_option autoImplicit false
open NumberField Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralFamilyMembership

theorem unifEx {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) : ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h0 : (π : v.adicCompletion k) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion k) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem q_ne {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) : (√(RamanujanSelberg.q v) : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast (Real.sqrt_pos.2 h).ne'

theorem esymm_eq {s t : Multiset ℂ} (hc : s.card = t.card) (h : ∀ j, 1 ≤ j → j ≤ s.card → s.esymm j = t.esymm j) :
    s = t := by
  have e : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · rw [h j hj0 (by simpa using hj)]
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots e

theorem indep {X O ι : Type} (T : O → (X → ℂ) → X → ℂ)
    (hlin : ∀ o (u : Finset ι) (c : ι → ℂ) (f : ι → X → ℂ),
      T o (fun x => ∑ i ∈ u, c i * f i x) = fun x => ∑ i ∈ u, c i * T o (f i) x)
    (l : ι → O → ℂ) (hd : ∀ j j', j ≠ j' → ∃ o, l j o ≠ l j' o) :
    ∀ (s : Finset ι) (ψ : ι → X → ℂ), (∀ j o, T o (ψ j) = fun x => l j o * ψ j x) →
      (∀ x, ∑ j ∈ s, ψ j x = 0) → ∀ j ∈ s, ψ j = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro ψ _ _ j hj; simp at hj
  | insert j0 s hj0 ih =>
    intro ψ hψ hsum
    have hsm : ∀ o (c : ℂ) (f : X → ℂ), T o (fun x => c * f x) = fun x => c * T o f x := by
      intro o c f
      have := hlin o {j0} (fun _ => c) (fun _ => f)
      simpa using this
    have hT : ∀ o x, ∑ i ∈ insert j0 s, l i o * ψ i x = 0 := by
      intro o x
      have h1 := hlin o (insert j0 s) (fun _ => 1) ψ
      have h0 : (fun x => ∑ i ∈ insert j0 s, (fun _ => (1 : ℂ)) i * ψ i x) = fun x => (0 : ℂ) * ψ j0 x := by
        funext y; simpa using hsum y
      rw [h0, hsm] at h1
      have := congrFun h1 x
      simp only [zero_mul, one_mul, hψ] at this
      exact this.symm
    have key : ∀ j ∈ s, ψ j = 0 := by
      intro j hj
      have hne : j ≠ j0 := fun h => hj0 (h ▸ hj)
      obtain ⟨o, ho⟩ := hd j j0 hne
      have h1 := ih (fun i x => (l i o - l j0 o) * ψ i x) (fun i o' => by
        funext x
        rw [hsm, hψ]
        ring) (fun x => by
          have e1 := hT o x
          have e2 := hsum x
          rw [Finset.sum_insert hj0] at e1 e2
          have : ∑ i ∈ s, (l i o - l j0 o) * ψ i x = ∑ i ∈ s, l i o * ψ i x - l j0 o * ∑ i ∈ s, ψ i x := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          linear_combination e1 - l j0 o * e2) j hj
      funext x
      have := congrFun h1 x
      simp only [Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_left (sub_ne_zero.2 ho)
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · funext x
      have := hsum x
      rw [Finset.sum_insert hj0, Finset.sum_eq_zero fun i hi => by rw [key i hi]; rfl] at this
      simpa using this
    · exact key j hj
end ArtinGaloisProofs.SpectralFamilyMembership
