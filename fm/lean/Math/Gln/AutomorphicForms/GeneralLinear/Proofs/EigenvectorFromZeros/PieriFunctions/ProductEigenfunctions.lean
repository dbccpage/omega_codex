import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.SeveralPlaceOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.LocalLemmas

open Matrix MeasureTheory Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoVariablePieriNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}
abbrev XX (m : ℕ) : Type := (Fin m → ℤ) × (Fin m → ℤ)
def IsDominantPair (μ : XX m) : Prop := Antitone μ.1 ∧ Antitone μ.2
def Dom (s : XX m →₀ ℂ) : Prop := ∀ μ, s μ ≠ 0 → IsDominantPair μ
def Lam (T : XX m → ℂ) : (XX m →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ T
def Eig (T : XX m → ℂ) (e : (XX m → ℂ) → XX m → ℂ) (a : ℂ) : Prop :=
  ∀ s : XX m →₀ ℂ, Dom s → ∃ s' : XX m →₀ ℂ, ⇑s' = e ⇑s ∧ Dom s' ∧ Lam T s' = a * Lam T s

theorem eig_gen (T : XX m → ℂ) (e : (XX m → ℂ) → XX m → ℂ) (a : ℂ) (P : Finset (Finset (Fin m))) (σ : Finset (Fin m) → XX m ≃ XX m)
    (p : XX m → Prop) (h1 : ∀ f l, e f l = if p l then ∑ I ∈ P, f ((σ I).symm l) else 0) (h2 : ∀ l, ¬ p l → T l = 0)
    (h3 : ∀ μ, IsDominantPair μ → ∑ I ∈ P, T (σ I μ) = a * T μ) (h4 : ∀ l I, p l → IsDominantPair ((σ I).symm l) → IsDominantPair l) : Eig T e a := by
  intro s hs
  set s₁ : XX m →₀ ℂ := ∑ I ∈ P, Finsupp.equivMapDomain (σ I) s with hs₁
  have ap : ∀ l, s₁ l = ∑ I ∈ P, s ((σ I).symm l) := fun l => by
    rw [hs₁, Finsupp.finsetSum_apply]; rfl
  refine ⟨s₁.filter p, ?_, ?_, ?_⟩
  · funext l
    rw [h1, Finsupp.filter_apply, ap]
  · intro l hl
    rw [Finsupp.filter_apply] at hl
    split_ifs at hl with hp
    · rw [ap] at hl
      obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact h4 l I hp (hs _ hI)
    · exact absurd rfl hl
  · have a1 : Lam T (s₁.filter p) = Lam T s₁ := by
      conv_rhs => rw [← Finsupp.filter_add_filter_not s₁ p, map_add]
      have : Lam T (s₁.filter fun l => ¬ p l) = 0 := by
        rw [Lam, Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [Finsupp.support_filter, Finset.mem_filter] at hl
        rw [h2 l hl.2, smul_zero]
      rw [this, add_zero]
    rw [a1, hs₁, map_sum]
    have hh : ∀ I, Finsupp.linearCombination ℂ T (Finsupp.equivMapDomain (σ I) s) = Finsupp.linearCombination ℂ (T ∘ σ I) s :=
      fun I => Finsupp.linearCombination_equivMapDomain ℂ (σ I) s
    simp only [Lam, hh, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [← Finset.smul_sum]
    have := h3 μ (hs μ (Finsupp.mem_support_iff.1 hμ))
    simp only [Function.comp, this, smul_eq_mul]
    ring

theorem eig_iter {T : XX m → ℂ} {e : (XX m → ℂ) → XX m → ℂ} {a : ℂ} (h : Eig T e a) (n : ℕ) : Eig T (e^[n]) (a ^ n) := by
  induction n with
  | zero => intro s hs; exact ⟨s, rfl, hs, by simp⟩
  | succ n ih =>
    intro s hs
    obtain ⟨s1, e1, d1, l1⟩ := ih s hs
    obtain ⟨s2, e2, d2, l2⟩ := h s1 d1
    refine ⟨s2, ?_, d2, ?_⟩
    · rw [e2, e1, Function.iterate_succ_apply']
    · rw [l2, l1]; ring

theorem eig_fold {ι : Type} {T : XX m → ℂ} (e : ι → (XX m → ℂ) → XX m → ℂ) (x : ι → ℂ) (h : ∀ j, Eig T (e j) (x j)) (n : ι → ℕ) (L : List ι)
    (s : XX m →₀ ℂ) (hs : Dom s) : ∃ s' : XX m →₀ ℂ, ⇑s' = L.foldr (fun i G => (e i)^[n i] G) ⇑s ∧ Dom s' ∧
      Lam T s' = (L.map fun j => x j ^ n j).prod * Lam T s := by
  induction L with
  | nil => exact ⟨s, rfl, hs, by simp⟩
  | cons j L ih =>
    obtain ⟨s1, e1, d1, l1⟩ := ih
    obtain ⟨s2, e2, d2, l2⟩ := eig_iter (h j) (n j) s1 d1
    refine ⟨s2, ?_, d2, ?_⟩
    · rw [e2, e1]; rfl
    · rw [l2, l1, List.map_cons, List.prod_cons]; ring

def one (I : Finset (Fin m)) : Fin m → ℤ := fun j => if j ∈ I then 1 else 0

theorem eigen_esymm_left_of_pieri {β : Multiset ℂ} {t t' : (Fin m → ℤ) → ℂ} (ht : Pieri β t) (i : ℕ) (hi : i ≤ m) :
    Eig (fun μ : XX m => t μ.1 * t' μ.2) (EsL i) (β.esymm i) := by
  refine eig_gen _ _ _ (Finset.powersetCard i Finset.univ) (fun I => (Equiv.addRight (one I)).prodCongr (Equiv.refl _))
    (fun l => Antitone l.1) (fun f l => ?_) (fun l hl => ?_) (fun μ hμ => ?_) (fun l I hl h => ⟨hl, h.2⟩)
  · show ElementaryShiftOnSequences i (fun x => f (x, l.2)) l.1 = _
    unfold ElementaryShiftOnSequences
    by_cases h : Antitone l.1
    · rw [if_pos h, if_pos h]
      refine Finset.sum_congr rfl fun I _ => ?_
      congr 1
    · rw [if_neg h, if_neg h]
  · show t l.1 * _ = 0
    rw [ht.zero _ hl, zero_mul]
  · show ∑ I ∈ _, t (μ.1 + one I) * t' μ.2 = _
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    exact ht.rule μ.1 hμ.1 i hi

theorem eigen_esymm_right_of_pieri {β' : Multiset ℂ} {t t' : (Fin m → ℤ) → ℂ} (ht : Pieri β' t') (i : ℕ) (hi : i ≤ m) :
    Eig (fun μ : XX m => t μ.1 * t' μ.2) (EsR i) (β'.esymm i) := by
  refine eig_gen _ _ _ (Finset.powersetCard i Finset.univ) (fun I => (Equiv.refl _).prodCongr (Equiv.addRight (one I)))
    (fun l => Antitone l.2) (fun f l => ?_) (fun l hl => ?_) (fun μ hμ => ?_) (fun l I hl h => ⟨h.1, hl⟩)
  · show ElementaryShiftOnSequences i (fun x => f (l.1, x)) l.2 = _
    unfold ElementaryShiftOnSequences
    by_cases h : Antitone l.2
    · rw [if_pos h, if_pos h]
      refine Finset.sum_congr rfl fun I _ => ?_
      congr 1
    · rw [if_neg h, if_neg h]
  · show _ * t' l.2 = 0
    rw [ht.zero _ hl, mul_zero]
  · show ∑ I ∈ _, t μ.1 * t' (μ.2 + one I) = _
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    exact ht.rule μ.2 hμ.2 i hi

end GeneralLinearForms.Proofs₂.TwoVariablePieriNonvanishing
