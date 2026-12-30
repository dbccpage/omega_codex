import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Exactness.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Exactness.TelescopingHomotopy

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
open Finset AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {t k : ℕ}

def koszulContractingHomotopy : AddMonoid.End (KoszulMultiComplex p t k) := ∑ i, initialProjectionProduct (koszulCoordinateProjection (p := p) (k := k)) i.val * koszulCoordinateHomotopy i

lemma koszul_homotopy_identity :
    (∑ j : Fin t, koszulPartialDifferential (p := p) (k := k) j) * koszulContractingHomotopy + koszulContractingHomotopy * (∑ j : Fin t, koszulPartialDifferential j) =
      1 - initialProjectionProduct koszulCoordinateProjection t :=
  telescoping_homotopy_eq_one_sub _ _ _ Di_mul_si_add_si_mul_Di (fun _ _ h => partialDifferential_homotopy_anticomm h) (fun _ _ h => Dj_pi_of_ne h) projection_mul_partialDifferential partialDifferential_mul_projection

lemma koszul_end_sum_apply {ι : Type*} (s : Finset ι) (F : ι → AddMonoid.End (KoszulMultiComplex p t k)) (f : KoszulMultiComplex p t k) :
    (∑ j ∈ s, F j) f = ∑ j ∈ s, F j f := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ← ih]; rfl

lemma KD_eq_sum_Di (f : KoszulMultiComplex p t k) : KoszulDifferential₂ p t k f = (∑ j : Fin t, koszulPartialDifferential (p := p) (k := k) j) f := by
  funext α
  rw [koszul_end_sum_apply, Finset.sum_apply]
  rfl

lemma P_zero_of (n : ℕ) : ∀ (f : KoszulMultiComplex p t k) (α : Fin t → ℕ), f α = 0 →
    initialProjectionProduct (koszulCoordinateProjection (p := p) (k := k)) n f α = 0 := by
  induction n with
  | zero => intro f α h; exact h
  | succ n ih =>
    intro f α h
    simp only [initialProjectionProduct]
    split_ifs with hn
    · have h' : koszulCoordinateProjection (p := p) (k := k) ⟨n, hn⟩ f α = 0 := by rw [koszulCoordinateProjection_apply, h, map_zero]; simp
      exact ih _ α h'
    · exact ih f α h

lemma koszul_projection_prod_apply_of_ne_zero (n : ℕ) : ∀ (f : KoszulMultiComplex p t k) (α : Fin t → ℕ) (l : Fin t), l.val < n → α l ≠ 0 →
    initialProjectionProduct (koszulCoordinateProjection (p := p) (k := k)) n f α = 0 := by
  induction n with
  | zero => intro f α l hl; omega
  | succ n ih =>
    intro f α l hl hα
    simp only [initialProjectionProduct]
    split_ifs with hn
    · by_cases hln : l.val < n
      · exact ih _ α l hln hα
      · have e : l = ⟨n, hn⟩ := by ext; simp; omega
        subst e
        have h' : koszulCoordinateProjection (p := p) (k := k) ⟨n, hn⟩ f α = 0 := by rw [koszulCoordinateProjection_apply, if_neg hα]
        exact P_zero_of n _ α h'
    · exact ih f α l (by have := l.isLt; omega) hα

lemma sum_update_add_self_eq_sum_add (α : Fin t → ℕ) (i : Fin t) (v : ℕ) :
    ∑ l, Function.update α i v l + α i = ∑ l, α l + v := by
  rw [sum_update_of_mem (mem_univ i), ← Finset.sum_sdiff (subset_univ {i}) (f := α), sum_singleton]
  ring

theorem koszulDifferential_raises_degree : KoszulDifferentialRaisesDegree p := by
  intro t k n f hf α hα
  unfold KoszulDifferential₂
  refine sum_eq_zero fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [hf _ ?_, mul_zero]
    have := sum_update_add_self_eq_sum_add α i (α i - 1)
    omega

theorem koszul_exact_in_positive_degree : KExact_Cut p := by
  intro t k n f hf hD
  refine ⟨koszulContractingHomotopy f, ?_, ?_⟩
  · intro α hα
    show ((∑ i : Fin t, initialProjectionProduct (koszulCoordinateProjection (p := p) (k := k)) i.val * koszulCoordinateHomotopy i :
      AddMonoid.End (KoszulMultiComplex p t k))) f α = 0
    rw [koszul_end_sum_apply, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    refine P_zero_of _ _ α ?_
    show koszulCoordinateHomotopy i f α = 0
    rw [koszul_si_apply, hf _ ?_, map_zero, mul_zero]
    have := sum_update_add_self_eq_sum_add α i (α i + 1)
    omega
  · have H : KoszulDifferential₂ p t k (koszulContractingHomotopy f) + koszulContractingHomotopy (KoszulDifferential₂ p t k f) = f - initialProjectionProduct koszulCoordinateProjection t f := by
      rw [KD_eq_sum_Di, KD_eq_sum_Di]
      exact congrArg (fun F : AddMonoid.End (KoszulMultiComplex p t k) => F f) koszul_homotopy_identity
    have hP : initialProjectionProduct (koszulCoordinateProjection (p := p) (k := k)) t f = 0 := by
      funext α
      by_cases h : ∃ l, α l ≠ 0
      · obtain ⟨l, hl⟩ := h
        exact koszul_projection_prod_apply_of_ne_zero t f α l l.isLt hl
      · push Not at h
        refine P_zero_of t f α (hf α ?_)
        simp [h]
    rw [hD, map_zero, add_zero, hP, sub_zero] at H
    exact H

lemma prod_koszulNorm_eq_sum_single : ∏ i, KoszulNormElement p t k i = ∑ g : Fin t → ZMod (p ^ k), AddMonoidAlgebra.single g 1 := by
  unfold KoszulNormElement
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun g _ => ?_
  rw [AddMonoidAlgebra.prod_single]
  simp [Finset.univ_sum_single]

lemma prodN_coeff (a : Fin t → ZMod (p ^ k)) : (∏ i, KoszulNormElement p t k i).coeff a = 1 := by
  rw [prod_koszulNorm_eq_sum_single, coeff_sum, Finsupp.finsetSum_apply]
  simp [coeff_single, Finsupp.single_apply]

theorem koszul_kernel_degree_zero : KoszulKernelDegreeZero p := by
  intro t k r hr
  have hπ : ∀ i (a : Fin t → ZMod (p ^ k)), r.coeff (Function.update a i 0) = r.coeff a := by
    intro i a
    have h := so_T i r
    rw [hr i, map_zero] at h
    have h2 : coordinateZeroProjection i r = r := (sub_eq_zero.1 h.symm).symm
    exact congrArg (fun x : KoszulGroupRing p t k => x.coeff a) h2
  have hc : ∀ (n : ℕ) (a : Fin t → ZMod (p ^ k)),
      r.coeff (fun l => if l.val < n then 0 else a l) = r.coeff a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      by_cases hn : n < t
      · have e : (fun l : Fin t => if l.val < n + 1 then (0 : ZMod (p ^ k)) else a l) =
            Function.update (fun l => if l.val < n then 0 else a l) ⟨n, hn⟩ 0 := by
          funext l
          by_cases hl : l = ⟨n, hn⟩
          · subst hl; simp
          · rw [Function.update_of_ne hl]
            have : l.val ≠ n := fun e => hl (Fin.ext e)
            by_cases h3 : l.val < n
            · simp [h3, show l.val < n + 1 by omega]
            · simp [h3, show ¬ l.val < n + 1 by omega]
        rw [e, hπ, ih]
      · have e : (fun l : Fin t => if l.val < n + 1 then (0 : ZMod (p ^ k)) else a l) =
            (fun l => if l.val < n then 0 else a l) := by
          funext l
          have := l.isLt
          simp [show l.val < n + 1 by omega, show l.val < n by omega]
        rw [e, ih]
  refine ⟨r.coeff 0, koszulGroupRing_ext_coeff fun a => ?_⟩
  rw [coeff_smul_apply, prodN_coeff, smul_eq_mul, mul_one, ← hc t a]
  congr 1
  funext l
  simp [l.isLt]

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
