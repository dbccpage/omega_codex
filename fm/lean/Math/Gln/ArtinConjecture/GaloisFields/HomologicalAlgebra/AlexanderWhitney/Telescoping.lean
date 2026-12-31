import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.AlexanderWhitney.WedgeProduct
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.AlexanderWhitneyInduction
open ArtinGalois.Z ArtinGalois.StokesWedgeAlexanderWhitney

variable {E V W F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem intervalIntegrable_radial_integrand {s : Set E} (hc : Convex ℝ s) {r : ℕ} {η : E → E [⋀^Fin (r + 1)]→L[ℝ] W} (he : ContinuousOn η s)
    {p x : E} (hp : p ∈ s) (hx : x ∈ s) (v : Fin r → E) :
    IntervalIntegrable (fun t : ℝ => t ^ r • η (p + t • (x - p)) (Fin.cons (x - p) v : Fin (r + 1) → E))
      volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hm : MapsTo (fun t : ℝ => p + t • (x - p)) (Icc 0 1) s := fun t ht => hc.add_smul_sub_mem hp hx ht
  exact (continuousOn_pow r).smul ((ContinuousAlternatingMap.apply ℝ E W (Fin.cons (x - p) v)).continuous.comp_continuousOn
    (he.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hm))

theorem rad_zero_on {s : Set E} {r : ℕ} {η : E → E [⋀^Fin (r + 1)]→L[ℝ] W} {α : E → E [⋀^Fin r]→L[ℝ] W} {p : E}
    (hf : ∀ x ∈ s, ∀ v, α x v = ∫ t in (0 : ℝ)..1, t ^ r • η (p + t • (x - p)) (Fin.cons (x - p) v))
    {K : Set E} (hK : Convex ℝ K) (hKs : K ⊆ s) (hp : p ∈ K) (h0 : ∀ x ∈ K, η x = 0) {x : E} (hx : x ∈ K) :
    α x = 0 := by
  ext v
  rw [hf x (hKs hx), intervalIntegral.integral_congr (g := fun _ => (0 : W))]
  · simp
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  simp [h0 _ (hK.add_smul_sub_mem hp hx ht)]

theorem rad_first {s : Set E} (hc : Convex ℝ s) {m : ℕ} {η : E → E [⋀^Fin (m + 1)]→L[ℝ] W}
    {α : E → E [⋀^Fin m]→L[ℝ] W} (z : Fin (m + 1) → E) (hz : ∀ i, z i ∈ s)
    (hf : ∀ x ∈ s, ∀ v, α x v = ∫ t in (0 : ℝ)..1, t ^ m • η (z 0 + t • (x - z 0)) (Fin.cons (x - z 0) v)) :
    gI α z = 0 := by
  unfold gI
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  rw [hf _ (gpt_mem_of_convex hc hz ht)]
  have e1 : associatedPoint z t - z 0 = ∑ i, t i • (z i.succ - z 0) := by simp [associatedPoint]
  have hdep : ∀ f : E [⋀^Fin (m + 1)]→L[ℝ] W,
      f (Fin.cons (∑ i, t i • (z i.succ - z 0)) (fun i => z i.succ - z 0) : Fin (m + 1) → E) = 0 := by
    intro f
    have hnd : ¬ LinearIndependent ℝ
        (Fin.cons (∑ i, t i • (z i.succ - z 0)) (fun i => z i.succ - z 0) : Fin (m + 1) → E) := by
      rw [linearIndependent_finCons]
      rintro ⟨_, h⟩
      exact h (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
    exact f.toAlternatingMap.map_linearDependent _ hnd
  simp only [e1, hdep, smul_zero, intervalIntegral.integral_zero]

theorem const0 {s : Set E} (ho : IsOpen s) (hc : Convex ℝ s) {η : E → E [⋀^Fin 0]→L[ℝ] W} (hg : Good s η)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : η x = η y := by
  have hd : ∀ z ∈ s, DifferentiableAt ℝ η z := fun z hz =>
    (hg.1.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz)
  have hg' : ∀ z ∈ s, fderiv ℝ (fun x => η x 0) z = 0 := by
    intro z hz; ext e
    have h := extDeriv_apply (hd z hz) (fun _ : Fin 1 => e)
    rw [hg.2 z hz, Fin.sum_univ_one] at h
    have h0 : (0 : Fin 1).removeNth (fun _ : Fin 1 => e) = (0 : Fin 0 → E) := Subsingleton.elim _ _
    rw [h0] at h
    simpa using h.symm
  have hdiff : DifferentiableOn ℝ (fun x => η x 0) s := fun z hz => by
    have := ((ContinuousAlternatingMap.apply ℝ E W (0 : Fin 0 → E)).differentiableAt.comp z (hd z hz))
    exact this.differentiableWithinAt
  have := hc.is_const_of_fderivWithin_eq_zero hdiff
    (fun z hz => by rw [fderivWithin_of_isOpen ho hz]; exact hg' z hz) hx hy
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  exact this

theorem simplexIntegral_sub {s : Set E} (hc : Convex ℝ s) {n : ℕ} {om₁ om₂ : E → E [⋀^Fin n]→L[ℝ] V}
    (h₁ : ContinuousOn om₁ s) (h₂ : ContinuousOn om₂ s) (y : Fin (n + 1) → E) (hy : ∀ i, y i ∈ s) :
    gI (fun x => om₁ x - om₂ x) y = gI om₁ y - gI om₂ y := by
  unfold gI
  simp only [ContinuousAlternatingMap.sub_apply]
  exact integral_sub (intg hc h₁ y hy _) (intg hc h₂ y hy _)

theorem alternating_face_sum_telescope {n : ℕ} (G : E → (Fin (n + 1) → E) → F) (y : Fin (n + 2) → E) :
    ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val • G ((y ∘ k.succAbove) 0) (y ∘ k.succAbove) =
      ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val • G (y 0) (y ∘ k.succAbove) +
        (G (y 1) (y ∘ Fin.succ) - G (y 0) (y ∘ Fin.succ)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun k : Fin (n + 2) => (-1 : ℝ) ^ k.val • G (y 0) (y ∘ k.succAbove))]
  simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_smul,
    Fin.succ_zero_eq_one]
  abel

theorem comb {n : ℕ} (S : Set E) (Ψ : E → E → (Fin n → E) → F)
    (hadd : ∀ a b c w, a ∈ S → b ∈ S → c ∈ S → (∀ i, w i ∈ S) → Ψ a c w = Ψ a b w + Ψ b c w)
    (h0 : n = 0 → ∀ a b w, Ψ a b w = 0) (y : Fin (n + 2) → E) (hy : ∀ i, y i ∈ S) :
    ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val • Ψ ((y ∘ k.succAbove) 0) ((y ∘ k.succAbove) 1) ((y ∘ k.succAbove) ∘ Fin.succ)
      = -∑ j : Fin (n + 1), (-1 : ℝ) ^ j.val • Ψ (y 0) (y 1) ((y ∘ Fin.succ) ∘ j.succAbove) := by
  cases n with
  | zero => simp [h0 rfl]
  | succ m =>
    have i1 : ∀ j : Fin (m + 1), (Fin.succ (Fin.succ j)).succAbove (1 : Fin (m + 2)) = 1 := by
      intro j
      rw [show (1 : Fin (m + 2)) = Fin.succ 0 from Fin.succ_zero_eq_one.symm, Fin.succ_succAbove_succ,
        Fin.succ_succAbove_zero]
      exact Fin.succ_zero_eq_one
    have i2 : (Fin.succ (0 : Fin (m + 2))).succAbove (1 : Fin (m + 2)) = Fin.succ 1 := by
      rw [show (1 : Fin (m + 2)) = Fin.succ 0 from Fin.succ_zero_eq_one.symm, Fin.succ_succAbove_succ,
        Fin.succAbove_zero]
    have f1 : ∀ j : Fin (m + 1), (y ∘ (Fin.succ (Fin.succ j)).succAbove) ∘ Fin.succ =
        (y ∘ Fin.succ) ∘ (Fin.succ j).succAbove := by
      intro j; funext i; simp [Fin.succ_succAbove_succ]
    have f2 : (y ∘ (Fin.succ (0 : Fin (m + 2))).succAbove) ∘ Fin.succ = (y ∘ Fin.succ) ∘ Fin.succ := by
      funext i; simp
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := m + 1)]
    simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.succAbove_zero, i1, i2, f1, f2]
    rw [hadd (y 0) (y 1) (y (Fin.succ 1)) ((y ∘ Fin.succ) ∘ Fin.succ) (hy _) (hy _) (hy _) (fun i => hy _)]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_succ, Fin.succ_zero_eq_one, Fin.val_one,
      one_mul, mul_neg, mul_one, neg_neg, Finset.sum_neg_distrib, neg_smul, smul_add, neg_add_rev]
    abel

end ArtinGaloisProofs.AlexanderWhitneyInduction
