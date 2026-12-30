import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.CoefficientOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open MvPolynomial AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
variable {K X : Type} [Field K] {h : ℕ}

def polynomialFunctions₂ (x : Fin h → X → K) (j : ℕ) : Submodule K (X → K) where
  carrier := {g | ∃ Φ : MvPolynomial (Fin h) K, (∀ t ∈ Φ.support, t.degree < j) ∧ ∀ v, g v = eval (fun i => x i v) Φ}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    classical
    rintro f g ⟨Φ, h1, h2⟩ ⟨Ψ, h3, h4⟩
    exact ⟨Φ + Ψ, fun t ht => (Finset.mem_union.1 (support_add ht)).elim (h1 t) (h3 t), fun v => by simp [h2, h4]⟩
  smul_mem' := by
    rintro c f ⟨Φ, h1, h2⟩
    exact ⟨c • Φ, fun t ht => h1 t (support_smul ht), fun v => by simp [h2, smul_eval]⟩

variable {x : Fin h → X → K}

theorem polynomialFunctions_mono {j k : ℕ} (hk : j ≤ k) : polynomialFunctions₂ x j ≤ polynomialFunctions₂ x k :=
  fun _ ⟨Φ, h1, h2⟩ => ⟨Φ, fun t ht => (h1 t ht).trans_le hk, h2⟩

theorem polynomialFunctions_zero {g : X → K} (hg : g ∈ polynomialFunctions₂ x 0) : g = 0 := by
  obtain ⟨Φ, h1, h2⟩ := hg
  have : Φ = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun t ht => by simpa using h1 t ht)
  funext v; simp [h2, this]

theorem const_mem_polynomialFunctions₂ (c : K) (j : ℕ) : (fun _ : X => c) ∈ polynomialFunctions₂ x (j + 1) := by
  classical
  refine ⟨C c, fun t ht => ?_, fun v => by simp⟩
  have : t = 0 := by
    by_contra h0
    exact mem_support_iff.1 ht (by rw [coeff_C, if_neg (Ne.symm h0)])
  simp [this]

theorem Q_x {j : ℕ} {g : X → K} (hg : g ∈ polynomialFunctions₂ x j) (i : Fin h) : x i * g ∈ polynomialFunctions₂ x (j + 1) := by
  classical
  obtain ⟨Φ, h1, h2⟩ := hg
  refine ⟨MvPolynomial.X i * Φ, fun t ht => ?_, fun v => by simp [h2]⟩
  rw [support_X_mul, Finset.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  have := h1 s hs
  simp only [addLeftEmbedding_apply, map_add, Finsupp.degree_single]
  omega

theorem mul_mem_polynomialFunctions_succ {j : ℕ} {g φ : X → K} (hg : g ∈ polynomialFunctions₂ x j) (hφ : φ ∈ Submodule.span K (Set.range x)) :
    φ * g ∈ polynomialFunctions₂ x (j + 1) := by
  induction hφ using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact Q_x hg i
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem polynomialFunctions_induction (P : ℕ → Submodule K (X → K)) (h1 : ∀ j, (fun _ : X => (1 : K)) ∈ P (j + 1))
    (hx : ∀ j i, ∀ g ∈ polynomialFunctions₂ x j, g ∈ P j → x i * g ∈ P (j + 1)) (j : ℕ) : polynomialFunctions₂ x j ≤ P j := by
  classical
  have key : ∀ j, ∀ s : Fin h →₀ ℕ, s.degree < j → (fun v => ∏ i, x i v ^ s i) ∈ polynomialFunctions₂ x j ⊓ P j := by
    intro j
    induction j with
    | zero => intro s hs; omega
    | succ j ih =>
      intro s hs
      by_cases h0 : s = 0
      · subst h0; simpa using ⟨const_mem_polynomialFunctions₂ 1 j, h1 j⟩
      · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
          by_contra hn; push Not at hn; exact h0 (Finsupp.ext hn)
        obtain ⟨t, rfl⟩ : ∃ t, s = Finsupp.single i 1 + t :=
          ⟨s - Finsupp.single i 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
        have ht := ih t (by simp only [map_add, Finsupp.degree_single] at hs; omega)
        have e : (fun v => ∏ k, x k v ^ (Finsupp.single i 1 + t : Fin h →₀ ℕ) k) = x i * fun v => ∏ k, x k v ^ t k := by
          funext v
          simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, Finsupp.single_apply, pow_ite, pow_one,
            pow_zero, Finset.prod_ite_eq, Finset.mem_univ, if_true, Pi.mul_apply]
        rw [e]
        exact ⟨Q_x ht.1 i, hx j i _ ht.1 ht.2⟩
  rintro g ⟨Φ, h2, h3⟩
  have e : g = ∑ s ∈ Φ.support, coeff s Φ • fun v => ∏ i, x i v ^ s i := by
    funext v
    rw [h3, eval_eq_sum_of_support_subset Φ.support Φ fun _ hs => hs]
    simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (key j s (h2 s hs)).2

theorem polynomialFunctions_le_of_mem_span {k : ℕ} {z : Fin k → X → K} (hz : ∀ i, x i ∈ Submodule.span K (Set.range z)) (j : ℕ) :
    polynomialFunctions₂ x j ≤ polynomialFunctions₂ z j :=
  polynomialFunctions_induction (polynomialFunctions₂ z) (const_mem_polynomialFunctions₂ 1) (fun _ i _ _ hg => mul_mem_polynomialFunctions_succ hg (hz i)) j

section
variable {G : Type} [Group G] {x : Fin h → G → K} (hx : ∀ i u v, x i (u * v) = x i u + x i v)
include hx

theorem Q_cm {j : ℕ} {g : G → K} (hg : g ∈ polynomialFunctions₂ x j) {a b : G} (hab : ∀ i, x i a = x i b) : g a = g b := by
  obtain ⟨Φ, -, h2⟩ := hg
  simp only [h2, hab]

theorem polynomialFunctions_translate (u : G) (j : ℕ) : ∀ g ∈ polynomialFunctions₂ x j, (fun v => g (u * v)) ∈ polynomialFunctions₂ x j := by
  refine polynomialFunctions_induction (fun j => (polynomialFunctions₂ x j).comap (LinearMap.funLeft K K fun v => u * v)) (const_mem_polynomialFunctions₂ 1)
    (fun j i g _ hg => ?_) j
  have e : LinearMap.funLeft K K (fun v => u * v) (x i * g) =
      x i u • LinearMap.funLeft K K (fun v => u * v) g + x i * LinearMap.funLeft K K (fun v => u * v) g := by
    funext v; simp [hx, add_mul]
  rw [Submodule.mem_comap, e]
  exact add_mem (Submodule.smul_mem _ _ (polynomialFunctions_mono (Nat.le_succ j) hg)) (Q_x hg i)

theorem Q_del (u : G) (j : ℕ) : ∀ g ∈ polynomialFunctions₂ x j, (fun v => g (u * v) - g v) ∈ polynomialFunctions₂ x (j - 1) := by
  refine polynomialFunctions_induction (fun j => (polynomialFunctions₂ x (j - 1)).comap (LinearMap.funLeft K K (fun v => u * v) - LinearMap.id))
    (fun j => ?_) (fun j i g h0 hg => ?_) j
  · show (fun _ : G => (1 : K) - 1) ∈ polynomialFunctions₂ x (j + 1 - 1)
    simp only [sub_self]; exact zero_mem _
  · have e : (LinearMap.funLeft K K (fun v => u * v) - LinearMap.id : (G → K) →ₗ[K] (G → K)) (x i * g) =
        x i u • (fun v => g (u * v)) +
          x i * (LinearMap.funLeft K K (fun v => u * v) - LinearMap.id : (G → K) →ₗ[K] (G → K)) g := by
      funext v; simp [hx]; ring
    rw [Submodule.mem_comap, e]
    refine add_mem (Submodule.smul_mem _ _ (polynomialFunctions_translate hx u j g h0)) ?_
    cases j with
    | zero => rw [polynomialFunctions_zero hg, mul_zero]; exact zero_mem _
    | succ j => exact Q_x hg i

theorem Q_dif (j : ℕ) : ∀ g ∈ polynomialFunctions₂ x j, ∀ l : List G, l.length = j → dif l g = 0 := by
  induction j with
  | zero => intro g hg l hl; rw [List.length_eq_zero_iff.1 hl, polynomialFunctions_zero hg]; rfl
  | succ j ih =>
    intro g hg l hl
    obtain _ | ⟨v, l⟩ := l
    · simp at hl
    · exact ih _ (Q_del hx v _ g hg) l (by simpa using hl)
end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
