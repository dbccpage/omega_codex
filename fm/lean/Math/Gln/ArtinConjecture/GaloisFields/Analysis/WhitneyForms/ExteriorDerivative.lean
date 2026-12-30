import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Basic
set_option autoImplicit false
open scoped ContDiff
open Filter
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit

theorem insertNth_succ_zero {ι : Type} {m : ℕ} (k' : Fin (m + 1)) (g : ι) (u : Fin (m + 1) → ι) :
    Fin.insertNth (α := fun _ => ι) k'.succ g u 0 = u 0 := by
  conv_lhs => rw [← Fin.succ_succAbove_zero k']
  exact Fin.insertNth_apply_succAbove _ _ _ _

theorem tail_insertNth {ι : Type} {m : ℕ} (k' : Fin (m + 1)) (g : ι) (u : Fin (m + 1) → ι) :
    Fin.tail (Fin.insertNth (α := fun _ => ι) k'.succ g u) = Fin.insertNth (α := fun _ => ι) k' g (Fin.tail u) := by
  funext j
  induction j using Fin.succAboveCases k' with
  | x => simp [Fin.tail]
  | p j' => simp [Fin.tail, ← Fin.succ_succAbove_succ]

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ι → E → ℝ}
variable {s : Set E} (hs : IsOpen s) (hφ : ∀ g, ContDiffOn ℝ ∞ (φ g) s)
include hs hφ

theorem sum_wedgeOfDifferentials_insertNth_zero {x : E} (hx : x ∈ s) (F : Finset ι) (hF : ∑ g ∈ F, fderiv ℝ (φ g) x = 0) (m : ℕ) (u : Fin m → ι)
    (v : Fin (m + 1) → E) : ∑ g ∈ F, WedgeOfDifferentials φ (m + 1) (Fin.insertNth 0 g u) x v = 0 := by
  simp only [Ps_wedge hs hφ m _ hx v, Fin.insertNth_zero', Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : ∑ g ∈ F, fderiv ℝ (φ g) x (v j) = 0 := by
    rw [← ContinuousLinearMap.sum_apply, hF]; rfl
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h, zero_mul, mul_zero]

theorem Ps_slot {x : E} (hx : x ∈ s) (F : Finset ι) (hF : ∑ g ∈ F, fderiv ℝ (φ g) x = 0) :
    ∀ (m : ℕ) (u : Fin m → ι) (k : Fin (m + 1)) (v : Fin (m + 1) → E),
      ∑ g ∈ F, WedgeOfDifferentials φ (m + 1) (Fin.insertNth k g u) x v = 0 := by
  intro m
  induction m with
  | zero =>
    intro u k v
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    exact sum_wedgeOfDifferentials_insertNth_zero hs hφ hx F hF 0 u v
  | succ m' ih =>
    intro u k v
    induction k using Fin.cases with
    | zero => exact sum_wedgeOfDifferentials_insertNth_zero hs hφ hx F hF _ u v
    | succ k' =>
      simp only [Ps_wedge hs hφ (m' + 1) _ hx v, insertNth_succ_zero, tail_insertNth]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [← Finset.mul_sum, ih (Fin.tail u) k' (j.removeNth v), mul_zero]

theorem Wd_d (hl : ∀ x ∈ s, ∃ V ∈ nhds x, {g | ∃ y ∈ V, φ g y ≠ 0}.Finite) (h1 : ∀ x ∈ s, ∑ᶠ g, φ g x = 1)
    (n : ℕ) (t : Fin (n + 1) → ι) {x : E} (hx : x ∈ s) (v : Fin (n + 1) → E) :
    extDeriv (ElementaryWhitneyForm φ n t) x v =
      ∑ᶠ g, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * ElementaryWhitneyForm φ (n + 1) (Fin.insertNth k g t) x v := by
  obtain ⟨F, hF0, hF⟩ := exists_finset_sum_fderiv_eq_zero hs hφ hl h1 hx
  rw [← Ps_succ, finsum_eq_sum_of_support_subset _ (s := F) ?_]
  · have e : ∀ g, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * ElementaryWhitneyForm φ (n + 1) (Fin.insertNth k g t) x v =
        φ g x * WedgeOfDifferentials φ (n + 1) t x v + ∑ k' : Fin (n + 1), (-1 : ℝ) ^ (k'.succ).val * (φ (t 0) x *
          WedgeOfDifferentials φ (n + 1) (Fin.insertNth k' g (Fin.tail t)) x v) := by
      intro g
      rw [Fin.sum_univ_succ]
      simp only [ElementaryWhitneyForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Fin.insertNth_zero', Fin.cons_zero,
        Fin.tail_cons, insertNth_succ_zero, tail_insertNth, Fin.val_zero, pow_zero, one_mul]
    simp only [e, Finset.sum_add_distrib]
    have hs1 : ∑ g ∈ F, φ g x = 1 := by
      rw [← h1 x hx]
      refine (finsum_eq_sum_of_support_subset _ fun g hg => ?_).symm
      by_contra hgF
      exact hg (hF0 g hgF).self_of_nhds
    rw [← Finset.sum_mul, hs1, one_mul, Finset.sum_comm]
    have h2 : ∀ k' : Fin (n + 1), ∑ g ∈ F, (-1 : ℝ) ^ (k'.succ).val * (φ (t 0) x *
        WedgeOfDifferentials φ (n + 1) (Fin.insertNth k' g (Fin.tail t)) x v) = 0 := fun k' => by
      simp only [← Finset.mul_sum, Ps_slot hs hφ hx F hF n (Fin.tail t) k' v, mul_zero]
    simp only [h2, Finset.sum_const_zero, add_zero]
  · intro g hg
    by_contra hgF
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have h0 := (Wd_ev (n + 1) (Fin.insertNth k g t) x ⟨k, by simpa using hF0 g hgF⟩).self_of_nhds
    apply hk
    simp [h0]

omit hs hφ in
theorem whitneyFormProperties_holds : WhF := by
  intro E _ _ _ ι
  refine ⟨fun φ n t => ElementaryWhitneyForm φ n t, fun s hs φ hg => ⟨fun n t => Wd_smooth hs hg.1 n t,
    fun n t x _ h i V hV => Wd_supp n t x h i V hV, fun t x _ v => Wd_deg0 t x v,
    fun n t x hx v => Wd_d hs hg.1 hg.2.1 hg.2.2 n t hx v, fun hE n t x hx v i hv => ?_⟩,
    fun s hs φ φ' hg hg' A π hA hπ n t x hx v => ?_⟩
  · show φ (t 0) x • WedgeOfDifferentials φ n (Fin.tail t) x v = 0
    rw [Ps_basic hs hg.1 hE n (Fin.tail t) x hx v i hv, smul_zero]
  · have hP := Ps_nat hs hg.1 hg'.1 A π hA hπ n (Fin.tail t) x hx v
    show φ' (π (t 0)) (A x) • WedgeOfDifferentials φ' n (Fin.tail (π ∘ t)) (A x) (fun i => A (v i)) = φ (t 0) x • WedgeOfDifferentials φ n (Fin.tail t) x v
    rw [hπ _ x hx]
    congr 1

end ArtinGaloisProofs.WhitneyFormSplit
