import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Defs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace ArtinSoluble.G.Minor

open MvPolynomial

variable {ι σ σ' K : Type} [Field K] [DecidableEq ι] {f g : MvPolynomial ι K}

theorem eq_C_of_degreeOf (h : ∀ i, degreeOf i f = 0) : ∃ c, f = C c :=
  ⟨_, vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem fun i a => mem_vars_iff_degreeOf_ne_zero.1 a (h i))⟩

theorem prime_of (h1 : ∀ i, degreeOf i f ≤ 1) {o : ι} (ho : degreeOf o f ≠ 0)
    (h : ∀ g h, f = g * h → (∀ i, degreeOf i g = 0 ∨ degreeOf i h = 0) →
      ∀ k l, degreeOf k g ≠ 0 → degreeOf l h ≠ 0 → degreeOf k f ≠ 0 → degreeOf l f ≠ 0 → False) : Prime f := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨c, -, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 u
    exact ho (degreeOf_C _ _)
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 (e ▸ ne_zero_of_degreeOf_ne_zero ho)
  have d : ∀ i, degreeOf i f = degreeOf i a + degreeOf i b := fun i => e ▸ degreeOf_mul_eq ha hb
  have k : ∀ a : MvPolynomial ι K, a ≠ 0 → ¬IsUnit a → ∃ i, degreeOf i a ≠ 0 := fun a ha u => by
    by_contra! z
    obtain ⟨c, rfl⟩ := eq_C_of_degreeOf z
    exact u ((Ne.isUnit (by simpa using ha)).map C)
  by_contra! u
  obtain ⟨i, hi⟩ := k a ha u.1
  obtain ⟨j, hj⟩ := k b hb u.2
  exact h a b e (fun i => by have := d i; have := h1 i; omega) i j hi hj (by rw [d]; omega) (by rw [d]; omega)

theorem eq_C_mul_of_dvd (h : f ∣ g) (hg : g ≠ 0) (d : ∀ i, degreeOf i g ≤ degreeOf i f) : ∃ c ≠ 0, g = C c * f := by
  obtain ⟨q, rfl⟩ := h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hg
  obtain ⟨c, rfl⟩ := eq_C_of_degreeOf (f := q) fun i => by simpa [degreeOf_mul_eq a b] using d i
  exact ⟨c, by simpa using b, mul_comm _ _⟩

def ind (J : Finset ι) : ι →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

theorem ind_apply (J : Finset ι) (i : ι) : ind J i = if i ∈ J then 1 else 0 := by
  simp [ind, Finsupp.finset_sum_apply, Finsupp.single_apply]

theorem ind_injective : Function.Injective (ind (ι := ι)) := fun J J' h => by
  ext i
  have := DFunLike.congr_fun h i
  simp only [ind_apply] at this
  grind

variable [Fintype ι] {a b : Finset ι → K}

def poly (a : Finset ι → K) : MvPolynomial ι K := ev (fun J => C (a J)) X

theorem poly_eq (a : Finset ι → K) : poly a = ∑ J, monomial (ind J) (a J) :=
  Finset.sum_congr rfl fun J _ => (monomial_sum_index J _ _).symm

@[simp] theorem coeff_poly (a : Finset ι → K) (J) : coeff (ind J) (poly a) = a J := by
  simp [poly_eq, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, ind_injective.eq_iff]

theorem poly_ne_zero {J} (h : a J ≠ 0) : poly a ≠ 0 := fun e => h (by rw [← coeff_poly a, e, CompatibilityTheory.MvPolynomial.coeff_zero])

theorem degreeOf_poly (a : Finset ι → K) (i) : degreeOf i (poly a) ≤ 1 := by
  rw [poly_eq]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun J _ => degreeOf_le_iff.2 fun m hm => ?_)
  rw [Finset.mem_singleton.1 (support_monomial_subset hm), ind_apply]
  split_ifs <;> simp

@[simp] theorem eval_poly (a : Finset ι → K) (t) : eval t (poly a) = ev a t := by simp [poly, ev]

variable [Nontrivial ι]

theorem degreeOf_connected (h : Connected a) (h1 : a ∅ = 1) (i) : degreeOf i (poly a) ≠ 0 := fun z => by
  have k : ∀ J, i ∈ J → a J = 0 := fun J hJ => by
    by_contra n
    simpa [z, ind_apply, hJ] using monomial_le_degreeOf i (f := poly a) (m := ind J) (by simpa)
  obtain ⟨j, hj⟩ := exists_ne i
  refine hj (Finset.mem_singleton.1 (h {i} (fun J => ?_) i (by simp) j))
  by_cases hJ : i ∈ J
  · rw [k J hJ, k _ (by simpa), zero_mul]
  · simp [hJ, h1, Finset.sdiff_singleton_eq_erase]

theorem prime_poly (h : Connected a) (h1 : a ∅ = 1) : Prime (poly a) := by
  refine prime_of (degreeOf_poly a) (degreeOf_connected h h1 (Classical.arbitrary ι)) fun f g e d k l hk hl _ _ => ?_
  have c : ∀ J, a J = coeff (ind (J ∩ f.vars)) f * coeff (ind (J \ f.vars)) g := fun J => by
    rw [← coeff_poly a, e, CompatibilityTheory.MvPolynomial.coeff_mul]
    refine Finset.sum_eq_single_of_mem (ind (J ∩ f.vars), ind (J \ f.vars)) ?_ fun x hx n => ?_
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; ext i; simp only [Finsupp.add_apply, ind_apply]; grind
    contrapose! n
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 n
    ext i <;>
    · have h1 := monomial_le_degreeOf i (CompatibilityTheory.MvPolynomial.mem_support_iff.2 n1)
      have h2 := monomial_le_degreeOf i (CompatibilityTheory.MvPolynomial.mem_support_iff.2 n2)
      have h3 := DFunLike.congr_fun (Finset.HasAntidiagonal.mem_antidiagonal.1 hx) i
      have h4 := d i
      simp only [Finsupp.add_apply, ind_apply, Finset.mem_inter, Finset.mem_sdiff, mem_vars_iff_degreeOf_ne_zero] at h3 ⊢
      clear * - h1 h2 h3 h4
      grind
  refine mem_vars_iff_degreeOf_ne_zero.1 (h f.vars (fun J => ?_) k (mem_vars_iff_degreeOf_ne_zero.2 hk) l) ((d l).resolve_right hl)
  rw [← mul_one (a J), ← h1]
  simp only [c, Finset.empty_inter, Finset.empty_sdiff, Finset.inter_assoc, Finset.inter_self, Finset.sdiff_inter_self, sdiff_idem,
    Finset.sdiff_eq_empty_iff_subset.2 Finset.inter_subset_right]
  ring

theorem exists_eq_of_dvd (h : Connected a) (h1 : a ∅ = 1) {b : σ → Finset ι → K} (hb : ∀ s, b s ∅ = 1) {t : Finset σ}
    (d : poly a ∣ ∏ s ∈ t, poly (b s)) : ∃ s ∈ t, b s = a := by
  obtain ⟨s, hs, d⟩ := (prime_poly h h1).exists_mem_finset_dvd d
  obtain ⟨c, -, e⟩ := eq_C_mul_of_dvd d (poly_ne_zero (J := ∅) (by simp [hb]))
    fun i => (degreeOf_poly _ i).trans (Nat.pos_of_ne_zero (degreeOf_connected h h1 i))
  obtain rfl : 1 = c := by simpa [hb, h1] using congrArg (coeff (ind ∅)) e
  exact ⟨s, hs, _root_.funext fun J => by simpa using congrArg (coeff (ind J)) e⟩

theorem exists_inj {a b : σ → Finset ι → K} (ha : ∀ s, a s ∅ = 1) (hb : ∀ s, b s ∅ = 1) (hs : ∀ s, Connected (a s))
    (s t : Finset σ) (d : ∏ i ∈ s, poly (a i) ∣ ∏ i ∈ t, poly (b i)) :
    ∃ e : σ → σ, ∀ i ∈ s, e i ∈ t ∧ b (e i) = a i ∧ ∀ j ∈ s, e i = e j → i = j := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => exact ⟨id, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi] at d
    obtain ⟨j, hj, k⟩ := exists_eq_of_dvd (hs i) (ha i) hb (dvd_of_mul_right_dvd d)
    rw [← Finset.mul_prod_erase _ _ hj, k, mul_dvd_mul_iff_left (prime_poly (hs i) (ha i)).ne_zero] at d
    obtain ⟨e, he⟩ := ih _ d
    refine ⟨fun x => if x = i then j else e x, ?_⟩
    clear * - he hj k hi
    grind

end ArtinSoluble.G.Minor
