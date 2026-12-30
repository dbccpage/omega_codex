import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] [IsFiniteZpModule p G]

theorem exists_form {g : G} (hg : ¬ IsOfFinOrder g) : ∃ a : G →ₜ* Multiplicative ℤ_[p], a g ≠ 1 := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  obtain ⟨i, hi⟩ : ∃ i, (e g).2.toAdd i ≠ 0 := by
    by_contra! h
    have : g = (e g).1 := by rw [← he, e.eq_symm_apply]; exact Prod.ext rfl (funext h)
    exact hg (this ▸ (e g).1.2)
  exact ⟨⟨⟨⟨fun x => .ofAdd ((e x).2.toAdd i), by simp⟩, by simp⟩,
    continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp e.continuous.snd))⟩, hi⟩

theorem of_sub_one_regular [PComplete p A] (f : ℤ_[p] →+* A) {g : G} (hg : ¬ IsOfFinOrder g) :
    of A g - 1 ∈ nonZeroDivisors _ := by
  have := PComplete.out (p := p) (A := A)
  have h : IsPrimitive (of ℤ_[p] g - 1) := by
    have := isPrimitive_aeval (p := p) (A := ℤ_[p]) hg (P := Polynomial.X - Polynomial.C 1)
      (Polynomial.map_monic_ne_zero (Polynomial.monic_X_sub_C (1 : ℤ_[p])))
    simpa using this
  simpa using h.mapCoeff_mem_nonZeroDivisors f (Ideal.span {(p : A)})
    fun a ha => Ideal.le_radical (by
      rw [PadicInt.maximalIdeal_eq_span_p] at ha
      rw [Ideal.mem_span_singleton] at ha ⊢
      simpa using map_dvd f ha)

theorem eq_zero_of_lines [PComplete p A] (f : ℤ_[p] →+* A) {g h : G} (N : Subgroup G)
    (hN : IsClosed (N : Set G)) (hhN : h ∈ N) (hh : ¬ IsOfFinOrder h) (hg : ∀ n : ℕ, 0 < n → g ^ n ∉ N)
    {z : Iwasawa A G} (hz : ∀ (i : ℕ) (U : OpenSubgroup G), g * h ^ i ∈ U → proj U z = 0) : z = 0 := by
  obtain ⟨a, hag, hah⟩ : ∃ a : G →ₜ* Multiplicative ℤ_[p], a g ≠ 1 ∧ a h = 1 := by
    obtain ⟨a, ha⟩ := exists_form (p := p) (g := (g : G ⧸ N)) fun H => by
      obtain ⟨n, hn, H⟩ := H.exists_pow_eq_one
      exact hg n hn ((QuotientGroup.eq_one_iff _).1 H)
    exact ⟨a.comp ⟨QuotientGroup.mk' N, continuous_quot_mk⟩, ha,
      (congrArg a ((QuotientGroup.eq_one_iff _).2 hhN)).trans (map_one a)⟩
  obtain ⟨b, hb⟩ := exists_form (p := p) hh
  have key : ∀ n : ℕ, ∏ i ∈ Finset.range n, (of A (g * h ^ i) - 1) ∣ z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      let M := (Subgroup.closure {g * h ^ n}).topologicalClosure
      have : IsClosed (M : Set G) := Subgroup.isClosed_topologicalClosure _
      obtain ⟨π, hπ⟩ : ∃ π : G →ₜ* G ⧸ M, ∀ x, π x = 1 ↔ x ∈ M :=
        ⟨⟨QuotientGroup.mk' M, continuous_quot_mk⟩, QuotientGroup.eq_one_iff⟩
      have h1 : push A π z = 0 := Iwasawa.ext fun V => by
        rw [proj_push π _ V (mem_of_mem_comap π V), hz n, map_zero, map_zero]
        show π _ ∈ V
        rw [(hπ _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_closure_singleton_self _))]
        exact one_mem _
      have h2 : (M : Set G) ⊆
          {x | (a x).toAdd * (b (g * h ^ n)).toAdd = (b x).toAdd * (a (g * h ^ n)).toAdd} :=
        closure_minimal (fun x hx => by
          obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.1 hx
          simp only [Set.mem_setOf_eq, map_zpow, toAdd_zpow]; ring)
          (isClosed_eq ((continuous_toAdd.comp a.continuous).mul continuous_const)
            ((continuous_toAdd.comp b.continuous).mul continuous_const))
      have h3 : push A π (∏ i ∈ Finset.range n, (of A (g * h ^ i) - 1)) ∈ nonZeroDivisors _ := by
        rw [map_prod]
        refine prod_mem fun i hi => ?_
        rw [map_sub, map_one, push_of]
        refine of_sub_one_regular f fun H => ?_
        obtain ⟨k, hk, H⟩ := H.exists_pow_eq_one
        have h4 := h2 ((hπ _).1 ((map_pow _ _ _).trans H))
        simp only [Set.mem_setOf_eq, map_pow, map_mul, toAdd_pow, toAdd_mul, hah, toAdd_one] at h4
        have h5 : k * (a g).toAdd * (b h).toAdd * (n - i) = 0 := by linear_combination h4
        simp [hk.ne', hag, hb, sub_eq_zero, (Finset.mem_range.1 hi).ne'] at h5
      have h4 : w ∈ RingHom.ker (push A π) := h3.1 _ (by rw [← map_mul, ← hw, h1])
      rw [ker_push (p := p), show {x | π x = 1} = (M : Set G) from Set.ext hπ,
        augIdeal_topologicalClosure (p := p), augIdeal, Set.image_singleton, Ideal.mem_span_singleton] at h4
      rw [Finset.prod_range_succ, hw]
      exact mul_dvd_mul_left _ h4
  have := PComplete.out (p := p) (A := A)
  have := isAdicComplete G (Ideal.span {(p : A)}) (Ideal.mem_span_singleton_self _)
  refine eq_of_forall_mk_eq (adicIdeal G (Ideal.span {(p : A)})) fun n => ?_
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem, Finset.pow_eq_prod_const]
  exact Ideal.mem_of_dvd _ (key n) (Ideal.prod_mem_prod fun i _ =>
    Ideal.mem_sup_right (Ideal.subset_span ⟨_, trivial, rfl⟩))

open Matrix Charts
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def complementaryMinor (X : Matrix ι (ι ⊕ ι) A) (a : ι → ι ⊕ ι) : A :=
  (fromRows ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix a id) X).det

theorem map_complementaryMinor {B : Type} [CommRing B] (f : A →+* B) (X : Matrix ι (ι ⊕ ι) A) (a) :
    f (complementaryMinor X a) = complementaryMinor (X.map f) a := by
  rw [complementaryMinor, f.map_det]
  congr 1
  ext (i | i) j <;> simp [one_apply]

theorem complementaryMinor_empty (X : Matrix ι (ι ⊕ ι) A) : complementaryMinor X (sel ∅) = X.toCols₂.det := by
  rw [← one_mul X.toCols₂.det, ← det_one (n := ι), ← det_fromBlocks_zero₁₂ _ X.toCols₁, complementaryMinor]
  congr 1
  ext (i | i) (j | j) <;> simp [one_apply, sel]

theorem complementaryMinor_eq {X : Matrix ι (ι ⊕ ι) A} {J : Finset ι} {C : Matrix ι ι A} (h : X * frame J C = 0) :
    ∃ c, ∀ a, complementaryMinor X a = c * pluckerVector₂ (frame J C) a := by
  let M := (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix id (complementCoordinate J)
  have h1 : ∀ (a : ι → ι ⊕ ι) (Y : Matrix (ι ⊕ ι) ι A),
      (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix a id * Y = Y.submatrix a id := fun a Y => by
    ext i j; simp only [mul_apply, submatrix_apply, one_apply]; simp [-Fintype.sum_sum_type]
  obtain ⟨v, hv⟩ : ∃ v, v * (fromCols (frame J C) M).det = 1 := by
    refine ⟨complementaryMinor ((1 : Matrix (ι ⊕ ι) (ι ⊕ ι) A).submatrix (complementCoordinate J) id) (sel J), ?_⟩
    rw [complementaryMinor, ← det_mul, fromRows_mul_fromCols]
    simp only [h1]
    trans (fromBlocks 1 0 C 1).det
    · congr 2 <;> ext i j <;> by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;>
        simp [M, frame, sel, complementCoordinate, hi, hj, one_apply] <;> grind
    · simp
  refine ⟨v * (X * M).det, fun a => ?_⟩
  have : complementaryMinor X a * (fromCols (frame J C) M).det = pluckerVector₂ (frame J C) a * (X * M).det := by
    rw [complementaryMinor, ← det_mul, fromRows_mul_fromCols, h, det_fromBlocks_zero₂₁, h1, pluckerVector₂]
  linear_combination v * this - complementaryMinor X a * hv

end ArtinSoluble.R.Divides
