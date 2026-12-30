import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Classical
section
variable {F n : Type} [Field F] [Fintype n] [LinearOrder n]
def isReducedEchelonForm (J : Submodule F (n → F)) (K : Set n) (P : n → n → F) : Prop :=
  (∀ j, P j ∈ J) ∧ (∀ w ∈ J, ∀ i, ∑ j, w j * P j i = w i) ∧ (∀ j i, i < j → P j i = 0) ∧
    (∀ j ∉ K, ∀ i, P j i = 0) ∧ (∀ j ∈ K, P j j = 1) ∧ ∀ j, ∀ i ∈ K, i ≠ j → P j i = 0

theorem pivots_subset_of_isReducedEchelonForm {J : Submodule F (n → F)} {K L : Set n} {P Q : n → n → F}
    (hP : isReducedEchelonForm J K P) (hQ : isReducedEchelonForm J L Q) : K ⊆ L := by
  intro j hj
  by_contra h
  have e := hQ.2.1 _ (hP.1 j) j
  rw [hP.2.2.2.2.1 j hj, Finset.sum_eq_zero] at e
  · exact zero_ne_one e
  · intro l _
    rcases lt_trichotomy l j with h1 | h1 | h1
    · rw [hP.2.2.1 j l h1, zero_mul]
    · rw [h1, hQ.2.2.2.1 j h, mul_zero]
    · rw [hQ.2.2.1 l j h1, mul_zero]

theorem isReducedEchelonForm_unique {J : Submodule F (n → F)} {K L : Set n} {P Q : n → n → F}
    (hP : isReducedEchelonForm J K P) (hQ : isReducedEchelonForm J L Q) : P = Q := by
  obtain rfl : K = L := (pivots_subset_of_isReducedEchelonForm hP hQ).antisymm (pivots_subset_of_isReducedEchelonForm hQ hP)
  funext j i
  by_cases hj : j ∈ K
  · rw [← hQ.2.1 _ (hP.1 j) i, Finset.sum_eq_single j, hP.2.2.2.2.1 j hj, one_mul]
    · intro l _ hl
      by_cases h : l ∈ K
      · rw [hP.2.2.2.2.2 j l h hl, zero_mul]
      · rw [hQ.2.2.2.1 l h, mul_zero]
    · simp
  · rw [hP.2.2.2.1 j hj, hQ.2.2.2.1 j hj]

theorem exists_isReducedEchelonForm (J : Submodule F (n → F)) : ∃ P K, isReducedEchelonForm J K P := by
  let K : Set n := {j | ∃ w ∈ J, w j = 1 ∧ ∀ i < j, w i = 0}
  have h1 : ∀ j, ∃ w ∈ J, (∀ i < j, w i = 0) ∧ (j ∉ K → ∀ i, w i = 0) ∧ (j ∈ K → w j = 1) ∧
      ∀ i ∈ K, i ≠ j → w i = 0 := by
    intro j
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      by_cases hj : j ∈ K
      · obtain ⟨w, hw, w1, w0⟩ := id hj
        choose! P p1 p2 p3 p4 p5 using ih
        have z : ∀ i ≤ j, ∑ l with j < l, w l * P l i = 0 := fun i hi =>
          Finset.sum_eq_zero fun l hl => by
            have := (Finset.mem_filter.1 hl).2
            rw [p2 l this i (hi.trans_lt this), mul_zero]
        refine ⟨w - ∑ l with j < l, w l • P l, J.sub_mem hw (J.sum_mem fun l hl =>
          J.smul_mem _ (p1 l (Finset.mem_filter.1 hl).2)), fun i hi => ?_, fun h => (h hj).elim,
          fun _ => ?_, fun i hi hij => ?_⟩
        all_goals simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        · rw [z i hi.le, w0 i hi, sub_zero]
        · rw [z j le_rfl, w1, sub_zero]
        · rcases lt_or_gt_of_ne hij with h | h
          · rw [z i h.le, w0 i h, sub_zero]
          · rw [Finset.sum_eq_single i, p4 i h hi, mul_one, sub_self]
            · intro l hl hli
              rw [p5 l (Finset.mem_filter.1 hl).2 i hi hli.symm, mul_zero]
            · intro hh
              exact (hh (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)).elim
      · exact ⟨0, J.zero_mem, fun _ _ => rfl, fun _ _ => rfl, fun h => (hj h).elim, fun _ _ _ => rfl⟩
  choose P p1 p2 p3 p4 p5 using h1
  have h2 : ∀ u ∈ J, (∀ i ∈ K, u i = 0) → ∀ i, u i = 0 := by
    intro u hu h i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_contra hi
      refine hi (h i ⟨(u i)⁻¹ • u, J.smul_mem _ hu, ?_, fun l hl => ?_⟩)
      · simp [hi]
      · simp [ih l hl]
  refine ⟨P, K, p1, fun w hw i => ?_, p2, p3, p4, p5⟩
  have := h2 (∑ j, w j • P j - w) (J.sub_mem (J.sum_mem fun l _ => J.smul_mem _ (p1 l)) hw)
    (fun l hl => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single l, p4 l hl, mul_one, sub_self]
      · intro b _ hb
        rw [p5 b l hl hb.symm, mul_zero]
      · simp) i
  simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] using this

def reducedEchelonMatrix (J : Submodule F (n → F)) : n → n → F := (exists_isReducedEchelonForm J).choose

theorem reducedEchelonMatrix_eq {J : Submodule F (n → F)} {K : Set n} {P : n → n → F} (h : isReducedEchelonForm J K P) :
    reducedEchelonMatrix J = P := isReducedEchelonForm_unique (exists_isReducedEchelonForm J).choose_spec.choose_spec h

theorem eq_span_mul_reducedEchelonMatrix (J : Submodule F (n → F)) {ι : Type} (e : ι → n) (he : Function.Surjective e)
    (c : F) (hc : c ≠ 0) : J = Submodule.span F (Set.range fun b i => c * reducedEchelonMatrix J (e b) i) := by
  obtain ⟨P, K, h⟩ := exists_isReducedEchelonForm J
  rw [reducedEchelonMatrix_eq h]
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · have : w = ∑ j, (w j * c⁻¹) • fun i => c * P j i := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← h.2.1 w hw i]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [this]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨b, rfl⟩ := he j
    exact ⟨b, rfl⟩
  · rintro _ ⟨b, rfl⟩
    exact J.smul_mem c (h.1 (e b))

theorem reducedEchelonMatrix_specialises {A : Type} [CommRing A] [IsDomain A] {m : ℕ} (v : Fin m → n → A) :
    ∃ (g : A) (Q : n → n → A), g ≠ 0 ∧ ∀ φ : A →+* F, φ g ≠ 0 → ∀ j i,
      reducedEchelonMatrix (Submodule.span F (Set.range fun b l => φ (v b l))) j i * φ g = φ (Q j i) := by
  let L := FractionRing A
  have inj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  obtain ⟨P, K, p1, p2, p3, p4, p5, p6⟩ :=
    exists_isReducedEchelonForm (Submodule.span L (Set.range fun b l => algebraMap A L (v b l)))
  choose M hM using fun j => (Submodule.mem_span_range_iff_exists_fun L).1 (p1 j)
  obtain ⟨⟨g, hg⟩, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (fun x : n × Fin m => M x.1 x.2)
  choose N hN using hN
  let Q : n → n → A := fun j i => ∑ b, N (j, b) * v b i
  have hQ : ∀ j i, algebraMap A L (Q j i) = algebraMap A L g * P j i := by
    intro j i
    rw [← hM j]
    simp only [Q, map_sum, map_mul, hN, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Algebra.smul_def g, mul_assoc]
  have z : ∀ j i, P j i = 0 → Q j i = 0 := fun j i h => inj (by rw [hQ, h, mul_zero, map_zero])
  refine ⟨g, Q, nonZeroDivisors.ne_zero hg, fun φ hφ j i => ?_⟩
  rw [reducedEchelonMatrix_eq (K := K) (P := fun j i => φ (Q j i) * (φ g)⁻¹)]
  · exact inv_mul_cancel_right₀ hφ _
  refine ⟨fun j => ?_, fun w hw i => ?_, fun j i h => ?_, fun j h i => ?_, fun j h => ?_,
    fun j i h h' => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun F).2 ⟨fun b => φ (N (j, b)) * (φ g)⁻¹, ?_⟩
    funext i
    simp only [Q, map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  · have e : ∀ b, ∑ j, φ (v b j) * (φ (Q j i) * (φ g)⁻¹) = φ (v b i) := by
      intro b
      have : ∑ j, v b j * Q j i = v b i * g := inj (by
        have := p2 _ (Submodule.subset_span ⟨b, rfl⟩) i
        simp only at this
        simp only [map_sum, map_mul, hQ]
        rw [← this, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring)
      have := congrArg φ this
      simp only [map_sum, map_mul] at this
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [this, mul_inv_cancel_right₀ hφ]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hw
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← e b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [z j i (p3 j i h), map_zero, zero_mul]
  · simp only [z j i (p4 j h i), map_zero, zero_mul]
  · have : Q j j = g := inj (by rw [hQ, p5 j h, mul_one])
    simp only [this, mul_inv_cancel₀ hφ]
  · simp only [z j i (p6 j i h h'), map_zero, zero_mul]
end
end ProPGrothendieck.SurfaceActionLimitTower.M
