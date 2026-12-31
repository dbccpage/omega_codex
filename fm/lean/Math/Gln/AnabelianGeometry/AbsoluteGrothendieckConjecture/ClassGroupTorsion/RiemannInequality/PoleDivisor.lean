import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Divisor

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem finite_support_pole_order₃ (h : F) : (Function.support fun V : Place k F => max 0 (-ord V h)).Finite :=
  (ord_finite h).subset fun V hV => by
    simp only [Function.mem_support] at hV ⊢
    intro h0; apply hV; simp [h0]

variable (k) in
def poleDivisor₇ (h : F) : Dv k F :=
  Finsupp.ofSupportFinite (fun V : Place k F => max 0 (-ord V h)) (finite_support_pole_order₃ h)

theorem poleDivisor_apply₅ (h : F) (V : Place k F) : poleDivisor₇ k h V = max 0 (-ord V h) := rfl

theorem poleDivisor_apply_nonneg₂ (h : F) (V : Place k F) : 0 ≤ poleDivisor₇ k h V := le_max_left _ _

theorem pr_pd_le (h : F) (V : Place k F) : -poleDivisor₇ k h V ≤ ord V h := by
  rw [poleDivisor_apply₅]; have := le_max_right 0 (-ord V h); linarith

theorem poleDivisor_nonneg₄ (h : F) : 0 ≤ poleDivisor₇ k h := Finsupp.le_def.2 fun V => poleDivisor_apply_nonneg₂ h V

theorem deg_poleDivisor_eq_finsum (h : F) : deg (poleDivisor₇ k h) = ∑ᶠ V : Place k F, max 0 (-ord V h) := by
  rw [deg_eq_finsum]; rfl

theorem aeval_mem_place₁₀ (V : Place k F) {g : F} (hg : g ∈ V.1) (p : Polynomial k) :
    Polynomial.aeval g p ∈ V.1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [Polynomial.aeval_monomial]; exact mul_mem (V.2.1 a) (pow_mem hg _)

theorem ord_aeval_eq_zero_of_coeff_zero_ne_zero₂ (V : Place k F) {g : F} (hg : 0 < ord V g) {q : Polynomial k}
    (hq : q.coeff 0 ≠ 0) : Polynomial.aeval g q ≠ 0 ∧ ord V (Polynomial.aeval g q) = 0 := by
  obtain ⟨r, hr⟩ : Polynomial.X ∣ q - Polynomial.C (q.coeff 0) := by
    rw [Polynomial.X_dvd_iff]; simp
  have he : Polynomial.aeval g q = algebraMap k F (q.coeff 0) + g * Polynomial.aeval g r := by
    have : q = Polynomial.C (q.coeff 0) + Polynomial.X * r := by rw [← hr]; ring
    conv_lhs => rw [this]
    simp
  have hc : algebraMap k F (q.coeff 0) ≠ 0 := (map_ne_zero _).2 hq
  have hg0 : g ≠ 0 := by rintro rfl; simp [ord_zero] at hg
  have h1 := ord_add_of_lt V hc (g := g * Polynomial.aeval g r) (by
    rw [ord_const]
    by_cases h0 : g * Polynomial.aeval g r = 0
    · exact Or.inl h0
    right
    have hr0 : Polynomial.aeval g r ≠ 0 := right_ne_zero_of_mul h0
    rw [ord_mul V hg0 hr0]
    have := (mem_iff_ord V _).1 (aeval_mem_place₁₀ V ((mem_iff_ord V g).2 hg.le) r)
    linarith)
  rw [he]; exact ⟨h1.1, h1.2.trans (ord_const V _)⟩

theorem exists_ord_aeval_eq_mul_ord (p : Polynomial k) (hp : p ≠ 0) : ∃ t : ℕ, ∀ (V : Place k F) (g : F), 0 < ord V g →
    Polynomial.aeval g p ≠ 0 ∧ ord V (Polynomial.aeval g p) = t * ord V g := by
  obtain ⟨q, hq, hdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨p.rootMultiplicity 0, fun V g hg => ?_⟩
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [Polynomial.X_dvd_iff] using h
  have hg0 : g ≠ 0 := by rintro rfl; simp [ord_zero] at hg
  obtain ⟨h1, h2⟩ := ord_aeval_eq_zero_of_coeff_zero_ne_zero₂ V hg hq0
  have he : Polynomial.aeval g p = g ^ p.rootMultiplicity 0 * Polynomial.aeval g q := by
    conv_lhs => rw [hq]
    simp
  rw [he]
  refine ⟨mul_ne_zero (pow_ne_zero _ hg0) h1, ?_⟩
  rw [ord_mul V (pow_ne_zero _ hg0) h1, ord_pow, h2, add_zero]

theorem exists_ord_eq_mul_ord_of_mem_adjoin_of_pos {g c : F} (hc : c ∈ k⟮g⟯) (hc0 : c ≠ 0) :
    ∃ a : ℤ, ∀ V : Place k F, 0 < ord V g → ord V c = a * ord V g := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k c).1 hc
  have hr : r ≠ 0 := by rintro rfl; simp at hrs; exact hc0 hrs
  have hs : s ≠ 0 := by rintro rfl; simp at hrs; exact hc0 hrs
  obtain ⟨t1, h1⟩ := exists_ord_aeval_eq_mul_ord (F := F) r hr
  obtain ⟨t2, h2⟩ := exists_ord_aeval_eq_mul_ord (F := F) s hs
  refine ⟨(t1 : ℤ) - t2, fun V hV => ?_⟩
  obtain ⟨hr1, hr2⟩ := h1 V g hV
  obtain ⟨hs1, hs2⟩ := h2 V g hV
  rw [hrs, ord_div V hr1 hs1, hr2, hs2]; ring

theorem exists_ord_eq_mul_ord_of_mem_adjoin_of_neg {f c : F} (hc : c ∈ k⟮f⟯) (hc0 : c ≠ 0) :
    ∃ a : ℤ, ∀ V : Place k F, ord V f < 0 → ord V c = a * ord V f := by
  have hle : k⟮f⟯ ≤ k⟮f⁻¹⟯ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k f⁻¹)
  obtain ⟨a, ha⟩ := exists_ord_eq_mul_ord_of_mem_adjoin_of_pos (hle hc) hc0
  refine ⟨-a, fun V hV => ?_⟩
  rw [ha V (by rw [ord_inv]; linarith), ord_inv]; ring

theorem sum_ne_zero_of_ord_strict_min {ι : Type} (V : Place k F) (s : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ s)
    (hfi : f i ≠ 0) (h : ∀ j ∈ s, j ≠ i → f j = 0 ∨ ord V (f i) + 1 ≤ ord V (f j)) :
    ∑ j ∈ s, f j ≠ 0 := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  have h2 := ord_sum_ge V (s.erase i) f (n := ord V (f i) + 1)
    fun j hj => h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  refine (ord_add_of_lt V hfi ?_).1
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · right; linarith

theorem ne_zero_of_transcendental₄ {f : F} (hf : Transcendental k f) : f ≠ 0 := by
  rintro rfl; exact hf isAlgebraic_zero

theorem linearIndependent_pow_of_transcendental₁₃ {f : F} (hf : Transcendental k f) (m : ℕ) :
    LinearIndependent k (fun a : Fin m => f ^ (a : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h0 : Polynomial.aeval f (∑ b : Fin m, Polynomial.monomial (b : ℕ) (c b)) = 0 := by
    simpa [Polynomial.aeval_monomial, Algebra.smul_def] using hc
  have hp := transcendental_iff.1 hf _ h0
  have := congrArg (fun p => Polynomial.coeff p (a : ℕ)) hp
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this


end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
