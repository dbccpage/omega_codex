import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem IsForm.map_zero' {K : PField p} [FiniteDimensional ℚ_[p] K] {b : ℂ_[p] → ℂ_[p]} (hb : IsForm K b) :
    b 0 = 0 := by
  have h := hb.2.1 0 0
  rw [add_zero] at h
  linear_combination -h

theorem IsForm.sum_mul {K : PField p} [FiniteDimensional ℚ_[p] K] {b : ℂ_[p] → ℂ_[p]} (hb : IsForm K b)
    {X : Type} (s : Finset X) (c g : X → ℂ_[p]) (hg : ∀ k ∈ s, g k ∈ CritCl.NormalClosureCoefficientField K) :
    ∑ k ∈ s, b (c k) * g k = b (∑ k ∈ s, c k * g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hb.map_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hb.2.1, ← ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)),
      mul_comm (c a) (g a), hb.2.2.1 (g a) (hg a (Finset.mem_insert_self a s)) (c a), mul_comm (g a) (b (c a))]

theorem IsForm.under {K : PField p} [FiniteDimensional ℚ_[p] K] {b : ℂ_[p] → ℂ_[p]} (hb : IsForm K b)
    {X : Type} {𝔅 : Set (X → ℂ_[p])} (hL : ∀ g ∈ 𝔅, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K) {c : ℝ} {Φ : X → ℂ_[p]}
    (hΦ : Under 𝔅 c Φ) (D : X →₀ ℂ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (hD : ∀ g ∈ 𝔅, ‖D.sum fun k z => z * g k‖ ≤ r) :
    ‖D.sum fun k z => b z * Φ k‖ ≤ c * r := by
  classical
  have key : ∀ f : X → ℂ_[p], Finsupp.linearCombination ℂ_[p] f (D.mapRange b hb.map_zero') =
      D.sum fun k z => b z * f k := by
    intro f
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun k => by simp)]
    simp only [smul_eq_mul]
  have h := hΦ (D.mapRange b hb.map_zero') r hr (fun g hg => by
    rw [key]
    unfold Finsupp.sum
    rw [hb.sum_mul D.support (fun k => D k) g (fun k _ => hL g hg k)]
    exact (hb.2.2.2 _).trans (hD g hg))
  rwa [key] at h

theorem near_sub {K : PField p} {e : ℕ} {φ : ℂ_[p] → ℂ_[p]} {Q : (NormalClosureIntegers K)[X]} (hQ : Near K e φ Q) {w : ℂ_[p]}
    (hw : ‖w‖ ≤ 1) : ‖Polynomial.aeval w Q - φ w‖ ≤ (p : ℝ)⁻¹ ^ e := by
  rw [norm_sub_rev]
  exact hQ w hw


def nearPolynomial {N : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [Fact (7 ≤ p)] [HasQuad K] (P : Par N)
    (x : GL (Fin N) K) (e : ℕ) : (NormalClosureIntegers K)[X] :=
  Classical.choose (Overconvergence.near_hi P x e)

theorem near_nearPolynomial {N : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [Fact (7 ≤ p)] [HasQuad K] (P : Par N)
    (x : GL (Fin N) K) (e : ℕ) : Near K e (fun w => P.hi w x) (nearPolynomial P x e) :=
  Classical.choose_spec (Overconvergence.near_hi P x e)

theorem pow_dvd_hiIn_sub_nearPolynomial {N : ℕ} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] [Fact (7 ≤ p)] [HasQuad K]
    {R : Type} [CommRing R] [Algebra (NormalClosureIntegers K)[X] R] [PComplete p R] (P : Par N) (x : GL (Fin N) K) (e : ℕ) :
    (p : R) ^ e ∣ P.hiIn R x - algebraMap (NormalClosureIntegers K)[X] R (nearPolynomial P x e) :=
  pow_dvd_evalAtWeight_sub (fun e' => Overconvergence.near_hi P x e') (near_nearPolynomial P x e)

theorem exists_prec (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ, B * (p : ℝ)⁻¹ ^ e ≤ ε := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 (by positivity)
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul B
  rw [mul_zero] at ht
  obtain ⟨e, he⟩ := (ht.eventually (Iic_mem_nhds hε)).exists
  exact ⟨e, he⟩

theorem sum_image_fiber {X Y M : Type} [DecidableEq Y] [AddCommMonoid M] (s : Finset X) (f : X → Y) (a : X → ℂ_[p])
    (G : Y → ℂ_[p] →+ M) :
    ∑ t ∈ s.image f, G t (∑ k ∈ s with f k = t, a k) = ∑ k ∈ s, G (f k) (a k) := by
  simp_rw [map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun k hk => Finset.mem_image_of_mem f hk)]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.1 hk).2]

def IsForm.toAddHom {K : PField p} [FiniteDimensional ℚ_[p] K] {b : ℂ_[p] → ℂ_[p]} (hb : IsForm K b) : ℂ_[p] →+ ℂ_[p] where
  toFun := b
  map_zero' := hb.map_zero'
  map_add' := hb.2.1

def diracIdx {X : Type} [DecidableEq X] (d₁ d₂ : X × X →₀ ℂ_[p]) (e₁ e₂ : X →₀ ℂ_[p]) : Finset (X × X × X) :=
  (d₁.support ×ˢ e₁.support).image (fun q => (q.1.1, q.1.2, q.2)) ∪
    (d₂.support ×ˢ e₂.support).image (fun q => (q.2, q.1.2, q.1.1))

def diracCoef {X : Type} (d₁ d₂ : X × X →₀ ℂ_[p]) (e₁ e₂ : X →₀ ℂ_[p]) (k : X × X × X) : ℂ_[p] :=
  d₁ (k.1, k.2.1) * e₁ k.2.2 - d₂ (k.2.2, k.2.1) * e₂ k.1

theorem sum_diracIdx {X M : Type} [DecidableEq X] [AddCommGroup M] (d₁ d₂ : X × X →₀ ℂ_[p]) (e₁ e₂ : X →₀ ℂ_[p])
    (G : X × X × X → ℂ_[p] →+ M) :
    ∑ k ∈ diracIdx d₁ d₂ e₁ e₂, G k (diracCoef d₁ d₂ e₁ e₂ k) =
      ∑ q ∈ d₁.support ×ˢ e₁.support, G (q.1.1, q.1.2, q.2) (d₁ q.1 * e₁ q.2) -
        ∑ q ∈ d₂.support ×ˢ e₂.support, G (q.2, q.1.2, q.1.1) (d₂ q.1 * e₂ q.2) := by
  unfold diracCoef diracIdx
  simp_rw [map_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left, Finset.sum_image]
    · intro a _ c _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2
    · intro k _ hk
      by_cases h1 : d₁ (k.1, k.2.1) = 0
      · simp [h1]
      · have h2 : e₁ k.2.2 = 0 := by
          by_contra h2
          exact hk (Finset.mem_image.2 ⟨((k.1, k.2.1), k.2.2),
            Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 h1, Finsupp.mem_support_iff.2 h2⟩, rfl⟩)
        simp [h2]
  · rw [← Finset.sum_subset Finset.subset_union_right, Finset.sum_image]
    · intro a _ c _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.2.2 h.2.1) h.1
    · intro k _ hk
      by_cases h1 : d₂ (k.2.2, k.2.1) = 0
      · simp [h1]
      · have h2 : e₂ k.1 = 0 := by
          by_contra h2
          exact hk (Finset.mem_image.2 ⟨((k.2.2, k.2.1), k.1),
            Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 h1, Finsupp.mem_support_iff.2 h2⟩, rfl⟩)
        simp [h2]

theorem sum_prod_smul {X Y A : Type} [CommRing A] [Algebra ℂ_[p] A] (s : Finset X) (t : Finset Y) (a : X → ℂ_[p])
    (b : Y → ℂ_[p]) (u : X → A) (v : Y → A) :
    ∑ q ∈ s ×ˢ t, (a q.1 * b q.2) • (u q.1 * v q.2) = (∑ x ∈ s, a x • u x) * ∑ y ∈ t, b y • v y := by
  rw [Finset.sum_mul_sum, Finset.sum_product]
  simp_rw [smul_mul_smul_comm]

theorem cauchy_mul {ι₁ ι₂ : Type} (a : ℕ → ι₁ → ℂ_[p]) (b : ℕ → ι₂ → ℂ_[p]) (s₁ : Set ι₁) (s₂ : Set ι₂)
    (ha : ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ i ∈ s₁, ‖a n i - a m i‖ ≤ ε) (hA : ∃ C : ℝ, ∀ n, ∀ i ∈ s₁, ‖a n i‖ ≤ C)
    (hb : ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ j ∈ s₂, ‖b n j - b m j‖ ≤ ε) (hB : ∃ C : ℝ, ∀ n, ∀ j ∈ s₂, ‖b n j‖ ≤ C) :
    ∀ ε > (0 : ℝ), ∃ n₀, ∀ n ≥ n₀, ∀ m ≥ n₀, ∀ i ∈ s₁, ∀ j ∈ s₂, ‖a n i * b n j - a m i * b m j‖ ≤ ε := by
  intro ε hε
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hK : 0 < |A| + |B| + 1 := by positivity
  obtain ⟨n₁, h₁⟩ := ha (ε / (|A| + |B| + 1)) (div_pos hε hK)
  obtain ⟨n₂, h₂⟩ := hb (ε / (|A| + |B| + 1)) (div_pos hε hK)
  refine ⟨max n₁ n₂, fun n hn m hm i hi j hj => ?_⟩
  have e1 := h₁ n (le_of_max_le_left hn) m (le_of_max_le_left hm) i hi
  have e2 := h₂ n (le_of_max_le_right hn) m (le_of_max_le_right hm) j hj
  have hr : a n i * b n j - a m i * b m j = (a n i - a m i) * b n j + a m i * (b n j - b m j) := by ring
  rw [hr]
  set δ := ε / (|A| + |B| + 1)
  have hδ : 0 ≤ δ := (div_pos hε hK).le
  calc ‖(a n i - a m i) * b n j + a m i * (b n j - b m j)‖
      ≤ ‖a n i - a m i‖ * ‖b n j‖ + ‖a m i‖ * ‖b n j - b m j‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ δ * |B| + |A| * δ := add_le_add (mul_le_mul e1 ((hB n j hj).trans (le_abs_self B)) (norm_nonneg _) hδ)
        (mul_le_mul ((hA m i hi).trans (le_abs_self A)) e2 (norm_nonneg _) (abs_nonneg A))
    _ ≤ δ * (|A| + |B| + 1) := by nlinarith [abs_nonneg A, abs_nonneg B]
    _ = ε := div_mul_cancel₀ ε hK.ne'

def prodF {X : Type} (d : X × X →₀ ℂ_[p]) (e : X →₀ ℂ_[p]) : (X × X) × X →₀ ℂ_[p] :=
  Finsupp.onFinset (d.support ×ˢ e.support) (fun q => d q.1 * e q.2) fun q hq =>
    Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hq),
      Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hq)⟩

theorem prodF_sum {X M : Type} [AddCommMonoid M] (d : X × X →₀ ℂ_[p]) (e : X →₀ ℂ_[p]) (g : (X × X) × X → ℂ_[p] → M)
    (hg : ∀ q, g q 0 = 0) : (prodF d e).sum g = ∑ q ∈ d.support ×ˢ e.support, g q (d q.1 * e q.2) :=
  Finsupp.onFinset_sum _ hg

theorem form_cauchy {X : Type} {K : PField p} [FiniteDimensional ℚ_[p] K] {b : ℂ_[p] → ℂ_[p]} (hb : IsForm K b)
    {𝔅₁ : Set (X × X → ℂ_[p])} {𝔅₂ : Set (X → ℂ_[p])} (hL₁ : ∀ g ∈ 𝔅₁, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K)
    (hL₂ : ∀ g ∈ 𝔅₂, ∀ k, g k ∈ CritCl.NormalClosureCoefficientField K) {c : ℝ} {Φ : (X × X) × X → ℂ_[p]}
    (hΦ : Under {g | ∃ g₁ ∈ 𝔅₁, ∃ g₂ ∈ 𝔅₂, g = fun k : (X × X) × X => g₁ k.1 * g₂ k.2} c Φ)
    (d d' : X × X →₀ ℂ_[p]) (e e' : X →₀ ℂ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (hnm : ∀ g₁ ∈ 𝔅₁, ∀ g₂ ∈ 𝔅₂, ‖((d.sum fun k z => z * g₁ k) * e.sum fun x z => z * g₂ x) -
      (d'.sum fun k z => z * g₁ k) * e'.sum fun x z => z * g₂ x‖ ≤ r) :
    ‖(∑ q ∈ d.support ×ˢ e.support, b (d q.1 * e q.2) * Φ q) -
      ∑ q ∈ d'.support ×ˢ e'.support, b (d' q.1 * e' q.2) * Φ q‖ ≤ c * r := by
  have hsub : ∀ q (z₁ z₂ : ℂ_[p]), b (z₁ - z₂) * Φ q = b z₁ * Φ q - b z₂ * Φ q := fun _ z₁ z₂ => by
    rw [show b (z₁ - z₂) = b z₁ - b z₂ from map_sub hb.toAddHom z₁ z₂, sub_mul]
  have key := hb.under (X := (X × X) × X) (fun g hg => by
      obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := hg
      exact fun k => (CritCl.NormalClosureCoefficientField K).mul_mem (hL₁ g₁ h₁ k.1) (hL₂ g₂ h₂ k.2)) hΦ (prodF d e - prodF d' e') hr
    (fun g hg => by
      obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := hg
      beta_reduce
      rw [Finsupp.sum_sub_index (fun _ z₁ z₂ => sub_mul z₁ z₂ _),
        prodF_sum d e (fun k z => z * (g₁ k.1 * g₂ k.2)) (fun _ => zero_mul _),
        prodF_sum d' e' (fun k z => z * (g₁ k.1 * g₂ k.2)) (fun _ => zero_mul _)]
      have e1 := sum_prod_smul (A := ℂ_[p]) d.support e.support (fun k => d k) (fun x => e x) g₁ g₂
      have e2 := sum_prod_smul (A := ℂ_[p]) d'.support e'.support (fun k => d' k) (fun x => e' x) g₁ g₂
      simp only [smul_eq_mul] at e1 e2
      rw [e1, e2]
      exact hnm g₁ h₁ g₂ h₂)
  rw [Finsupp.sum_sub_index hsub, prodF_sum d e (fun q z => b z * Φ q) (fun _ => by simp [hb.map_zero']),
    prodF_sum d' e' (fun q z => b z * Φ q) (fun _ => by simp [hb.map_zero'])] at key
  exact key

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
