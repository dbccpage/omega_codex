import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ReductionEchelonBasis

variable {Ω : Type} [Field Ω]

theorem indep_sub {n m : ℕ} (t : Fin n → Fin m → Ω) (x : Fin m → Ω) (c : Fin n → Ω)
    (ht : LinearIndependent Ω t) (hx : x ∉ Submodule.span Ω (Set.range t)) :
    LinearIndependent Ω (fun k => t k - c k • x) := by
  rw [Fintype.linearIndependent_iff] at ht ⊢
  intro g hg
  have h1 : ∑ k, g k • t k = (∑ k, g k * c k) • x := by
    have : ∑ k, g k • (t k - c k • x) = ∑ k, g k • t k - (∑ k, g k * c k) • x := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
    rw [this] at hg
    exact sub_eq_zero.1 hg
  by_cases hs : ∑ k, g k * c k = 0
  · rw [hs, zero_smul] at h1
    exact ht g h1
  · exfalso; apply hx
    have : x = (∑ k, g k * c k)⁻¹ • ∑ k, g k • t k := by
      rw [h1, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem exists_max {n m : ℕ} (w : ValuationSubring Ω) (A : Fin n → Fin m → Ω) (i0 : Fin n) (a0 : Fin m)
    (h0 : A i0 a0 ≠ 0) :
    ∃ i α, A i α ≠ 0 ∧ ∀ j β, A j β / A i α ∈ w := by
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin m))
    (fun q => w.valuation (A q.1 q.2)) ⟨(i0, a0), Finset.mem_univ _⟩
  have hq0 : A q.1 q.2 ≠ 0 := by
    intro hz
    have := hq (i0, a0) (Finset.mem_univ _)
    simp only [hz, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact h0 this
  refine ⟨q.1, q.2, hq0, fun j β => ?_⟩
  rw [← w.valuation_le_one_iff, map_div₀]
  have hv : w.valuation (A q.1 q.2) ≠ 0 := (Valuation.ne_zero_iff _).2 hq0
  rw [div_le_one₀ (zero_lt_iff.2 hv)]
  exact hq (j, β) (Finset.mem_univ _)

end PadicSections.G.ReductionEchelonBasis

namespace PadicSections.G.ReductionEchelonBasis

variable {Ω : Type} [Field Ω]

def red (w : ValuationSubring Ω) (ρ : w →+* Ω) (x : Ω) : Ω :=
  if h : x ∈ w then ρ ⟨x, h⟩ else 0

theorem red_of (w : ValuationSubring Ω) (ρ : w →+* Ω) {x : Ω} (h : x ∈ w) :
    red w ρ x = ρ ⟨x, h⟩ := by
  unfold red; rw [dif_pos h]

theorem exists_integral_echelon_form_linearIndependent (w : ValuationSubring Ω) (ρ : w →+* Ω) (E : Subfield Ω) :
    ∀ (n m : ℕ) (A : Fin n → Fin m → Ω), (∀ i α, A i α ∈ E) → LinearIndependent Ω A →
    ∃ B : Fin n → Fin m → Ω, (∀ i, ∃ c : Fin n → Ω, (∀ j, c j ∈ E) ∧ B i = ∑ j, c j • A j) ∧
      (∀ i α, B i α ∈ w) ∧ LinearIndependent Ω (fun i α => red w ρ (B i α)) := by
  intro n
  induction n with
  | zero =>
    intro m A _ _
    exact ⟨A, fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type⟩
  | succ n ih =>
    intro m A hE hA
    have hA0 : A 0 ≠ 0 := hA.ne_zero 0
    obtain ⟨a0, ha0⟩ := Function.ne_iff.1 hA0
    obtain ⟨i, α, hne, hmax⟩ := exists_max w A 0 a0 ha0
    set σ := Equiv.swap (0 : Fin (n + 1)) i with hσ
    set A₁ : Fin (n + 1) → Fin m → Ω := fun j => A (σ j) with hA₁
    have h10 : A₁ 0 = A i := by simp [hA₁, hσ]
    have hA₁i : LinearIndependent Ω A₁ := hA.comp σ σ.injective
    have hE₁ : ∀ j β, A₁ j β ∈ E := fun j β => hE _ _
    set a := A₁ 0 α with ha
    have ha0' : a ≠ 0 := by rw [ha, h10]; exact hne
    have hmax₁ : ∀ j β, A₁ j β / a ∈ w := by
      intro j β; rw [ha, h10]; exact hmax _ _
    set d : Fin n → Ω := fun k => A₁ k.succ α / a with hd
    set A' : Fin n → Fin m → Ω := fun k => A₁ k.succ - d k • A₁ 0 with hA'
    have hsucc := (linearIndependent_finSucc).1 hA₁i
    have hA'i : LinearIndependent Ω A' := indep_sub (Fin.tail A₁) (A₁ 0) d hsucc.1 hsucc.2
    have haE : a ∈ E := hE₁ 0 α
    have hdE : ∀ k, d k ∈ E := fun k => div_mem (hE₁ _ _) haE
    have hA'E : ∀ k β, A' k β ∈ E := by
      intro k β
      simp only [hA', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact sub_mem (hE₁ _ _) (mul_mem (hdE k) (hE₁ _ _))
    have hA'α : ∀ k, A' k α = 0 := by
      intro k
      simp only [hA', hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← ha]
      field_simp
      ring
    obtain ⟨B', hB'c, hB'w, hB'i⟩ := ih m A' hA'E hA'i
    have hB'α : ∀ k, B' k α = 0 := by
      intro k
      obtain ⟨c, -, hc⟩ := hB'c k
      rw [hc, Finset.sum_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [Pi.smul_apply, hA'α l, smul_zero]
    set r : Fin m → Ω := a⁻¹ • A₁ 0 with hr
    set B : Fin (n + 1) → Fin m → Ω := Fin.cons r B' with hB
    have hcB : ∀ j, ∃ c : Fin (n + 1) → Ω, (∀ l, c l ∈ E) ∧ B j = ∑ l, c l • A₁ l := by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · refine ⟨Pi.single 0 a⁻¹, fun l => ?_, ?_⟩
        · by_cases hl : l = 0
          · subst hl; rw [Pi.single_eq_same]; exact inv_mem haE
          · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
        · rw [hB, Fin.cons_zero, hr]
          rw [Finset.sum_eq_single (0 : Fin (n + 1))]
          · rw [Pi.single_eq_same]
          · intro l _ hl; rw [Pi.single_eq_of_ne hl, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
      · obtain ⟨c, hcE, hc⟩ := hB'c k
        refine ⟨Fin.cons (-∑ l, c l * d l) c, fun l => ?_, ?_⟩
        · refine Fin.cases ?_ (fun l => ?_) l
          · rw [Fin.cons_zero]
            exact neg_mem (sum_mem fun l _ => mul_mem (hcE l) (hdE l))
          · rw [Fin.cons_succ]; exact hcE l
        · rw [hB, Fin.cons_succ, hc, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, hA', smul_sub, Finset.sum_sub_distrib, smul_smul]
          rw [neg_smul, Finset.sum_smul]
          abel
    refine ⟨B, fun j => ?_, fun j β => ?_, ?_⟩
    · obtain ⟨c, hcE, hc⟩ := hcB j
      refine ⟨fun l => c (σ l), fun l => hcE _, ?_⟩
      rw [hc]
      have := Equiv.sum_comp σ (fun l => c l • A₁ l)
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hA₁, hσ, Equiv.swap_apply_self]
    · refine Fin.cases ?_ (fun k => ?_) j
      · rw [hB, Fin.cons_zero, hr, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
        exact hmax₁ 0 β
      · rw [hB, Fin.cons_succ]; exact hB'w k β
    · rw [linearIndependent_finSucc]
      refine ⟨?_, ?_⟩
      · exact hB'i
      · intro hmem
        have hker : Submodule.span Ω (Set.range (Fin.tail fun i α => red w ρ (B i α))) ≤
            LinearMap.ker (LinearMap.proj α : (Fin m → Ω) →ₗ[Ω] Ω) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_proj, Function.eval,
            Fin.tail, hB, Fin.cons_succ, hB'α k]
          rw [red_of w ρ (zero_mem _)]
          exact map_zero ρ
        have h1 := hker hmem
        simp only [LinearMap.mem_ker, LinearMap.coe_proj, Function.eval, hB, Fin.cons_zero] at h1
        have hr1 : r α = 1 := by
          rw [hr, Pi.smul_apply, smul_eq_mul, ← ha, inv_mul_cancel₀ ha0']
        rw [hr1, red_of w ρ (one_mem _)] at h1
        have h2 : ρ ⟨1, one_mem _⟩ = 1 := map_one ρ
        rw [h2] at h1
        exact one_ne_zero h1

end PadicSections.G.ReductionEchelonBasis
