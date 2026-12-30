import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.FixedElements
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace UniformiserPowerComponents
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P4_T LtL_P4_R TeichmullerExpansionApprox ScalarTeichmullerLimits PadicTeichmullerRoots FrobeniusFixedElements
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

theorem al_mk_add (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a b : ℂ_[l]) (ha : a ∈ k.1) (hb : b ∈ k.1) (h : a + b ∈ k.1) :
    D.al ⟨a + b, h⟩ = D.al ⟨a, ha⟩ + D.al ⟨b, hb⟩ := by rw [← map_add]; rfl
theorem periodRing_scalarMap_sub (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a b : ℂ_[l]) (ha : a ∈ k.1) (hb : b ∈ k.1) (h : a - b ∈ k.1) :
    D.al ⟨a - b, h⟩ = D.al ⟨a, ha⟩ - D.al ⟨b, hb⟩ := by rw [← map_sub]; rfl
theorem al_mk_mul (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (a b : ℂ_[l]) (ha : a ∈ k.1) (hb : b ∈ k.1) (h : a * b ∈ k.1) :
    D.al ⟨a * b, h⟩ = D.al ⟨a, ha⟩ * D.al ⟨b, hb⟩ := by rw [← map_mul]; rfl

theorem exists_uniformiser_pow_expansion {D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R} {te : O →* D.A} {θ : R →+* ℂ_[l]}
    {φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure} {e g : ℕ} (E : Env D te θ φ₃ e g)
    (c : ℂ_[l]) (hc : c ∈ k.1) : ∃ cm : ℕ → ℂ_[l], ∃ hcm : ∀ m, cm m ∈ k.1,
      (∀ m, D.al ⟨cm m, hcm m⟩ ∈ (S0 D te).topologicalClosure) ∧ c = ∑ m ∈ Finset.range e, cm m * (ϖ : ℂ_[l]) ^ m := by
  obtain ⟨M, hM⟩ := scale c
  have hc1 : (l : ℂ_[l]) ^ M * c ∈ k.1 := mul_mem (pow_mem (natCast_mem _ l) M) hc
  obtain ⟨d, hd, cm, hcm, hceq⟩ := comp k ϖ D.uf.1 g E.hg E.hT e E.he E.isClosedSubfield _ hc1 hM
  have hmem : ∀ m, D.al ⟨cm m, (hcm m).1⟩ ∈ (S0 D te).topologicalClosure := fun m =>
    (alS D te θ E.hB φ₃ E.hφc E.phi_te_eq_pow E.isClosedSubfield g E.hg (fun n => d n m) (fun n => hd n m) (cm m) (hcm m).1 (hcm m).2).1
  have hk : ∀ m, (l : ℂ_[l])⁻¹ ^ M * cm m ∈ k.1 := fun m => mul_mem (pow_mem (inv_mem (natCast_mem _ l)) M) (hcm m).1
  refine ⟨fun m => (l : ℂ_[l])⁻¹ ^ M * cm m, hk, fun m => ?_, ?_⟩
  · have : (⟨_, hk m⟩ : k.1) = (l : k.1)⁻¹ ^ M * ⟨cm m, (hcm m).1⟩ := Subtype.ext (by push_cast; rfl)
    rw [this, map_mul, map_pow]
    exact Subring.mul_mem _ (Subring.pow_mem _ (Subring.le_topologicalClosure _ (al_prime_inv_mem_generatingSubring D te)) M) (hmem m)
  · have hl0 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
    have e1 : c = (l : ℂ_[l])⁻¹ ^ M * ((l : ℂ_[l]) ^ M * c) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl0, one_pow, one_mul]
    rw [e1, hceq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

theorem exists_eq_padic_add_padic_mul_of_fixed {D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R} {te : O →* D.A} {θ : R →+* ℂ_[l]}
    {φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure} {e g : ℕ} (E : Env D te θ φ₃ e g) :
    ∃ d₀ : ℂ_[l], d₀ ∈ k.1 ∧ ∀ (c : ℂ_[l]) (hc : c ∈ k.1) (hR : D.al ⟨c, hc⟩ ∈ (S0 D te).topologicalClosure),
      ((φ₃ (φ₃ ⟨_, hR⟩) : (S0 D te).topologicalClosure) : R) = D.al ⟨c, hc⟩ →
      ∃ a b : ℚ_[l], c = algebraMap ℚ_[l] ℂ_[l] a + algebraMap ℚ_[l] ℂ_[l] b * d₀ := by
  set P : ℂ_[l] → Prop := fun d => ∃ hd : d ∈ k.1, ∃ hR : D.al ⟨d, hd⟩ ∈ (S0 D te).topologicalClosure,
    d ≠ 0 ∧ (φ₃ ⟨_, hR⟩ : R) = -D.al ⟨d, hd⟩ with hP
  have key : ∀ (c : ℂ_[l]) (hc : c ∈ k.1) (hR : D.al ⟨c, hc⟩ ∈ (S0 D te).topologicalClosure),
      ((φ₃ (φ₃ ⟨_, hR⟩) : (S0 D te).topologicalClosure) : R) = D.al ⟨c, hc⟩ →
      ∃ a₁ : ℚ_[l], ∃ c₂ : ℂ_[l], 2 * c = algebraMap ℚ_[l] ℂ_[l] a₁ + c₂ ∧ (c₂ = 0 ∨ P c₂) := by
    intro c hc hR hfix
    obtain ⟨c', hc', hφ⟩ := sig E c hc hR
    have hR' : D.al ⟨c', hc'⟩ ∈ (S0 D te).topologicalClosure := hφ ▸ (φ₃ ⟨_, hR⟩).2
    have hφ' : (φ₃ ⟨_, hR'⟩ : R) = D.al ⟨c, hc⟩ := by
      have : (⟨_, hR'⟩ : (S0 D te).topologicalClosure) = φ₃ ⟨_, hR⟩ := Subtype.ext hφ.symm
      rw [this, hfix]
    have h1 : c + c' ∈ k.1 := add_mem hc hc'
    have hR1 : D.al ⟨_, h1⟩ ∈ (S0 D te).topologicalClosure := by
      rw [al_mk_add D c c' hc hc' h1]; exact Subring.add_mem _ hR hR'
    have hfix1 : (φ₃ ⟨_, hR1⟩ : R) = D.al ⟨_, h1⟩ := by
      have : (⟨_, hR1⟩ : (S0 D te).topologicalClosure) = ⟨_, hR⟩ + ⟨_, hR'⟩ :=
        Subtype.ext (by show D.al ⟨_, h1⟩ = _; rw [al_mk_add D c c' hc hc' h1]; rfl)
      rw [this, map_add, Subring.coe_add, hφ, hφ', al_mk_add D c c' hc hc' h1, add_comm]
    obtain ⟨a₁, ha₁⟩ := fix1 E _ h1 hR1 hfix1
    have h2 : c - c' ∈ k.1 := sub_mem hc hc'
    refine ⟨a₁, c - c', by rw [← ha₁]; ring, ?_⟩
    by_cases h0 : c - c' = 0
    · exact Or.inl h0
    · right
      have hR2 : D.al ⟨_, h2⟩ ∈ (S0 D te).topologicalClosure := by
        rw [periodRing_scalarMap_sub D c c' hc hc' h2]; exact Subring.sub_mem _ hR hR'
      refine ⟨h2, hR2, h0, ?_⟩
      have : (⟨_, hR2⟩ : (S0 D te).topologicalClosure) = ⟨_, hR⟩ - ⟨_, hR'⟩ :=
        Subtype.ext (by show D.al ⟨_, h2⟩ = _; rw [periodRing_scalarMap_sub D c c' hc hc' h2]; rfl)
      rw [this, map_sub, AddSubgroupClass.coe_sub, hφ, hφ', periodRing_scalarMap_sub D c c' hc hc' h2]
      ring
  by_cases hex : ∃ d, P d
  · obtain ⟨d₀, hd₀k, hd₀R, hd₀0, hd₀φ⟩ := hex
    refine ⟨d₀, hd₀k, fun c hc hR hfix => ?_⟩
    obtain ⟨a₁, c₂, heq, hc₂⟩ := key c hc hR hfix
    have h2inv : (2 : ℂ_[l]) ≠ 0 := two_ne_zero
    have hcval : c = (algebraMap ℚ_[l] ℂ_[l] a₁ + c₂) / 2 := by
      field_simp; linear_combination heq
    rcases hc₂ with h0 | ⟨hc₂k, hc₂R, hc₂0, hc₂φ⟩
    · refine ⟨a₁ / 2, 0, ?_⟩
      rw [hcval, h0, map_div₀, map_ofNat, map_zero, zero_mul, add_zero, add_zero]
    ·
      have hpq : ∀ (x y : ℂ_[l]) (hx : x ∈ k.1) (hy : y ∈ k.1) (hxR : D.al ⟨x, hx⟩ ∈ (S0 D te).topologicalClosure)
          (hyR : D.al ⟨y, hy⟩ ∈ (S0 D te).topologicalClosure),
          (φ₃ ⟨_, hxR⟩ : R) = -D.al ⟨x, hx⟩ → (φ₃ ⟨_, hyR⟩ : R) = -D.al ⟨y, hy⟩ →
          ∃ a : ℚ_[l], x * y = algebraMap ℚ_[l] ℂ_[l] a := by
        intro x y hx hy hxR hyR hxφ hyφ
        have hm : x * y ∈ k.1 := mul_mem hx hy
        have hmR : D.al ⟨_, hm⟩ ∈ (S0 D te).topologicalClosure := by
          rw [al_mk_mul D x y hx hy hm]; exact Subring.mul_mem _ hxR hyR
        refine fix1 E _ hm hmR ?_
        have : (⟨_, hmR⟩ : (S0 D te).topologicalClosure) = ⟨_, hxR⟩ * ⟨_, hyR⟩ :=
          Subtype.ext (by show D.al ⟨_, hm⟩ = _; rw [al_mk_mul D x y hx hy hm]; rfl)
        rw [this, map_mul, Subring.coe_mul, hxφ, hyφ, al_mk_mul D x y hx hy hm]
        ring
      obtain ⟨α, hα⟩ := hpq c₂ d₀ hc₂k hd₀k hc₂R hd₀R hc₂φ hd₀φ
      obtain ⟨β, hβ⟩ := hpq d₀ d₀ hd₀k hd₀k hd₀R hd₀R hd₀φ hd₀φ
      have hβ0 : algebraMap ℚ_[l] ℂ_[l] β ≠ 0 := by rw [← hβ]; exact mul_ne_zero hd₀0 hd₀0
      have hβ0' : β ≠ 0 := fun h => hβ0 (by rw [h, map_zero])
      refine ⟨a₁ / 2, α / (2 * β), ?_⟩
      have hc₂v : c₂ = algebraMap ℚ_[l] ℂ_[l] α / algebraMap ℚ_[l] ℂ_[l] β * d₀ := by
        rw [← hα, ← hβ]; field_simp
      rw [hcval, hc₂v, map_div₀, map_div₀, map_mul, map_ofNat]
      field_simp
  · refine ⟨0, zero_mem _, fun c hc hR hfix => ?_⟩
    obtain ⟨a₁, c₂, heq, hc₂⟩ := key c hc hR hfix
    rcases hc₂ with h0 | hp
    · refine ⟨a₁ / 2, 0, ?_⟩
      have h2inv : (2 : ℂ_[l]) ≠ 0 := two_ne_zero
      rw [h0, add_zero] at heq
      rw [map_div₀, map_ofNat, map_zero, zero_mul, add_zero]
      field_simp; linear_combination heq
    · exact absurd ⟨c₂, hp⟩ hex
end UniformiserPowerComponents
end PadicSections.G.LocalCurveModels
