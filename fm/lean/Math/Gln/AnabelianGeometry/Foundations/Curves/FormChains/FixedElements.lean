import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedSpan

noncomputable section

open Classical

namespace PadicSections.G.FixedSpanRepresentation

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LiftFixedSpan

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_sum_smul_of_mem_adjoin_subfield (C : Cv k Ω) (E : Subfield C.F) {x : C.F}
    (hx : x ∈ Algebra.adjoin Ω (E : Set C.F)) :
    ∃ (n : ℕ) (μ : Fin n → Ω) (d : Fin n → C.F), (∀ i, d i ∈ E) ∧ x = ∑ i, μ i • d i := by
  have hx' : x ∈ Submodule.span Ω (Submonoid.closure (E : Set C.F) : Set C.F) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx
  obtain ⟨n, μ, g, hg⟩ := Submodule.mem_span_set'.1 hx'
  refine ⟨n, μ, fun i => (g i : C.F), fun i => ?_, hg.symm⟩
  exact (Submonoid.closure_le (S := E.toSubmonoid)).2 (fun z hz => hz) (g i).2

theorem mem_of_mem_adjoin_of_lift_fixed (C : Cv k Ω) (hC : C.IsCurveModel) [IsAlgClosed k] [IsAlgClosed Ω]
    (htr : Cardinal.aleph0 ≤ Algebra.trdeg k Ω) (E : Subfield C.F) (hE : E ≤ C.F₀)
    (hkE : ∀ c : k, algebraMap k C.F c ∈ E) {x : C.F}
    (hx : x ∈ Algebra.adjoin Ω (E : Set C.F)) (hfix : ∀ σ : Ω ≃ₐ[k] Ω, (C.lift σ).σ x = x) :
    x ∈ E := by
  obtain ⟨n, μ, d, hd, rfl⟩ := exists_sum_smul_of_mem_adjoin_subfield C E hx
  let Ek : Submodule k C.F :=
    { carrier := E
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      smul_mem' := fun c z hz => by
        rw [Algebra.smul_def]
        exact E.mul_mem (hkE c) hz }
  let W : Submodule k C.F := Submodule.span k (Set.range d)
  have hW : W ≤ Ek := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hd i)
  haveI : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range d)
  let b := Module.finBasis k W
  have hdW : ∀ i, d i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hdi : ∀ i, d i = ∑ l, (b.repr ⟨d i, hdW i⟩ l) • ((b l : W) : C.F) := by
    intro i
    have := b.sum_repr ⟨d i, hdW i⟩
    have h2 := congrArg (Subtype.val) this
    rw [Submodule.coe_sum] at h2
    simpa using h2.symm
  let ν : Fin (Module.finrank k W) → Ω :=
    fun l => ∑ i, μ i * algebraMap k Ω (b.repr ⟨d i, hdW i⟩ l)
  have hsum : ∑ i, μ i • d i = ∑ l, ν l • ((b l : W) : C.F) := by
    have : ∀ i, μ i • d i = ∑ l, (μ i * algebraMap k Ω (b.repr ⟨d i, hdW i⟩ l)) • ((b l : W) : C.F) := by
      intro i
      conv_lhs => rw [hdi i]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_smul, algebraMap_smul]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_smul]
  have hbE : ∀ l, ((b l : W) : C.F) ∈ E := fun l => hW (b l).2
  have hbF : ∀ l, ((b l : W) : C.F) ∈ C.F₀ := fun l => hE (hbE l)
  have hindk : LinearIndependent k (fun l => ((b l : W) : C.F)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hindΩ : LinearIndependent Ω (fun l => ((b l : W) : C.F)) :=
    hC.2.2.2.2.2.1 _ _ hbF hindk
  have hνfix : ∀ l, ∀ σ : Ω ≃ₐ[k] Ω, σ (ν l) = ν l := by
    intro l σ
    have h1 := hfix σ
    rw [hsum, act C hC σ ν _ hbF] at h1
    have h2 : ∑ l, (σ (ν l) - ν l) • ((b l : W) : C.F) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
    have := (Fintype.linearIndependent_iff.1 hindΩ) _ h2 l
    exact sub_eq_zero.1 this
  rw [hsum]
  refine E.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := PadicSections.G.TranscendentalAutomorphismFix.aut_fix htr (ν l) (hνfix l)
  rw [← hc, algebraMap_smul, Algebra.smul_def]
  exact E.mul_mem (hkE c) (hbE l)

theorem mem_of_mem_closure_of_lift_fixed (C : Cv k Ω) (hC : C.IsCurveModel) [IsAlgClosed k] [IsAlgClosed Ω]
    (htr : Cardinal.aleph0 ≤ Algebra.trdeg k Ω) (E : Subfield C.F) (hE : E ≤ C.F₀)
    (hkE : ∀ c : k, algebraMap k C.F c ∈ E) (f : C.F)
    (hfc : f ∈ Subfield.closure ((E : Set C.F) ∪ Set.range (algebraMap Ω C.F)))
    (hf : ∀ σ : Ω ≃ₐ[k] Ω, (C.lift σ).σ f = f) : f ∈ E := by
  set S := Algebra.adjoin Ω (E : Set C.F) with hS
  obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 hfc
  have hle : Subring.closure ((E : Set C.F) ∪ Set.range (algebraMap Ω C.F)) ≤ S.toSubring := by
    apply Subring.closure_le.2
    rintro z (hz | ⟨w, rfl⟩)
    · exact Algebra.subset_adjoin hz
    · exact Subalgebra.algebraMap_mem _ w
  have haS : a ∈ S := hle ha
  have hbS : b ∈ S := hle hb
  by_cases hb0 : b = 0
  · rw [← hab, hb0, div_zero]
    exact E.zero_mem
  have hfb : f * b ∈ S := by rw [← hab, div_mul_cancel₀ _ hb0]; exact haS
  have hactE : ∀ σ : Ω ≃ₐ[k] Ω, ∀ {n : ℕ} (μ : Fin n → Ω) (d : Fin n → C.F), (∀ i, d i ∈ E) →
      (C.lift σ).σ (∑ i, μ i • d i) = ∑ i, σ (μ i) • d i :=
    fun σ n μ d hd => act C hC σ μ d (fun i => hE (hd i))
  have hliftS : ∀ σ : Ω ≃ₐ[k] Ω, ∀ {x : C.F}, x ∈ S → (C.lift σ).σ x ∈ S := by
    intro σ x hx
    obtain ⟨n, μ, d, hd, rfl⟩ := exists_sum_smul_of_mem_adjoin_subfield C E hx
    rw [hactE σ μ d hd]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (hd i)) _
  let P : ℕ → Prop := fun n => ∃ b' : C.F, b' ≠ 0 ∧ f * b' ∈ S ∧
    ∃ (μ : Fin n → Ω) (d : Fin n → C.F), (∀ i, d i ∈ E) ∧ b' = ∑ i, μ i • d i
  have hex : ∃ n, P n := by
    obtain ⟨n, μ, d, hd, hbe⟩ := exists_sum_smul_of_mem_adjoin_subfield C E hbS
    exact ⟨n, b, hb0, hfb, μ, d, hd, hbe⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ P m := fun m hm => Nat.find_min hex hm
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hspec
    obtain ⟨b', hb'0, _, μ, d, _, hbe⟩ := hspec
    exact hb'0 (by rw [hbe]; simp)
  rw [hm] at hspec
  have hPm : ¬ P m := hmin m (by omega)
  obtain ⟨b', hb'0, hfb', μ, d, hd, hbe⟩ := hspec
  have hμ0 : μ 0 ≠ 0 := by
    intro h0
    apply hPm
    refine ⟨b', hb'0, hfb', fun i => μ i.succ, fun i => d i.succ, fun i => hd _, ?_⟩
    rw [hbe, Fin.sum_univ_succ, h0, zero_smul, zero_add]
  set μ' : Fin (m + 1) → Ω := fun i => (μ 0)⁻¹ * μ i with hμ'
  set b₁ : C.F := ∑ i, μ' i • d i with hb₁
  have hb₁e : b₁ = (μ 0)⁻¹ • b' := by
    rw [hbe, Finset.smul_sum, hb₁]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hμ', mul_smul]
  have hb₁0 : b₁ ≠ 0 := by
    rw [hb₁e]
    exact smul_ne_zero (inv_ne_zero hμ0) hb'0
  have hfb₁ : f * b₁ ∈ S := by
    rw [hb₁e, mul_smul_comm]
    exact Subalgebra.smul_mem _ hfb' _
  have hμ'0 : μ' 0 = 1 := by rw [hμ']; exact inv_mul_cancel₀ hμ0
  have hb₁fix : ∀ σ : Ω ≃ₐ[k] Ω, (C.lift σ).σ b₁ = b₁ := by
    intro σ
    by_contra hne
    apply hPm
    refine ⟨(C.lift σ).σ b₁ - b₁, sub_ne_zero.2 hne, ?_, fun i => σ (μ' i.succ) - μ' i.succ,
      fun i => d i.succ, fun i => hd _, ?_⟩
    · have h1 : (C.lift σ).σ (f * b₁) = f * (C.lift σ).σ b₁ := by rw [map_mul, hf σ]
      rw [mul_sub, ← h1]
      exact Subalgebra.sub_mem _ (hliftS σ hfb₁) hfb₁
    · rw [hb₁, hactE σ μ' d hd, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, hμ'0, map_one,
        ← sub_smul, sub_self, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_smul]
  have hb₁S : b₁ ∈ S := by
    rw [hb₁]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (hd i)) _
  have hb₁E : b₁ ∈ E := mem_of_mem_adjoin_of_lift_fixed C hC htr E hE hkE hb₁S hb₁fix
  have ha₁E : f * b₁ ∈ E :=
    mem_of_mem_adjoin_of_lift_fixed C hC htr E hE hkE hfb₁ (fun σ => by rw [map_mul, hf σ, hb₁fix σ])
  have : f = (f * b₁) / b₁ := by rw [mul_div_cancel_right₀ _ hb₁0]
  rw [this]
  exact E.div_mem ha₁E hb₁E

end PadicSections.G.FixedSpanRepresentation
