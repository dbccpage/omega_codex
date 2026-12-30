import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.BasisExpansion
import Gln.ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.WittValuedStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Filter Topology

namespace ArtinAllFieldsProofs.WittBasisExpansion
open ArtinSoluble.Z (WittSubring)

theorem sumExtend_inl {ι K V : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V} (hs : LinearIndependent K v)
    (i : ι) : Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  classical
  simp only [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
  rfl

theorem retract_of_expansion {p : ℕ} [hp : Fact p.Prime] {Λ A B C : Type} (D : Λ → A → WittSubring p) (D' : Λ → B → WittSubring p)
    (E : B ⊕ C → Λ → WittSubring p) (hEl : ∀ β l, E (Sum.inl β) l = D' l β)
    (hind' : LinearIndependent (IsLocalRing.ResidueField (WittSubring p)) fun i l => IsLocalRing.residue (WittSubring p) (E i l))
    (a : A → B ⊕ C → WittSubring p) (ha0 : ∀ α, Tendsto (fun i => (a α i : ℂ_[p])) cofinite (𝓝 0))
    (haE' : ∀ α l, (D l α : ℂ_[p]) = ∑' i, (a α i : ℂ_[p]) * E i l)
    (t : A → ℂ_[p]) (t' : B → ℂ_[p]) (ht : ∀ α, t α ∈ WittSubring p) (ht' : ∀ β, t' β ∈ WittSubring p)
    (h0 : Tendsto t cofinite (𝓝 0)) (h0' : Tendsto t' cofinite (𝓝 0))
    (hrel : ∀ l, ∑' α, (D l α : ℂ_[p]) * t α = ∑' β, (D' l β : ℂ_[p]) * t' β) (β : B) :
    ∑' α, (a α (Sum.inl β) : ℂ_[p]) * t α = t' β := by
  have hn1 : ∀ x : WittSubring p, ‖(x : ℂ_[p])‖ ≤ 1 := norm_le_one
  have hg : Tendsto (fun z : A × (B ⊕ C) => (a z.1 z.2 : ℂ_[p]) * t z.1)
      cofinite (𝓝 0) :=
    null_prod (a := fun α i => (a α i : ℂ_[p])) (t := t) (fun α i => hn1 (a α i)) (fun α => norm_le_one_of_mem (ht α)) ha0 h0
  obtain ⟨cI, hcI⟩ : ∃ cI : B ⊕ C → ℂ_[p],
      ∀ i, cI i = ∑' α, (a α i : ℂ_[p]) * t α := ⟨_, fun _ => rfl⟩
  have hcIm : ∀ i, cI i ∈ WittSubring p := fun i => by
    rw [hcI]; exact tsum_mem_wittSubring fun α => mul_mem (a α i).2 (ht α)
  have hcI0 : Tendsto cI cofinite (𝓝 0) := (null_tsum_fst hg).congr fun i => (hcI i).symm
  obtain ⟨c', hc'⟩ : ∃ c' : B ⊕ C → ℂ_[p],
      ∀ i, c' i = Sum.elim t' (fun _ => 0) i := ⟨_, fun _ => rfl⟩
  have hc'm : ∀ i, c' i ∈ WittSubring p := fun i => by
    rw [hc']
    cases i with
    | inl β' => exact ht' β'
    | inr _ => exact zero_mem _
  have hc'0 : Tendsto c' cofinite (𝓝 0) := by
    refine null_iff.2 fun ε hε => ((null_iff.1 h0' ε hε).image Sum.inl).subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, hc'] at hi
    cases i with
    | inl β' => exact ⟨β', hi, rfl⟩
    | inr _ => simp only [Sum.elim_inr, norm_zero] at hi; linarith
  have hsE : ∀ {f : B ⊕ C → ℂ_[p]}, Tendsto f cofinite (𝓝 0) →
      ∀ l, Summable fun i => f i * E i l := fun hf l =>
    summable_of_null (null_of_le hf fun i => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hn1 _))
  have key : ∀ l, ∑' i, cI i * E i l = ∑' i, c' i * E i l := by
    intro l
    have h1 : ∑' i, c' i * E i l = ∑' β', (D' l β' : ℂ_[p]) * t' β' := by
      rw [← Sum.inl_injective.tsum_eq (f := fun i => c' i * E i l) ?_]
      · exact tsum_congr fun β' => by rw [hc', hEl, Sum.elim_inl, mul_comm]
      · intro i hi
        cases i with
        | inl β' => exact ⟨β', rfl⟩
        | inr _ => exact absurd (by simp only [hc', Sum.elim_inr, zero_mul]) hi
    have hle : ∀ α i, ‖(a α i : ℂ_[p]) * E i l * t α‖ ≤ ‖(a α i : ℂ_[p]) * t α‖ := fun α i => by
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hn1 _)) (norm_nonneg _)
    have hf : Summable (Function.uncurry fun α i => (a α i : ℂ_[p]) * E i l * t α) :=
      summable_of_null (null_of_le hg fun z => hle z.1 z.2)
    have h₁ : ∀ α, Summable fun i => (a α i : ℂ_[p]) * E i l * t α := fun α =>
      summable_of_null (null_of_le (ha0 α) fun i => (hle α i).trans (by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem (ht α))))
    have h₂ : ∀ i, Summable fun α => (a α i : ℂ_[p]) * E i l * t α := fun i =>
      summable_of_null (null_of_le h0 fun α => (hle α i).trans (by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hn1 _)))
    have h2 : ∑' α, (D l α : ℂ_[p]) * t α = ∑' i, cI i * E i l := by
      calc ∑' α, (D l α : ℂ_[p]) * t α = ∑' α, ∑' i, (a α i : ℂ_[p]) * E i l * t α :=
            tsum_congr fun α => by rw [haE' α l, tsum_mul_right]
        _ = ∑' i, ∑' α, (a α i : ℂ_[p]) * E i l * t α := (hf.tsum_comm' h₁ h₂).symm
        _ = ∑' i, cI i * E i l := tsum_congr fun i => by
            rw [hcI, ← tsum_mul_right]; exact tsum_congr fun α => by ring
    rw [h1, ← hrel l, h2]
  obtain ⟨d, hd⟩ : ∃ d : B ⊕ C → WittSubring p, ∀ i, (d i : ℂ_[p]) = cI i - c' i :=
    ⟨fun i => ⟨cI i - c' i, sub_mem (hcIm i) (hc'm i)⟩, fun _ => rfl⟩
  have hd0 : d = 0 := by
    refine expand_unique E hind' (a := d) ?_ fun l => ?_
    · have := hcI0.sub hc'0
      rw [sub_zero] at this
      exact this.congr fun i => (hd i).symm
    · simp only [hd, sub_mul]
      rw [Summable.tsum_sub (hsE hcI0 l) (hsE hc'0 l), key l, sub_self]
  have := congrArg (fun d : B ⊕ C → WittSubring p => (d (Sum.inl β) : ℂ_[p])) hd0
  simp only [hd, Pi.zero_apply, ZeroMemClass.coe_zero, hcI, hc', Sum.elim_inl] at this
  exact sub_eq_zero.1 this


theorem exists_wittValued_retraction {p : ℕ} [hp : Fact p.Prime] {Λ A B : Type} (D : Λ → A → WittSubring p) (D' : Λ → B → WittSubring p)
    (hsep : ∀ t : B →₀ WittSubring p, (∃ β, IsUnit (t β)) → ∃ l, ‖t.sum fun β c => (c : ℂ_[p]) * D' l β‖ = 1) :
    ∃ γ : B → A → WittSubring p, (∀ α, Tendsto (γ · α) cofinite (𝓝 0)) ∧
    ∀ (t : A → ℂ_[p]) (t' : B → ℂ_[p]), (∀ α, t α ∈ WittSubring p) → (∀ β, t' β ∈ WittSubring p) →
      Tendsto t cofinite (𝓝 0) → Tendsto t' cofinite (𝓝 0) →
      (∀ l, ∑' α, (D l α : ℂ_[p]) * t α = ∑' β, (D' l β : ℂ_[p]) * t' β) →
      ∀ β, ∑' α, (γ β α : ℂ_[p]) * t α = t' β := by
  classical
  choose Lf hLf using (IsLocalRing.residue_surjective : Function.Surjective (IsLocalRing.residue (WittSubring p)))
  obtain ⟨L, hL0, hL⟩ : ∃ L : IsLocalRing.ResidueField (WittSubring p) → WittSubring p, L 0 = 0 ∧
      ∀ z, IsLocalRing.residue (WittSubring p) (L z) = z := by
    refine ⟨fun z => if z = 0 then 0 else Lf z, by simp, fun z => ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, hLf]
  obtain ⟨v, hv⟩ : ∃ v : B → Λ → IsLocalRing.ResidueField (WittSubring p),
      ∀ β l, v β l = IsLocalRing.residue (WittSubring p) (D' l β) := ⟨_, fun _ _ => rfl⟩
  have hind : LinearIndependent (IsLocalRing.ResidueField (WittSubring p)) v := by
    rw [linearIndependent_iff]
    intro c hc
    by_contra hne
    obtain ⟨β₀, hβ₀⟩ : ∃ β, c β ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hne (Finsupp.ext h)
    obtain ⟨l, hl⟩ := hsep (c.mapRange L hL0) ⟨β₀, (IsLocalRing.residue_ne_zero_iff_isUnit _).1
      (by rw [Finsupp.mapRange_apply, hL]; exact hβ₀)⟩
    have e1 : ((c.mapRange L hL0).sum fun β z => (z : ℂ_[p]) * D' l β) =
        (((c.mapRange L hL0).sum fun β z => z * D' l β : WittSubring p) : ℂ_[p]) := by
      simp [Finsupp.sum]
    have e2 : IsLocalRing.residue (WittSubring p) ((c.mapRange L hL0).sum fun β z => z * D' l β) = 0 := by
      rw [Finsupp.sum_mapRange_index (fun β => zero_mul _), Finsupp.sum, map_sum]
      have := congrFun hc l
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun β _ => by rw [map_mul, hL, hv]
    rw [residue_eq_zero_iff_norm, ← e1, hl] at e2
    exact lt_irrefl _ e2
  obtain ⟨E, hEl, hE⟩ : ∃ E : B ⊕ ↑(Module.Basis.sumExtendIndex hind) → Λ → WittSubring p,
      (∀ β l, E (Sum.inl β) l = D' l β) ∧
      ∀ i l, IsLocalRing.residue (WittSubring p) (E i l) = Module.Basis.sumExtend hind i l := by
    refine ⟨fun i l => Sum.elim (fun β => D' l β) (fun c => L (Module.Basis.sumExtend hind (Sum.inr c) l)) i,
      fun β l => rfl, fun i l => ?_⟩
    cases i with
    | inl β => simp only [Sum.elim_inl]; rw [sumExtend_inl hind β, hv]
    | inr c => simp only [Sum.elim_inr]; exact hL _
  have hind' : LinearIndependent (IsLocalRing.ResidueField (WittSubring p)) fun i l => IsLocalRing.residue (WittSubring p) (E i l) := by
    have e : (fun i l => IsLocalRing.residue (WittSubring p) (E i l)) = ⇑(Module.Basis.sumExtend hind) :=
      funext fun i => funext fun l => hE i l
    rw [e]
    exact (Module.Basis.sumExtend hind).linearIndependent
  have hspan : ∀ y : Λ → IsLocalRing.ResidueField (WittSubring p), ∃ c : _ →₀ IsLocalRing.ResidueField (WittSubring p),
      ∀ l, y l = c.sum fun i z => z * IsLocalRing.residue (WittSubring p) (E i l) := by
    intro y
    refine ⟨(Module.Basis.sumExtend hind).repr y, fun l => ?_⟩
    have := congrFun ((Module.Basis.sumExtend hind).linearCombination_repr y) l
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hE]
  choose a ha0 haE using fun α => expand_exists E hspan (fun l => D l α)
  have haE' : ∀ α l, (D l α : ℂ_[p]) = ∑' i, (a α i : ℂ_[p]) * E i l := fun α l => haE α l
  refine ⟨fun β α => a α (Sum.inl β), fun α => ?_, ?_⟩
  · rw [tendsto_subtype_rng, ZeroMemClass.coe_zero]
    exact (ha0 α).comp Sum.inl_injective.tendsto_cofinite
  · intro t t' ht ht' h0 h0' hrel β
    exact retract_of_expansion D D' E hEl hind' a ha0 haE' t t' ht ht' h0 h0' hrel β

theorem nodeRetractW : NodeRetractW := by
  intro p _ Λ A B D D' h
  exact exists_wittValued_retraction D D' h

end ArtinAllFieldsProofs.WittBasisExpansion
