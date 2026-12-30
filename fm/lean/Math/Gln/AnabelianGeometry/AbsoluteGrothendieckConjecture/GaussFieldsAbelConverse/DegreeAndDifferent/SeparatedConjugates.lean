import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.SimultaneouslyMovedElement

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial Classical

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem exists_generator_conjugates_separated (C L0 : Subfield CC) (x0 : CC) (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹)
    (hC : IsAlgClosed C) (hCL0 : C ≤ L0) (hL0c : IsClosed (L0 : Set CC))
    (hd : closure {s : CC | isAlgebraicOverSubfield L0 s} = Set.univ) (halg : isAlgebraicOverSubfield L0 x0) :
    ∃ (x : CC) (R : Finset CC) (y : CC → CC),
      x ∈ Subfield.closure ((L0 : Set CC) ∪ {x0}) ∧ x0 ∈ R ∧ y x0 = x ∧ Set.InjOn y R ∧
      (∀ β ∈ R, ‖y β‖ = ‖x‖) ∧ ‖x‖ ≤ 1 ∧
      (∀ β ∈ R.erase x0, ((p : ℝ) ^ 3)⁻¹ ≤ ‖x - y β‖) ∧
      (∀ τ : CC ≃+* CC, (∀ c, ‖τ c‖ = ‖c‖) → (∀ a ∈ L0, τ a = a) →
        ∀ β ∈ R, τ β ∈ R ∧ τ (y β) = y (τ β)) ∧
      (∀ q : Polynomial CC, (∀ n, q.coeff n ∈ L0) → q.eval x = 0 →
        ∀ β ∈ R, q.eval (y β) = 0) := by
  have _i : IsAlgClosed C := hC
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hex : ∃ n, ∃ q : Polynomial CC, q ≠ 0 ∧ (∀ k, q.coeff k ∈ L0) ∧ q.eval x0 = 0 ∧
      q.natDegree = n := by
    obtain ⟨q, hq0, hqc, hqx⟩ := halg
    exact ⟨_, q, hq0, hqc, hqx, rfl⟩
  obtain ⟨f, hf0, hfc, hfx, hfd⟩ := Nat.find_spec hex
  have hfmin : ∀ q : Polynomial CC, q ≠ 0 → (∀ k, q.coeff k ∈ L0) → q.eval x0 = 0 →
      f.natDegree ≤ q.natDegree := fun q hq0 hqc hqx => by
    rw [hfd]; exact Nat.find_min' hex ⟨q, hq0, hqc, hqx, rfl⟩
  set R := f.roots.toFinset with hRdef
  have hmemR : ∀ β, β ∈ R ↔ f.eval β = 0 := fun β => by
    rw [hRdef, Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]
  have hx0R : x0 ∈ R := (hmemR x0).2 hfx
  have hσex : ∀ β : CC, ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ a ∈ L0, σ a = a) ∧
      (β ∈ R → σ x0 = β) := by
    intro β
    by_cases hβ : β ∈ R
    · obtain ⟨σ, h1, h2, h3⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Mx.exists_isometric_aut_conj_roots L0 hp hL0c hd f hf0 hfc x0 β hfx hfmin
        ((hmemR β).1 hβ)
      exact ⟨σ, h1, h2, fun _ => h3⟩
    · exact ⟨RingEquiv.refl CC, fun _ => rfl, fun _ _ => rfl, fun h => absurd h hβ⟩
  choose σ' hσn hσ0 hσx using hσex
  have hε0 : (0 : ℝ) ≤ ((p : ℝ) ^ 3)⁻¹ := by positivity
  have hεpos : (0 : ℝ) < ((p : ℝ) ^ 3)⁻¹ := by positivity
  have hε : (p : ℝ) ^ 2 * ((p : ℝ) ^ 3)⁻¹ ≤ (p : ℝ)⁻¹ := by
    rw [show (p : ℝ) ^ 3 = p ^ 2 * p by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hp0.ne'), one_mul]
  have hmv : ∀ β : {β // β ∈ R.erase x0}, ∃ a ∈ Subfield.closure ((L0 : Set CC) ∪ {x0}),
      ‖a‖ ≤ 1 ∧ ((p : ℝ) ^ 3)⁻¹ < ‖σ' β a - a‖ := fun β =>
    exists_integral_lt_norm_map_sub hε0 hε f hf0 hfc hfx hp hd (σ' β) (hσn β) (hσ0 β)
      (by rw [hσx β (Finset.mem_of_mem_erase β.2)]; exact Finset.ne_of_mem_erase β.2)
  choose a haL ha1 hamv using hmv
  obtain ⟨x, hxL, hx1, hxm⟩ := exists_integral_forall_le_norm_map_sub L0 C hCL0 x0 _ (ι := {β // β ∈ R.erase x0}) (fun β => σ' β) (fun β => hσ0 β) a
    haL ha1 hamv Finset.univ
  have hsep : ∀ τ : CC ≃+* CC, (∀ a ∈ L0, τ a = a) → τ x0 ≠ x0 →
      ((p : ℝ) ^ 3)⁻¹ ≤ ‖τ x - x‖ := by
    intro τ hτ0 hτx
    have hβR : τ x0 ∈ R := (hmemR _).2 (eval_ringEquiv_root_eq_zero τ f (fun n => hτ0 _ (hfc n)) x0 hfx)
    have hβ : τ x0 ∈ R.erase x0 := Finset.mem_erase.2 ⟨hτx, hβR⟩
    rw [ringEquiv_eq_on_closure_union_singleton L0 x0 τ (σ' (τ x0)) hτ0 (hσ0 _) (hσx _ hβR).symm x hxL]
    exact hxm ⟨τ x0, hβ⟩ (Finset.mem_univ _)
  have hτR : ∀ τ : CC ≃+* CC, (∀ a ∈ L0, τ a = a) → ∀ β ∈ R, τ β ∈ R := fun τ hτ0 β hβ =>
    (hmemR _).2 (eval_ringEquiv_root_eq_zero τ f (fun n => hτ0 _ (hfc n)) β ((hmemR β).1 hβ))
  have hyx0 : σ' x0 x = x :=
    ringEquiv_eq_on_closure_union_singleton L0 x0 (σ' x0) (RingEquiv.refl CC) (hσ0 x0) (fun _ _ => rfl) (hσx x0 hx0R) x hxL
  refine ⟨x, R, fun β => σ' β x, hxL, hx0R, hyx0, ?_, fun β _ => hσn β x, hx1, ?_, ?_, ?_⟩
  · intro β hβ γ hγ hyy
    by_contra hne
    have hτ0 : ∀ a ∈ L0, ((σ' β).trans (σ' γ).symm) a = a := fun a ha => by
      rw [RingEquiv.trans_apply, hσ0 β a ha, RingEquiv.symm_apply_eq, hσ0 γ a ha]
    have hτx : ((σ' β).trans (σ' γ).symm) x0 ≠ x0 := by
      rw [RingEquiv.trans_apply, hσx β hβ, Ne, RingEquiv.symm_apply_eq, hσx γ hγ]
      exact hne
    have hτxx : ((σ' β).trans (σ' γ).symm) x = x := by
      rw [RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
      exact hyy
    have h := hsep _ hτ0 hτx
    rw [hτxx, sub_self, norm_zero] at h
    exact absurd h (not_le.2 hεpos)
  · intro β hβ
    have h := hsep (σ' β) (hσ0 β) (by
      rw [hσx β (Finset.mem_of_mem_erase hβ)]; exact Finset.ne_of_mem_erase hβ)
    show _ ≤ ‖x - σ' β x‖
    rw [← norm_neg, neg_sub]
    exact h
  · intro τ _ hτ0 β hβ
    refine ⟨hτR τ hτ0 β hβ, ?_⟩
    have h := ringEquiv_eq_on_closure_union_singleton L0 x0 ((σ' β).trans τ) (σ' (τ β))
      (fun a ha => by rw [RingEquiv.trans_apply, hσ0 β a ha, hτ0 a ha]) (hσ0 _)
      (by rw [RingEquiv.trans_apply, hσx β hβ, hσx _ (hτR τ hτ0 β hβ)]) x hxL
    rw [RingEquiv.trans_apply] at h
    exact h
  · intro q hqc hqx β _
    exact eval_ringEquiv_root_eq_zero (σ' β) q (fun n => hσ0 β _ (hqc n)) x hqx

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
