import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.CentralValues
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.CentralCommutator

namespace PadicSections.G.FreeT1Ind

open Finset Module PadicSections.G.FreeT1Aux PadicSections.G.FreeT1Proj

theorem quot_val {P : Type} [Group P] [Fintype P] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (σ : P →* (V →ₗ[ℂ] V)) (Z : Subgroup P) [Fintype Z]
    (descentField1 : ∀ h ∈ Z, ∀ g : P, g * h = h * g) (y : P) :
    LinearMap.trace ℂ _ (resRep σ Z 1 descentField1 y) =
      (Fintype.card Z : ℂ)⁻¹ * ∑ h : Z, LinearMap.trace ℂ V (σ (y * h)) := by
  rw [trace_resRep, trace_mul_proj]
  simp

theorem main_rep {r n : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hn : n ^ 4 < r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) : ∀ (N : ℕ) (P : Type) [Group P] [Fintype P],
    Fintype.card P = N → (∃ k, Fintype.card P = r ^ k) →
    ∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
      [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
      (σ₁ : P →* (V₁ →ₗ[ℂ] V₁)) (σ₂ : P →* (V₂ →ₗ[ℂ] V₂)) (th : P → ℂ),
      (∀ y, th y = LinearMap.trace ℂ V₁ (σ₁ y) - LinearMap.trace ℂ V₂ (σ₂ y)) →
      (∀ y, ∃ f : Fin n → ℕ, th y = ∑ i, ζ ^ f i) →
      ∃ la : Fin n → (P →* Multiplicative (ZMod r)), ∀ y, th y = ∑ i, ec ζ (la i y) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P _ _ hN ⟨k, hk⟩ V₁ V₂ _ _ _ _ _ _ σ₁ σ₂ th hth hyp
  classical
  by_cases hc : ∀ a b : P, a * b = b * a
  · letI : CommGroup P := { (inferInstance : Group P) with mul_comm := hc }
    exact PadicSections.G.AbelianCase.ab_main hr hr2 hn hk σ₁ σ₂ th hth hζ hyp
  obtain ⟨z₁, hz₁, hz₁1⟩ := PadicSections.G.FreeT1Grp.exists_central_comm hr hk hc
  set Z : Subgroup P := Subgroup.center P ⊓ commutator P with hZ
  have hZc : Z ≤ Subgroup.center P := inf_le_left
  have hZd : Z ≤ commutator P := inf_le_right
  have hZn : Z.Normal := Subgroup.normal_inf_normal _ _
  have descentField1 : ∀ h ∈ Z, ∀ g : P, g * h = h * g := fun h hh g => Subgroup.mem_center_iff.1 (hZc hh) g
  have hinv := PadicSections.G.FreeT1Step.coset_inv hr hr2 hn hk σ₁ σ₂ th hth hζ hyp Z hZc hZd
  let τ₁ : P ⧸ Z →* _ := QuotientGroup.lift Z (resRep σ₁ Z 1 descentField1) (by
    intro z hz
    rw [MonoidHom.mem_ker, resRep_H σ₁ Z 1 descentField1 ⟨z, hz⟩]
    simp; rfl)
  let τ₂ : P ⧸ Z →* _ := QuotientGroup.lift Z (resRep σ₂ Z 1 descentField1) (by
    intro z hz
    rw [MonoidHom.mem_ker, resRep_H σ₂ Z 1 descentField1 ⟨z, hz⟩]
    simp; rfl)
  let th' : P ⧸ Z → ℂ := fun q => LinearMap.trace ℂ _ (τ₁ q) - LinearMap.trace ℂ _ (τ₂ q)
  have hval : ∀ y : P, th' (y : P ⧸ Z) = th y := by
    intro y
    simp only [th', τ₁, τ₂, QuotientGroup.lift_mk]
    rw [quot_val, quot_val, ← mul_sub, ← Finset.sum_sub_distrib]
    have : ∀ h : Z, LinearMap.trace ℂ V₁ (σ₁ (y * h)) - LinearMap.trace ℂ V₂ (σ₂ (y * h)) = th y := by
      intro h; rw [← hth, hinv y h h.2]
    rw [Finset.sum_congr rfl fun h _ => this h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  have hyp' : ∀ q : P ⧸ Z, ∃ f : Fin n → ℕ, th' q = ∑ i, ζ ^ f i := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [hval]; exact hyp y
  have hcardQ : Fintype.card (P ⧸ Z) * Fintype.card Z = Fintype.card P := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    simp only [Nat.card_eq_fintype_card] at this
    exact this.symm
  have hZ1 : 1 < Fintype.card Z := by
    rw [Fintype.one_lt_card_iff]
    exact ⟨⟨z₁, hz₁⟩, 1, fun h => hz₁1 (congrArg Subtype.val h)⟩
  have hlt : Fintype.card (P ⧸ Z) < N := by
    rw [← hN, ← hcardQ]
    have : 0 < Fintype.card (P ⧸ Z) := Fintype.card_pos
    nlinarith
  have hpow : ∃ j, Fintype.card (P ⧸ Z) = r ^ j := by
    have hdvd : Fintype.card (P ⧸ Z) ∣ r ^ k := by
      rw [← hk, ← hcardQ]; exact Dvd.intro _ rfl
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).1 hdvd
    exact ⟨j, hj⟩
  obtain ⟨la', hla'⟩ := ih _ hlt (P ⧸ Z) rfl hpow _ _ τ₁ τ₂ th' (fun q => rfl) hyp'
  refine ⟨fun i => (la' i).comp (QuotientGroup.mk' Z), fun y => ?_⟩
  rw [← hval, hla']
  rfl

end PadicSections.G.FreeT1Ind
