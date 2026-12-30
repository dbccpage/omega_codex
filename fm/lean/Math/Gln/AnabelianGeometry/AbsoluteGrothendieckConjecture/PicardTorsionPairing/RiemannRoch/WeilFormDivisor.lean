import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.RiemannRoch.AdeleMultiplication
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem rc_sup {ω : functionFieldAdeles k F →ₗ[k] k} {D E : Dv k F} (hD : ω ∈ weilForms₂ D) (hE : ω ∈ weilForms₂ E) :
    ω ∈ weilForms₂ (D ⊔ E) := by
  classical
  refine ⟨fun α hα => ?_, hD.2⟩
  let β : functionFieldAdeles k F := ⟨fun V => if -D V ≤ ord V (α.1 V) then α.1 V else 0, by
    have h2 : {V : Place k F | α.1 V ∉ V.1}.Finite := α.2
    refine h2.subset fun V hV h => hV ?_
    show (if -D V ≤ ord V (α.1 V) then α.1 V else 0) ∈ V.1
    split_ifs
    · exact h
    · exact zero_mem _⟩
  have hβ : ∀ V, β.1 V = if -D V ≤ ord V (α.1 V) then α.1 V else 0 := fun _ => rfl
  have h1 : ω β = 0 := hD.1 β fun V => by
    rw [hβ]
    split_ifs with h
    · exact Or.inr h
    · exact Or.inl rfl
  have h2 : ω (α - β) = 0 := hE.1 (α - β) fun V => by
    show α.1 V - β.1 V = 0 ∨ -E V ≤ ord V (α.1 V - β.1 V)
    rw [hβ]
    split_ifs with h
    · exact Or.inl (sub_self _)
    · rw [sub_zero]
      refine (hα V).imp id fun h3 => ?_
      have h4 : (D ⊔ E : Dv k F) V = max (D V) (E V) := Finsupp.sup_apply D E V
      rw [h4] at h3
      omega
  rw [map_sub, h1, sub_zero] at h2
  exact h2

theorem deg_le_of_mem_weilForms {γ : ℤ} (hγ : IsRiemannGenus k F γ) {ω : functionFieldAdeles k F →ₗ[k] k} (h0 : ω ≠ 0) {D : Dv k F} (hD : ω ∈ weilForms₂ D) :
    deg D ≤ 2 * γ - 2 := by
  by_contra h
  obtain ⟨hf, hd⟩ := rc_dim hγ D
  rw [riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (by omega)] at hd
  have h1 : Module.finrank k (weilForms₂ D) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h1
  rw [h1] at hD
  exact h0 ((Submodule.mem_bot k).1 hD)

theorem rc_max {γ : ℤ} (hγ : IsRiemannGenus k F γ) : ∃ (ω : functionFieldAdeles k F →ₗ[k] k) (K : Dv k F), ω ≠ 0 ∧ ω ∈ weilForms₂ K ∧
    ∀ D : Dv k F, ω ∈ weilForms₂ D → D ≤ K := by
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨hf, hd⟩ := rc_dim hγ (Finsupp.single P (-2))
  have hg := isGenus_nonneg hγ
  rw [dim_riemannRochSpace_eq_zero_of_deg_neg (by rw [deg_single]; omega), deg_single] at hd
  have hne : weilForms₂ (Finsupp.single P (-2) : Dv k F) ≠ ⊥ := fun h => by
    rw [← Submodule.finrank_eq_zero] at h
    omega
  obtain ⟨ω, hω, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, ⟨K, hK, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ D : Dv k F, ω ∈ weilForms₂ D ∧ deg D = n)
    ⟨2 * γ - 2, fun z ⟨D, hD, hz⟩ => hz ▸ deg_le_of_mem_weilForms hγ h0 hD⟩ ⟨_, _, hω, rfl⟩
  refine ⟨ω, K, h0, hK, fun D hD => ?_⟩
  have h1 := hmax _ ⟨_, rc_sup hD hK, rfl⟩
  have h2 : K = D ⊔ K := eq_of_le_of_deg le_sup_right (by omega)
  rw [h2]
  exact le_sup_left

theorem rc_inj {ω : functionFieldAdeles k F →ₗ[k] k} (h0 : ω ≠ 0) {a : F} (h : ∀ α, ω (rc_mul a α) = 0) : a = 0 := by
  by_contra ha
  refine h0 (LinearMap.ext fun α => ?_)
  have e := h (rc_mul a⁻¹ α)
  rwa [rc_mul_mul, mul_inv_cancel₀ ha, rc_mul_one] at e

theorem rc_onto {γ : ℤ} (hγ : IsRiemannGenus k F γ) {ω ω' : functionFieldAdeles k F →ₗ[k] k} {K D : Dv k F} (h0 : ω ≠ 0) (hK : ω ∈ weilForms₂ K)
    (hm : ∀ D : Dv k F, ω ∈ weilForms₂ D → D ≤ K) (hD : ω' ∈ weilForms₂ D) :
    ∃ c ∈ RiemannRochSubmodule₅ (K - D), ω.comp (rc_mul c) = ω' := by
  obtain ⟨a, b, hab, h⟩ := rc_dep hγ hD hK
  have ha : a ≠ 0 := fun ha => by
    refine hab.resolve_left (not_not.mpr ha) (rc_inj h0 fun α => ?_)
    have e := h α
    rwa [ha, rc_mul_zero, map_zero, zero_add] at e
  have he : ω.comp (rc_mul ((-1 : k) • (b * a⁻¹))) = ω' := LinearMap.ext fun α => by
    have e := h (rc_mul a⁻¹ α)
    rw [rc_mul_mul, rc_mul_mul, mul_inv_cancel₀ ha, rc_mul_one] at e
    rw [LinearMap.comp_apply, rc_mul_smul, map_smul, smul_eq_mul]
    linear_combination -e
  refine ⟨_, ?_, he⟩
  generalize (-1 : k) • (b * a⁻¹) = c at he
  rw [mem_riemannRochSpace]
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  have h1 : c⁻¹ ∈ RiemannRochSubmodule₅ (D + (dv k c - D)) := (mem_riemannRochSpace _ _).2 (Or.inr fun V => by
    rw [add_sub_cancel, principalDivisor_apply₂, ord_inv])
  have h2 := rc_comp_mem hD h1
  have h3 : ω'.comp (rc_mul c⁻¹) = ω := LinearMap.ext fun α => by
    rw [← he, LinearMap.comp_apply, LinearMap.comp_apply, rc_mul_mul, mul_inv_cancel₀ hc, rc_mul_one]
  rw [h3] at h2
  intro V
  have h4 := hm _ h2 V
  simp only [Finsupp.neg_apply, Finsupp.sub_apply, principalDivisor_apply₂] at h4 ⊢
  omega

end
end AbsoluteGrothendieck.PicTorsionPairing
