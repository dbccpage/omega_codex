import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.DeterminedByCentre

noncomputable section

namespace PadicSections.G
namespace ValConjTrans

open ValConjDet
open scoped Pointwise

variable {M K : Type} [Field M] [Field K] [Algebra M K]

theorem nonunits_iff' (W : ValuationSubring K) {z : K} :
    z ∈ W.nonunits ↔ (z = 0 ∨ z⁻¹ ∉ W) := by
  rw [ValuationSubring.mem_nonunits_iff]
  by_cases h0 : z = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (W.valuation.pos_iff.2 h0), not_le]

def ctr {S : Subring K} (W : ValuationSubring K) (hW : S ≤ W.toSubring) :
    Ideal (integralClosure S K) where
  carrier := {b | W.valuation (b : K) < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ha hb)
  zero_mem' := by
    change W.valuation 0 < 1
    rw [map_zero]
    exact zero_lt_one
  smul_mem' := fun c b hb => by
    change W.valuation ((c : K) * b) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2
      (mem_of_int S W hW c.2))) hb

theorem mem_centre_iff_valuation_lt_one {S : Subring K} (W : ValuationSubring K) (hW : S ≤ W.toSubring)
    (b : integralClosure S K) : b ∈ ctr W hW ↔ W.valuation (b : K) < 1 := Iff.rfl

theorem centre_isPrime₃ {S : Subring K} (W : ValuationSubring K) (hW : S ≤ W.toSubring) :
    (ctr W hW).IsPrime := by
  refine Ideal.IsPrime.mk ?_ ?_
  · rw [Ideal.ne_top_iff_one, mem_centre_iff_valuation_lt_one]
    change ¬ W.valuation 1 < 1
    rw [map_one]
    exact lt_irrefl 1
  · intro a b hab
    rw [mem_centre_iff_valuation_lt_one] at hab ⊢
    rw [mem_centre_iff_valuation_lt_one]
    by_contra hn
    push Not at hn
    change W.valuation ((a : K) * b) < 1 at hab
    rw [map_mul] at hab
    exact (not_lt.2 (one_le_mul hn.1 hn.2)) hab

theorem trans [IsGalois M K] (W₁ W₂ : ValuationSubring K)
    (h : W₁.comap (algebraMap M K) = W₂.comap (algebraMap M K)) :
    ∃ ρ : K ≃ₐ[M] K, ∀ b, ρ b ∈ W₁ ↔ b ∈ W₂ := by
  set O := W₁.comap (algebraMap M K) with hOdef
  let S : Subring K := O.toSubring.map (algebraMap M K)
  have hSW : ∀ W : ValuationSubring K, W.comap (algebraMap M K) = O → S ≤ W.toSubring := by
    rintro W hW _ ⟨y, hy, rfl⟩
    rw [← hW] at hy
    exact hy
  have hSfix : ∀ (g : K ≃ₐ[M] K) (s : K), s ∈ S → g s = s := by
    rintro g _ ⟨y, -, rfl⟩
    exact g.commutes y
  let gS : (K ≃ₐ[M] K) → (K →ₐ[S] K) := fun g =>
    { g.toRingEquiv.toRingHom with commutes' := fun s => hSfix g _ s.2 }
  have hBst : ∀ (g : K ≃ₐ[M] K) (b : K), b ∈ integralClosure S K → g b ∈ integralClosure S K :=
    fun g b hb => (hb.map (gS g) : _)
  let B := integralClosure S K
  let act : MulSemiringAction (K ≃ₐ[M] K) B :=
    { smul := fun g b => ⟨g b, hBst g b b.2⟩
      one_smul := fun b => rfl
      mul_smul := fun g g' b => rfl
      smul_zero := fun g => Subtype.ext (map_zero g)
      smul_add := fun g a b => Subtype.ext (map_add g _ _)
      smul_one := fun g => Subtype.ext (map_one g)
      smul_mul := fun g a b => Subtype.ext (map_mul g _ _) }
  have hsm : ∀ (g : K ≃ₐ[M] K) (b : B), ((g • b : B) : K) = g b := fun g b => rfl
  have : SMulCommClass (K ≃ₐ[M] K) S B := ⟨fun g s b => by
    apply Subtype.ext
    change g ((s : K) * b) = (s : K) * g b
    rw [map_mul, hSfix g _ s.2]⟩
  have hW₁ : W₁.comap (algebraMap M K) = O := rfl
  have hW₂ : W₂.comap (algebraMap M K) = O := h.symm
  have : Algebra.IsInvariant S B (K ≃ₐ[M] K) := ⟨fun b hb => by
    have hbot : (b : K) ∈ (⊥ : IntermediateField M K) :=
      (InfiniteGalois.mem_bot_iff_fixed (b : K)).2 fun g => congrArg Subtype.val (hb g)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hbot
    have hbW : (b : K) ∈ W₁ := mem_of_int S W₁ (hSW W₁ hW₁) b.2
    rw [← hy] at hbW
    exact ⟨⟨b, by rw [← hy]; exact ⟨y, hbW, rfl⟩⟩, rfl⟩⟩
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul (K ≃ₐ[M] K) B := by
    refine ⟨continuous_prod_of_discrete_right.2 fun b => continuous_discrete_rng.2 fun c => ?_⟩
    rw [isOpen_iff_forall_mem_open]
    intro g₀ hg₀
    refine ⟨g₀ • (MulAction.stabilizer (K ≃ₐ[M] K) (b : K) : Set (K ≃ₐ[M] K)), ?_,
      (stabilizer_isOpen_of_isIntegral (b : K)).leftCoset g₀, ⟨1, Subgroup.one_mem _, mul_one g₀⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    have hk' : k (b : K) = b := hk
    change (g₀ * k) • b = c
    have : (g₀ * k) • b = g₀ • b := Subtype.ext (by
      change g₀ (k (b : K)) = g₀ b
      rw [hk'])
    rw [this]
    exact hg₀
  have hunder : (ctr W₁ (hSW W₁ hW₁)).under S = (ctr W₂ (hSW W₂ hW₂)).under S := by
    ext s
    change algebraMap S B s ∈ ctr W₁ (hSW W₁ hW₁) ↔ algebraMap S B s ∈ ctr W₂ (hSW W₂ hW₂)
    rw [mem_centre_iff_valuation_lt_one, mem_centre_iff_valuation_lt_one]
    change W₁.valuation (s : K) < 1 ↔ W₂.valuation (s : K) < 1
    rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, nonunits_iff',
      nonunits_iff']
    obtain ⟨y, -, hy⟩ := s.2
    rw [← hy, ← map_inv₀]
    have : algebraMap M K y⁻¹ ∈ W₁ ↔ algebraMap M K y⁻¹ ∈ W₂ := by
      change y⁻¹ ∈ O ↔ y⁻¹ ∈ W₂.comap (algebraMap M K)
      rw [h]
    rw [this]
  have := centre_isPrime₃ W₁ (hSW W₁ hW₁)
  have := centre_isPrime₃ W₂ (hSW W₂ hW₂)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := S)
    (G := K ≃ₐ[M] K) _ _ hunder
  let W₃ : ValuationSubring K := W₁.comap (g⁻¹ : K ≃ₐ[M] K).toRingEquiv.toRingHom
  have hm3 : ∀ b, b ∈ W₃ ↔ (g⁻¹ : K ≃ₐ[M] K) b ∈ W₁ := fun b => Iff.rfl
  have hW₃ : W₃.comap (algebraMap M K) = O := by
    ext y
    change (g⁻¹ : K ≃ₐ[M] K) (algebraMap M K y) ∈ W₁ ↔ y ∈ O
    rw [AlgEquiv.commutes]
    rfl
  have hc : ∀ b, IsIntegral S b → (b ∈ W₃.nonunits ↔ b ∈ W₂.nonunits) := by
    intro b hb
    have key : b ∈ W₂.nonunits ↔ (g⁻¹ : K ≃ₐ[M] K) b ∈ W₁.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff]
      have h1 : (⟨b, hb⟩ : B) ∈ ctr W₂ (hSW W₂ hW₂) ↔ (⟨b, hb⟩ : B) ∈ g • ctr W₁ (hSW W₁ hW₁) := by
        rw [← hg]
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_centre_iff_valuation_lt_one, mem_centre_iff_valuation_lt_one] at h1
      exact h1
    rw [key, nonunits_iff', nonunits_iff', hm3, map_inv₀,
      map_eq_zero_iff _ (AlgEquiv.injective _)]
  have e1 := det (M := M) W₃ W₂ S (fun y hy => ⟨y, by rw [← hW₃]; exact hy, rfl⟩) (hSW W₂ hW₂) hc
  have e2 := det (M := M) W₂ W₃ S (fun y hy => ⟨y, by rw [← hW₂]; exact hy, rfl⟩) (hSW W₃ hW₃)
    (fun b hb => (hc b hb).symm)
  exact ⟨g⁻¹, fun b => ⟨fun hb => e1 hb, fun hb => e2 hb⟩⟩

end ValConjTrans
end PadicSections.G
