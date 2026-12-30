import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.IntegralClosureCentre
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Statements

noncomputable section

namespace PadicSections
namespace K
namespace S3ValT

open Pointwise PadicSections.K.IntegralClosureLeadingCoeff

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

theorem vlt (W : ValuationSubring L) (y : L) : W.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ W := by
  by_cases hy : y = 0
  · simp [hy]
  have h0 : 0 < W.valuation y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0]
  simp [hy]

def A0 (W : ValuationSubring L) : Subring L := W.toSubring ⊓ (algebraMap K L).range

theorem A0_fix (W : ValuationSubring L) (σ : L ≃ₐ[K] L) (a : L) (ha : a ∈ A0 K L W) :
    σ a = a := by
  obtain ⟨k, hk⟩ := (Subring.mem_inf.mp ha).2
  rw [← hk]; exact σ.commutes k

theorem mem_smul (W : ValuationSubring L) (σ : L ≃ₐ[K] L) (b : L)
    (hb : b ∈ integralClosure (A0 K L W) L) : σ b ∈ integralClosure (A0 K L W) L := by
  let f : L →ₐ[A0 K L W] L :=
    { σ.toRingEquiv.toRingHom with
      commutes' := fun a => A0_fix K L W σ a.1 a.2 }
  exact (hb : IsIntegral _ b).map f

@[reducible] def act (W : ValuationSubring L) :
    MulSemiringAction (L ≃ₐ[K] L) (integralClosure (A0 K L W) L) where
  smul σ b := ⟨σ b, mem_smul K L W σ b b.2⟩
  one_smul b := Subtype.ext rfl
  mul_smul σ τ b := Subtype.ext rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_add σ a b := Subtype.ext (map_add σ (a : L) b)
  smul_one σ := Subtype.ext (map_one σ)
  smul_mul σ a b := Subtype.ext (map_mul σ (a : L) b)

theorem act_coe (W : ValuationSubring L) (σ : L ≃ₐ[K] L) (b : integralClosure (A0 K L W) L) :
    ((letI := act K L W; σ • b : integralClosure (A0 K L W) L) : L) = σ b := rfl

end S3ValT
end K
end PadicSections


namespace PadicSections
namespace K
namespace S3ValT

open Pointwise PadicSections.K.IntegralClosureLeadingCoeff

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

theorem main (h : IsGalois K L) (W₁ W₂ : ValuationSubring L)
    (htr : ∀ a : K, algebraMap K L a ∈ W₁ ↔ algebraMap K L a ∈ W₂) :
    ∃ σ : L ≃ₐ[K] L, ∀ x : L, σ x ∈ W₂ ↔ x ∈ W₁ := by
  haveI := h
  set A := A0 K L W₁ with hAdef
  letI := act K L W₁
  letI : TopologicalSpace (integralClosure A L) := ⊥
  have : DiscreteTopology (integralClosure A L) := ⟨rfl⟩
  have hA1 : A ≤ W₁.toSubring := inf_le_left
  have hA2 : A ≤ W₂.toSubring := fun a ha => by
    obtain ⟨k, hk⟩ := (Subring.mem_inf.mp ha).2
    have h1 := (Subring.mem_inf.mp ha).1
    rw [← hk] at h1 ⊢; exact (htr k).mp h1
  have hB1 : ∀ b : integralClosure A L, (b : L) ∈ W₁ := fun b => intCl_le A W₁ hA1 b b.2
  have hB2 : ∀ b : integralClosure A L, (b : L) ∈ W₂ := fun b => intCl_le A W₂ hA2 b b.2
  have : ContinuousSMul (L ≃ₐ[K] L) (integralClosure A L) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    convert stabilizer_isOpen_of_isIntegral (K := K) (b : L) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    exact ⟨fun hg => congrArg Subtype.val hg, fun hg => Subtype.ext hg⟩
  have : SMulCommClass (L ≃ₐ[K] L) A (integralClosure A L) := ⟨fun σ a b => by
    apply Subtype.ext
    change σ ((a : L) * b) = (a : L) * σ b
    rw [map_mul, A0_fix K L W₁ σ a a.2]⟩
  have : Algebra.IsInvariant A (integralClosure A L) (L ≃ₐ[K] L) := ⟨fun b hb => by
    have hfix : ∀ σ : L ≃ₐ[K] L, σ (b : L) = b := fun σ => congrArg Subtype.val (hb σ)
    have hbot : (b : L) ∈ (⊥ : IntermediateField K L) :=
      (InfiniteGalois.mem_bot_iff_fixed (b : L)).mpr hfix
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hbot
    have hA : (b : L) ∈ A := Subring.mem_inf.mpr ⟨hB1 b, ⟨k, hk⟩⟩
    exact ⟨⟨b, hA⟩, Subtype.ext rfl⟩⟩
  let φ1 : integralClosure A L →+* W₁ :=
    { toFun := fun b => ⟨b, hB1 b⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ2 : integralClosure A L →+* W₂ :=
    { toFun := fun b => ⟨b, hB2 b⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let P : Ideal (integralClosure A L) := (IsLocalRing.maximalIdeal W₁).comap φ1
  let Q : Ideal (integralClosure A L) := (IsLocalRing.maximalIdeal W₂).comap φ2
  have hP : ∀ b, b ∈ P ↔ W₁.valuation (b : L) < 1 := fun b => W₁.valuation_lt_one_iff (φ1 b)
  have hQ : ∀ b, b ∈ Q ↔ W₂.valuation (b : L) < 1 := fun b => W₂.valuation_lt_one_iff (φ2 b)
  have hPQ : P.under A = Q.under A := by
    ext a
    change algebraMap A (integralClosure A L) a ∈ P ↔ algebraMap A (integralClosure A L) a ∈ Q
    rw [hP, hQ]
    change W₁.valuation (a : L) < 1 ↔ W₂.valuation (a : L) < 1
    obtain ⟨k, hk⟩ := (Subring.mem_inf.mp a.2).2
    rw [vlt, vlt, ← hk, ← map_inv₀, htr]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := L ≃ₐ[K] L) P Q hPQ
  let W₃ := W₁.comap (g.symm.toRingEquiv : L →+* L)
  have hW3 : ∀ x, x ∈ W₃ ↔ g.symm x ∈ W₁ := fun x => ValuationSubring.mem_comap
  have hinv : ∀ y : L, (g⁻¹ : L ≃ₐ[K] L) y = g.symm y := fun y => rfl
  have hc : ∀ b ∈ (integralClosure A L).toSubring,
      W₂.valuation b < 1 ↔ W₃.valuation b < 1 := by
    intro b hb
    let b' : integralClosure A L := ⟨b, hb⟩
    have hQb : W₂.valuation b < 1 ↔ b' ∈ Q := (hQ b').symm
    rw [hQb, hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hP, vlt, vlt, hW3]
    change (g⁻¹ : L ≃ₐ[K] L) b = 0 ∨ ((g⁻¹ : L ≃ₐ[K] L) b)⁻¹ ∉ W₁ ↔ b = 0 ∨ g.symm b⁻¹ ∉ W₁
    rw [hinv, map_inv₀, map_eq_zero_iff _ g.symm.injective]
  have h23 : ∀ x ∈ W₂, x ∈ W₃ := eqW K A W₂ W₃ hc (fun k hk => by
    have h1 := (hW3 _).mp hk
    rw [AlgEquiv.commutes] at h1
    exact Subring.mem_inf.mpr ⟨h1, ⟨k, rfl⟩⟩)
  have h32 : ∀ x ∈ W₃, x ∈ W₂ := eqW K A W₃ W₂ (fun b hb => (hc b hb).symm)
    (fun k hk => Subring.mem_inf.mpr ⟨(htr k).mpr hk, ⟨k, rfl⟩⟩)
  refine ⟨g, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 := (hW3 _).mp (h23 _ hx); simpa using h1
  · exact h32 _ ((hW3 _).mpr (by simpa using hx))

end S3ValT

theorem valuationSubringsConjugate_holds₂ : ValuationSubringsConjugate₂ :=
  fun K L _ _ _ h W₁ W₂ htr => S3ValT.main K L h W₁ W₂ htr

end K
end PadicSections

end
