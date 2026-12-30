import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusExponent

noncomputable section

namespace PadicSections
namespace G

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem act_eq_of_forall_mem_iff (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (hP : ∀ b, σ b ∈ w ↔ b ∈ w) :
    HE.act σ w = w := by
  ext b
  unfold HE.act
  rw [ValuationSubring.mem_comap]
  have := hP (σ.symm b)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem apply_mem_iff_of_act_eq (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (h : HE.act σ w = w) :
    ∀ b, σ b ∈ w ↔ b ∈ w := by
  intro b
  have e : σ b ∈ HE.act σ w ↔ b ∈ w := by
    unfold HE.act
    rw [ValuationSubring.mem_comap]
    simp
  rw [h] at e
  exact e

theorem inv_apply_mem_iff_of_apply_mem_iff {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hP : ∀ b, σ b ∈ w ↔ b ∈ w) :
    ∀ b, σ⁻¹ b ∈ w ↔ b ∈ w := by
  intro b
  have := hP (σ⁻¹ b)
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
  exact this.symm

theorem mul_apply_mem_iff₂ {σ τ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : ∀ b, σ b ∈ w ↔ b ∈ w)
    (hτ : ∀ b, τ b ∈ w ↔ b ∈ w) : ∀ b, (σ * τ) b ∈ w ↔ b ∈ w := by
  intro b
  rw [AlgEquiv.mul_apply, hσ, hτ]

theorem pow_apply_mem_iff {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : ∀ b, σ b ∈ w ↔ b ∈ w) (i : ℕ) :
    ∀ b, (σ ^ i) b ∈ w ↔ b ∈ w := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; exact mul_apply_mem_iff₂ ih hσ

theorem pow_apply_eq_self_of_fixed {σ : HE.GK K} {x : HE.Cl K} (h : σ x = x) (i : ℕ) : (σ ^ i) x = x := by
  have hs : σ ∈ MulAction.stabilizer (HE.GK K) x := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h
  have := pow_mem hs i
  rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this

theorem inv_apply_eq_self_of_fixed {σ : HE.GK K} {x : HE.Cl K} (h : σ x = x) : σ⁻¹ x = x := by
  have := congrArg (σ⁻¹ : HE.GK K) h
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this
  exact this.symm

theorem tame_inertia_root_of_uniformiser_second_part (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (t : HE.Cl K) (m : ℕ)
    (hm : ¬ p ∣ m) (hu : IsUniformiserOfSubfield F.toSubfield w (t ^ m))
    (hI : ∀ g : HE.GK K, HE.InertAt g w ↔ HE.act g w = w ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c)
    (hT1 : ∀ ζ : HE.Cl K, ζ ^ m = 1 → ∃ i ∈ F.fixingSubgroup, HE.InertAt i w ∧ i t = ζ * t) :
    ∀ a g, g ∈ F.fixingSubgroup → HE.Fr p g w a → (∀ c : HE.Cl K, c ^ p ^ a = c → c ∈ F) → ∃ g₀ ∈ F.fixingSubgroup, g₀ t = t ∧ HE.Fr p g₀ w a ∧
    ∀ c : HE.Cl K, g₀ c = c → (∀ i ∈ F.fixingSubgroup, i t = t → HE.InertAt i w → i c = c) → ∀ h ∈ F.fixingSubgroup, h t = t → HE.act h w = w → h c = c := by
  intro a g hgF hFr hconst
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht0 : t ≠ 0 := by
    rintro rfl; exact hu.2.1 (zero_pow hm0)
  have htm : t ^ m ∈ F := hu.1
  have hgfix : ∀ x ∈ F, g x = x := (IntermediateField.mem_fixingSubgroup_iff F g).1 hgF
  set ζ := g t / t with hζ
  have hζm : ζ ^ m = 1 := by
    rw [hζ, div_pow, ← map_pow, hgfix _ htm, div_self (pow_ne_zero _ ht0)]
  have hgt : g t = ζ * t := by rw [hζ, div_mul_cancel₀ _ ht0]
  obtain ⟨i, hiF, hiI, hit⟩ := hT1 ζ⁻¹ (by rw [inv_pow, hζm, inv_one])
  have hiζ : i ζ = ζ := inertia_fixes_constant hiI (rootOfUnity_mem_constants₂ hm hζm)
  have hζ0 : ζ ≠ 0 := by rintro h0; rw [h0, zero_pow hm0] at hζm; exact zero_ne_one hζm
  have hFr0 : HE.Fr p (i * g) w a := by
    refine ⟨hFr.1, fun b => ?_, fun b hb => ?_⟩
    · rw [AlgEquiv.mul_apply, hiI.1, hFr.2.1]
    · rw [AlgEquiv.mul_apply]
      have e : i (g b) - b ^ p ^ a = (i (g b) - g b) + (g b - b ^ p ^ a) := by ring
      rw [e]
      exact Valuation.map_add_lt _ (hiI.2 _ ((hFr.2.1 b).2 hb)) (hFr.2.2 b hb)
  refine ⟨i * g, mul_mem hiF hgF, ?_, hFr0, ?_⟩
  · rw [AlgEquiv.mul_apply, hgt, map_mul, hiζ, hit, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  intro c hg₀c hIc h hhF hht hhw
  set g₀ := i * g with hg₀
  have hhfix : ∀ x ∈ F, h x = x := (IntermediateField.mem_fixingSubgroup_iff F h).1 hhF
  obtain ⟨ρ, hρ, hρk⟩ := powLimit_lim g₀ h a hFr.1 (fun x hx => frobenius_apply_constant hFr0 hx)
    (fun x hx => hhfix x (hconst x hx))
  have hρF : ρ ∈ F.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨j, hj⟩ := hρ x
    rw [hj]
    have := pow_mem (mul_mem hiF hgF) j
    exact (IntermediateField.mem_fixingSubgroup_iff F _).1 this x hx
  have hfixρ : ∀ x, g₀ x = x → ρ x = x := by
    intro x hx
    obtain ⟨j, hj⟩ := hρ x
    rw [hj, pow_apply_eq_self_of_fixed hx]
  have hg₀t : g₀ t = t := by
    rw [hg₀, AlgEquiv.mul_apply, hgt, map_mul, hiζ, hit, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  have hPρ : ∀ b, ρ b ∈ w ↔ b ∈ w := by
    intro b
    obtain ⟨j, hj⟩ := hρ b
    rw [hj]
    exact pow_apply_mem_iff hFr0.2.1 j b
  set δ := ρ⁻¹ * h with hδ
  have hδF : δ ∈ F.fixingSubgroup := mul_mem (inv_mem hρF) hhF
  have hδt : δ t = t := by
    rw [hδ, AlgEquiv.mul_apply, hht, inv_apply_eq_self_of_fixed (hfixρ t hg₀t)]
  have hδI : HE.InertAt δ w := by
    rw [hI]
    refine ⟨act_eq_of_forall_mem_iff δ w (mul_apply_mem_iff₂ (inv_apply_mem_iff_of_apply_mem_iff hPρ) (apply_mem_iff_of_act_eq h w hhw)), ?_⟩
    intro c' hc'
    rw [hδ, AlgEquiv.mul_apply, ← hρk c' hc', ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hδc := hIc δ hδF hδt hδI
  have e : h = ρ * δ := by rw [hδ, mul_inv_cancel_left]
  rw [e, AlgEquiv.mul_apply, hδc, hfixρ c hg₀c]

end G
end PadicSections
