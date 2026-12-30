import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.CocycleValues
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Lines Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A k ν ι κ : Type} [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [Fintype κ] [DecidableEq κ] {S T Z : Set (Place p)} {Q : ι → Marked p} {q : Marked p}
  {W : MatRep K.toSubgroup ν k} {e : Fin (2 * half K ν) → Chain K k ν} {ℓ : ι → ν → k}
  {H : Subgroup K.toSubgroup} {γ τ : K.toSubgroup} {l : ν → k}
open Density

theorem span_top {G X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] (f : X ≃ₗ[k] Y) {x : G → X} {y : G → Y}
    (hx : Submodule.span k (Set.range x) = ⊤) (h : ∀ g, ∃ (g' : G) (u : kˣ), y g' = u • f (x g)) : Submodule.span k (Set.range y) = ⊤ := by
  rw [eq_top_iff, ← f.range, LinearMap.range_eq_map, ← hx, Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', u, e⟩ := h g
  exact (Submodule.smul_mem_iff' _ u).1 (Submodule.subset_span ⟨g', e⟩)

variable (h : Adapted A W S H γ τ l)
include h

theorem nonempty : Nonempty ν := by
  obtain ⟨e, he, -⟩ := h.line.exists_fixed
  by_contra! H; simp at he

theorem scalar : ∃ a : k, a ≠ 0 ∧ ¬ IsOfFinOrder a ∧ W τ = a • 1 ∧ W.tate A τ = a⁻¹ • 1 := by
  obtain ⟨h1, a, h2, h3⟩ := h.scalar
  have := nonempty h
  have e : a • W τ⁻¹ = 1 := by rw [← smul_one_mul, ← h2, ← map_mul, mul_inv_cancel, map_one]
  have h0 : a ≠ 0 := by rintro rfl; simp at e
  exact ⟨a, h0, h3, h2, by simp [MatRep.tate_apply, epsChar_eq_one h1, (eq_inv_smul_iff₀ h0).2 e]⟩

theorem adapted_tate {l' : ν → k} (h1 : l ⬝ᵥ l' = 1) (h2 : W γ *ᵥ l' = l') : Adapted A (W.tate A) S H γ τ l' where
  toRegular := ⟨h.odd, h.complex, h.level, h.tame, h.totReg.tate.rep, span_top (transposeLinearEquiv ν ν k k) h.spans
    fun g => ⟨g⁻¹, epsChar _ A k g⁻¹, by rw [MatRep.tate_apply, inv_inv]; rfl⟩, h.totReg.tate.inv⟩
  normal := h.normal
  closed := h.closed
  inertia := h.inertia
  central := h.central
  eps_γ := h.eps_γ
  triv g hg := ⟨by simp [MatRep.tate_apply, (h.triv _ (inv_mem hg)).1, epsChar_eq_one (h.triv g hg).2], (h.triv g hg).2⟩
  scalar := let ⟨a, _, o, _, e⟩ := scalar h; ⟨h.scalar.1, _, e, by simpa [isOfFinOrder_iff_pow_eq_one] using o⟩
  line := by
    rw [MatRep.tate_apply, epsChar_eq_one h.eps_γ, Units.val_one, one_smul]
    exact h.line.dual (by simp [← map_mul]) h1 h2

theorem sah_adaptedPoint : SahLemmaHypotheses W.lin H := by
  obtain ⟨-, a, hz, ha⟩ := h.scalar
  have e : ∀ g, W.lin g = toLin' (W g) := fun _ => rfl
  refine ⟨h.normal, fun g hg => by rw [e, (h.triv g hg).1, toLin'_one]; rfl,
    span_top toLin' h.spans fun g => ⟨g, 1, by rw [e, one_smul]⟩, τ, h.central, ?_⟩
  have := (sub_ne_zero.2 fun e : a = 1 => ha (e ▸ .one)).isUnit.map (algebraMap k (Module.End k (ν → k)))
  rw [map_sub, map_one] at this
  rw [e, hz, map_smul, toLin'_one]; exact this

theorem sah_tateDual : SahLemmaHypotheses (W.tate A).lin H := let ⟨_, a, b⟩ := h.line.exists_fixed; sah_adaptedPoint (adapted_tate h a b)

theorem distinct : (Distinct fun b => (cond b W (W.tate A)).lin) ∧ FrobeniusFree fun b => (cond b W (W.tate A)).lin := by
  obtain ⟨a, h0, ha, h1, h2⟩ := scalar h
  have := nonempty h
  have e : ∀ b v, (cond b W (W.tate A)).lin τ v = cond b a a⁻¹ • v := by rintro (_ | _) v <;> simp [h1, h2, smul_mulVec]
  refine ⟨fun i j f hf => ?_, .of_scalar (z := τ) h0 ha (Bool.rec (.inr (e _)) (.inl (e _)))⟩
  have hf := hf τ 1
  rw [e, e, map_smul] at hf
  have hf := smul_left_injective k (f.map_ne_zero_iff.2 one_ne_zero) hf
  have n : a ≠ a⁻¹ := fun e => ha (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [sq]; nth_rw 2 [e]; exact mul_inv_cancel₀ h0⟩)
  cases i <;> cases j
  exacts [rfl, (n hf.symm).elim, (n hf).elim, rfl]

end ArtinSoluble.L.Rep.Point
