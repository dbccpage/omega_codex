import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.MatrixLieAlgebras.RootSpaces
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.MatrixLieAlgebras.AdjointSpan

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Matrix Submodule Density

namespace Dichotomy
variable {F E G n : Type} [Field F] [Field E] [Algebra F E] [Group G] [Fintype n] [DecidableEq n]

def lieAlgebra (a : G →* Matrix n n E) : Submodule E (Matrix n n E) := (envelope a).toSubmodule.comap ad

variable {a : G →* Matrix n n E} {R : (Matrix n n E)ˣ} {q : n → E}

theorem mem_lieAlgebra {x : Matrix n n E} : x ∈ lieAlgebra a ↔ ad x ∈ envelope a := .rfl

theorem isRational_lieAlgebra {ρ : G → Matrix n n F} (ha : ∀ g, a g = lift R (ρ g)) : IsRational F R (lieAlgebra a) := by
  intro l x hx
  have (b) (hb : b ∈ envelope a) :
      ∃ b' ∈ envelope a, ∀ y : Matrix n n F, b' (lift R y) = lift R (component R l (b (lift R y))) := by
    rw [mem_envelope] at hb
    induction hb using closure_induction with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ hb hc =>
      obtain ⟨⟨b, hb, e⟩, c, hc, e'⟩ := And.intro hb hc
      exact ⟨b + c, add_mem hb hc, by simp [e, e']⟩
    | smul_mem c _ hb =>
      obtain ⟨g, rfl⟩ := hb
      exact ⟨_, Subalgebra.smul_mem _ (conjugation_mem a g) (algebraMap F E (l c)), by simp [ha, ← map_mul]⟩
  obtain ⟨b, hb, e⟩ := this _ hx
  rwa [mem_lieAlgebra, LinearMap.ext_on_range (span_range_lift F R) (f := ad _) (g := b) fun y => by
    simp [e, component_mul_lift, component_lift_mul]]

theorem commutator_mem (h : ∀ g, (fun i j k l => (q i - q j + q k - q l) * (a g i j * a g⁻¹ k l)) ∈
      span E (Set.range fun m i j k l => a m i j * a m⁻¹ k l)) (b) (hb : b ∈ envelope a) :
    ad (diagonal q) * b - b * ad (diagonal q) ∈ envelope a := by
  let Ψ : Module.End E (Matrix n n E) →ₗ[E] n → n → n → n → E :=
    ⟨⟨fun T i j k l => T (single j k 1) i l, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have apply (T i j k l) : Ψ T i j k l = T (single j k 1) i l := rfl
  have injective : Function.Injective Ψ := fun S T e => (stdBasis E n n).ext fun ⟨j, k⟩ => by
    rw [stdBasis_eq_single]
    exact Matrix.ext fun i l => congrArg (· i j k l) e
  have entries (g) : Ψ (conjugation a g) = fun i j k l => a g i j * a g⁻¹ k l := by
    ext i j k l
    simp [apply, mul_apply, single_apply, ite_and]
  have root (j k) : ad (diagonal q) (single j k 1) = (q j - q k) • single j k 1 := by
    ext i l
    by_cases e : j = i ∧ k = l <;> simp [e]
  have weight (T) : Ψ (ad (diagonal q) * T - T * ad (diagonal q)) =
      fun i j k l => (q i - q j + q k - q l) * Ψ T i j k l := by
    ext i j k l
    simp only [apply, LinearMap.sub_apply, Module.End.mul_apply, root, map_smul]
    simp only [ad_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [mem_envelope] at hb ⊢
  refine (span_le (p := (span E (Set.range (conjugation a))).comap
    (LinearMap.mulLeft E (ad (diagonal q)) - .mulRight E (ad (diagonal q))))).2 (Set.range_subset_iff.2 fun g => ?_) hb
  rw [SetLike.mem_coe, mem_comap, ← apply_mem_span_image_iff_mem_span injective]
  simpa only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, weight, ← Set.range_comp',
    entries] using h g

variable [CharZero E] [Nonempty n]

theorem isGeneric (rows : ∀ (v : n → F) i, (R.val *ᵥ (algebraMap F E ∘ v)) i = 0 → v = 0)
    (diag : ∀ x : Matrix n n F, x.trace = 0 → (lift R x).IsDiag → x = 0) : IsGeneric F R where
  eq_zero {y} i h := Matrix.ext fun k j => by
    have : (lift R y * R.val) i j = 0 := by simp [mul_apply, h]
    rw [lift_apply, Units.inv_mul_cancel_right] at this
    exact congrFun (rows (y · j) i this) k
  eq_smul {y} h := by
    have := (algebraMap F E).charZero
    exact ⟨y.trace / Fintype.card n, sub_eq_zero.1 (diag _ (by simp) fun i j ne => by simp [h ne, ne])⟩

theorem isDiag_or_ad_mem (hR : IsGeneric F R) (rational : IsRational F R (lieAlgebra a)) (hq : IsSidonFamily q)
    (stable : ∀ b ∈ envelope a, ad (diagonal q) * b - b * ad (diagonal q) ∈ envelope a) :
    (∀ g, (a g).IsDiag) ∨ ∀ i j, i ≠ j → ad (single i j 1) ∈ envelope a := by
  refine (scalar_or_single_mem hR (isGraded_of_isSidonFamily hq fun x hx => ?_) rational fun x hx y hy => ?_).imp_left
    fun scalar g i j ne => ?_
  · rw [mem_lieAlgebra, ad_commutator]
    exact stable _ hx
  · rw [mem_lieAlgebra, ad_commutator]
    exact sub_mem ((envelope a).mul_mem hx hy) ((envelope a).mul_mem hy hx)
  have left : a g⁻¹ * a g = 1 := by simp [← map_mul]
  have right : a g * a g⁻¹ = 1 := by simp [← map_mul]
  obtain ⟨c, hc⟩ := scalar (diagonal q - a g * diagonal q * a g⁻¹) <| mem_lieAlgebra.2 <| by
    convert mul_mem (stable _ (conjugation_mem a g)) (conjugation_mem a g⁻¹) using 1
    refine LinearMap.ext fun x => ?_
    simp only [map_sub, LinearMap.sub_apply, Module.End.mul_apply, ad_apply, conjugation_apply, inv_inv, mul_assoc,
      ← mul_assoc (a g) (a g⁻¹), right, one_mul, mul_one]
  obtain rfl : c = 0 := by simpa [trace_mul_cycle (a g), left] using congrArg trace hc
  have : q i * a g i j - a g i j * q j = 0 := by
    simpa [sub_mul, mul_assoc, left] using congrArg (fun x => (x * a g) i j) hc.symm
  refine eq_zero_of_ne_zero_of_mul_left_eq_zero (x := q i - q j) (fun e => ne ?_) (by linear_combination this)
  exact or_self_iff.1 (hq i j j j (by linear_combination e))

end Dichotomy

open Dichotomy in
theorem torusDichotomy : TorusDichotomy := by
  intro F E G _ _ _ _ _ r ρ R q det hq
  obtain ⟨R, rfl⟩ := R.isUnit_iff_isUnit_det.2 det.isUnit
  rw [← coe_units_inv]
  intro rows diag stable
  obtain _ | _ := subsingleton_or_nontrivial (Fin r)
  · refine .inl fun g => ⟨(ρ g).trace, Matrix.ext fun i j => ?_⟩
    simp [Subsingleton.elim j i, trace, Fintype.sum_subsingleton _ i]
  let a : G →* Matrix (Fin r) (Fin r) E := (lift R).toMonoidHom.comp ρ
  have ha (g) : a g = lift R (ρ g) := rfl
  have hR := isGeneric rows diag
  refine (isDiag_or_ad_mem hR (isRational_lieAlgebra ha) hq (commutator_mem stable)).imp
    (fun h g => hR.eq_smul (h g)) fun h => ?_
  obtain ⟨g, hg, gram⟩ := hasGram_of_ad_mem a h
  refine ⟨g, hg, ?_⟩
  rw [← map_ne_zero (algebraMap F E), RingHom.map_det]
  refine ne_of_eq_of_ne (congrArg _ (Matrix.ext fun i j => ?_)) gram
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, adjoint, ha, trace_lift]
  rw [map_sub, map_one, map_mul]

end MainClauses.AnabelianReciprocity.ProP.Two
