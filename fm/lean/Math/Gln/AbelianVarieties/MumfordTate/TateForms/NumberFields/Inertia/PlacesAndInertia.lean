import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.InertiaLift

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_place {L : IntermediateField ℚ ℂ} [NumberField L] (P : Ideal (𝓞 L)) [P.IsMaximal] :
    ∃ (q : ℕ) (_ : Fact q.Prime) (ι : Qb →+* PadicAlgCl q), (q : 𝓞 L) ∈ P ∧
      ∀ (x : 𝓞 L) (y : Qb), (y : ℂ) = (x : L) → (x ∈ P ↔ ‖ι y‖ < 1) := lmC5_place P

theorem exists_inert_lift {L : IntermediateField ℚ ℂ} [NumberField L] {q : ℕ} [Fact q.Prime]
    (ι : Qb →+* PadicAlgCl q) (τ : L ≃+* L)
    (h : ∀ (x : 𝓞 L) (y y' : Qb), (y : ℂ) = (x : L) → (y' : ℂ) = τ x → ‖ι y' - ι y‖ < 1) :
    ∃ σ : ℂ ≃+* ℂ, Inert ι σ ∧ ∀ x : L, σ x = τ x := lmC5_lift ι τ h

theorem exists_comp_eq {q : ℕ} [Fact q.Prime] (ι ι' : Qb →+* PadicAlgCl q) :
    ∃ τ : Qb ≃+* Qb, ∀ x, ι' x = ι (τ x) := by
  choose t ht using lmC5_range ι ι'
  have hinj := ι.injective
  let tr : Qb →+* Qb :=
    { toFun := t
      map_one' := hinj (by rw [ht, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [ht, map_mul, map_mul, ht, ht])
      map_zero' := hinj (by rw [ht, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [ht, map_add, map_add, ht, ht]) }
  have hbij : Function.Bijective tr := by
    refine ⟨fun a b hab => ι'.injective ((ht a).symm.trans ((congrArg ι hab).trans (ht b))),
      fun w => ?_⟩
    obtain ⟨y, hy⟩ := lmC5_range ι' ι w
    exact ⟨y, hinj ((ht y).trans hy)⟩
  exact ⟨RingEquiv.ofBijective tr hbij, fun x => (ht x).symm⟩

theorem Inert.pow {q : ℕ} [Fact q.Prime] {ι : Qb →+* PadicAlgCl q} {σ : ℂ ≃+* ℂ} (h : Inert ι σ)
    (k : ℕ) : Inert ι (σ ^ k) := by
  induction k with
  | zero =>
    intro x y hy _
    have hyx : y = x := Subtype.ext (by simpa using hy)
    subst hyx
    simp
  | succ k ih =>
    intro x y hy hx
    rw [pow_succ] at hy
    let z : Qb := lmC5_res σ x
    have h1 := h x z rfl hx
    have hzn : ‖ι z‖ ≤ 1 := by
      have e : ι z = ι x + (ι z - ι x) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx h1.le)
    have h2 := ih z y (by rw [hy]; rfl) hzn
    have e : ι y - ι x = (ι y - ι z) + (ι z - ι x) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 h1)

end MumfordTateTateForms
