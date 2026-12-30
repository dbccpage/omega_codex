import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.BasisLift
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.ProjectiveRange

noncomputable section

namespace PadicSections
namespace G
namespace BasisInduction

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem step (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel) (Sl : Set Sg)
    (e : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (hF : IdempotentCornerMaps.IsWordEndomorphismFamily Md Sl e)
    (hid : ∀ κ, e κ * e κ = e κ) (κ : ℕ) (hκ : 1 ≤ κ) {n : ℕ}
    (b : Module.Basis (Fin n) (PowerQuotientRing W p κ) (LinearMap.range (e κ))) :
    ∃ b' : Module.Basis (Fin n) (PowerQuotientRing W p (κ + 1)) (LinearMap.range (e (κ + 1))),
      ∀ i, Md.ps κ ((b' i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b i : Md.L κ) : Md.A κ) := by
  obtain ⟨u, hu, -, hag⟩ := hF (κ + 1)
  have he0 : ∀ x, (e κ x : Md.A κ) = Md.ModelWordOperator κ u x := hag κ (by omega)
  have he1 : ∀ x, (e (κ + 1) x : Md.A (κ + 1)) = Md.ModelWordOperator (κ + 1) u x := hag (κ + 1) le_rfl
  have := IdempotentRangeProjective.proj Md hAx (κ + 1) (e (κ + 1)) (hid _)
  obtain ⟨-, -, -, hsm, -, hst⟩ := hAx
  obtain ⟨hmaps, hsurj, hkern⟩ := hst κ u hu
  have ms0 := IdempotentRangeProjective.mem_stab Md κ u (e κ) he0 (hid κ)
  have ms1 := IdempotentRangeProjective.mem_stab Md (κ + 1) u (e (κ + 1)) he1 (hid (κ + 1))
  have inj0 : ∀ a c : LinearMap.range (e κ),
      ((a : Md.L κ) : Md.A κ) = ((c : Md.L κ) : Md.A κ) → a = c :=
    fun a c h => Subtype.ext (Subtype.ext h)
  have inj1 : ∀ a c : LinearMap.range (e (κ + 1)),
      ((a : Md.L (κ + 1)) : Md.A (κ + 1)) = ((c : Md.L (κ + 1)) : Md.A (κ + 1)) → a = c :=
    fun a c h => Subtype.ext (Subtype.ext h)
  have hin1 : ∀ x : LinearMap.range (e (κ + 1)),
      ((x : Md.L (κ + 1)) : Md.A (κ + 1)) ∈ StabOn (Md.ModelWordOperator (κ + 1) u) (Md.L (κ + 1)) := by
    intro x; obtain ⟨y, hy⟩ := x.2; exact (ms1 _).mpr ⟨y, by rw [hy]⟩
  have hmem : ∀ x : LinearMap.range (e (κ + 1)), ∃ y : Md.L κ,
      (e κ y : Md.A κ) = Md.ps κ ((x : Md.L (κ + 1)) : Md.A (κ + 1)) :=
    fun x => (ms0 _).mp (hmaps (hin1 x))
  choose g hg using hmem
  let ψf : LinearMap.range (e (κ + 1)) → LinearMap.range (e κ) :=
    fun x => ⟨e κ (g x), LinearMap.mem_range_self _ _⟩
  have key : ∀ x, ((ψf x : Md.L κ) : Md.A κ) = Md.ps κ ((x : Md.L (κ + 1)) : Md.A (κ + 1)) :=
    fun x => hg x
  let ψ : LinearMap.range (e (κ + 1)) →+ LinearMap.range (e κ) :=
    { toFun := ψf
      map_zero' := inj0 _ _ (by rw [key]; simp)
      map_add' := fun x y => inj0 _ _ (by
        rw [key]; push_cast; rw [map_add, key, key]) }
  have hψ : ∀ (c : PowerQuotientRing W p (κ + 1)) x, ψ (c • x) = red W p κ c • ψ x := by
    intro c x
    refine inj0 _ _ ?_
    show ((ψf (c • x) : Md.L κ) : Md.A κ) = _
    rw [key, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul, Submodule.coe_smul]
    rw [hsm]
    show _ = red W p κ c • ((ψf x : Md.L κ) : Md.A κ)
    rw [key]
  have hψs : Function.Surjective ψ := by
    intro z
    have hz : ((z : Md.L κ) : Md.A κ) ∈ StabOn (Md.ModelWordOperator κ u) (Md.L κ) := by
      obtain ⟨y, hy⟩ := z.2; exact (ms0 _).mpr ⟨y, by rw [hy]⟩
    obtain ⟨a, ha, hpa⟩ := hsurj hz
    obtain ⟨y, rfl⟩ := (ms1 a).mp ha
    refine ⟨⟨e (κ + 1) y, LinearMap.mem_range_self _ _⟩, inj0 _ _ ?_⟩
    show ((ψf _ : Md.L κ) : Md.A κ) = _
    rw [key]; exact hpa
  have hk : ∀ x, ψ x = 0 →
      ∃ y, x = (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) • y := by
    intro x hx
    have h0 : Md.ps κ ((x : Md.L (κ + 1)) : Md.A (κ + 1)) = 0 := by
      rw [← key]; show (((ψ x : LinearMap.range (e κ)) : Md.L κ) : Md.A κ) = 0; rw [hx]; rfl
    obtain ⟨a, ha, hxa⟩ := (hkern _ (hin1 x)).mp h0
    obtain ⟨y, rfl⟩ := (ms1 a).mp ha
    refine ⟨⟨e (κ + 1) y, LinearMap.mem_range_self _ _⟩, inj1 _ _ ?_⟩
    rw [hxa]; rfl
  have hf : Function.Surjective (red W p κ) := by
    intro c
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ w, Ideal.Quotient.factor_mk _ _⟩
  have ht : (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) *
      Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← pow_add]
    exact pow_dvd_pow p (by omega)
  have hker : ∀ c : PowerQuotientRing W p (κ + 1), red W p κ c = 0 →
      ∃ d, c = Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) * d := by
    intro c hc
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective c
    have : Ideal.Quotient.mk (Ideal.span {p ^ κ}) w = 0 := by
      rw [← hc]; exact (Ideal.Quotient.factor_mk _ _).symm
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    obtain ⟨v, rfl⟩ := this
    exact ⟨Ideal.Quotient.mk _ v, (map_mul _ _ _)⟩
  obtain ⟨b', hb'⟩ := BasisLifting.lift_basis (red W p κ) hf _ ht hker ψ hψ hψs hk b
  refine ⟨b', fun i => ?_⟩
  rw [← key]
  exact congrArg (fun z : LinearMap.range (e κ) => ((z : Md.L κ) : Md.A κ)) (hb' i)

end BasisInduction
end G
end PadicSections
