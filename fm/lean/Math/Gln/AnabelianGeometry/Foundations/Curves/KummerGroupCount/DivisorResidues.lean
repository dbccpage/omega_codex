import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G

open B

section DivisorResidueHom

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_pow_nsmul₉ {f : F} {D : HDiv k F} (hD : IsDivOf k F f D) (m : ℕ) :
    IsDivOf k F (f ^ m) (m • D) := by
  induction m with
  | zero => simpa using (PadicSections.V.CPDesc_div_one (k := k) (F := F))
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact PadicSections.V.CPDesc_div_mul ih hD

variable (k F) in
noncomputable def unitDivisor (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (f : Fˣ) :
    HDiv k F :=
  Classical.choose (hD f f.ne_zero)

theorem unitDivisor_spec (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (f : Fˣ) :
    IsDivOf k F (f : F) (unitDivisor k F hD f) :=
  Classical.choose_spec (hD f f.ne_zero)

theorem unitDivisor_eq (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {f : Fˣ} {E : HDiv k F}
    (h : IsDivOf k F (f : F) E) : unitDivisor k F hD f = E :=
  PadicSections.V.CPDesc_div_unique hU (unitDivisor_spec hD f) h

theorem unitDivisor_one (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) : unitDivisor k F hD 1 = 0 :=
  unitDivisor_eq hU hD (by simpa using (PadicSections.V.CPDesc_div_one (k := k) (F := F)))

theorem unitDivisor_mul (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (f g : Fˣ) :
    unitDivisor k F hD (f * g) = unitDivisor k F hD f + unitDivisor k F hD g :=
  unitDivisor_eq hU hD (by
    rw [Units.val_mul]; exact PadicSections.V.CPDesc_div_mul (unitDivisor_spec hD f) (unitDivisor_spec hD g))

theorem unitDivisor_pow (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (f : Fˣ) (m : ℕ) :
    unitDivisor k F hD (f ^ m) = m • unitDivisor k F hD f :=
  unitDivisor_eq hU hD (by rw [Units.val_pow_eq_pow_val]; exact isDivOf_pow_nsmul₉ (unitDivisor_spec hD f) m)

variable (k F) in
noncomputable def orderResidueHom (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (S : Finset (HPlace k F)) (n : ℕ) :
    Fˣ →* Multiplicative (S → ZMod n) where
  toFun f := Multiplicative.ofAdd (fun V => ((unitDivisor k F hD f V.1 : ℤ) : ZMod n))
  map_one' := by
    rw [unitDivisor_one hU hD]
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1; funext V; simp
  map_mul' f g := by
    rw [unitDivisor_mul hU hD, ← ofAdd_add]
    congr 1; funext V; simp

theorem orderResidueHom_apply (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (S : Finset (HPlace k F)) (n : ℕ)
    (f : Fˣ) (V : S) :
    Multiplicative.toAdd (orderResidueHom k F hU hD S n f) V = ((unitDivisor k F hD f V.1 : ℤ) : ZMod n) :=
  rfl

theorem unitDivisor_memU (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {S : Finset (HPlace k F)} {n : ℕ}
    {f : Fˣ} : f ∈ twU k F S n ↔ ∀ V, V ∉ S → (n : ℤ) ∣ unitDivisor k F hD f V := by
  constructor
  · intro h
    obtain ⟨D, hDf, hn⟩ := h
    rw [unitDivisor_eq hU hD hDf]; exact hn
  · intro h; exact ⟨_, unitDivisor_spec hD f, h⟩

theorem dvd_unitDivisor_of_nth_power (hU : ∀ V : HPlace k F, ∃ t, IsUnif V t)
    (hD : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) {n : ℕ} {f : Fˣ}
    (hf : f ∈ twPow F n) (V : HPlace k F) : (n : ℤ) ∣ unitDivisor k F hD f V := by
  obtain ⟨u, rfl⟩ := hf
  rw [powMonoidHom_apply, unitDivisor_pow hU hD, Finsupp.smul_apply, nsmul_eq_mul]
  exact dvd_mul_right _ _

end DivisorResidueHom

end G
end PadicSections
