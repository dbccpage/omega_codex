import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ideleDivisor₂_uniq (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {x : Ide ka K}
    {D D' : B.HDiv ka K} (h : IsIdDiv x D) (h' : IsIdDiv x D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have e := (h V t ht).symm.trans (h' V t ht)
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact zpow_right_injective₀ h0 ht.1.ne e

theorem ideleDivisor₂_eq (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {x : Ide ka K}
    {D : B.HDiv ka K} (h : IsIdDiv x D) : ideleDivisor₂ x = D := by
  have hex : ∃ D, IsIdDiv x D := ⟨D, h⟩
  unfold ideleDivisor₂; rw [dif_pos hex]; exact ideleDivisor₂_uniq hu hex.choose_spec h

theorem ideleDivisor₂_isInv {x : Ide ka K} {D : B.HDiv ka K} (h : IsIdDiv x D) : IsIdDiv x⁻¹ (-D) := by
  intro V t ht
  have e : ((x⁻¹ : Ide ka K) : B.HPlace ka K → Kˣ) V = ((x : B.HPlace ka K → Kˣ) V)⁻¹ := rfl
  rw [e, Units.val_inv_eq_inv_val, map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem ideleDivisor₂_isMul {x y : Ide ka K} {D D' : B.HDiv ka K} (h : IsIdDiv x D) (h' : IsIdDiv y D') :
    IsIdDiv (x * y) (D + D') := by
  intro V t ht
  have e : ((x * y : Ide ka K) : B.HPlace ka K → Kˣ) V =
      (x : B.HPlace ka K → Kˣ) V * (y : B.HPlace ka K → Kˣ) V := rfl
  rw [e, Units.val_mul, map_mul, h V t ht, h' V t ht, Finsupp.add_apply,
    zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem ideleDivisor₂_isPiE {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (E : B.HDiv ka K) :
    IsIdDiv (piE pi E) E := by
  intro V t ht
  have e : ((piE pi E : Ide ka K) : B.HPlace ka K → Kˣ) V = pi V ^ E V := rfl
  rw [e, Units.val_zpow_eq_zpow_val, map_zpow₀, PadicSections.K.RiemannRochSubspace₂.unif_val_eq V (hpi V) ht]

theorem ideleDivisor₂_deg0 : (0 : B.HDiv ka K).deg = 0 := by
  simp [B.HDiv.deg]

end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem ideleDivisor₂_holds : IdeleDivisorProperties := by
  intro l _ ka K _ _ _ d hok
  obtain ⟨-, -, -, -, -, -, -, -, hpi, hx0, -, -, -, hB⟩ := hok
  obtain ⟨hu, -, -, -, hdivex, hdeg0, -, -, hidv⟩ := hB
  have hadd : ∀ x y : Ide ka K, (ideleDivisor₂ (x * y)).deg = (ideleDivisor₂ x).deg + (ideleDivisor₂ y).deg := by
    intro x y
    obtain ⟨Dx, hx⟩ := hidv x
    obtain ⟨Dy, hy⟩ := hidv y
    rw [ideleDivisor₂_eq hu (ideleDivisor₂_isMul hx hy), ideleDivisor₂_eq hu hx, ideleDivisor₂_eq hu hy, PadicSections.K.RiemannRochDimensionChain.deg_add]
  refine ⟨fun x D h => ⟨ideleDivisor₂_eq hu h, ideleDivisor₂_eq hu (ideleDivisor₂_isInv h)⟩, hadd, ?_, ?_⟩
  · rw [basePointIdele, ideleDivisor₂_eq hu (ideleDivisor₂_isPiE hpi _), PadicSections.K.RiemannRochDimensionChain.deg_single _ hx0]
  · intro M h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha⟩ | ⟨hunit, -⟩
      · obtain ⟨Da, hDa⟩ := hdivex (a : K) a.ne_zero
        have hI : IsIdDiv x Da := by
          intro V t ht; rw [ha V]; exact hDa V t ht
        rw [ideleDivisor₂_eq hu hI]; exact hdeg0 _ _ a.ne_zero hDa
      · have hI : IsIdDiv x 0 := by
          intro V t ht; rw [hunit V]; simp
        rw [ideleDivisor₂_eq hu hI]; exact ideleDivisor₂_deg0
    | one =>
      have hI : IsIdDiv (1 : Ide ka K) 0 := by
        intro V t ht; simp
      rw [ideleDivisor₂_eq hu hI]; exact ideleDivisor₂_deg0
    | mul x y _ _ ihx ihy => rw [hadd, ihx, ihy, add_zero]
    | inv x _ ih =>
      obtain ⟨D, hD⟩ := hidv x
      rw [ideleDivisor₂_eq hu hD] at ih
      rw [ideleDivisor₂_eq hu (ideleDivisor₂_isInv hD)]
      have := PadicSections.K.RiemannRochDimensionChain.deg_add D (-D)
      rw [add_neg_cancel, ideleDivisor₂_deg0, ih] at this
      linarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
