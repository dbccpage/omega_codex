import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main02
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace EvaluationHomComap
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
  (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c))
include hc
theorem comap_eq_place_or_eq_top (R : HPlace K L) : (∃ P0 : HPlace k F', R.1.comap (algebraMap F' L) = P0.1) ∨ R.1.comap (algebraMap F' L) = ⊤ := by
  by_cases h : R.1.comap (algebraMap F' L) = ⊤
  · exact Or.inr h
  · refine Or.inl ⟨⟨R.1.comap (algebraMap F' L), fun c => ?_, h⟩, rfl⟩
    rw [ValuationSubring.mem_comap, hc]; exact R.2.1 _
omit hc in
theorem max_comap (R : HPlace K L) (P0 : HPlace k F') (hR : R.1.comap (algebraMap F' L) = P0.1) (y : F') :
    P0.1.valuation y < 1 ↔ R.1.valuation (algebraMap F' L y) < 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  rw [CompositePlace.lt_one_iff P0.1 hy, CompositePlace.lt_one_iff R.1 ((_root_.map_ne_zero _).2 hy), ← map_inv₀, ← hR, ValuationSubring.mem_comap]
theorem const_cm [IsAlgClosed k] (hF : IsFunField k F') (R : HPlace K L) (P0 : HPlace k F')
    (hR : R.1.comap (algebraMap F' L) = P0.1) (U : ValuationSubring K) (hU : ∀ c : k, algebraMap k K c ∈ U) :
    IsCompositePlace U R P0 := by
  intro z
  constructor
  · intro hz
    obtain ⟨c, hcz⟩ := ZeroSetFiniteness.val_ex hF P0 hz
    refine ⟨algebraMap k K c, hU c, ?_⟩
    rw [CompositePlace.val_iff, ← hc, ← map_sub]
    exact (max_comap R P0 hR _).1 hcz
  · rintro ⟨a, -, ha⟩
    have hm : algebraMap F' L z ∈ R.1 := by
      have e : algebraMap F' L z = (algebraMap F' L z - algebraMap K L a) + algebraMap K L a := by ring
      rw [e]; exact add_mem ((R.1.valuation_le_one_iff _).1 ha.le) (R.2.1 a)
    have : z ∈ R.1.comap (algebraMap F' L) := hm
    rwa [hR] at this
end EvaluationHomComap

namespace EvaluationHomComap
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {k K F' L : Type} [Field k] [Field K] [Field F'] [Field L] [Algebra k K] [Algebra k F'] [Algebra K L] [Algebra F' L]
def ev (R : HPlace K L) (hv : ∀ z : F', ∃ a, Val R (algebraMap F' L z) a) (z : F') : K := Classical.choose (hv z)
theorem ev_spec (R : HPlace K L) (hv : ∀ z : F', ∃ a, Val R (algebraMap F' L z) a) (z : F') : Val R (algebraMap F' L z) (ev R hv z) :=
  Classical.choose_spec (hv z)
theorem ev_eq (R : HPlace K L) (hv : ∀ z : F', ∃ a, Val R (algebraMap F' L z) a) {z : F'} {a : K} (h : Val R (algebraMap F' L z) a) :
    ev R hv z = a := CompositePlace.val_uniq R.1 R.2.1 (ev_spec R hv z) h
def evHom (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (R : HPlace K L)
    (hv : ∀ z : F', ∃ a, Val R (algebraMap F' L z) a) : F' →ₐ[k] K where
  toFun := ev R hv
  map_one' := ev_eq R hv (by rw [map_one, ← map_one (algebraMap K L)]; exact CompositePlace.val_const R 1)
  map_mul' x y := ev_eq R hv (by
    rw [CompositePlace.val_iff, map_mul, map_mul]
    exact CompositePlace.val_mul R.1 (CompositePlace.cle R.1 R.2.1 _) (CompositePlace.cle R.1 R.2.1 _) (ev_spec R hv x) (ev_spec R hv y))
  map_zero' := ev_eq R hv (by rw [map_zero, ← map_zero (algebraMap K L)]; exact CompositePlace.val_const R 0)
  map_add' x y := ev_eq R hv (by
    rw [CompositePlace.val_iff, map_add, map_add]; exact CompositePlace.val_add R.1 (ev_spec R hv x) (ev_spec R hv y))
  commutes' c := ev_eq R hv (by rw [hc]; exact CompositePlace.val_const R _)
theorem evHom_apply (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (R : HPlace K L)
    (hv : ∀ z : F', ∃ a, Val R (algebraMap F' L z) a) (z : F') : evHom hc R hv z = ev R hv z := rfl
theorem move_cm (hc : ∀ c, algebraMap F' L (algebraMap k F' c) = algebraMap K L (algebraMap k K c)) (R : HPlace K L)
    (hv : ∀ z : F', ∃ a, Val R (algebraMap F' L z) a) (U : ValuationSubring K) (P : HPlace k F') :
    IsCompositePlace U R P ↔ ∀ z, z ∈ P.1 ↔ evHom hc R hv z ∈ U := by
  constructor
  · intro h z
    rw [h z]
    constructor
    · rintro ⟨a, haU, ha⟩; rw [evHom_apply, ev_eq R hv ha]; exact haU
    · intro hz; exact ⟨_, hz, ev_spec R hv z⟩
  · intro h z
    rw [h z]
    constructor
    · intro hz; exact ⟨_, hz, ev_spec R hv z⟩
    · rintro ⟨a, haU, ha⟩; rw [evHom_apply, ev_eq R hv ha]; exact haU
end EvaluationHomComap
end PadicSections.G.LocalCurveModels
