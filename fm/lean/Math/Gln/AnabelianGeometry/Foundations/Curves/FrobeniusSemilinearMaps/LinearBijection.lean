import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.StableSpaceStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.PsiOnDecomposition

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt]

def T0L [Finite k0] (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (hD : ∀ t, D.si t = t ^ Nat.card k0) (n : ℕ) (w : Kt) :
    Kt →ₗ[k0] Kt where
  toFun := T0 D n w
  map_add' a b := by
    simp only [T0, mul_add]
    exact DecompositionPsiAdditivity.psi_add D _ _
  map_smul' a c := by
    letI := Fintype.ofFinite k0
    have ha : D.si (algebraMap k0 Kt a) = algebraMap k0 Kt a := by
      rw [hD, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    simp only [T0, RingHom.id_apply, Algebra.smul_def]
    rw [mul_left_comm, ← ha, DecompositionPsiAdditivity.psi_frobenius_mul₂, ha]

theorem linearT0_apply [Finite k0] (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (hD : ∀ t, D.si t = t ^ Nat.card k0) (n : ℕ)
    (w c : Kt) : T0L D hD n w c = T0 D n w c := rfl

theorem bijOn_image {X Y : Type} {g : X → Y} (hg : Function.Injective g) {φ : X → X} {f : Y → Y}
    (hc : ∀ x, f (g x) = g (φ x)) {s : Set X} (hb : Set.BijOn φ s s) : Set.BijOn f (g '' s) (g '' s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, hb.mapsTo hx, (hc x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hc, hc] at h
    rw [hb.injOn hx hx' (hg h)]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := hb.surjOn hx
    exact ⟨g x', ⟨x', hx', rfl⟩, hc x'⟩

end InverseFrobeniusLinearOrders
end G
end PadicSections
