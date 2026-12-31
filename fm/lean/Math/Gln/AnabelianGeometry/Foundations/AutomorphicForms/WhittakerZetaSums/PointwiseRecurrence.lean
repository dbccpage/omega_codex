import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.NormalisedSums
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem hDiv_deg_single (v : B.HPlace ka K) (k : ℤ) : B.HDiv.deg (Finsupp.single v k) = k * v.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem piE_add₂ (pi : B.HPlace ka K → Kˣ) (E E' : B.HDiv ka K) :
    piE pi (E + E') = piE pi E * piE pi E' := by
  apply Subtype.ext
  funext w
  simp only [piE, Subgroup.coe_mul, Pi.mul_apply, Finsupp.add_apply, zpow_add]

theorem char_piE_add_single (pi : B.HPlace ka K → Kˣ) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (F : B.HDiv ka K) (v : B.HPlace ka K) :
    (ch (piE pi (F + Finsupp.single v 1)) : PadicAlgCl l) =
      (ch (piE pi F) : PadicAlgCl l) * (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) := by
  rw [piE_add₂, map_mul, Units.val_mul]

theorem isHeckeMultiplicative_eq_sub_single_mul {la : B.HDiv ka K → PadicAlgCl l} (hla : IsHeckeMultiplicative la) (E : B.HDiv ka K)
    (v : B.HPlace ka K) : la E = la (E - Finsupp.single v (E v)) * la (Finsupp.single v (E v)) := by
  by_cases hk : E v = 0
  · rw [hk, Finsupp.single_zero, sub_zero, hla.1, mul_one]
  · have hd : Disjoint (E - Finsupp.single v (E v)).support (Finsupp.single v (E v)).support := by
      rw [Finset.disjoint_left]
      intro w hw hw'
      rw [Finsupp.mem_support_iff] at hw
      have : w = v := by
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hw') (Finsupp.single_eq_of_ne hne)
      subst this
      exact hw (by simp)
    have := hla.2.1 _ _ hd
    rwa [sub_add_cancel] at this

theorem prod_placeWeightAtOrder_sub_single (T : Finset (B.HPlace ka K)) (v : B.HPlace ka K) (hvT : v ∉ T)
    (E : B.HDiv ka K) (k : ℤ) :
    ∏ w ∈ T, (placeWeightAtOrder w ((E - Finsupp.single v k) w) : PadicAlgCl l) = ∏ w ∈ T, placeWeightAtOrder w (E w) := by
  refine Finset.prod_congr rfl fun w hw => ?_
  have hne : w ≠ v := fun h => hvT (h ▸ hw)
  rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero]

end FunctionFieldLFunctionRoots
end G
end PadicSections

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def weightedDivisorSummand (pi : B.HPlace ka K → Kˣ) (la : B.HDiv ka K → PadicAlgCl l)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (T : Finset (B.HPlace ka K)) (E : B.HDiv ka K) :
    PadicAlgCl l :=
  la E * (ch (piE pi E) : PadicAlgCl l) * ∏ w ∈ T, placeWeightAtOrder w (E w)

theorem whittakerZeta_pointwise_recurrence {la : B.HDiv ka K → PadicAlgCl l} (hla : IsHeckeMultiplicative la) (pi : B.HPlace ka K → Kˣ)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (T : Finset (B.HPlace ka K)) (v : B.HPlace ka K)
    (hvT : v ∉ T) (E : B.HDiv ka K) (hE : 0 ≤ E v) :
    weightedDivisorSummand pi la ch T E * placeWeightAtOrder v (E v) =
      -weightedDivisorSummand pi la ch T E +
        ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) * la (Finsupp.single v 1) *
          (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) *
          (if 1 ≤ E v then weightedDivisorSummand pi la ch T (E - Finsupp.single v 1) else 0) -
        ((Nat.card ka ^ v.deg : ℕ) : PadicAlgCl l) ^ 2 *
          (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) ^ 2 *
          (if 2 ≤ E v then weightedDivisorSummand pi la ch T (E - Finsupp.single v 2) else 0) := by
  unfold weightedDivisorSummand
  rw [prod_placeWeightAtOrder_sub_single T v hvT E 1, prod_placeWeightAtOrder_sub_single T v hvT E 2]
  by_cases h0 : E v = 0
  · rw [h0]; simp [placeWeightAtOrder]
  by_cases h1 : E v = 1
  · have hs : la E = la (E - Finsupp.single v 1) * la (Finsupp.single v 1) := by
      have := isHeckeMultiplicative_eq_sub_single_mul hla E v; rwa [h1] at this
    have hc : (ch (piE pi E) : PadicAlgCl l) =
        (ch (piE pi (E - Finsupp.single v 1)) : PadicAlgCl l) *
          (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) := by
      rw [← char_piE_add_single, sub_add_cancel]
    rw [h1, if_pos le_rfl, if_neg (by norm_num), placeWeightAtOrder, if_neg one_ne_zero, hs, hc]
    ring
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ E v - 2 by omega)
  have hk : E v = (n : ℤ) + 2 := by omega
  have hs : la E = la (E - Finsupp.single v ((n : ℤ) + 2)) * la (Finsupp.single v ((n : ℤ) + 2)) := by
    have := isHeckeMultiplicative_eq_sub_single_mul hla E v; rwa [hk] at this
  have hs1 : la (E - Finsupp.single v 1) =
      la (E - Finsupp.single v ((n : ℤ) + 2)) * la (Finsupp.single v ((n : ℤ) + 1)) := by
    have := isHeckeMultiplicative_eq_sub_single_mul hla (E - Finsupp.single v 1) v
    have e0 : (E - Finsupp.single v 1 : B.HDiv ka K) v = (n : ℤ) + 1 := by
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, hk]; ring
    have e1 : E - Finsupp.single v 1 - Finsupp.single v ((n : ℤ) + 1) =
        E - Finsupp.single v ((n : ℤ) + 2) := by
      rw [sub_sub, ← Finsupp.single_add]; congr 2; ring
    rwa [e0, e1] at this
  have hs2 : la (E - Finsupp.single v 2) =
      la (E - Finsupp.single v ((n : ℤ) + 2)) * la (Finsupp.single v (n : ℤ)) := by
    have := isHeckeMultiplicative_eq_sub_single_mul hla (E - Finsupp.single v 2) v
    have e0 : (E - Finsupp.single v 2 : B.HDiv ka K) v = (n : ℤ) := by
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, hk]; ring
    have e1 : E - Finsupp.single v 2 - Finsupp.single v (n : ℤ) =
        E - Finsupp.single v ((n : ℤ) + 2) := by
      rw [sub_sub, ← Finsupp.single_add]; congr 2; ring
    rwa [e0, e1] at this
  have hr := hla.2.2 v n
  have hc1 : (ch (piE pi E) : PadicAlgCl l) =
      (ch (piE pi (E - Finsupp.single v 1)) : PadicAlgCl l) *
        (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) := by
    rw [← char_piE_add_single, sub_add_cancel]
  have hc2 : (ch (piE pi (E - Finsupp.single v 1)) : PadicAlgCl l) =
      (ch (piE pi (E - Finsupp.single v 2)) : PadicAlgCl l) *
        (ch (piE pi (Finsupp.single v 1)) : PadicAlgCl l) := by
    rw [← char_piE_add_single]
    congr 3
    rw [sub_add, ← Finsupp.single_sub]; norm_num
  rw [hk, if_pos (by omega), if_pos (by omega), placeWeightAtOrder, if_neg (by omega), hs, hs1, hs2, hr, hc1, hc2]
  ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
