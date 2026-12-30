import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om : Type u} [Field Om]

def HyperellipticDefiningPoly (f : Om[X]) : (RatFunc Om)[X] := X ^ 2 - C (algebraMap Om[X] (RatFunc Om) f)

theorem ratFunc_sq_ne_of_squarefree {f : Om[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) (q : RatFunc Om) :
    q ^ 2 ≠ algebraMap Om[X] (RatFunc Om) f := by
  intro hq
  have hi : IsIntegral Om[X] (q ^ 2) := by rw [hq]; exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := Om[X])
    (K := RatFunc Om) two_pos hi
  have h2 : r ^ 2 = f := by
    apply IsFractionRing.injective Om[X] (RatFunc Om)
    rw [map_pow, hr, hq]
  have hu : IsUnit r := hf r ⟨1, by rw [mul_one, ← sq, h2]⟩
  have : f.natDegree = 0 := by rw [← h2]; exact natDegree_eq_zero_of_isUnit (hu.pow 2)
  omega

theorem irreducible_hyperellipticDefiningPoly {f : Om[X]} (h : ∀ q : RatFunc Om, q ^ 2 ≠ algebraMap Om[X] (RatFunc Om) f) :
    Irreducible (HyperellipticDefiningPoly f) := by
  have hd : (HyperellipticDefiningPoly f).natDegree = 2 := by unfold HyperellipticDefiningPoly; exact natDegree_X_pow_sub_C
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [hd]; decide
  · intro q hq
    apply h q
    unfold HyperellipticDefiningPoly at hq
    simpa [sub_eq_zero] using hq

theorem irr_of_squarefree {f : Om[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) :
    Irreducible (HyperellipticDefiningPoly f) :=
  irreducible_hyperellipticDefiningPoly (ratFunc_sq_ne_of_squarefree hf hd)

variable (f : Om[X]) [Fact (Irreducible (HyperellipticDefiningPoly f))]

def HyperellipticCoordX : AdjoinRoot (HyperellipticDefiningPoly f) := algebraMap (RatFunc Om) (AdjoinRoot (HyperellipticDefiningPoly f)) RatFunc.X

def HyperellipticCoordY : AdjoinRoot (HyperellipticDefiningPoly f) := AdjoinRoot.root (HyperellipticDefiningPoly f)

theorem algebraMap_eq_aeval_hyperellipticCoordX (a : Om[X]) :
    algebraMap (RatFunc Om) (AdjoinRoot (HyperellipticDefiningPoly f)) (algebraMap Om[X] (RatFunc Om) a) =
      aeval (HyperellipticCoordX f) a := by
  rw [HyperellipticCoordX, aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply,
    aeval_X_left_apply]

theorem hyperellipticCoordY_sq : HyperellipticCoordY f ^ 2 = aeval (HyperellipticCoordX f) f := by
  have h := AdjoinRoot.eval₂_root (HyperellipticDefiningPoly f)
  unfold HyperellipticDefiningPoly at h
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [← algebraMap_eq_aeval_hyperellipticCoordX, AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.1 h

theorem transcendental_hyperellipticCoordX : Transcendental Om (HyperellipticCoordX f) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc Om) (AdjoinRoot (HyperellipticDefiningPoly f))).injective).2
    RatFunc.transcendental_X

theorem adjoin_hyperellipticCoords_eq_top :
    IntermediateField.adjoin Om ({HyperellipticCoordX f, HyperellipticCoordY f} : Set (AdjoinRoot (HyperellipticDefiningPoly f))) = ⊤ := by
  set K := IntermediateField.adjoin Om ({HyperellipticCoordX f, HyperellipticCoordY f} : Set (AdjoinRoot (HyperellipticDefiningPoly f)))
    with hK
  have hx : HyperellipticCoordX f ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hy : HyperellipticCoordY f ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have polarization_condition : ∀ a : Om[X], aeval (HyperellipticCoordX f) a ∈ K := fun a => by
    rw [show HyperellipticCoordX f = K.val ⟨HyperellipticCoordX f, hx⟩ from rfl, Polynomial.aeval_algHom_apply]
    exact (aeval (⟨HyperellipticCoordX f, hx⟩ : K) a).2
  have hR : ∀ r : RatFunc Om, algebraMap (RatFunc Om) (AdjoinRoot (HyperellipticDefiningPoly f)) r ∈ K := by
    intro r
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Om[X]) r
    rw [map_div₀, algebraMap_eq_aeval_hyperellipticCoordX, algebraMap_eq_aeval_hyperellipticCoordX]
    exact K.div_mem (polarization_condition a) (polarization_condition b)
  rw [eq_top_iff]
  rintro z -
  have hz : z ∈ Algebra.adjoin (RatFunc Om)
      ({AdjoinRoot.root (HyperellipticDefiningPoly f)} : Set (AdjoinRoot (HyperellipticDefiningPoly f))) := by
    rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem w hw => rw [Set.mem_singleton_iff.1 hw]; exact hy
  | algebraMap r => exact hR r
  | add a b _ _ ha hb => exact K.add_mem ha hb
  | mul a b _ _ ha hb => exact K.mul_mem ha hb

def HyperellipticAdjoinRootCurve : KCurve Om (AdjoinRoot (HyperellipticDefiningPoly f)) f :=
  ⟨HyperellipticCoordX f, HyperellipticCoordY f, hyperellipticCoordY_sq f, transcendental_hyperellipticCoordX f, adjoin_hyperellipticCoords_eq_top f⟩

end K
end PadicSections

end
