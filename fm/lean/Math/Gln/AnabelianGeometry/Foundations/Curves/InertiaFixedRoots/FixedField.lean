import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.GeometricGroup

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

theorem geomFixedRootMemField_holds : GeomFixedRootMemField := by
  intro p ka K _ _ _ _ _ L hL hC n hn hpn β hβ hβn
  obtain ⟨-, -, hKL, -, -⟩ := hC
  by_cases h0 : β = 0
  · rw [h0]; exact L.zero_mem
  have := normal_closure_over_subfield L hKL
  have ha0 : (⟨β ^ n, hβn⟩ : L) ≠ 0 := fun h =>
    h0 ((pow_eq_zero_iff (by omega)).1 (congrArg Subtype.val h))
  have hnL : (n : L) ≠ 0 := by
    intro h
    have h1 : ((n : L) : Cl K) = 0 := by rw [h]; rfl
    have h2 : ((n : L) : Cl K) = algebraMap K (Cl K) (algebraMap ka K (n : ka)) := by simp
    rw [h2, ← map_zero (algebraMap K (Cl K)), ← map_zero (algebraMap ka K)] at h1
    have h3 : (n : ka) = 0 := (algebraMap ka K).injective ((algebraMap K (Cl K)).injective h1)
    exact hpn ((CharP.cast_eq_zero_iff ka p n).1 h3)
  have hsep : (X ^ n - C (⟨β ^ n, hβn⟩ : L)).Separable := separable_X_pow_sub_C _ hnL ha0
  have hint : IsIntegral L β := Normal.isIntegral ‹_› β
  have hdvd : minpoly L β ∣ X ^ n - C (⟨β ^ n, hβn⟩ : L) := minpoly.dvd L β (by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 rfl)
  have hmsep : (minpoly L β).Separable := hsep.of_dvd hdvd
  have hroots : ∀ γ ∈ (minpoly L β).rootSet (Cl K), γ = β := by
    intro γ hγ
    have hγ0 : aeval γ (minpoly L β) = 0 := (mem_rootSet.1 hγ).2
    have hmeq : minpoly L γ = minpoly L β :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hγ0 (minpoly.monic hint)).symm
    obtain ⟨e, he⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := L) (E := Cl K)).1 hmeq
    have h1 := hβ _ (autOverBase_geo L hKL e)
    rw [autOverBase_apply] at h1
    rw [← he]
    exact h1
  have hcard := card_rootSet_eq_natDegree (K := Cl K) hmsep (IsAlgClosed.splits _)
  have hβmem : β ∈ (minpoly L β).rootSet (Cl K) :=
    mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval L β⟩
  have hdeg : (minpoly L β).natDegree = 1 := by
    rw [← hcard]
    exact Fintype.card_eq_one_iff.2 ⟨⟨β, hβmem⟩, fun x => Subtype.ext (hroots _ x.2)⟩
  obtain ⟨x, hx⟩ := minpoly.mem_range_of_degree_eq_one L β
    (by rw [degree_eq_natDegree (minpoly.ne_zero hint), hdeg, Nat.cast_one])
  rw [← hx]
  exact x.2

end G
end PadicSections

end
