import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightStatement

noncomputable section

open Classical

namespace PadicSections.G.HeightPart04

open Matrix

theorem inter0 {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) (hx : ∀ m : ℕ, (l : ℤ_[l]) ^ m ∣ x) : x = 0 := by
  by_contra h0
  have hs := PadicInt.unitCoeff_spec h0
  obtain ⟨d, hd⟩ := hx (x.valuation + 1)
  have hne : (l : ℤ_[l]) ^ x.valuation ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have e : ((PadicInt.unitCoeff h0 : ℤ_[l])) * (l : ℤ_[l]) ^ x.valuation = ((l : ℤ_[l]) * d) * (l : ℤ_[l]) ^ x.valuation := by
    calc _ = x := hs.symm
      _ = _ := hd
      _ = _ := by rw [pow_succ]; ring
  have e2 := mul_right_cancel₀ hne e
  have hu : IsUnit ((l : ℤ_[l]) * d) := by rw [← e2]; exact (PadicInt.unitCoeff h0).isUnit
  exact (mem_nonunits_iff.mp PadicInt.p_nonunit) (isUnit_of_mul_isUnit_left hu)

theorem gramMatrixSingular_holds : PadicSections.G.ClassesOverSubfield.GramMatrixSingular := by
  intro l _ q G c hc hdiv
  have hGc : (G.map (Int.castRingHom ℤ_[l])) *ᵥ c = 0 := by
    funext j
    apply inter0
    intro m
    obtain ⟨s, hs⟩ := hdiv m j
    have hsum : ((G.map (Int.castRingHom ℤ_[l])) *ᵥ c) j =
        ((∑ i, G j i * (PadicInt.appr (c i) m : ℤ) : ℤ) : ℤ_[l]) +
          ∑ i, (G j i : ℤ_[l]) * (c i - (PadicInt.appr (c i) m : ℤ_[l])) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [hsum]
    refine dvd_add ?_ (Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right ?_ _))
    · rw [hs]; push_cast; exact dvd_mul_right _ _
    · exact Ideal.mem_span_singleton.mp (PadicInt.appr_spec m (c i))
  have hdet : (G.map (Int.castRingHom ℤ_[l])).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, hGc⟩
  rw [show (G.map (Int.castRingHom ℤ_[l])) = (Int.castRingHom ℤ_[l]).mapMatrix G from rfl, ← RingHom.map_det] at hdet
  have hdet' : G.det = 0 := by
    have : ((G.det : ℤ) : ℤ_[l]) = 0 := by simpa using hdet
    exact_mod_cast this
  obtain ⟨u, hu, hGu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet'
  exact ⟨u, hu, hGu⟩

end PadicSections.G.HeightPart04
