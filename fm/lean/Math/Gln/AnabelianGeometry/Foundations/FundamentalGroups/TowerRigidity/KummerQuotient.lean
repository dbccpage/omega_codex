import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.KummerReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections.G

open B

private theorem genRigQuot_const {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (hk : IsAlgClosed k) {l : ℕ} {S : Set (HPlace k L)} (m : ℕ) (hm : m ≠ 0)
    (z : twT k L A l S) (hz : z ^ m = 1) :
    ∃ c : k, algebraMap L (twT k L A l S) (algebraMap k L c) = z := by
  letI : Algebra k (twT k L A l S) :=
    ((algebraMap L (twT k L A l S)).comp (algebraMap k L)).toAlgebra
  have hint : IsIntegral k z := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm, ?_⟩
    simp [Polynomial.eval₂_sub, hz]
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := integralClosure k (twT k L A l S))).2
  obtain ⟨c, hc⟩ := hsurj ⟨z, hint⟩
  exact ⟨c, congrArg Subtype.val hc⟩

theorem genRigQuot : RootQuotientMemLayer := by
  intro k L A _ _ _ _ _ hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN n y hy0 hyN
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  set N' : IntermediateField L (twT k L A l S) := IntermediateField.comap (twT k L A l S).val N
  have hfix := InfiniteGalois.fixedField_fixingSubgroup N'
  change σ y / y ∈ N'
  rw [← hfix]
  intro δ
  have hδ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 δ.2
  have hz : δ.1 (y ^ (l ^ n)) = y ^ (l ^ n) := hδ _ hyN
  have hm : l ^ n ≠ 0 := pow_ne_zero _ hl.pos.ne'
  set ζ := δ.1 y / y with hζdef
  have hζ : ζ ^ (l ^ n) = 1 := by
    rw [hζdef, div_pow, ← map_pow, hz, div_self (pow_ne_zero _ hy0)]
  obtain ⟨c, hcz⟩ := genRigQuot_const hk (l ^ n) hm ζ hζ
  have hσζ : σ ζ = ζ := by rw [← hcz, h1 c]
  have hδy : δ.1 y = ζ * y := by rw [hζdef, div_mul_cancel₀ _ hy0]
  have hζ0 : ζ ≠ 0 := by
    rintro h0; rw [h0, zero_pow hm] at hζ; exact zero_ne_one hζ
  change δ.1 (σ y / y) = σ y / y
  rw [map_div₀, ← h4, hδy, map_mul, hσζ, mul_div_mul_left _ _ hζ0]

end PadicSections.G
