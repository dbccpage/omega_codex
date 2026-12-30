import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCoversStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerRelation.TowerDivisible

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem layerKummerStepPartner_prim {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {z : ℕ → k} (hz : isCompatiblePrimitiveRoots l z) (a : ℕ) : IsPrimitiveRoot (proLTowerConstant k L A l (z a)) (l ^ a) :=
  (hz a).1.map_of_injective (f := (algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L))
    ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)).injective

theorem layerKummerStepPartner_stab (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k')
    (hz : isCompatiblePrimitiveRoots l z) (hz' : isCompatiblePrimitiveRoots l z') (H : Subgroup (fullTowerGaloisGroup k L A l)) (a : ℕ) (f : fixedLayer H)
    (F' : maximalProLExtension k' L' A' l) (hK : TowerKummerRelation al z z' H a f F') (r : maximalProLExtension k L A l) (r' : maximalProLExtension k' L' A' l)
    (hr : r ^ (l ^ a) = (f : maximalProLExtension k L A l)) (hr' : r' ^ (l ^ a) = F') (hl : l.Prime) :
    partnerSubgroup₂ al (stabilizerIn₂ H r) = stabilizerIn₂ (partnerSubgroup₂ al H) r' := by
  have hn0 : l ^ a ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hza := layerKummerStepPartner_prim (L := L) (A := A) hz a
  have hza' := layerKummerStepPartner_prim (L := L') (A := A') hz' a
  ext g'
  constructor
  · rintro ⟨g, ⟨hgH, hgr⟩, rfl⟩
    refine ⟨⟨g, hgH, rfl⟩, ?_⟩
    have hgr0 : g r = proLTowerConstant k L A l (z a) ^ 0 * r := by rw [pow_zero, one_mul]; exact hgr
    have e := hK.2.2 g hgH r r' hr hr' 0 hgr0
    rw [pow_zero, one_mul] at e
    exact e
  · rintro ⟨⟨g, hgH, rfl⟩, hgr'⟩
    refine ⟨g, ⟨hgH, ?_⟩, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hK.1 (by rw [← hr, zero_pow hn0])
    have hr0' : r' ≠ 0 := by
      rintro rfl
      exact hK.2.1 (by rw [← hr', zero_pow hn0])
    have hgf : g (f : maximalProLExtension k L A l) = f :=
      (IntermediateField.mem_fixedField_iff _ _).1 f.2 g hgH
    have hw : (g r * r⁻¹) ^ (l ^ a) = 1 := by
      rw [mul_pow, ← map_pow, hr, hgf, inv_pow, hr, mul_inv_cancel₀ hK.1]
    have : NeZero (l ^ a) := ⟨hn0⟩
    obtain ⟨i, -, hi⟩ := hza.eq_pow_of_pow_eq_one hw
    have hgr : g r = proLTowerConstant k L A l (z a) ^ i * r := by
      rw [hi, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
    have e := hK.2.2 g hgH r r' hr hr' i hgr
    have hgr2 : al g r' = r' := hgr'
    rw [hgr2] at e
    have hz1 : proLTowerConstant k' L' A' l (z' a) ^ i = 1 := by
      have := congrArg (· * r'⁻¹) e
      simp only [mul_assoc, mul_inv_cancel₀ hr0', mul_one] at this
      exact this.symm
    have hd := (hza'.pow_eq_one_iff_dvd i).1 hz1
    have hz2 : proLTowerConstant k L A l (z a) ^ i = 1 := (hza.pow_eq_one_iff_dvd i).2 hd
    show g r = r
    rw [hgr, hz2, one_mul]

end

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem layerKummerStepPartner_pow (H : Subgroup (fullTowerGaloisGroup k L A l)) (hl : l.Prime) (j u : ℕ) (hu : ¬ (l : ℤ) ∣ u)
    (h : fixedLayer H) (w : maximalProLExtension k L A l) (hw : w ^ (l ^ j) = (h : maximalProLExtension k L A l))
    (hh : (h : maximalProLExtension k L A l) ≠ 0) :
    stabilizerIn₂ H (w ^ u) = stabilizerIn₂ H w := by
  have hn0 : l ^ j ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hh (by rw [← hw, zero_pow hn0])
  ext g
  constructor
  · rintro ⟨hgH, hg⟩
    refine ⟨hgH, ?_⟩
    have hg' : g (w ^ u) = w ^ u := hg
    have hgh : g (h : maximalProLExtension k L A l) = h := (IntermediateField.mem_fixedField_iff _ _).1 h.2 g hgH
    set c := g w * w⁻¹ with hc
    have hgw : g w = c * w := by rw [hc, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    have hcn : c ^ (l ^ j) = 1 := by
      rw [hc, mul_pow, ← map_pow, hw, hgh, inv_pow, hw, mul_inv_cancel₀ hh]
    have hcu : c ^ u = 1 := by
      have e : c ^ u * w ^ u = w ^ u := by rw [← mul_pow, ← hgw, ← map_pow, hg']
      have hwu : w ^ u ≠ 0 := pow_ne_zero _ hw0
      have := congrArg (· * (w ^ u)⁻¹) e
      simp only [mul_assoc, mul_inv_cancel₀ hwu, mul_one] at this
      exact this
    have hcop : Nat.Coprime (l ^ j) u := by
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd hl).2 (fun hd => hu (by exact_mod_cast hd))
    have hc1 : c = 1 := by
      have := pow_gcd_eq_one.2 ⟨hcn, hcu⟩
      rwa [hcop.gcd_eq_one, pow_one] at this
    show g w = w
    rw [hgw, hc1, one_mul]
  · rintro ⟨hgH, hg⟩
    refine ⟨hgH, ?_⟩
    have hg' : g w = w := hg
    show g (w ^ u) = w ^ u
    rw [map_pow, hg']

end

theorem layerKummerStepPartner_holds : LayerKummerStepPartner := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' hH hz hz' H hHo j u hu h h' hK y hy
  obtain ⟨hp, hl, hlp, -, ⟨hk', hc', -, hA', hAl', -⟩, -, -⟩ := hH
  have hl0 : (l : k') ≠ 0 := by
    intro h0
    have hd := (CharP.cast_eq_zero_iff k' p l).1 h0
    exact hlp (((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm)
  obtain ⟨w, hw⟩ := towerPrimeDivisible_holds l k' L' A' hk' hA' hAl' hl hl0 (h' : maximalProLExtension k' L' A' l) j
  refine ⟨w, hw, ?_⟩
  have hh0 : (h' : maximalProLExtension k' L' A' l) ≠ 0 := by
    intro h0
    apply hK.2.1
    rw [SubmonoidClass.coe_pow, h0, zero_pow]
    rintro rfl
    exact hu (by simp)
  have hwu : (w ^ u) ^ (l ^ j) = ((h' ^ u : fixedLayer (partnerSubgroup₂ al H)) : maximalProLExtension k' L' A' l) := by
    rw [← pow_mul, mul_comm, pow_mul, hw, SubmonoidClass.coe_pow]
  rw [layerKummerStepPartner_stab al z z' hz hz' H j h _ hK y (w ^ u) hy hwu hl,
    layerKummerStepPartner_pow (partnerSubgroup₂ al H) hl j u hu h' w hw hh0]

end G
end PadicSections

end
