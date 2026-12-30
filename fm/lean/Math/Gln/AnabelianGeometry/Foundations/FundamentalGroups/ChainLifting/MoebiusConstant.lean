import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ChainLifting.ResidueImage

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusResidueEmbedding

open GenusZeroSpecialisation HR MoebiusChainField SpecialisationDatum SpecialisationGaussData RootLiftingAlongResidue MoebiusPointInjective ResidueEmbeddingOfPlace

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem exists_moebius_lift_residue_embedding (P : Pre l a u) (y : P.w) (hy : ∀ d : ClosureResidueField u, J P y ≠ algebraMap (ClosureResidueField u) _ d)
    (al be : Option (HE.Cl K)) (hne : al ≠ be) (hal : ∀ c, al = some c → c ∈ u)
    (hbe : ∀ c, be = some c → c ∈ u) :
    ∃ m : P.w, ((m : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) =
        moebiusCoordinate al be ((y : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) ∧
      J P m = moebiusCoordinate (redPt u al) (redPt u be) (J P y) := by
  have hN : redPt u (none : Option (HE.Cl K)) = none := rfl
  rcases al with _ | a0 <;> rcases be with _ | b0
  · exact absurd rfl hne
  · have hb := hbe b0 rfl
    let cb : P.w := ⟨cM l a b0, cMem P b0 hb⟩
    have h0 : J P (y - cb) ≠ 0 := by
      rw [residueImage_sub, residueImage_const P b0 hb, sub_ne_zero]; exact hy _
    obtain ⟨v, hv, hJ⟩ := wInv P (y - cb) h0
    refine ⟨v, ?_, ?_⟩
    · rw [hv]
      show _ = 1 / (_ - _)
      rw [one_div]
      congr 1
    · rw [hJ, hN, redSome u b0 hb, residueImage_sub, residueImage_const P b0 hb]
      show _ = 1 / (_ - _)
      rw [one_div]
  · have ha := hal a0 rfl
    let ca : P.w := ⟨cM l a a0, cMem P a0 ha⟩
    refine ⟨y - ca, ?_, ?_⟩
    · show _ - ((cM l a a0 : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) = _
      rw [coe_cM_eq_algebraMap]
      rfl
    · rw [hN, redSome u a0 ha, residueImage_sub, residueImage_const P a0 ha]
      rfl
  · have ha := hal a0 rfl
    have hb := hbe b0 rfl
    let ca : P.w := ⟨cM l a a0, cMem P a0 ha⟩
    let cb : P.w := ⟨cM l a b0, cMem P b0 hb⟩
    have h0 : J P (y - cb) ≠ 0 := by
      rw [residueImage_sub, residueImage_const P b0 hb, sub_ne_zero]; exact hy _
    obtain ⟨v, hv, hJ⟩ := wInv P (y - cb) h0
    refine ⟨(y - ca) * v, ?_, ?_⟩
    · show ((((y - ca : P.w) : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K)))) * ((v : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K))) = _
      rw [hv, ← div_eq_mul_inv]
      show (_ - ((cM l a a0 : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K)))) /
        (_ - ((cM l a b0 : MarkedLineTower l a) : AlgebraicClosure (RatFunc (HE.Cl K)))) = _
      rw [coe_cM_eq_algebraMap, coe_cM_eq_algebraMap]
      rfl
    · rw [residueImage_mul, hJ, redSome u a0 ha, redSome u b0 hb, residueImage_sub, residueImage_sub, residueImage_const P a0 ha, residueImage_const P b0 hb,
        ← div_eq_mul_inv]
      rfl

theorem const_of_moebius_eq_const {k : Type} [Field k] (al be : Option k) (hne : al ≠ be)
    (y : AlgebraicClosure (RatFunc k)) (d : k) (h : moebiusCoordinate al be y = algebraMap k _ d) :
    ∃ e : k, y = algebraMap k _ e := by
  rcases al with _ | a0 <;> rcases be with _ | b0
  · exact absurd rfl hne
  · simp only [moebiusCoordinate] at h
    by_cases hy : y - algebraMap k _ b0 = 0
    · exact ⟨b0, sub_eq_zero.mp hy⟩
    · have hd : d ≠ 0 := by
        rintro rfl
        rw [map_zero] at h
        exact one_div_ne_zero hy h
      refine ⟨b0 + 1 / d, ?_⟩
      rw [map_add, map_div₀, map_one, ← h]
      field_simp
      ring
  · simp only [moebiusCoordinate] at h
    exact ⟨d + a0, by rw [map_add, ← h]; ring⟩
  · simp only [moebiusCoordinate] at h
    by_cases hy : y - algebraMap k _ b0 = 0
    · exact ⟨b0, sub_eq_zero.mp hy⟩
    · have hab : a0 ≠ b0 := fun e => hne (by rw [e])
      rw [div_eq_iff hy] at h
      have hd : d ≠ 1 := by
        rintro rfl
        rw [map_one, one_mul, sub_right_inj] at h
        exact hab ((algebraMap k (AlgebraicClosure (RatFunc k))).injective h)
      have hd' : (1 : AlgebraicClosure (RatFunc k)) - algebraMap k _ d ≠ 0 := by
        rw [sub_ne_zero, ← map_one (algebraMap k (AlgebraicClosure (RatFunc k)))]
        exact fun e => hd ((algebraMap k _).injective e).symm
      refine ⟨(a0 - d * b0) / (1 - d), ?_⟩
      rw [map_div₀, map_sub, map_sub, map_mul, map_one, eq_div_iff hd']
      linear_combination h

end MoebiusResidueEmbedding
end G
end PadicSections
