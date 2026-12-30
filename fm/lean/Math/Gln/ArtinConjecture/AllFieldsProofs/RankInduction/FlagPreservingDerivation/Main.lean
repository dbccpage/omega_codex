import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.FlagPreservingDerivation.FrameVariation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FlaggedDualDerivations
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing TrivSqZeroExt

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}
  {𝔭 : Ideal (𝒰 O F n)}

theorem natCast_ne_zero' [𝔭.IsPrime] (h0 : (p : 𝒰 O F n) ∉ 𝔭) (m : ℕ) (hm : m ≠ 0) : (m : 𝒰 O F n ⧸ 𝔭) ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.one_lt.ne'
  have hbO : IsUnit (b : O) := by
    by_contra hnb
    have hbm : (b : O) ∈ maximalIdeal O := hnb
    have hpm : (p : O) ∈ maximalIdeal O := IsScal.p_mem
    obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)
    have h1 : (1 : O) ∈ maximalIdeal O := by
      have := congrArg (Int.cast : ℤ → O) hxy
      push_cast at this
      rw [← this]
      exact add_mem (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hbm)
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  push_cast
  refine mul_ne_zero (pow_ne_zero _ ?_) ?_
  · rw [Ne, ← map_natCast (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]; exact h0
  · have : ((b : ℕ) : 𝒰 O F n ⧸ 𝔭) = algebraMap O (𝒰 O F n ⧸ 𝔭) b := by simp
    rw [this]; exact (hbO.map _).ne_zero

theorem unit_one_add {O' σ : Type} [CommRing O'] [IsCNL O'] (a : σ) : IsUnit (1 + Ser.X O' a) := by
  have hx := Ser.X_mem (O := O') a
  have := (IsLocalRing.isUnit_or_isUnit_one_sub_self (-Ser.X O' a)).resolve_left fun u =>
    mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hx) (by simpa using u.neg)
  simpa [sub_neg_eq_add] using this

theorem isUnit_det_j (v : WildPrime F) : IsUnit (toMat (uS O F n).t ((uS O F n).j v).y).det := by
  let res := IsLocalRing.residue (𝒰 O F n)
  have e : ((uS O F n).j v).y.map res = 1 := by
    ext i k
    show res ((1 + Matrix.of fun i k => Ser.X O (SCo.j v (.y i k))) i k) = (1 : Gal.Mat n _) i k
    rw [Matrix.add_apply, map_add, Matrix.of_apply, (IsLocalRing.residue_eq_zero_iff _).2 (Ser.X_mem _), add_zero,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h1 : res (toMat (uS O F n).t ((uS O F n).j v).y).det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, e, toMat_one, Matrix.det_one]
  by_contra hu
  have : res (toMat (uS O F n).t ((uS O F n).j v).y).det = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu))
  rw [h1] at this; exact one_ne_zero this

end ArtinAllFieldsProofs.FlaggedDualDerivations
