import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.ResidueFieldAlgebraic

noncomputable section

namespace PadicSections
namespace G
namespace KummerValuationUniqueness

open ResidueMapLocalExtension ResidueFieldAlgebraicExtension Polynomial

variable {L M : Type} [Field L] [Field M] [Algebra L M] {Ot : ValuationSubring L}
  {W : ValuationSubring M} (hW : W.comap (algebraMap L M) = Ot)

include hW in
theorem y_mem {l : ℕ} (hl : l.Prime) {y : M} {f : L} (hf : f ∈ Ot) (hyf : y ^ l = algebraMap L M f) :
    y ∈ W := by
  by_contra h
  have h1 : 1 < W.valuation y := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact h
  have h2 : W.valuation (y ^ l) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, hyf]; exact mem_w hW hf
  rw [map_pow] at h2
  exact absurd h2 (not_le.mpr (one_lt_pow₀ h1 hl.ne_zero))

theorem residue_pow_eq_iota_residue {l : ℕ} (hl : l.Prime) {y : M} {f : L} (hf : f ∈ Ot) (hyf : y ^ l = algebraMap L M f) :
    IsLocalRing.residue W ⟨y, y_mem hW hl hf hyf⟩ ^ l =
      iota Ot W hW (IsLocalRing.residue Ot ⟨f, hf⟩) := by
  rw [iota_residue, ← map_pow]
  congr 1
  apply Subtype.ext
  simp only [SubmonoidClass.coe_pow]
  exact hyf

theorem eval_red (Q : Polynomial Ot) (x : W) :
    (Q.map (IsLocalRing.residue Ot)).eval₂ (iota Ot W hW) (IsLocalRing.residue W x) =
      IsLocalRing.residue W (Q.eval₂ (phi Ot W hW) x) := by
  rw [eval₂_map, iota_comp, ← Polynomial.hom_eval₂]

theorem eval_coe (Q : Polynomial Ot) (x : W) :
    ((Q.eval₂ (phi Ot W hW) x : W) : M) = aeval (x : M) (Q.map Ot.subtype) := by
  have h1 := Polynomial.hom_eval₂ Q (phi Ot W hW) W.subtype x
  have h2 : W.subtype.comp (phi Ot W hW) = (algebraMap L M).comp Ot.subtype := rfl
  rw [h2, ← eval₂_map] at h1
  exact h1

theorem no_small_root {l : ℕ} (hl : l.Prime) {y : M} {f : L} (hf : f ∈ Ot)
    (hyf : y ^ l = algebraMap L M f) (hirr : Irreducible (X ^ l - C (IsLocalRing.residue Ot ⟨f, hf⟩)))
    (q : Polynomial (IsLocalRing.ResidueField Ot)) (hq : q ≠ 0) (hdeg : q.natDegree < l) :
    q.eval₂ (iota Ot W hW) (IsLocalRing.residue W ⟨y, y_mem hW hl hf hyf⟩) ≠ 0 := by
  let _ : Algebra (IsLocalRing.ResidueField Ot) (IsLocalRing.ResidueField W) := (iota Ot W hW).toAlgebra
  intro h0
  set yb := IsLocalRing.residue W ⟨y, y_mem hW hl hf hyf⟩
  have hmon : (X ^ l - C (IsLocalRing.residue Ot ⟨f, hf⟩)).Monic := monic_X_pow_sub_C _ hl.ne_zero
  have hroot : aeval yb (X ^ l - C (IsLocalRing.residue Ot ⟨f, hf⟩)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, residue_pow_eq_iota_residue hW hl hf hyf]
    exact sub_self _
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hq0 : aeval yb q = 0 := h0
  have hle := minpoly.degree_le_of_ne_zero (IsLocalRing.ResidueField Ot) yb hq hq0
  rw [← hmin, degree_X_pow_sub_C hl.pos] at hle
  rw [degree_eq_natDegree hq] at hle
  have h3 : l ≤ q.natDegree := by exact_mod_cast hle
  omega

end KummerValuationUniqueness
end G
end PadicSections
