import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.Statements
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.TwistedMatrixStatements
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.PoleBasisStatement
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.MatrixRankBaseChange

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B
open Classical

def poleOrderStepBound {m : ℕ} (h : ℕ) (n : Fin m → ℤ) : ℕ := h + 1 + ∑ i, (n i).toNat

theorem le_mul_poleOrderStepBound_sub {m : ℕ} (hm : 1 ≤ m) (h : ℕ) (n : Fin m → ℤ) (i : Fin m) :
    ((h : ℤ) + 1) ≤ (m : ℤ) * (poleOrderStepBound h n : ℕ) - n i := by
  unfold poleOrderStepBound
  have h1 : (n i).toNat ≤ ∑ i, (n i).toNat :=
    Finset.single_le_sum (f := fun i => (n i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : n i ≤ ((n i).toNat : ℤ) := Int.self_le_toNat (n i)
  have h3 : ((h + 1 + ∑ i, (n i).toNat : ℕ) : ℤ) ≤ (m : ℤ) * ((h + 1 + ∑ i, (n i).toNat : ℕ) : ℤ) := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith [Int.natCast_nonneg (h + 1 + ∑ i, (n i).toNat)]
  push_cast at h3 ⊢
  have h1' : ((n i).toNat : ℤ) ≤ ((∑ i, (n i).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h1'
  linarith

theorem rank_eq_twistedProduct_rank_map (hG5 : RankEqTwistedProductRank) (hAp2 : LeastPoleElementsGenerate) (hMap : SemilinearMatrixMapRingHom)
    {R k L : Type} [CommRing R] [Field k] [Field L] [Algebra k L] (ρ : R →+* k)
    (p al : ℕ) (g : ℤ) (c : HPlace k L) (hD : IsStableRankSetting k L p al {c}) (hq : 2 < p ^ al) (hg : IsGenus k L g)
    (m : ℕ) (hm : 1 ≤ m) (t : L) (ht : PoleEx c m t) (y : Fin m → L) (n : Fin m → ℤ)
    (hy : IsLeastPoleOrderInClass c m y n) (Z : L) (h : ℕ) (hZ : PoleEx c h Z)
    (P : Fin m → Fin m → Polynomial R)
    (hP : ∀ i', Z * y i' ^ (p ^ al) = ∑ i'', (P i' i'').eval₂ ((algebraMap k L).comp ρ) t * y i'') :
    IsFunctionStableRank c (p ^ al) Z ((frobeniusTwistedProduct (semilinearMulMatrix (poleOrderStepBound h n) m n ((h : ℤ) + 1) (p ^ al) P) (p ^ al)).map ρ).rank := by
  haveI : IsAlgClosed k := hD.1
  have hF : IsFunField k L := hD.2.2.2.2.1
  obtain ⟨tA, -, tP⟩ := regularOffPlace_and_hasPoleOrderAt_of_poleEx hF ht
  obtain ⟨ZA, Z0, ZP⟩ := regularOffPlace_and_hasPoleOrderAt_of_poleEx hF hZ
  have hinj : Function.Injective (fun i => (n i : ZMod m)) := by
    intro i i' hii
    have e1 := (hy i).2.2.2.1
    have e2 := (hy i').2.2.2.1
    simp only at hii
    rw [e1, e2, ZMod.natCast_eq_natCast_iff'] at hii
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt i'.2] at hii)
  have hspan := ((hAp2 k L hF c t m g hg hm tA tP).2 y n hy).1
  have hmap1 := (hMap R k ρ (poleOrderStepBound h n) m n ((h : ℤ) + 1) (p ^ al) P).1
  have hmap2 := (hMap R k ρ (poleOrderStepBound h n) m n ((h : ℤ) + 1) (p ^ al) P).2
    (semilinearMulMatrix (poleOrderStepBound h n) m n ((h : ℤ) + 1) (p ^ al) P)
  rw [hmap2, hmap1]
  refine hG5 k L p al c hD t m (poleOrderStepBound h n) y n ((h : ℤ) + 1) (h : ℤ) Z
    (fun i' i'' => (P i' i'').map ρ) hm tA tP (fun i => ⟨(hy i).1, (hy i).2.1, (hy i).2.2.1⟩) hinj hspan
    (by omega) (le_mul_poleOrderStepBound_sub hm h n) ZA Z0 ZP ?_ ?_
  · have : (2 : ℤ) ≤ ((p ^ al - 1 : ℕ) : ℤ) := by
      have : 2 ≤ p ^ al - 1 := by omega
      exact_mod_cast this
    nlinarith [Int.natCast_nonneg h]
  · intro i'
    rw [hP i']
    refine Finset.sum_congr rfl fun i'' _ => ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]

end HR
end G
end PadicSections
