import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.ValuationRingUnique
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace RationalPointsBijection

open Polynomial PointValuationRing ValuationRingUniqueness KummerReductionSourceData

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

local notation "ι" => algebraMap k[X] (RatFunc k)

theorem sig_eq (v : ValuationSubring (RatFunc k)) (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ v)
    (hz : RatFunc.X ∈ v) (φ : IsLocalRing.ResidueField v →+* L)
    (hφk : ∀ a : k, φ (IsLocalRing.residue v ⟨algebraMap k (RatFunc k) a, hk a⟩) = algebraMap k L a)
    (y : L) (hy : φ (IsLocalRing.residue v ⟨RatFunc.X, hz⟩) = y) :
    (⟨v, φ⟩ : Σ v : ValuationSubring (RatFunc k), IsLocalRing.ResidueField v →+* L) =
      ⟨vOf k y, residueMapAtPoint k y⟩ := by
  have hv := uniq v hk hz φ hφk y hy
  subst hv
  have hpv := pol_val (vOf k y) hk hz φ hφk
  rw [hy] at hpv
  have hφ : φ = residueMapAtPoint k y := by
    apply Ideal.Quotient.ringHom_ext
    ext r
    show φ (IsLocalRing.residue _ r) = residueMapAtPoint k y (IsLocalRing.residue _ r)
    rw [residueMapAtPoint_res]
    obtain ⟨a, b, hb, hr⟩ := r.2
    rw [th_eq r hb hr]
    have hmul : r * ⟨ι b, pol_mem _ hk hz b⟩ = ⟨ι a, pol_mem _ hk hz a⟩ :=
      Subtype.ext (by rw [MulMemClass.coe_mul, hr]; field_simp [iota_ne y hb])
    have := congrArg (fun t => φ (IsLocalRing.residue _ t)) hmul
    simp only [map_mul] at this
    rw [hpv, hpv] at this
    rw [eq_div_iff hb]; exact this
  rw [hφ]


theorem resid_mem {v : ValuationSubring (RatFunc k)} {x : RatFunc k} (hx : x ∈ v) :
    resid v x = IsLocalRing.residue v ⟨x, hx⟩ := by
  unfold resid; rw [dif_pos hx]

theorem iota_X : ι X = RatFunc.X := RatFunc.algebraMap_X

theorem iota_X_sub_C (c : k) : ι (X - C c) = RatFunc.X - RatFunc.C c := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem nz_of_val (v : ValuationSubring (RatFunc k)) (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ v)
    (hz : RatFunc.X ∈ v) (φ : IsLocalRing.ResidueField v →+* L)
    (hφk : ∀ a : k, φ (IsLocalRing.residue v ⟨algebraMap k (RatFunc k) a, hk a⟩) = algebraMap k L a)
    (g : k[X]) (h : v.valuation (ι g) = 1) :
    aeval (φ (IsLocalRing.residue v ⟨RatFunc.X, hz⟩)) g ≠ 0 := by
  rw [← pol_val v hk hz φ hφk g]
  have hu : IsUnit (⟨ι g, pol_mem v hk hz g⟩ : v) := (ValuationSubring.valuation_eq_one_iff v _).mpr h
  exact (hu.map (φ.comp (IsLocalRing.residue v))).ne_zero

def FrobeniusPointsOffBranch (c : k) (Q : ℕ) : Set (AlgebraicClosure k) :=
  {y | y ^ Q = y ∧ y ≠ 0 ∧ y ≠ 1 ∧ y ≠ algebraMap k _ c}

theorem pts_facts {c : k} {Q : ℕ} {x : Σ v : ValuationSubring (RatFunc k),
      IsLocalRing.ResidueField v →+* AlgebraicClosure k}
    (hx : x ∈ Pts (K := RatFunc k) k (FourPuncturePlaces k c) Q) :
    ∃ (hk : ∀ a : k, algebraMap k (RatFunc k) a ∈ x.1) (hz : RatFunc.X ∈ x.1),
      (∀ a : k, x.2 (IsLocalRing.residue x.1 ⟨algebraMap k (RatFunc k) a, hk a⟩) =
        algebraMap k _ a) ∧
      x.2 (resid x.1 RatFunc.X) = x.2 (IsLocalRing.residue x.1 ⟨RatFunc.X, hz⟩) ∧
      x.1.valuation RatFunc.X = 1 ∧ x.1.valuation (RatFunc.X - 1) = 1 ∧
      x.1.valuation (RatFunc.X - RatFunc.C c) = 1 := by
  obtain ⟨⟨_, hk⟩, hS, h3, _⟩ := hx
  simp only [FourPuncturePlaces, Set.mem_ofPred_eq, not_or, not_not] at hS
  obtain ⟨h0, h1, h2⟩ := hS
  have hz : RatFunc.X ∈ x.1 := (ValuationSubring.valuation_le_one_iff _ _).mp h0.le
  refine ⟨hk, hz, fun a => ?_, by rw [resid_mem hz], h0, h1, h2⟩
  rw [← resid_mem (hk a)]; exact h3 a

theorem vOf_val (y : L) (g : k[X]) (hg : aeval y g ≠ 0) : (vOf k y).valuation (ι g) = 1 := by
  have h1 : ι g ∈ vOf k y := ⟨g, 1, by simp, by simp⟩
  have h2 : (ι g)⁻¹ ∈ vOf k y := ⟨1, g, hg, by rw [map_one, one_div]⟩
  have hu : IsUnit (⟨ι g, h1⟩ : vOf k y) := IsUnit.of_mul_eq_one (⟨_, h2⟩ : vOf k y) (Subtype.ext (by
    rw [MulMemClass.coe_mul, OneMemClass.coe_one]; exact mul_inv_cancel₀ (iota_ne y hg)))
  exact (ValuationSubring.valuation_eq_one_iff _ _).mp hu

theorem aeval_pow_Q {Q : ℕ} (hadd : ∀ a b : L, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hkQ : ∀ a : k, (algebraMap k L a) ^ Q = algebraMap k L a) {y : L} (hy : y ^ Q = y)
    (g : k[X]) : (aeval y g) ^ Q = aeval y g := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, hadd, ha, hb]
  | monomial n c => rw [aeval_monomial, mul_pow, hkQ, ← pow_mul, mul_comm n Q, pow_mul, hy]

theorem bij (c : k) (Q : ℕ) (hQ : 1 < Q)
    (hadd : ∀ a b : AlgebraicClosure k, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hkQ : ∀ a : k, (algebraMap k (AlgebraicClosure k) a) ^ Q = algebraMap k _ a) :
    Set.BijOn (fun x => x.2 (resid x.1 RatFunc.X)) (Pts (K := RatFunc k) k (FourPuncturePlaces k c) Q) (FrobeniusPointsOffBranch c Q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hk, hz, hφk, hres, h0, h1, h2⟩ := pts_facts hx
    have h4 := hx.2.2.2
    simp only [FrobeniusPointsOffBranch, Set.mem_ofPred_eq]
    rw [hres]
    refine ⟨h4 _, ?_, ?_, ?_⟩
    · have := nz_of_val x.1 hk hz x.2 hφk X (by rw [iota_X]; exact h0)
      rwa [aeval_X] at this
    · have := nz_of_val x.1 hk hz x.2 hφk (X - 1) (by rw [map_sub, iota_X, map_one]; exact h1)
      rw [map_sub, aeval_X, map_one] at this
      exact sub_ne_zero.mp this
    · have := nz_of_val x.1 hk hz x.2 hφk (X - C c) (by rw [iota_X_sub_C]; exact h2)
      rw [map_sub, aeval_X, aeval_C] at this
      exact sub_ne_zero.mp this
  · intro x1 hx1 x2 hx2 he
    obtain ⟨hk1, hz1, hφk1, hres1, -⟩ := pts_facts hx1
    obtain ⟨hk2, hz2, hφk2, hres2, -⟩ := pts_facts hx2
    simp only at he
    rw [hres1, hres2] at he
    obtain ⟨v1, φ1⟩ := x1
    obtain ⟨v2, φ2⟩ := x2
    rw [sig_eq v1 hk1 hz1 φ1 hφk1 _ rfl, sig_eq v2 hk2 hz2 φ2 hφk2 _ rfl]
    simp only at he
    rw [he]
  · rintro y ⟨hyQ, hy0, hy1, hyc⟩
    have hmem : ∀ a : k, algebraMap k (RatFunc k) a ∈ vOf k y := fun a =>
      ⟨C a, 1, by simp, by rw [map_one, div_one, RatFunc.algebraMap_C]; rfl⟩
    have hX : RatFunc.X ∈ vOf k y := ⟨X, 1, by simp, by rw [map_one, div_one, iota_X]⟩
    refine ⟨⟨vOf k y, residueMapAtPoint k y⟩, ⟨⟨?_, hmem⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro htop
      have hm : (X ^ Q - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hQ
      have htop' : vOf k y = ⊤ := htop
      have hin : (ι (X ^ Q - X))⁻¹ ∈ vOf k y := by rw [htop']; exact ValuationSubring.mem_top _
      obtain ⟨a, b, hb, h⟩ := hin
      have hιm : ι (X ^ Q - X) ≠ 0 := RatFunc.algebraMap_ne_zero hm
      have e : ι b = ι (a * (X ^ Q - X)) := by
        rw [eq_div_iff (iota_ne y hb)] at h
        rw [map_mul, ← h]; field_simp
      have e2 := RatFunc.algebraMap_injective k e
      apply hb
      rw [e2, map_mul, map_sub, map_pow, aeval_X, hyQ, sub_self, mul_zero]
    · simp only [FourPuncturePlaces, Set.mem_ofPred_eq, not_or, not_not]
      refine ⟨?_, ?_, ?_⟩
      · rw [← iota_X]; exact vOf_val y X (by rwa [aeval_X])
      · have := vOf_val (k := k) y (X - 1) (by rw [map_sub, aeval_X, map_one]; exact sub_ne_zero.mpr hy1)
        rwa [map_sub, iota_X, map_one] at this
      · have := vOf_val (k := k) y (X - C c) (by rw [map_sub, aeval_X, aeval_C]; exact sub_ne_zero.mpr hyc)
        rwa [iota_X_sub_C] at this
    · intro a
      show residueMapAtPoint k y (resid (vOf k y) (algebraMap k (RatFunc k) a)) = _
      rw [resid_mem (hmem a), residueMapAtPoint_res, th_eq _ (a := C a) (b := 1) (by simp)
        (by rw [map_one, div_one, RatFunc.algebraMap_C]; rfl)]
      simp
    · intro w
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
      show (residueMapAtPoint k y (IsLocalRing.residue _ r)) ^ Q = residueMapAtPoint k y (IsLocalRing.residue _ r)
      rw [residueMapAtPoint_res]
      obtain ⟨a, b, hb, hr⟩ := r.2
      rw [th_eq r hb hr, div_pow, aeval_pow_Q hadd hkQ hyQ, aeval_pow_Q hadd hkQ hyQ]
    · show residueMapAtPoint k y (resid (vOf k y) RatFunc.X) = y
      rw [resid_mem hX, residueMapAtPoint_res, th_eq _ (a := X) (b := 1) (by simp) (by rw [map_one, div_one, iota_X])]
      simp

theorem pts_val {c : k} {Q : ℕ} {x : Σ v : ValuationSubring (RatFunc k),
      IsLocalRing.ResidueField v →+* AlgebraicClosure k}
    (hx : x ∈ Pts (K := RatFunc k) k (FourPuncturePlaces k c) Q) (g : k[X]) :
    x.2 (resid x.1 (ι g)) = aeval (x.2 (resid x.1 RatFunc.X)) g := by
  obtain ⟨hk, hz, hφk, hres, -⟩ := pts_facts hx
  rw [hres, resid_mem (pol_mem x.1 hk hz g)]
  exact pol_val x.1 hk hz x.2 hφk g

end RationalPointsBijection
end Hzk
end G
end PadicSections
