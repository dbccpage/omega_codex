import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.DivisibleDivisor
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover

noncomputable section

namespace PadicSections
namespace G
namespace TwoPlaceKummerRoot

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem val_one {E : Type} [Field E] [Algebra L E] (W : ValuationSubring E) (V : HPlace k L)
    (hW : W.comap (algebraMap L E) = V.1) (x : L) (hx : V.1.valuation x = 1) :
    W.valuation (algebraMap L E x) = 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : x ∈ V.1 := (V.1.valuation_le_one_iff x).1 hx.le
  have h2 : x⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [← hW] at h1 h2
  have a1 : W.valuation (algebraMap L E x) ≤ 1 := (W.valuation_le_one_iff _).2 h1
  have a2 : W.valuation (algebraMap L E x⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : W.valuation (algebraMap L E x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hx0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

theorem deg_single (hB : twBase k L A l) (V : HPlace k L) : HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  obtain ⟨hk, hF, -⟩ := hB
  haveI := hk
  have h1 : V.deg = 1 := (PadicSections.V.CBaseT_base k L hF).2.2.2.2.2.1 V
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), h1]
  simp

theorem exists_f (hT : twTowHyp k L A l S) (b : ℕ) (V V' : HPlace k L) :
    ∃ f : L, f ≠ 0 ∧ ∃ E : HDiv k L,
      IsDivOf k L f (-(((l ^ b : ℕ) : ℤ) • E) + (Finsupp.single V 1 - Finsupp.single V' 1)) := by
  obtain ⟨hk, hFb, hF, hA, halg, hl, hl0, -⟩ := hT
  haveI := hk
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  set X : HDiv k L := Finsupp.single V 1 - Finsupp.single V' 1 with hXdef
  have hX : X ∈ DegreeZeroDivisors k L := by
    show degHom k L X = 0
    rw [hXdef, map_sub]
    show HDiv.deg _ - HDiv.deg _ = 0
    rw [deg_single hB, deg_single hB, sub_self]
  have hN : 1 ≤ l ^ b := Nat.one_le_pow _ _ hl.pos
  have hN0 : ((l ^ b : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hl0
  obtain ⟨y, hy⟩ := PadicSections.K.ClTorDivP_main k L (Or.inr hFb) hF (l ^ b) hN hN0
    (QuotientAddGroup.mk ⟨X, hX⟩)
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq] at hy
  rw [AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨f, hf, hfD⟩ := hy
  refine ⟨f, hf, (E : HDiv k L), ?_⟩
  convert hfD using 1
  skip

theorem two (hT : twTowHyp k L A l S) (b : ℕ) (W : towerPlace k L A l S) (V V' : HPlace k L)
    (hV : V ∈ S) (hV' : V' ∈ S) (hne : V ≠ V') (hW : W.1.comap (algebraMap L _) = V.1) (t : L)
    (ht : IsUnif V t) :
    ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1 := by
  obtain ⟨f, hf, E, hfD⟩ := exists_f (A := A) hT b V V'
  obtain ⟨hk, hFb, hF, hA, halg, hl, hl0, -⟩ := hT
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  obtain ⟨y, hy⟩ := DivisibleDivisorRoot.root (S := S) hB b f hf _ hfD (fun U hU => by
    have h1 : U ≠ V := fun h => hU (h ▸ hV)
    have h2 : U ≠ V' := fun h => hU (h ▸ hV')
    simp [h1.symm, h2.symm])
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have htne : t ≠ 0 := by rintro rfl; simp at ht0
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    exact hf ((algebraMap L (twT k L A l S)).injective (by rw [← hy, map_zero]))
  set n : ℤ := E V
  set N : ℤ := ((l ^ b : ℕ) : ℤ)
  refine ⟨y * algebraMap L _ t ^ n, mul_ne_zero hy0 (zpow_ne_zero _ ((map_ne_zero _).2 htne)), ?_⟩
  have hpow : (y * algebraMap L (twT k L A l S) t ^ n) ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ) =
      algebraMap L (twT k L A l S) (f * t ^ (n * N) * t ^ (-1 : ℤ)) := by
    rw [mul_pow, hy, map_mul, map_mul, map_zpow₀, map_zpow₀, zpow_mul]
    congr 2
    rw [show N = ((l ^ b : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [hpow]
  apply val_one W.1 V hW
  have hDV := hfD V t ht
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, hDV]
  have hc : ((-(N • E) + (Finsupp.single V (1 : ℤ) - Finsupp.single V' 1) : HDiv k L) V) =
      -(N * n) + 1 := by
    simp [Finsupp.single_apply, hne, n]
  rw [hc, ← zpow_add₀ ht0, ← zpow_add₀ ht0]
  rw [show -(N * n) + 1 + n * N + -1 = 0 by ring, zpow_zero]

end TwoPlaceKummerRoot
end G
end PadicSections

end
