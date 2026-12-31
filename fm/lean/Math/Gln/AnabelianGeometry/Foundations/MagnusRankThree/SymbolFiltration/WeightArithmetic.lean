import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap


namespace PadicSections
namespace MagnusRankThree

open MagnusFiltration MagnusFiltration.SurfaceWeightFiltration

theorem zsmul_mem_weightIdeal_of_pow_dvd {p g w n j k : ℕ} (c : ℤ) (hc : (p : ℤ) ^ k ∣ c) {y : SurfaceWordRing p g w n}
    (hy : y ∈ J p g w n j) : c • y ∈ J p g w n (k + j) := by
  obtain ⟨t, rfl⟩ := hc
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_assoc]
  have hp : (p : SurfaceWordRing p g w n) ^ k ∈ J p g w n k := by simpa using pow_mem (p_mem p g w n) k
  exact mul_mem hp (mul_left_mem _ hy)

theorem pow_mul_mem_weightIdeal {p g w n j : ℕ} (k : ℕ) {y : SurfaceWordRing p g w n}
    (hy : y ∈ J p g w n j) : (p : SurfaceWordRing p g w n) ^ k * y ∈ J p g w n (k + j) := by
  have hp : (p : SurfaceWordRing p g w n) ^ k ∈ J p g w n k := by simpa using pow_mem (p_mem p g w n) k
  exact mul_mem hp hy

theorem proj_mem_weightIdeal (p : ℕ) [Fact p.Prime] (g : ℕ) {w : ℕ} (hw : 1 ≤ w) {m n j : ℕ}
    (hmn : m ≤ n) {y : SurfaceWordRing p g w n} (hy : y ∈ J p g w n j) :
    SurfaceWordRingMaps.proj p g hw hmn y ∈ J p g w m j := by
  obtain ⟨P, hP, rfl⟩ := hy
  exact ⟨P, hP, (SurfaceWordRingMaps.proj_mk p g hw hmn P).symm⟩

theorem mul_sub_one_sub_add_eq_mul {R : Type} [Ring R] (a b : R) :
    a * b - 1 - ((a - 1) + (b - 1)) = (a - 1) * (b - 1) := by noncomm_ring

noncomputable def AdditiveMapModDoubleWeight (p g w n : ℕ) {F : Type} [Group F] (φ : F →* (SurfaceWordRing p g w n)ˣ)
    (hφ : ∀ f, ((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1 ∈ J p g w n w) :
    F →* Multiplicative (SurfaceWordRing p g w n ⧸ J p g w n (w + w)) where
  toFun f := Multiplicative.ofAdd
    (QuotientAddGroup.mk (((φ f : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1))
  map_one' := by simp
  map_mul' a b := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq, map_mul, Units.val_mul]
    have e := mul_sub_one_sub_add_eq_mul ((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) ((φ b : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n)
    have e2 : -(((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) * ((φ b : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) +
        ((((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) + (((φ b : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1)) =
        -((((φ a : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1) * (((φ b : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1)) := by
      rw [← e]; abel
    rw [e2]
    exact neg_mem (mul_mem (hφ a) (hφ b))

end MagnusRankThree
end PadicSections
