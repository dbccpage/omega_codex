import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationSeparated

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps

namespace LetterRaisingWeights

theorem list_mem {p g w n : ℕ} {ι : Type} (a : ι → SurfaceWordRing p g w n) (ha : ∀ i, a i ∈ J p g w n w) :
    ∀ l : List ι, (l.map a).prod ∈ J p g w n (w * l.length)
  | [] => by simpa using mem_zero (1 : SurfaceWordRing p g w n)
  | c :: l => by
    have := mul_mem (ha c) (list_mem a ha l)
    rw [List.map_cons, List.prod_cons, List.length_cons]
    exact anti (le_of_eq (by ring)) this

theorem prod_map_sub_prod_map_telescope_deg {p g w n t : ℕ} {ι : Type} (a b : ι → SurfaceWordRing p g w n)
    (ha : ∀ i, a i ∈ J p g w n w) (hb : ∀ i, b i ∈ J p g w n w)
    (hab : ∀ i, a i - b i ∈ J p g w n (w + t)) :
    ∀ l : List ι, (l.map a).prod - (l.map b).prod ∈ J p g w n (w * l.length + t)
  | [] => by simp only [List.map_nil, List.prod_nil, sub_self]; exact zero_mem _
  | c :: l => by
    have e : (List.map a (c :: l)).prod - (List.map b (c :: l)).prod =
        (a c - b c) * (l.map a).prod + b c * ((l.map a).prod - (l.map b).prod) := by
      simp only [List.map_cons, List.prod_cons]; noncomm_ring
    rw [e]
    have h1 := mul_mem (hab c) (list_mem a ha l)
    have h2 := mul_mem (hb c) (prod_map_sub_prod_map_telescope_deg a b ha hb hab l)
    rw [List.length_cons]
    exact add_mem (anti (le_of_eq (by ring)) h1) (anti (le_of_eq (by ring)) h2)

theorem shift {p g w n : ℕ} (T : SurfaceWordRing p g w n →+* SurfaceWordRing p g w n) (t : ℕ)
    (hT : ∀ i, T (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) ∈ J p g w n w)
    (hd : ∀ i, T (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) - SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) ∈
      J p g w n (w + t))
    (j : ℕ) (u : SurfaceWordRing p g w n) (hu : u ∈ J p g w n j) : T u - u ∈ J p g w n (j + t) := by
  obtain ⟨P, hP, rfl⟩ := hu
  rw [TruncCoef.expand P, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun v _ => ?_
  obtain ⟨q, hq⟩ := hP v
  have hwt : freeMonoidWordWeight (fun _ : SL g => w) v = w * v.toList.length := by
    simp [freeMonoidWordWeight, List.map_const', List.sum_replicate, Nat.mul_comm]
  have hword : SurfaceWordRing.mk p g w n (word ℤ v) =
      (v.toList.map fun i => SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)).prod := by
    rw [word, map_list_prod, List.map_map]; rfl
  have hTw : T (SurfaceWordRing.mk p g w n (word ℤ v)) =
      (v.toList.map fun i => T (SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i))).prod := by
    rw [hword, map_list_prod, List.map_map]; rfl
  have hD : T (SurfaceWordRing.mk p g w n (word ℤ v)) - SurfaceWordRing.mk p g w n (word ℤ v) ∈
      J p g w n (w * v.toList.length + t) := by
    rw [hTw, hword]
    exact prod_map_sub_prod_map_telescope_deg _ _ hT (fun i => X_mem p g w n i) hd v.toList
  rw [map_zsmul, map_zsmul, ← zsmul_sub, hq, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, mul_assoc]
  refine anti ?_ (mul_mem (pow_mem (p_mem p g w n) _) (mul_left_mem _ hD))
  rw [hwt]
  generalize w * v.toList.length = W
  omega

end LetterRaisingWeights

end MagnusFiltration
end PadicSections
