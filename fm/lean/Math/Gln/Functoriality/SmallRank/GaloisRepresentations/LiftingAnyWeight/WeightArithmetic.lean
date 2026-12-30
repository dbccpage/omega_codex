import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.WeightTilings

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace HarrisStepWeightArithmetic
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

lemma range_rev (n : ℕ) {α : Type} (f : ℕ → α) :
    (Multiset.range n).map (fun j => f (n - 1 - j)) = (Multiset.range n).map f := by
  have e : (Multiset.range n).map (fun j => n - 1 - j) = Multiset.range n := by
    refine Multiset.Nodup.ext (Multiset.Nodup.map_on ?_ (Multiset.nodup_range n)) (Multiset.nodup_range n) |>.2 ?_
    · intro x hx y hy h
      simp only [Multiset.mem_range] at hx hy
      omega
    · intro x
      simp only [Multiset.mem_map, Multiset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        omega
      · intro hx
        exact ⟨n - 1 - x, by omega, by omega⟩
  conv_rhs => rw [← e]
  rw [Multiset.map_map]
  rfl

lemma sumset_map_add_left₃ (X Y : Multiset ℂ) (c : ℂ) : multisetSumset X (Y.map (c + ·)) = (multisetSumset X Y).map (c + ·) := by
  simp only [multisetSumset, Multiset.map_bind, Multiset.map_map]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  simp only [Function.comp]
  ring

lemma ap_map {n s : ℕ} {a : ℤ} (n0 : 0 < n) (ha : 2 * a = (n - 1) * (1 - s)) (c : ℂ) :
    ((Multiset.range n).map fun j : ℕ => a + s * j).map (fun x : ℤ => c - (x : ℂ)) =
      (apM n s).map ((c - ((n : ℂ) - 1) / 2) + ·) := by
  have hc : (2 : ℂ) * a = (n - 1) * (1 - s) := by exact_mod_cast ha
  rw [apM, Multiset.map_map, Multiset.map_map, ← range_rev n]
  refine Multiset.map_congr rfl fun j hj => ?_
  have hj' : j ≤ n - 1 := by have := Multiset.mem_range.1 hj; omega
  have e : ((n - 1 - j : ℕ) : ℂ) = (n : ℂ) - 1 - j := by
    rw [Nat.cast_sub hj', Nat.cast_sub (by omega)]; simp
  simp only [Function.comp]
  push_cast
  linear_combination (-1 / 2 : ℂ) * hc - (s : ℂ) * e

lemma cancel {n s : ℕ} {a : ℤ} (n0 : 0 < n) (s0 : 0 < s) (ha : 2 * a = (n - 1) * (1 - s)) (t : ℂ)
    (Ψ : Multiset ℂ) (H : Multiset ℤ)
    (e : multisetSumset Ψ (((Multiset.range n).map fun j : ℕ => a + s * j).map (fun x : ℤ => t - (x : ℂ))) =
      multisetSumset (apM n s) (H.map (fun x : ℤ => t - (x : ℂ)))) :
    Ψ = H.map fun x : ℤ => ((n : ℂ) - 1) / 2 - x := by
  set c : ℂ := t - ((n : ℂ) - 1) / 2 with hc
  have e2 : H.map (fun x : ℤ => t - (x : ℂ)) = (H.map fun x : ℤ => ((n : ℂ) - 1) / 2 - x).map (c + ·) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp, hc]
    ring
  rw [ap_map n0 ha, e2, sumset_map_add_left₃, sumset_map_add_left₃] at e
  have e3 := Multiset.map_injective (add_right_injective c) e
  have nz : apM n s ≠ 0 := fun z => by
    have := congrArg Multiset.card z
    simp [apM] at this
    omega
  refine PolarisedDeformation.K.monomialIrreducibility_statement.2.1 _ _ _ nz ?_
  rw [e3]
  exact (PolarisedDeformation.K.monomialIrreducibility_statement.2.2.2 0 _ _).1

lemma nodup_sum {n s : ℕ} (s0 : 0 < s) (t : ℂ) (H : Multiset ℤ) (nd : H.Nodup)
    (spr : ∀ x ∈ H, ∀ y ∈ H, x - y < s) :
    (multisetSumset (apM n s) (H.map (fun x : ℤ => t - (x : ℂ)))).Nodup := by
  have e : multisetSumset (apM n s) (H.map (fun x : ℤ => t - (x : ℂ))) =
      ((Multiset.range n) ×ˢ H).map fun p : ℕ × ℤ =>
        (s : ℂ) * ((p.1 : ℂ) - ((n : ℂ) - 1) / 2) + (t - (p.2 : ℂ)) := by
    simp only [multisetSumset, apM, Multiset.bind_map, SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map]
    rfl
  rw [e]
  refine Multiset.Nodup.map_on ?_ ((Multiset.nodup_range n).product nd)
  rintro ⟨i, x⟩ hp ⟨j, y⟩ hq h
  have hx : x ∈ H := (Multiset.mem_product.1 hp).2
  have hy : y ∈ H := (Multiset.mem_product.1 hq).2
  have h1 : (s : ℂ) * ((i : ℂ) - j) = (x : ℂ) - y := by
    simp only at h
    linear_combination h
  have h2 : (s : ℤ) * ((i : ℤ) - j) = x - y := by exact_mod_cast h1
  have a1 := spr x hx y hy
  have a2 := spr y hy x hx
  have s0' : (0 : ℤ) < s := by exact_mod_cast s0
  have eij : (i : ℤ) = j := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with c | c
    · have : (s : ℤ) * ((i : ℤ) - j) ≤ (s : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) s0'.le
      omega
    · have : (s : ℤ) * 1 ≤ (s : ℤ) * ((i : ℤ) - j) := mul_le_mul_of_nonneg_left (by omega) s0'.le
      omega
  rw [eij] at h2
  have : x = y := by
    have : x - y = 0 := by rw [← h2]; ring
    omega
  have : i = j := by exact_mod_cast eij
  simp [*]

end HarrisStepWeightArithmetic
end AutomorphyLifting.X
