import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.RegularNilpotentJordanForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.CyclotomicResultantBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.RootsOfUnitySums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigMonodromyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DiagonalTraceField
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.PerfectSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TwistedFrobeniusPointCount
section

open LarsenPinkRootElements

namespace DworkFamily.Q

theorem groupMainT {n : ℕ} [NeZero n] (h3 : 3 ≤ n) : ∃ J, GroupMainT n J :=
  CompositeTorusExponents.groupMainT_of (CompositeTorusExponents.bigExT torusFullT rootFullT geoT (lpIneq geoT (esc geoT normalSL)) dims)
    uni longRootSubgroupExists_holds r1 form containsAllTransvections_holds transvectionGeneration_holds (simp transvectionGeneration_holds) h3

end DworkFamily.Q
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

abbrev HfS (K : Type) [Field K] (M : ℕ) : Finset (Fin (M + 1) → K) :=
  (Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K (M + 1))).filter (fun ξ => ∏ k, ξ k = 1)

abbrev fc {s : ℕ} (F : (Fin s → K) → K) (ξ : Fin s → K) (Q : ℕ) : ℕ :=
  Nat.card {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ Q = ξ i * x i}

theorem pow_eq_one_and_prod_eq_one_of_mem₂ {ξ : Fin (M + 1) → K} (hξ : ξ ∈ HfS K M) :
    (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1 := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hξ
  exact ⟨fun k => (mem_rootsOfUnityFinset_iff₂ (Nat.succ_pos M)).1 (Fintype.mem_piFinset.1 h1 k), h2⟩

theorem hsum (hQ : 1 < Q) {ξ : Fin (M + 1) → K} (hξ : ξ ∈ HfS K M) :
    ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)))),
        (if x ≠ 0 ∧ ∀ i, x i ^ Q = ξ i * x i then WeightedFibreParameterCount ρ Q M x else 0) := by
  have h1 : ∀ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => insert 0 (RootsOfUnityFinset₃ K ((Q - 1) * (M + 1)))),
        ρ s * (if x ≠ 0 ∧ DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1 x = 0 ∧
          ∀ i, x i ^ Q = ξ i * x i then 1 else 0) := by
    intro s _
    rw [fc, card_eq hQ (Nat.succ_pos M) (pow_eq_one_and_prod_eq_one_of_mem₂ hξ).1, Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases c : x ≠ 0 ∧ ∀ i, x i ^ Q = ξ i * x i
  · rw [if_pos c]
    unfold WeightedFibreParameterCount
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases d : DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1 x = 0
    · rw [if_pos ⟨c.1, d, c.2⟩, if_pos d, mul_one]
    · rw [if_neg (fun e => d e.2.1), if_neg d, mul_zero]
  · rw [if_neg c]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg (fun e => c ⟨e.1, e.2.2⟩), mul_zero]

variable [IsAlgClosed K]

theorem twistedCount_eq_average_over_roots (hN : ((M + 1 : ℕ) : K) ≠ 0) (t : K → E) (L : Fin (M + 1) → ℕ)
    (F : (Fin (M + 1) → K) → K) :
    tcA t F {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ((((M + 1) ^ M : ℕ) : E) * ((Q : E) - 1))⁻¹ *
        ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ * (fc F ξ Q : E) := by
  have hH : {ξ : Fin (M + 1) → K | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} = ↑(HfS K M) := by
    ext ξ
    simp [mem_rootsOfUnityFinset_iff₂ (Nat.succ_pos M)]
  have hcard : Nat.card ↑(↑(HfS K M) : Set (Fin (M + 1) → K)) = (M + 1) ^ M := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact card_Hf hN
  unfold tcA
  rw [hH, finsum_mem_coe_finset, hcard]

variable [CharZero E]

theorem dwork_count_closed_form (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0) (hQE : (Q : E) - 1 ≠ 0) (hodd : Odd (M + 1)) (hNQ : (M + 1) ∣ Q - 1)
    (t : K → E) (L : Fin (M + 1) → ℕ) (hL : L 0 = 0) :
    ((Q : E) - 1) * ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₃ K (Q - 1)), ∑ z ∈ RootsOfUnityFinset₃ K (Q - 1),
        DworkSideSummandAllRanks ρ (fun y => t (y ^ ((Q - 1) / (M + 1)))) L z y := by
  have hNE : ((M + 1 : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero M)
  have hNM : (((M + 1) ^ M : ℕ) : E) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hNE
  have e1 : ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ((((M + 1) ^ M : ℕ) : E) * ((Q : E) - 1))⁻¹ * ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ *
        ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) := by
    rw [← sum_mul_sum_comm_weighted]
    exact Finset.sum_congr rfl fun s _ => by rw [twistedCount_eq_average_over_roots hN]
  have e2 : ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ *
        ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * (fc (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1) ξ Q : E) =
      ∑ ξ ∈ HfS K M, (∏ i, t (ξ i) ^ L i)⁻¹ *
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K ((Q - 1) * (M + 1))),
        (if ∀ i, x i ^ Q = ξ i * x i then ρ (x 0 ^ (M + 1) * DworkPartialFormAllRanks M x) else 0) :=
    Finset.sum_congr rfl fun ξ hξ => by
      rw [hsum hQ hξ, twisted_count_eq_rootsOfUnity_sum R hQ hadd hodd (pow_eq_one_and_prod_eq_one_of_mem₂ hξ).1 (pow_eq_one_and_prod_eq_one_of_mem₂ hξ).2]
  rw [e1, e2, sum_eq_sum_rootsOfUnity_tuples hQ t L, sum_eq_iterated_sum_rootsOfUnity R hQ hadd hN hodd hNQ t L hL]
  field_simp
end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

theorem inner (R : Rho ρ Q h) (hQ : 1 < Q) {c : K} (hc : c ^ Q = c) (f : K → E) (P : E)
    (hf : ∀ b, f b = ρ b * P) :
    ∑ b ∈ RootsOfUnityFinset₃ K (Q - 1), (if b = c then f b else 0) = ρ c * P := by
  by_cases h0 : c = 0
  · subst h0
    rw [R.zero, zero_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg ((mem_rootsOfUnityFinset_pred_iff hQ).1 hb).1]
  · rw [Finset.sum_eq_single_of_mem c ((mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨h0, hc⟩)]
    · rw [if_pos rfl, hf]
    · intro b _ hb
      rw [if_neg hb]

theorem sum_piFinset_snoc_rootsOfUnity (R : Rho ρ Q h) (hQ : 1 < Q) (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (chi c1 : K → E) (a : Fin (M + 1 + 1) → ℕ) (L : Fin (M + 1) → ℕ)
    (hlast : ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (chi y ^ a (Fin.last (M + 1)))⁻¹ = ρ y)
    (h0 : ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (chi y ^ a 0)⁻¹ = ρ y)
    (hk : ∀ k : Fin M, ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (chi y ^ a k.succ.castSucc)⁻¹ =
      ρ y * (c1 y ^ L k.succ)⁻¹)
    {v : K} (hv : v ∈ RootsOfUnityFinset₃ K (Q - 1)) :
    ∑ u ∈ Fintype.piFinset (fun _ : Fin (M + 1) => RootsOfUnityFinset₃ K (Q - 1)),
      (if ∑ i, (Fin.snoc (α := fun _ => K) u v : Fin (M + 1 + 1) → K) i = 0 then
        ∏ i, (chi ((Fin.snoc (α := fun _ => K) u v : Fin (M + 1 + 1) → K) i) ^ a i)⁻¹ else 0) =
    ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₃ K (Q - 1)),
      ρ v * ρ (-v - ∑ k, y k) * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹) := by
  rw [sum_pi_cons, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy' := Fintype.mem_piFinset.1 hy
  have hvQ := ((mem_rootsOfUnityFinset_pred_iff hQ).1 hv).2
  have hS : (∑ k, y k) ^ Q = ∑ k, y k :=
    sum_pow_eq_self_of_additive_pow hQ hadd _ _ fun k _ => ((mem_rootsOfUnityFinset_pred_iff hQ).1 (hy' k)).2
  have hc : (-v - ∑ k, y k) ^ Q = -v - ∑ k, y k :=
    sub_pow_eq_self_of_additive_pow hQ hadd (neg_pow_eq_self_of_additive_pow hQ hadd hvQ) hS
  have hsum : ∀ b : K, ∑ i, (Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
      Fin (M + 1 + 1) → K) i = b + ∑ k, y k + v := by
    intro b
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hprod : ∀ b ∈ RootsOfUnityFinset₃ K (Q - 1),
      ∏ i, (chi ((Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
        Fin (M + 1 + 1) → K) i) ^ a i)⁻¹ =
      ρ b * (ρ v * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹)) := by
    intro b hb
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero]
    rw [h0 b hb, hlast v hv, Finset.prod_congr rfl (fun k _ => hk k _ (hy' k))]
    ring
  have e : ∀ b ∈ RootsOfUnityFinset₃ K (Q - 1),
      (if ∑ i, (Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
        Fin (M + 1 + 1) → K) i = 0 then
        ∏ i, (chi ((Fin.snoc (α := fun _ => K) (Fin.cons b y : Fin (M + 1) → K) v :
          Fin (M + 1 + 1) → K) i) ^ a i)⁻¹ else 0) =
      if b = -v - ∑ k, y k then ρ b * (ρ v * ∏ k, (ρ (y k) * (c1 (y k) ^ L k.succ)⁻¹)) else 0 := by
    intro b hb
    have hiff : b + ∑ k, y k + v = 0 ↔ b = -v - ∑ k, y k := by
      constructor
      · intro hh
        linear_combination hh
      · intro hh
        rw [hh]
        ring
    rw [hsum, hprod b hb]
    simp only [hiff]
  rw [Finset.sum_congr rfl e, inner R hQ hc _ _ (fun _ => rfl)]
  ring

theorem connect [CharZero E] [IsAlgClosed K] (R : Rho ρ Q h) (hQ : 1 < Q)
    (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0)
    (chi c1 : K → E) (a : Fin (M + 1 + 1) → ℕ) (L : Fin (M + 1) → ℕ)
    (hlast : ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (chi y ^ a (Fin.last (M + 1)))⁻¹ = ρ y)
    (h0 : ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (chi y ^ a 0)⁻¹ = ρ y)
    (hk : ∀ k : Fin M, ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (chi y ^ a k.succ.castSucc)⁻¹ =
      ρ y * (c1 y ^ L k.succ)⁻¹) :
    ∑ y ∈ Fintype.piFinset (fun _ : Fin (M + 1 + 1) => RootsOfUnityFinset₃ K (Q - 1)),
      (if ∑ i, y i = 0 then ∏ i, (chi (y i) ^ a i)⁻¹ else 0) =
    ρ (-((M + 1 : ℕ) : K)) * ∑ y ∈ Fintype.piFinset (fun _ : Fin M => RootsOfUnityFinset₃ K (Q - 1)),
      ∑ z ∈ RootsOfUnityFinset₃ K (Q - 1), DworkSideSummandAllRanks ρ c1 L z y := by
  rw [sum_pi_snoc, Finset.sum_congr rfl
    (fun v hv => sum_piFinset_snoc_rootsOfUnity R hQ hadd chi c1 a L hlast h0 hk hv), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  set e : K := -((M + 1 : ℕ) : K) with he
  have he0 : e ≠ 0 := neg_ne_zero.2 hN
  have heQ : e ^ Q = e := neg_pow_eq_self_of_additive_pow hQ hadd (natCast_pow_eq_self_of_additive_pow hQ hadd _)
  have hinvQ : e⁻¹ ^ Q = e⁻¹ := by rw [inv_pow, heQ]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun v => e⁻¹ * v) (fun z => e * z) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have := (mem_rootsOfUnityFinset_pred_iff hQ).1 hv
    exact (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨mul_ne_zero (inv_ne_zero he0) this.1, by rw [mul_pow, hinvQ, this.2]⟩
  · intro z hz
    have := (mem_rootsOfUnityFinset_pred_iff hQ).1 hz
    exact (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨mul_ne_zero he0 this.1, by rw [mul_pow, heQ, this.2]⟩
  · intro v _
    field_simp
  · intro z _
    field_simp
  · intro v hv
    have hvF := (mem_rootsOfUnityFinset_pred_iff hQ).1 hv
    have e1 : v = e * (e⁻¹ * v) := by field_simp
    have e2 : -v = -(e * (e⁻¹ * v)) := by rw [← e1]
    have e3 : ((M + 1 : ℕ) : K) * (e⁻¹ * v) = -v := by
      rw [e2, he]
      ring
    unfold DworkSideSummandAllRanks
    rw [e3]
    conv_lhs => rw [e1]
    rw [R.mul _ _ heQ (by rw [mul_pow, hinvQ, hvF.2]), ← e1]
    ring
end
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Classical
open Polynomial Finset CharactersWithLocalConditions AutomorphyLiftingStatement NumberField DworkFamily.M

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {K E : Type} [Field K] [Field E] {ρ : K → E} {Q : ℕ} {h : K} {M : ℕ}

theorem dwork_jacobi_count_identity [CharZero E] [IsAlgClosed K] (R : Rho ρ Q h) (hQ : 1 < Q)
    (hadd : ∀ a b : K, (a + b) ^ Q = a ^ Q + b ^ Q)
    (hN : ((M + 1 : ℕ) : K) ≠ 0) (h2 : ((2 * (M + 1) : ℕ) : K) ≠ 0) (hodd : Odd (M + 1))
    (hD : 2 * (M + 1) ∣ Q - 1) (T t : K → E) (L : Fin (M + 1) → ℕ) (hL : L 0 = 0)
    (a : Fin (M + 1 + 1) → ℕ) (ha : ∀ i, ∑ ξ ∈ RootsOfUnityFinset₃ K (2 * (M + 1)), (T ξ ^ a i)⁻¹ = 0)
    (hlast : ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (T (y ^ ((Q - 1) / (2 * (M + 1)))) ^ a (Fin.last (M + 1)))⁻¹ = ρ y)
    (h0 : ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1), (T (y ^ ((Q - 1) / (2 * (M + 1)))) ^ a 0)⁻¹ = ρ y)
    (hk : ∀ k : Fin M, ∀ y ∈ RootsOfUnityFinset₃ K (Q - 1),
      (T (y ^ ((Q - 1) / (2 * (M + 1)))) ^ a k.succ.castSucc)⁻¹ =
      ρ y * (t (y ^ ((Q - 1) / (M + 1))) ^ L k.succ)⁻¹) :
    ∑ s ∈ RootsOfUnityFinset₃ K (Q - 1), ρ s * tcA t (DworkFamily.dw (M + 1) (s ^ (Q - 2)) 1)
        {ξ | (∀ k, ξ k ^ (M + 1) = 1) ∧ ∏ k, ξ k = 1} L Q =
      ρ (-((M + 1 : ℕ) : K)) * tcA T (DworkFamily.fer (2 * (M + 1)) (M + 1 + 1))
        {ξ | ∀ i, ξ i ^ (2 * (M + 1)) = 1} a Q := by
  have hQE : (Q : E) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hQ.ne')
  have hNQ : (M + 1) ∣ Q - 1 := (Dvd.intro_left 2 rfl).trans hD
  have h2E : ((2 * (M + 1) : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have j := jacobi_count_closed_form (E := E) hQ (Nat.succ_pos (M + 1)) h2 hD h2E hQE T a ha
  have s := dwork_count_closed_form R hQ hadd hN hQE hodd hNQ t L hL
  have c := connect R hQ hadd hN (fun y => T (y ^ ((Q - 1) / (2 * (M + 1)))))
    (fun y => t (y ^ ((Q - 1) / (M + 1)))) a L hlast h0 hk
  have jc := j.trans c
  have he : -((M + 1 : ℕ) : K) ∈ RootsOfUnityFinset₃ K (Q - 1) :=
    (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨neg_ne_zero.2 hN, neg_pow_eq_self_of_additive_pow hQ hadd (natCast_pow_eq_self_of_additive_pow hQ hadd _)⟩
  have hsq := R.sq _ he
  refine mul_left_cancel₀ hQE ?_
  rw [s, mul_left_comm, jc, ← mul_assoc, hsq, one_mul]
end

section conc
open DworkFamily.M.FiniteSubfieldCharSum

theorem rootFinset_eq_rootsOfUnityFinset {k : Type} [Field k] {n : ℕ} (hn : 0 < n) : rt k n = RootsOfUnityFinset₃ k n := by
  ext x
  rw [mem_rootsFinset hn, mem_rootsOfUnityFinset_iff₂ hn]

variable (P : Ideal Zb)

theorem not_mem_of_mul {N : ℕ} (h : ((2 * N : ℕ) : Zb) ∉ P) : (N : Zb) ∉ P ∧ (2 : Zb) ∉ P := by
  constructor
  · intro c
    apply h
    rw [Nat.cast_mul]
    exact P.mul_mem_left _ c
  · intro c
    apply h
    rw [Nat.cast_mul]
    exact P.mul_mem_right _ (by simpa using c)

variable [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field

theorem teichmullerLift_sq {N : ℕ} (h : ((2 * N : ℕ) : Zb) ∉ P) {ξ : Zb ⧸ P} (hξ : ξ ^ (2 * N) = 1) :
    tch N P (ξ ^ 2) = tch (2 * N) P ξ ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := lift P h hξ
  rw [teichmuller_mk_eq P h hz, ← map_pow, teichmuller_mk_eq P (not_mem_of_mul P h).1 (by rw [← pow_mul]; exact hz)]
  exact map_pow (algebraMap Zb Qb) z 2

theorem teichmullerLift_two_pow {N : ℕ} (h : ((2 * N : ℕ) : Zb) ∉ P) {ξ : Zb ⧸ P} (hξ : ξ ^ (2 * N) = 1) :
    tch 2 P (ξ ^ N) = tch (2 * N) P ξ ^ N := by
  obtain ⟨z, hz, rfl⟩ := lift P h hξ
  have h2 : ((2 : ℕ) : Zb) ∉ P := by simpa using (not_mem_of_mul P h).2
  rw [teichmuller_mk_eq P h hz, ← map_pow,
    teichmuller_mk_eq P h2 (by rw [← pow_mul, mul_comm]; exact hz)]
  exact map_pow (algebraMap Zb Qb) z N

theorem teichmullerLift_zero {m : ℕ} (hm : 0 < m) : tch m P 0 = 0 := by
  unfold tch
  rw [dif_neg]
  rintro ⟨z, hz, h0⟩
  have := congrArg (Ideal.Quotient.mk P) hz
  rw [map_pow, h0, zero_pow hm.ne', map_one] at this
  exact zero_ne_one this

variable {P}

theorem chr_eq {N Q : ℕ} (hN : 0 < N) (hs : Std (2 * N) P Q) {y : Zb ⧸ P} (hy : y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1)) :
    chr 2 P Q y = tch (2 * N) P (y ^ ((Q - 1) / (2 * N))) ^ N := by
  have D := dat P (m := 2 * N) (by omega) hs
  have hd : (y ^ ((Q - 1) / (2 * N))) ^ (2 * N) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel D.dvd]
    exact (mem_rootsOfUnityFinset_iff₂ D.Q0).1 hy
  obtain ⟨e, he⟩ := D.dvd
  have q1 : (Q - 1) / (2 * N) = e := by
    rw [he]
    exact Nat.mul_div_cancel_left e (by omega)
  have q2 : (Q - 1) / 2 = e * N := by
    rw [he, mul_assoc, mul_comm e N, ← mul_assoc, mul_comm 2 N, mul_assoc, mul_comm N,
      mul_assoc, mul_comm e, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  rw [← teichmullerLift_two_pow P hs.2.1 hd, q1, ← pow_mul, ← q2]
  rfl

theorem teichmullerLift_pow_div_eq_sq {N Q : ℕ} (hN : 0 < N) (hs : Std (2 * N) P Q) {y : Zb ⧸ P} (hy : y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1)) :
    tch N P (y ^ ((Q - 1) / N)) = tch (2 * N) P (y ^ ((Q - 1) / (2 * N))) ^ 2 := by
  have D := dat P (m := 2 * N) (by omega) hs
  have hd : (y ^ ((Q - 1) / (2 * N))) ^ (2 * N) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel D.dvd]
    exact (mem_rootsOfUnityFinset_iff₂ D.Q0).1 hy
  obtain ⟨e, he⟩ := D.dvd
  have q1 : (Q - 1) / (2 * N) = e := by
    rw [he]
    exact Nat.mul_div_cancel_left e (by omega)
  have q2 : (Q - 1) / N = e * 2 := by
    rw [he, show 2 * N * e = N * (e * 2) by ring]
    exact Nat.mul_div_cancel_left _ hN
  rw [← teichmullerLift_sq P hs.2.1 hd, q1, q2, pow_mul]

theorem rho_ex {N Q : ℕ} (hN : 0 < N) (hs : Std (2 * N) P Q) :
    ∃ h : Zb ⧸ P, Rho (K := Zb ⧸ P) (E := Qb) (chr 2 P Q) Q h := by
  have D := dat P (m := 2 * N) (by omega) hs
  have hQ := D.hQ
  have hQ0 := D.Q0
  have hpos2 : 0 < Q - 1 := hQ0
  have hchr : ∀ y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1), chr 2 P Q y = chi (2 * N) Q (tch (2 * N) P) y ^ N :=
    fun y hy => chr_eq hN hs hy
  have hr : ∀ y, y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1) → y ∈ rt (Zb ⧸ P) (Q - 1) := fun y hy => by
    rw [rootFinset_eq_rootsOfUnityFinset hpos2]
    exact hy
  have h0 : chr 2 P Q (0 : Zb ⧸ P) = 0 := by
    have : 0 < (Q - 1) / 2 := by
      obtain ⟨e, he⟩ := D.dvd
      have : 2 ∣ Q - 1 := ⟨N * e, by rw [he, mul_assoc]⟩
      exact Nat.div_pos (Nat.le_of_dvd hQ0 this) (by omega)
    unfold chr
    rw [zero_pow this.ne', teichmullerLift_zero P (by omega)]
  have hdv : 2 ∣ Q - 1 := (Dvd.intro _ rfl : 2 ∣ 2 * N).trans D.dvd
  have hb : 0 < (Q - 1) / 2 := Nat.div_pos (Nat.le_of_dvd hQ0 hdv) (by omega)
  obtain ⟨g, hg, hg1⟩ := exists_pow_ne (k := Zb ⧸ P) D.cQ hb (Nat.div_lt_self hQ0 (by omega))
  have hg' : g ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1) := by
    rw [← rootFinset_eq_rootsOfUnityFinset hpos2]
    exact hg
  refine ⟨g, h0, ?_, ?_, hg', ?_⟩
  · intro a b ha hb'
    by_cases a0 : a = 0
    · rw [a0, zero_mul, h0, zero_mul]
    by_cases b0 : b = 0
    · rw [b0, mul_zero, h0, mul_zero]
    have ha' := (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨a0, ha⟩
    have hb'' := (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨b0, hb'⟩
    have hab : a * b ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1) := (mem_rootsOfUnityFinset_pred_iff hQ).2 ⟨mul_ne_zero a0 b0, by rw [mul_pow, ha, hb']⟩
    rw [hchr _ hab, hchr _ ha', hchr _ hb'', D.chi_mul (hr _ ha') (hr _ hb''), mul_pow]
  · intro a ha
    rw [hchr _ ha, ← pow_add, ← two_mul]
    exact D.chi_pow (hr _ ha)
  · have hc := hchr g hg'
    have hm1 := D.d_mem hg
    have hm2 := D.pow_mem hm1 N
    set ξ := g ^ ((Q - 1) / (2 * N)) with hξ
    have hne : ξ ^ N ≠ 1 := by
      rw [hξ, ← pow_mul]
      have : (Q - 1) / (2 * N) * N = (Q - 1) / 2 := by
        obtain ⟨e, he⟩ := D.dvd
        rw [he, Nat.mul_div_cancel_left e (by omega), show 2 * N * e = 2 * (e * N) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [this]
      exact hg1
    have e1 : chi (2 * N) Q (tch (2 * N) P) g ^ N = tch (2 * N) P (ξ ^ N) := (D.t_pow hm1 N).symm
    have e2 : tch (2 * N) P (ξ ^ N) ≠ 1 := fun c => hne (D.eqOneOfMapEqOne _ hm2 c)
    have e3 : tch (2 * N) P (ξ ^ N) ^ 2 = 1 := by
      rw [D.t_pow hm1 N, ← pow_mul, mul_comm N 2]
      exact D.powEqOneOnRoots _ hm1
    rw [hc, e1]
    have e4 : (tch (2 * N) P (ξ ^ N) - 1) * (tch (2 * N) P (ξ ^ N) + 1) = 0 := by
      linear_combination e3
    rcases mul_eq_zero.1 e4 with h | h
    · exact absurd (sub_eq_zero.1 h) e2
    · exact eq_neg_of_add_eq_zero_left h

end conc
end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M

section mat
variable {n : ℕ} [NeZero n] {k : Type} [Field k]
def IsCosetBlockDiagonal (H : AddSubgroup (Fin n)) (g : GL (Fin n) k) : Prop := ∀ i j : Fin n, g.val i j ≠ 0 → i - j ∈ H
end mat

def IsGeometricInertiaAt {t0 : Qb} (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK) : Prop := MoretBaillyTheory.DecOn q g Set.univ id ∧ g tt = tt

def CharSumIdentityAnyRank : Prop := ∀ (N n u r : ℕ) (a : Fin r → ZMod N), IsDworkParameterAnyRank N n u → ListsNonzeroLabels N n u r a → ∃ (ε : ℤˣ) (w : ZMod N),
  (w = 1 ∨ w = -1) ∧ ∀ (P : Ideal Zb) (Q : ℕ), Std (2 * N) P Q →
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), cnt N n u P (s ^ (Q - 2)) 1 Q =
      (ε : ℤ) * (Q : Qb) * fermatJacobiTwistedCount N r (fun i => w * a i) P Q

def DworkCharacterSumEvaluation : Prop := ∀ (N n u : ℕ), IsDworkParameterAnyRank N n u → ∃ (ε : ℤˣ) (c : ℤ) (w : ZMod (2 * N)), (w = 1 ∨ w = -1) ∧
  ∀ (P : Ideal Zb) (Q : ℕ), Std (2 * N) P Q →
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q =
      (ε : ℤ) * chr 2 P Q (c : Zb ⧸ P) * fermatJacobiTwistedCount (2 * N) (N + 1)
        (fun i : Fin (N + 1) => w * if i.val < N then 2 * ((lab N n u (i.val : ZMod N)).val : ZMod (2 * N)) + N
          else -(N : ZMod (2 * N))) P Q

def TraceIdentityAnyRank₂ : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) →
  ∃ (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
    (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
      ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) ∧
    ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
      ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
        rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
          ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
            rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val

def TraceIdentityImpossibleAnyRank : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j)
  (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p →
  (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
    ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) →
  (∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
    ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
      rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
        ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
          rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val) → False

def GeometricMonodromyNotDiagonal : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) → False

def AffineLineSimplyConnected : Prop := ∀ (H : Subgroup (Kb ≃ₐ[Qb] Kb)) (S : Finset Kb), H ≤ GaloisGroupFixing Qb Kb tt →
  (∀ g ∈ GaloisGroupFixing Qb Kb tt, ∀ h ∈ H, g * h * g⁻¹ ∈ H) → (∀ g ∈ GaloisGroupFixing Qb Kb tt, (∀ y ∈ S, g y = y) → g ∈ H) →
  (∀ (a : Qb) (O : ValuationSubring Kb), IsPlaceOver Qb Kb tt a O → Ine Qb Kb tt O ⊆ H) → GaloisGroupFixing Qb Kb tt ≤ H

def InertiaFixesBlocks : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] [NeZero n] (j : Qb →+* Ql p) (J : Jac p j)
  (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n)),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → DworkPicardLefschetz.PLr N n p F.rhob → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (X0⁻¹ * F.rhob g * X0)) →
  ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g →
    (∃ i i' : Fin n, (X0⁻¹ * F.rhob g * X0).val i i' ≠ 0 ∧ i - i' ∉ H) → False

def BlockDiagonalMonodromyCriterion : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] [NeZero n] (j : Qb →+* Ql p) (J : Jac p j)
  (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n)),
  IsDworkParameterAnyRank N n u → ¬ p ∣ N → DworkPicardLefschetz.PLr N n p F.rhob → IsAdaptedBasisAtZero F p0 X0 → H ≠ ⊤ →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (X0⁻¹ * F.rhob g * X0)) →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Over g 1 → IsCosetBlockDiagonal H (X0⁻¹ * F.rhob g * X0)) →
  ∀ (t0 : Qb) (q : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : GK), t0 ^ N = 1 → IsGeometricInertiaAt q g → F.rhob g = 1

def MonodromyNotImprimitive : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] [NeZero n] (j : Qb →+* Ql p) (J : Jac p j)
  (F : Fam N n u p j J) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) (H : AddSubgroup (Fin n)),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → DworkPicardLefschetz.PLr N n p F.rhob → IsAdaptedBasisAtZero F p0 X0 → H ≠ ⊤ →
  (∀ g, ScalesParameterByRootOfUnity N n u g → Q.BlockP H (X0⁻¹ * F.rhob g * X0)) → False

def MonodromyContainsSpecialLinear : Prop := ∀ n : ℕ, 3 ≤ n → ∃ J : ℕ, ∀ (p f N u : ℕ) (e : ℕ → ℕ) (k : Type) [Field k] [IsAlgClosed k]
  [CharP k p] [NeZero n] (Γ Γg T : Subgroup (GL (Fin n) k)) (x φ : GL (Fin n) k) (ζ : k), p.Prime → 0 < f →
  (∀ c : kˣ, IsOfFinOrder c) → Finite Γ → Γg ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γg, g * h * g⁻¹ ∈ Γg) → T ≤ Γ →
  Group.IsSolvable T → Γ ≤ Γg ⊔ T → IsPrimitiveRoot ζ N → orderOf (u : ZMod N) = n →
  IsUnit ((1 : ZMod N) - (u : ZMod N)) → Q.HasPrimesOfPrescribedOrder n N u J e → Nat.Coprime n N →
  (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  x.val = Matrix.diagonal (fun j => ζ ^ u ^ j.val) → x ∈ Γ → φ ∈ Γ → φ * x * φ⁻¹ = x ^ u →
  (∀ g ∈ Γ, g.val.trace ^ (p ^ f) = g.val.trace) →
  Q.IsImprimitiveByCosets Γ ∨ ∃ (X : GL (Fin n) k) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
    (∀ g : GL (Fin n) k, HasFrobeniusFixedEntries (p ^ f') g → g.val.det = 1 → X⁻¹ * g * X ∈ Γg) ∧
    ∀ g ∈ Γ, ∃ c : kˣ, HasFrobeniusFixedEntries (p ^ f') (c • (X * g * X⁻¹))

def BigMonodromyAnyRank : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (N u p f : ℕ) (e : ℕ → ℕ) [Fact p.Prime] (j : Qb →+* Ql p)
  (J : Jac p j) (F : Fam N n u p j J), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p F.rhob → Q.HasPrimesOfPrescribedOrder n N u C e → Nat.Coprime n N →
  0 < f → p ^ f ≡ 1 [MOD N] → C < p →
  (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  ∃ (X : GL (Fin n) (kl p)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
    (∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h → h.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = X⁻¹ * h * X) ∧
    ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (X * F.rhob g * X⁻¹))

def BigMonodromyGoursatAnyRank : Prop := ∀ n : ℕ, 3 ≤ n → ∃ C : ℕ, ∀ (N u p f l : ℕ) (e : ℕ → ℕ) [Fact p.Prime] [Fact l.Prime]
  (jp : Qb →+* Ql p) (jl : Qb →+* Ql l) (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp)
  (Fl : Fam N n u l jl Jl), IsDworkParameterAnyRank N n u → DworkPicardLefschetz.PLr N n p Fp.rhob → DworkPicardLefschetz.PLr N n l Fl.rhob → Q.HasPrimesOfPrescribedOrder n N u C e →
  Nat.Coprime n N → 0 < f → p ^ f ≡ 1 [MOD N] → l ≡ 1 [MOD N] → C < p → p ^ (f * n ^ 2) < l →
  (∀ a b : ℕ, (p : ZMod N) ^ a * (u : ZMod N) ^ b ≠ -1) →
  (∀ a b : ℕ, (p : ZMod N) ^ a = (u : ZMod N) ^ b → (p : ZMod N) ^ a = 1) →
  ∃ (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l)) (f' : ℕ), 0 < f' ∧ f' ∣ f ∧ p ^ f' ≡ 1 [MOD N] ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, HasFrobeniusFixedEntries (p ^ f') (c • (Xp * Fp.rhob g * Xp⁻¹))) ∧
    (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl l)ˣ, HasFrobeniusFixedEntries l (c • (Xl * Fl.rhob g * Xl⁻¹))) ∧
    (∀ h : GL (Fin n) (kl l), HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl) ∧
    ∀ h : GL (Fin n) (kl p), HasFrobeniusFixedEntries (p ^ f') h →
      (∃ a : kl p, a ^ (p ^ f') = a ∧ a ^ n = h.val.det) →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1

end DworkFamily.DworkMonodromyAllRanks
end
end
section

open scoped Matrix
noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank

set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n] {k : Type} [Field k]

lemma minor {A : Matrix (Fin n) (Fin n) k} (h : A.rank ≤ 1) (i i' j j' : Fin n) :
    A i j * A i' j' = A i j' * A i' j := by
  have h' : Module.finrank k (LinearMap.range A.mulVecLin) ≤ 1 := h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.1 h'
  have col : ∀ b, ∃ c : k, ∀ a, A a b = c * (v : Fin n → k) a := fun b => by
    obtain ⟨c, hc⟩ := hv ⟨A.mulVecLin (Pi.single b 1), LinearMap.mem_range_self _ _⟩
    refine ⟨c, fun a => ?_⟩
    have e := congrFun (congrArg Subtype.val hc) a
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one] at e
    exact e.symm
  obtain ⟨c, hc⟩ := col j
  obtain ⟨c', hc'⟩ := col j'
  rw [hc, hc, hc', hc']
  ring

lemma entry {A B C : Matrix (Fin n) (Fin n) k} {a b : Fin n} (h : (A * B * C) a b ≠ 0) :
    ∃ x y, A a x ≠ 0 ∧ B x y ≠ 0 ∧ C y b ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hy
  have h2 := right_ne_zero_of_mul hy
  rw [Matrix.mul_apply] at h1
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  exact ⟨x, y, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx, h2⟩

lemma mono_inv {S : GL (Fin n) k} {τ : Equiv.Perm (Fin n)} (h : LarsenPink.Mono S τ) : LarsenPink.Mono S⁻¹ τ⁻¹ := by
  have e : ∀ i b, S.val i (τ⁻¹ i) * S⁻¹.val (τ⁻¹ i) b = (1 : Matrix (Fin n) (Fin n) k) i b := fun i b => by
    have e1 : (S.val * S⁻¹.val) i b = (1 : Matrix (Fin n) (Fin n) k) i b := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [← e1, Matrix.mul_apply]
    symm
    apply Finset.sum_eq_single (τ⁻¹ i)
    · intro c _ hc
      rw [h i c (fun hi => hc (by rw [hi]; simp)), zero_mul]
    · exact fun h0 => absurd (Finset.mem_univ _) h0
  intro y b hy
  have hb : τ y ≠ b := fun hb => hy (by rw [← hb]; simp)
  have e2 := e (τ y) b
  have e3 := e (τ y) (τ y)
  rw [show τ⁻¹ (τ y) = y by simp] at e2 e3
  rw [Matrix.one_apply_ne hb] at e2
  rw [Matrix.one_apply_eq] at e3
  exact (mul_eq_zero.1 e2).resolve_left (left_ne_zero_of_mul_eq_one e3)

def Sup (H : AddSubgroup (Fin n)) (c : Fin n) (M : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ a b, M a b ≠ 0 → a - c ∈ H ∧ b - c ∈ H

variable {H : AddSubgroup (Fin n)}

lemma bd1 {B : GL (Fin n) k} (h : IsCosetBlockDiagonal H B) {a b : Fin n} (hab : (B.val - 1) a b ≠ 0) : a - b ∈ H := by
  by_cases e : a = b
  · rw [e, sub_self]; exact H.zero_mem
  · refine h a b ?_
    rwa [Matrix.sub_apply, Matrix.one_apply_ne e, sub_zero] at hab

lemma block {B : GL (Fin n) k} (h : IsCosetBlockDiagonal H B) (hr : (B.val - 1).rank ≤ 1) {i j i' j' : Fin n}
    (h1 : (B.val - 1) i j ≠ 0) (h2 : (B.val - 1) i' j' ≠ 0) : i - i' ∈ H := by
  have e := minor hr i i' j j'
  have h3 : (B.val - 1) i j' ≠ 0 := left_ne_zero_of_mul (e ▸ mul_ne_zero h1 h2)
  have := H.sub_mem (bd1 h h3) (bd1 h h2)
  rwa [sub_sub_sub_cancel_right] at this

lemma sup_of {B : GL (Fin n) k} (h : IsCosetBlockDiagonal H B) (hr : (B.val - 1).rank ≤ 1) {i j : Fin n}
    (h1 : (B.val - 1) i j ≠ 0) : Sup H i (B.val - 1) := fun a b hab => by
  have e1 : a - i ∈ H := block h hr hab h1
  refine ⟨e1, ?_⟩
  have := H.sub_mem e1 (bd1 h hab)
  rwa [sub_sub_sub_cancel_left] at this

lemma sup_bd {D : GL (Fin n) k} (hD : IsCosetBlockDiagonal H D) (hD' : IsCosetBlockDiagonal H D⁻¹) {c : Fin n}
    {A : Matrix (Fin n) (Fin n) k} (hA : Sup H c A) : Sup H c (D.val * A * D⁻¹.val) := fun a b hab => by
  obtain ⟨x, y, h1, h2, h3⟩ := entry hab
  obtain ⟨h4, h5⟩ := hA x y h2
  have e1 := H.add_mem (hD a x h1) h4
  have e2 := H.sub_mem h5 (hD' y b h3)
  rw [sub_add_sub_cancel] at e1
  rw [sub_sub_sub_cancel_left] at e2
  exact ⟨e1, e2⟩

lemma sup_mono {S : GL (Fin n) k} (hS : LarsenPink.Mono S (Equiv.addRight (1 : Fin n))⁻¹) {c : Fin n}
    {A : Matrix (Fin n) (Fin n) k} (hA : Sup H c A) : Sup H (c - 1) (S.val * A * S⁻¹.val) := fun a b hab => by
  obtain ⟨x, y, h1, h2, h3⟩ := entry hab
  obtain ⟨h4, h5⟩ := hA x y h2
  have e1 : a = x - 1 := by
    by_contra e
    exact h1 (hS a x (fun h => e (by rw [h]; simp [sub_eq_add_neg, Equiv.Perm.inv_def])))
  have e2 : y = b + 1 := by
    by_contra e
    exact h3 (mono_inv hS y b (fun h => e (by rw [h]; rfl)))
  have e3 : a - (c - 1) = x - c := by rw [e1]; abel
  have e4 : b - (c - 1) = y - c := by rw [e2]; abel
  rw [e3, e4]
  exact ⟨h4, h5⟩

lemma top_of_one (h : (1 : Fin n) ∈ H) : H = ⊤ := by
  have key : ∀ m : ℕ, Fin.ofNat n m ∈ H := fun m => by
    induction m with
    | zero =>
      have : Fin.ofNat n 0 = 0 := rfl
      rw [this]; exact H.zero_mem
    | succ m ih =>
      have e : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Fin.ofNat, Nat.add_mod]
      rw [e]; exact H.add_mem ih h
  refine eq_top_iff.2 fun x _ => ?_
  have e : Fin.ofNat n x.val = x := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt x.2])
  rw [← e]; exact key _

lemma ex_ne {B : GL (Fin n) k} (h : B ≠ 1) : ∃ i j, (B.val - 1) i j ≠ 0 := by
  by_contra h0
  exact h (Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => not_not.1 fun hh => h0 ⟨i, j, hh⟩)))

lemma pure_end {G G2 : GL (Fin n) k} (h1 : (1 : Fin n) ∉ H) {c j i' j' : Fin n}
    (hc : Sup H c (G.val - 1)) (hc2 : Sup H (c - 1) (G2.val - 1)) (hb : IsCosetBlockDiagonal H (G * G2))
    (hr : ((G * G2).val - 1).rank ≤ 1) (hA : (G.val - 1) c j ≠ 0) (hB : (G2.val - 1) i' j' ≠ 0) : False := by
  have hdis : ∀ y, y - c ∈ H → y - (c - 1) ∈ H → False := fun y a b => h1 (by
    have := H.sub_mem b a
    have e : y - (c - 1) - (y - c) = 1 := by abel
    rwa [e] at this)
  have hAB : (G.val - 1) * (G2.val - 1) = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_contra h0
    exact hdis y (hc a y (left_ne_zero_of_mul h0)).2 (hc2 y b (right_ne_zero_of_mul h0)).1
  have hE : (G * G2).val - 1 = (G.val - 1) + (G2.val - 1) := by
    have : G.val * G2.val - 1 = (G.val - 1) * (G2.val - 1) + (G.val - 1) + (G2.val - 1) := by noncomm_ring
    rw [Units.val_mul, this, hAB, zero_add]
  have c0 : c - c ∈ H := by rw [sub_self]; exact H.zero_mem
  have b0 : (G2.val - 1) c j = 0 := by
    by_contra h0
    exact hdis c c0 (hc2 c j h0).1
  have a0 : (G.val - 1) i' j' = 0 := by
    by_contra h0
    exact hdis i' (hc i' j' h0).1 (hc2 i' j' hB).1
  have n1 : ((G * G2).val - 1) c j ≠ 0 := by
    rw [hE, Matrix.add_apply, b0, add_zero]; exact hA
  have n2 : ((G * G2).val - 1) i' j' ≠ 0 := by
    rw [hE, Matrix.add_apply, a0, zero_add]; exact hB
  have := H.neg_mem (block hb hr n1 n2)
  rw [neg_sub] at this
  exact hdis i' this (hc2 i' j' hB).1

theorem pure_main (hH : H ≠ ⊤) {G D S : GL (Fin n) k} (hG : IsCosetBlockDiagonal H G) (hr : (G.val - 1).rank ≤ 1)
    (hD : IsCosetBlockDiagonal H D) (hD' : IsCosetBlockDiagonal H D⁻¹) (hS : LarsenPink.Mono S (Equiv.addRight (1 : Fin n))⁻¹)
    (hb : IsCosetBlockDiagonal H (G * (D * S * G * (D * S)⁻¹)))
    (hr2 : ((G * (D * S * G * (D * S)⁻¹)).val - 1).rank ≤ 1) : G = 1 := by
  by_contra hne
  obtain ⟨i, j, hij⟩ := ex_ne hne
  have hc := sup_of hG hr hij
  have e : D.val * (S.val * (G.val - 1) * S⁻¹.val) * D⁻¹.val = (D * S * G * (D * S)⁻¹).val - 1 := by
    have e1 : (D * S * G * (D * S)⁻¹).val = D.val * (S.val * G.val * S⁻¹.val) * D⁻¹.val := by
      simp only [mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    have e2 : (1 : Matrix (Fin n) (Fin n) k) = D.val * (S.val * 1 * S⁻¹.val) * D⁻¹.val := by
      rw [Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rw [e1]
    conv_rhs => rw [e2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hc2 : Sup H (i - 1) ((D * S * G * (D * S)⁻¹).val - 1) := by
    rw [← e]
    exact sup_bd hD hD' (sup_mono hS hc)
  have hne2 : D * S * G * (D * S)⁻¹ ≠ 1 := fun h => hne (by
    have := congrArg (fun x => (D * S)⁻¹ * x * (D * S)) h
    simpa [mul_assoc] using this)
  obtain ⟨i', j', hij'⟩ := ex_ne hne2
  by_cases h1 : (1 : Fin n) ∈ H
  · exact hH (top_of_one h1)
  · exact pure_end h1 hc hc2 hb hr2 hij hij'

end DworkFamily.DworkMonodromyAllRanks.MonodromyTransvectionRank
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
open DworkFamily.M

theorem constEmbedding_eq_algebraMap (x : Qb) : kc x = algebraMap Qb Kb x := rfl

theorem constEmbedding_mul₂ (x y : Qb) : kc (x * y) = kc x * kc y := by simp [constEmbedding_eq_algebraMap]
theorem constEmbedding_one₂ : kc 1 = 1 := by simp [constEmbedding_eq_algebraMap]
theorem constEmbedding_inj₂ {x y : Qb} (h : kc x = kc y) : x = y := (algebraMap Qb Kb).injective h
theorem constEmbedding_pow₂ (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [constEmbedding_eq_algebraMap]

theorem algebraMap_polynomial_closure_injective : Function.Injective (algebraMap Qb[X] Kb) := MoretBaillyTheory.ValuationIntegrality.inj

theorem aeval_tt (q : Qb[X]) : aeval tt q = algebraMap Qb[X] Kb q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

theorem transc : Transcendental Qb tt := by
  rw [transcendental_iff]
  intro q hq
  rw [aeval_tt] at hq
  exact algebraMap_polynomial_closure_injective (hq.trans (map_zero _).symm)

theorem alg_tt : Algebra.IsAlgebraic Qb⟮tt⟯ Kb := by
  constructor
  intro z
  have h1 : IsAlgebraic (FractionRing Qb[X]) z := Algebra.IsAlgebraic.isAlgebraic z
  have h2 : IsAlgebraic Qb[X] z := (IsFractionRing.isAlgebraic_iff Qb[X] (FractionRing Qb[X]) Kb).2 h1
  obtain ⟨p, hp0, hp⟩ := h2
  let f : Qb[X] →+* Qb⟮tt⟯ := (aeval (AdjoinSimple.gen Qb tt)).toRingHom
  have hf : ∀ q, ((f q : Qb⟮tt⟯) : Kb) = algebraMap Qb[X] Kb q := fun q => by
    rw [← aeval_tt]
    exact (Polynomial.aeval_algHom_apply (Qb⟮tt⟯).val (AdjoinSimple.gen Qb tt) q).symm
  have hinj : Function.Injective f := fun a b hab => algebraMap_polynomial_closure_injective (by rw [← hf, ← hf, hab])
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hinj).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap (Qb⟮tt⟯) Kb).comp f = algebraMap Qb[X] Kb := RingHom.ext hf
  rw [this]
  exact hp

theorem root_facts {a : Qb} {y : Kb} {M : ℕ} (hM : 0 < M) (hy : y ^ M = tt - algebraMap Qb Kb a) :
    Transcendental Qb y ∧ Algebra.IsAlgebraic Qb⟮y⟯ Kb := by
  have ht : tt = y ^ M + algebraMap Qb Kb a := by rw [hy]; ring
  refine ⟨fun hal => transc ?_, ?_⟩
  · rw [ht]
    exact (hal.pow M).add (isAlgebraic_algebraMap a)
  · have : tt ∈ Qb⟮y⟯ := by
      rw [ht]
      exact add_mem (pow_mem (mem_adjoin_simple_self Qb y) M) (_root_.algebraMap_mem _ _)
    have := alg_tt
    exact KummerLagrangeResolvent.alg_up ‹_›

section val
variable {Ω : Type*} [Field Ω] (O : ValuationSubring Ω)
theorem val_root {y f : Ω} {m : ℕ} (hm : 0 < m) (h : y ^ m = f) (hf : O.valuation f = 1) :
    O.valuation y = 1 := by
  have h1 : O.valuation y ^ m = 1 := by rw [← map_pow, h, hf]
  rcases lt_trichotomy (O.valuation y) 1 with h2 | h2 | h2
  · exact absurd h1 (pow_lt_one₀ zero_le' h2 hm.ne').ne
  · exact h2
  · exact absurd h1 (one_lt_pow₀ h2 hm.ne').ne'
theorem root_nonunit {y f : Ω} {m : ℕ} (hm : 0 < m) (h : y ^ m = f) (hf : f ∈ O.nonunits) :
    y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hf ⊢
  by_contra h2
  have h3 := one_le_pow₀ (n := m) (not_lt.1 h2)
  rw [← map_pow, h] at h3
  exact absurd hf (not_lt.2 h3)
end val

section plc
variable {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a)
theorem constEmbedding_mem_valuationRing (x : Qb) : kc x ∈ p.O := (p.pol (C x)).1
theorem alg_mem (x : Qb) : algebraMap Qb Kb x ∈ p.O := (p.pol (C x)).1
theorem place_residue_constEmbedding (x : Qb) : p.π (kc x) = x := (p.pol (C x)).2.trans (eval_C)
theorem tt_mem : tt ∈ p.O := (p.pol X).1
theorem pi_tt : p.π tt = a := (p.pol X).2.trans (eval_X)
theorem le_one {z : Kb} (hz : z ∈ p.O) : p.O.valuation z ≤ 1 := (p.O.valuation_le_one_iff _).2 hz
theorem pi_mul {x y : Kb} (hx : x ∈ p.O) (hy : y ∈ p.O) : p.π (x * y) = p.π x * p.π y :=
  p.rd.mul _ _ (le_one p hx) (le_one p hy)
theorem pi_pow {x : Kb} (hx : x ∈ p.O) (m : ℕ) : p.π (x ^ m) = p.π x ^ m := by
  induction m with
  | zero => simpa using p.rd.one
  | succ m ih => rw [pow_succ, pow_succ, pi_mul p (pow_mem hx m) hx, ih]
theorem val_pol (q : Qb[X]) (h : q.eval a ≠ 0) : p.O.valuation (algebraMap Qb[X] Kb q) = 1 := by
  have h1 := le_one p (p.pol q).1
  refine le_antisymm h1 (not_lt.1 fun h2 => h ?_)
  rw [← (p.pol q).2]
  exact (p.rd.ker _ h1).2 h2
theorem sub_nonunit : tt - algebraMap Qb Kb a ∈ p.O.nonunits := by
  have h0 := (p.pol (X - C a))
  rw [ValuationSubring.mem_nonunits_iff]
  have h1 : algebraMap Qb[X] Kb (X - C a) = tt - algebraMap Qb Kb a := by
    rw [map_sub]; rfl
  rw [← h1]
  refine (p.rd.ker _ (le_one p h0.1)).1 ?_
  rw [h0.2]; simp
end plc

theorem exists_place_of_isPlaceOver₄ {a : Qb} {O : ValuationSubring Kb} (h : IsPlaceOver Qb Kb tt a O) : ∃ p : MoretBaillyTheory.PlaceOverPoint₂ a, p.O = O := by
  refine MoretBaillyTheory.FunctionFieldPlaceExtension.exists_place_of_valuationSubring a O (fun q => ?_) ?_
  · show algebraMap Qb[X] Kb q ∈ O
    rw [← aeval_tt]
    exact KummerLagrangeResolvent.aeval_mem O h.1 h.2.1 q
  · rw [ValuationSubring.mem_nonunits_iff]
    have : MoretBaillyTheory.FunctionFieldPlaceExtension.ph Qb (X - C a) = tt - algebraMap Qb Kb a := by
      show algebraMap Qb[X] Kb _ = _
      rw [map_sub]; rfl
    rw [this]
    exact h.2.2

def toAlg (g : GK) (h : Over g 1) : Kb ≃ₐ[Qb] Kb :=
  AlgEquiv.ofRingEquiv (f := g) (fun x => h x)
@[simp] theorem toAlg_apply (g : GK) (h : Over g 1) (z : Kb) : toAlg g h z = g z := rfl
theorem over_alg (A : Kb ≃ₐ[Qb] Kb) : Over (A.toRingEquiv : GK) 1 := fun x => A.commutes x

theorem exists_decomposition_element_over {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (σ : G) (z : Qb) (hz : z ≠ 0) (h : z * a = σ a) :
    ∃ g : GK, Over g σ ∧ g tt = kc z * tt ∧ MoretBaillyTheory.DecOn p g Set.univ σ ∧ ∀ x ∈ p.O, p.π (g x) = σ (p.π x) := by
  haveI := invertibleOfNonzero hz
  let σ' : Qb ≃+* Qb := σ.toRingEquiv
  let θ : Qb[X] ≃+* Qb[X] := (mapEquiv σ').trans (algEquivCMulXAddC z 0).toRingEquiv
  have hθ : ∀ q : Qb[X], θ q = (q.map σ'.toRingHom).comp (C z * X + C 0) := fun q => rfl
  have hev : ∀ q : Qb[X], (θ q).eval a = σ' (q.eval a) := fun q => by
    rw [hθ, eval_comp]
    simp only [eval_add, eval_mul, eval_C, eval_X, add_zero, h]
    exact Polynomial.eval_map_apply (σ'.toRingHom) a
  obtain ⟨g, hg, hs, hπ⟩ := MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds Qb a p σ' θ hev
  have hov : Over g σ := fun x => by
    show g (algebraMap Qb[X] Kb (C x)) = algebraMap Qb[X] Kb (C (σ x))
    rw [hg, hθ]
    simp
    rfl
  refine ⟨g, hov, ?_, ⟨hs, fun c _ => hov c⟩, hπ⟩
  show g (algebraMap Qb[X] Kb X) = _
  rw [hg, hθ]
  simp [kc, tt]

end DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank
end
end
section

open scoped Matrix MatrixGroups

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks

open DworkFamily.M

theorem gtX : MonodromyContainsSpecialLinear := by
  intro n hn3
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨J, hG⟩ := DworkFamily.Q.groupMainT hn3
  refine ⟨J, ?_⟩
  intro p f N u e k _ _ _ _ Γ Γg T x φ ζ hp hf hfo hfin hgΓ hnorm hTΓ hsol hΓ hζ hu hu1 braidPermutation₂ hcop
    hneg hin hx hxΓ hφΓ hφx htr
  rcases hG p N u e k Γ x φ ζ hp hfo hfin hζ hu braidPermutation₂ hx hxΓ hφΓ hφx with hC | hI
  · right
    obtain ⟨ff, F', N₀, X, hq, hK, hN, hN1, hN2, hper, -⟩ := hC n dvd_rfl (by omega)
    have hN0 : N ≠ 0 := DworkFamily.Q.CompositeTorusExponents.N_ne (by omega) hu
    have hf0 : ff ≠ 0 := by
      rintro rfl
      norm_num at hq
    let c : GL (Fin n) k →* GL (Fin n) k := (MulAut.conj X⁻¹).toMonoidHom
    have hY : N₀.map c ≤ Γg := by
      apply PerfectSubgroupSoluble.perfect_le hgΓ hnorm hTΓ hsol hΓ
      · rw [← Subgroup.map_commutator, hper]
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨w, hw, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (hN1 hg)
        obtain ⟨γ, hγ, rfl⟩ := hw
        refine Subgroup.mem_sup_of_normal_right.2 ⟨γ, hγ, z, hz, ?_⟩
        have hz' : X * z = z * X := Subgroup.mem_center_iff.1 hz X
        show γ * z = X⁻¹ * ((X * γ * X⁻¹) * z) * X⁻¹⁻¹
        calc γ * z = X⁻¹ * (X * γ * X⁻¹ * (X * z)) := by group
          _ = _ := by rw [hz']; group
    have hNΓg : ∀ g ∈ N₀, X⁻¹ * g * X ∈ Γg := by
      intro g hg
      have := hY ⟨g, hg, rfl⟩
      have e : c g = X⁻¹ * g * X := by
        show X⁻¹ * g * X⁻¹⁻¹ = _
        rw [inv_inv]
      rwa [e] at this
    obtain ⟨hK, hQ1⟩ := TorusScalingUnits.kind_pos hN0 (by omega) hu hu1 hcop hp hζ hneg hin x X hx F' hK
      (hN2 ⟨x, hxΓ, rfl⟩)
    have hq' : ∀ g : GL (Fin n) k, (∀ i j, g.val i j ^ p ^ ff = g.val i j) → g.val.det = 1 →
        g ∈ N₀ := by
      intro g hg hdet
      rw [hN]
      refine ⟨?_, ?_⟩
      · apply Units.ext
        rw [hK]
        ext i j
        simp [hg]
      · show g ∈ Matrix.GeneralLinearGroup.det.ker
        rw [MonoidHom.mem_ker]
        exact Units.ext hdet
    have hdvd : ff ∣ f := DworkFamily.F.DiagonalTraceField.dvd_of_trace_frobenius_fixed hp hf0 hq hn3 (fun d hd hdet => by
      have h1 := htr _ (hgΓ (hNΓg d (hq' d hd hdet)))
      have e : (X⁻¹ * d * X).val.trace = d.val.trace := by
        show ((X⁻¹).val * d.val * X.val).trace = _
        rw [Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rwa [e] at h1)
    refine ⟨X, ff, Nat.pos_of_ne_zero hf0, hdvd, ?_, fun g hg hdet => hNΓg _ (hq' g hg hdet),
      fun g hgΓ' => ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact hQ1
    obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 (hN2 ⟨g, hgΓ', rfl⟩)
    have hzi := Subgroup.inv_mem _ hz
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hzi
    obtain ⟨a, ha⟩ := hzi
    refine ⟨a, ?_⟩
    have hyy : ∀ i j, y.val i j ^ p ^ ff = y.val i j := by
      intro i j
      have h1 : F' y = y := hy
      have h3 := congrFun (congrFun ((hK y).symm.trans (congrArg Units.val h1)) i) j
      simpa using h3
    have e2 : X * g * X⁻¹ = y * z := e.symm
    have e3 : a • (X * g * X⁻¹) = y := by
      apply Units.ext
      have e4 : (a • (X * g * X⁻¹)).val = (X * g * X⁻¹).val * (z⁻¹).val := by
        rw [← ha]
        ext i j
        simp [Units.smul_def, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
      rw [e4, ← Units.val_mul, e2]
      simp
    intro i j
    rw [e3]
    exact hyy i j
  · exact Or.inl hI

end DworkFamily.DworkMonodromyAllRanks
end
end
section

open scoped Matrix Pointwise Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.ImprimitiveMonodromyBlocks
open DworkFamily.M DworkFamily.M.DworkMonodromyPermutation

section mat
variable {n : ℕ} {k : Type} [Field k]

lemma minor_zero (A : Matrix (Fin n) (Fin n) k) (hA : A.rank ≤ 1) (i i' j j' : Fin n) :
    A i j * A i' j' = A i j' * A i' j := by
  by_contra hne
  have h1 := Matrix.rank_submatrix_le A ![i, i'] ![j, j']
  have hd : (A.submatrix ![i, i'] ![j, j']).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simpa [sub_eq_zero] using hne
  rw [Matrix.rank_of_det_ne_zero hd] at h1
  simp at h1
  omega

lemma rank_conj (X R : GL (Fin n) k) : ((X⁻¹ * R * X).val - 1).rank = (R.val - 1).rank := by
  have e : (X⁻¹ * R * X).val - 1 = X⁻¹.val * (R.val - 1) * X.val := by
    have : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, this]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 X⁻¹.isUnit)]

lemma no_two {g : GL (Fin n) k} (hR : ∀ i i' j j', (g.val - 1) i j * (g.val - 1) i' j' =
    (g.val - 1) i j' * (g.val - 1) i' j) {a b : Fin n} (hab : a ≠ b) (h1 : g.val a a = 0)
    (h2 : g.val b b = 0) (h3 : g.val b a = 0) : False := by
  have := hR a b a b
  simp only [Matrix.sub_apply, h1, h2, h3, Matrix.one_apply_eq, Matrix.one_apply_ne hab.symm] at this
  simp at this

lemma row_ne (g : GL (Fin n) k) (r : Fin n) : ∃ c, g.val r c ≠ 0 := by
  have e : (g.val * g⁻¹.val) r r = 1 := by
    rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [Matrix.mul_apply] at e
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun c => g.val r c * g⁻¹.val c r) (by rw [e]; exact one_ne_zero)
  exact ⟨c, left_ne_zero_of_mul hc⟩

variable [NeZero n]

lemma h_bot {H : AddSubgroup (Fin n)} {g : GL (Fin n) k} (hR : ∀ i i' j j', (g.val - 1) i j * (g.val - 1) i' j' =
    (g.val - 1) i j' * (g.val - 1) i' j) (hb : Q.BlockP H g) {i i' : Fin n} (hne : g.val i i' ≠ 0)
    (hn : i - i' ∉ H) : H = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  rw [AddSubgroup.mem_bot]
  by_contra h0
  have z1 : g.val i' i' = 0 := by
    by_contra e
    exact hn (hb i i' i' i' hne e (by simp))
  have z2 : g.val (i' + h) (i' + h) = 0 := by
    by_contra e
    refine hn ?_
    have := hb i i' (i' + h) (i' + h) hne e (by simpa using H.neg_mem hh)
    have e2 : i - i' = i - (i' + h) + h := by abel
    rw [e2]
    exact H.add_mem this hh
  have z3 : g.val (i' + h) i' = 0 := by
    by_contra e
    refine hn ?_
    have := hb i i' (i' + h) i' hne e (by simp)
    have e2 : i - i' = i - (i' + h) + h := by abel
    rw [e2]
    exact H.add_mem this hh
  exact no_two hR (a := i') (b := i' + h) (fun e => h0 (by simpa using e.symm)) z1 z2 z3

lemma mono_of_bot {g : GL (Fin n) k} (hb : Q.BlockP (⊥ : AddSubgroup (Fin n)) g) : ∃ τ, LarsenPink.Mono g τ := by
  choose f hf using col_ne g
  have uniq : ∀ i c, g.val i c ≠ 0 → i = f c := fun i c h => by
    have := hb i c (f c) c h (hf c) (by simp)
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  have surj : Function.Surjective f := fun r => by
    obtain ⟨c, hc⟩ := row_ne g r
    exact ⟨c, (uniq r c hc).symm⟩
  have bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.2 surj, surj⟩
  exact ⟨Equiv.ofBijective f bij, fun i c hic => by_contra fun h => hic (uniq i c h)⟩

lemma swap_of {g : GL (Fin n) k} {τ : Equiv.Perm (Fin n)} (hR : ∀ i i' j j', (g.val - 1) i j * (g.val - 1) i' j' =
    (g.val - 1) i j' * (g.val - 1) i' j) (hτ : LarsenPink.Mono g τ) {i i' : Fin n} (hne : g.val i i' ≠ 0)
    (hii : i ≠ i') : τ = Equiv.swap i' i := by
  have t1 : τ i' = i := (by_contra fun e => hne (hτ i i' (Ne.symm e)))
  have fix : ∀ m, m ≠ i' → m ≠ i → τ m = m := fun m h1 h2 => by
    by_contra h
    exact no_two hR (a := i') (b := m) (Ne.symm h1) (hτ _ _ (by rw [t1]; exact Ne.symm hii))
      (hτ _ _ (Ne.symm h)) (hτ _ _ (by rw [t1]; exact h2))
  have t2 : τ i = i' := by
    by_contra e
    have e2 : τ i ≠ i := fun h => hii (τ.injective (by rw [h, t1]))
    have := fix (τ i) e e2
    exact e2 (τ.injective this)
  ext1 m
  by_cases h1 : m = i'
  · rw [h1, t1, Equiv.swap_apply_left]
  by_cases h2 : m = i
  · rw [h2, t2, Equiv.swap_apply_right]
  rw [fix m h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma no_comm (hn : 3 ≤ n) {i i' : Fin n} (hii : i ≠ i')
    (hc : Equiv.swap i' i * (Equiv.addRight (1 : Fin n))⁻¹ = (Equiv.addRight (1 : Fin n))⁻¹ * Equiv.swap i' i) :
    False := by
  set c : Equiv.Perm (Fin n) := (Equiv.addRight (1 : Fin n))⁻¹ with hcd
  have hs : ∀ x, c x + 1 = x := fun x => (Equiv.addRight (1 : Fin n)).apply_symm_apply x
  have v1 : ((1 : Fin n)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have n1 : (1 : Fin n) ≠ 0 := fun e => by
    rw [e] at v1; simp at v1
  have n2 : (1 : Fin n) + 1 ≠ 0 := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_add, v1] at this
    simp [Nat.mod_eq_of_lt (show 2 < n by omega)] at this
  have hm : ∀ x, c x ≠ x := fun x e => n1 (by
    have := hs x
    rw [e] at this
    simpa using this)
  have hi := congrArg (fun f : Equiv.Perm (Fin n) => f i') hc
  have hi2 := congrArg (fun f : Equiv.Perm (Fin n) => f i) hc
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hi hi2
  have a1 : c i' = i := by
    by_contra e
    rw [Equiv.swap_apply_of_ne_of_ne (hm i') e] at hi
    exact hii (c.injective hi).symm
  have a2 : c i = i' := by
    by_contra e
    rw [Equiv.swap_apply_of_ne_of_ne e (hm i)] at hi2
    exact hii (c.injective hi2)
  have b1 := hs i'
  have b2 := hs i
  rw [a1] at b1
  rw [a2] at b2
  apply n2
  have : i + (1 + 1) = i + 0 := by
    rw [← add_assoc, b1, b2, add_zero]
  exact add_left_cancel this
end mat

end DworkFamily.DworkMonodromyAllRanks.ImprimitiveMonodromyBlocks
end
end
section

open Finset DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank DworkFamily.M.FiniteSubfieldCharSum CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M

namespace TwistedCountAnyRank

theorem label_eq_self_of_ne_zero₂ {N n u : ℕ} {k : ZMod N} (h : DworkFamily.lab N n u k ≠ 0) : DworkFamily.lab N n u k = k := by
  unfold DworkFamily.lab at *
  split_ifs at h ⊢ with hc
  · exact absurd rfl h
  · rfl

theorem label_inj_of_ne_zero {M n u : ℕ} {j j' : Fin (M + 1)} (h : DworkFamily.lab (M + 1) n u (j.val : ZMod (M + 1)) ≠ 0)
    (h' : DworkFamily.lab (M + 1) n u (j'.val : ZMod (M + 1)) ≠ 0)
    (he : DworkFamily.lab (M + 1) n u (j.val : ZMod (M + 1)) = DworkFamily.lab (M + 1) n u (j'.val : ZMod (M + 1))) : j = j' := by
  rw [label_eq_self_of_ne_zero₂ h, label_eq_self_of_ne_zero₂ h'] at he
  have := congrArg ZMod.val he
  rw [ZMod.val_cast_of_lt j.2, ZMod.val_cast_of_lt j'.2] at this
  exact Fin.ext this

theorem labelNat_eq_zero_iff₂ {M n u : ℕ} (j : Fin (M + 1)) :
    DworkFamily.labelNat (M + 1) n u j = 0 ↔ DworkFamily.lab (M + 1) n u (j.val : ZMod (M + 1)) = 0 := by
  simp [DworkFamily.labelNat, ZMod.val_eq_zero]

theorem not_dvd_labelNat_of_ne_zero₂ {M n u : ℕ} (j : Fin (M + 1)) (h : DworkFamily.labelNat (M + 1) n u j ≠ 0) :
    ¬ ((M + 1 : ℕ) : ℤ) ∣ DworkFamily.labelNat (M + 1) n u j := by
  intro hd
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Int.natCast_dvd_natCast.1 hd)
  have h2 : DworkFamily.labelNat (M + 1) n u j < M + 1 := ZMod.val_lt _
  omega

theorem label_neg_one_ne_zero₂ {M n u : ℕ} (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) :
    DworkFamily.lab (M + 1) n u ((Fin.last M).val : ZMod (M + 1)) ≠ 0 := by
  have h3 := hp.three
  have : Fact (1 < M + 1) := ⟨by omega⟩
  have hm1 : (((Fin.last M).val : ℕ) : ZMod (M + 1)) = -1 := by
    have := ZMod.natCast_self (M + 1)
    push_cast at this
    simpa using eq_neg_of_add_eq_zero_left this
  rw [hm1]
  unfold DworkFamily.lab
  have hA : ¬ ((-1 : ZMod (M + 1)) = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (-1)) := by
    rintro (h | h)
    · simp at h
    · exact hp.neg h
  rw [if_neg hA]
  simp

end TwistedCountAnyRank

open TwistedCountAnyRank in
theorem charSumIdentityAnyRank_holds : DworkFamily.DworkMonodromyAllRanks.CharSumIdentityAnyRank := by
  intro N n u r a hPar hNZ
  have hN0 : N ≠ 0 := by have := hPar.three; omega
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have h3 := hPar.three
  set aL := DworkFamily.labelNat (M + 1) n u with haL
  set lb : Fin (M + 1) → ZMod (M + 1) := fun k => DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) with hlb
  have hha : ∀ j, aL j = 0 ∨ ¬ ((M + 1 : ℕ) : ℤ) ∣ aL j := fun j => by
    by_cases h : aL j = 0
    · exact Or.inl h
    · exact Or.inr (not_dvd_labelNat_of_ne_zero₂ j h)
  have ha0 : aL 0 = 0 := by
    rw [haL, labelNat_eq_zero_iff₂]
    simp [DworkFamily.lab]
  have hk1 : ¬ ((M + 1 : ℕ) : ℤ) ∣ aL (Fin.last M) :=
    not_dvd_labelNat_of_ne_zero₂ _ (fun q => label_neg_one_ne_zero₂ hPar ((labelNat_eq_zero_iff₂ _).1 q))
  have hlt : ∀ j, aL j < M + 1 := fun j => ZMod.val_lt _
  have hNZ' : (Finset.univ.val.map a) =
      ((Finset.univ : Finset (Fin (M + 1))).val.filter (fun k => lb k ≠ 0)).map lb := hNZ
  have hmem : ∀ i, ∃ k : Fin (M + 1), lb k ≠ 0 ∧ lb k = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem a (mem_univ i)
    rw [hNZ'] at this
    obtain ⟨k, hk, hk2⟩ := Multiset.mem_map.1 this
    exact ⟨k, (Multiset.mem_filter.1 hk).2, hk2⟩
  choose e he1 he2 using hmem
  have hnd : (Finset.univ.val.map a).Nodup := by
    rw [hNZ']
    refine Multiset.Nodup.map_on ?_ (Multiset.Nodup.filter _ univ.nodup)
    intro x hx y hy hxy
    exact label_inj_of_ne_zero (Multiset.mem_filter.1 hx).2 (Multiset.mem_filter.1 hy).2 hxy
  have ainj : Function.Injective a := fun i i' hi =>
    Multiset.inj_on_of_nodup_map hnd i (mem_univ i) i' (mem_univ i') hi
  have he : Function.Injective e := fun i i' hi => ainj (by rw [← he2, ← he2, hi])
  have hr : ∀ j, j ∉ T0 aL ↔ ∃ i, e i = j := fun j => by
    have hT : j ∉ T0 aL ↔ lb j ≠ 0 := by
      simp only [T0, mem_filter, mem_univ, true_and, haL]
      rw [labelNat_eq_zero_iff₂]
    rw [hT]
    constructor
    · intro hj
      have h1 : lb j ∈ Finset.univ.val.map a := by
        rw [hNZ']
        exact Multiset.mem_map_of_mem lb (Multiset.mem_filter.2 ⟨mem_univ j, hj⟩)
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.1 h1
      exact ⟨i, label_inj_of_ne_zero (he1 i) hj ((he2 i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact he1 i
  refine ⟨(-1) ^ ((T0 aL).erase 0).card, 1, Or.inl rfl, fun P Q hS => ?_⟩
  obtain ⟨hmax, h2N, hQ, hmod, p, f, hp, hpP, hQp⟩ := hS
  have hNP : ((M + 1 : ℕ) : Zb) ∉ P := fun q => h2N (by
    rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ q)
  have hS' : DworkFamily.M.Std (M + 1) P Q := ⟨hmax, hNP, hQ, hmod.of_mul_left 2, p, f, hp, hpP, hQp⟩
  haveI := hmax
  letI := Ideal.Quotient.field P
  haveI : IsAlgClosed (Zb ⧸ P) := algClosed P
  have D := dat (m := M + 1) P (by omega) hS'
  have hNk : ((M + 1 : ℕ) : Zb ⧸ P) ≠ 0 := fun q => hNP (by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using q)
  have main := sum_abs (k := Zb ⧸ P) (L := Qb) D hNk aL (Fin.last M) ha0 hk1 hha e he hr hlt
  have hexp : (fun i => aL (e i)) = fun i => ((1 : ZMod (M + 1)) * a i).val := by
    funext i
    rw [one_mul, ← he2]
    rfl
  rw [hexp] at main
  have hFQ : FQx P Q = ↑(RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1)) := by
    ext x
    simp only [FQx, Set.mem_ofPred_eq, mem_coe, mem_rootsOfUnityFinset_pred_iff hQ]
    exact and_comm
  rw [hFQ, finsum_mem_coe_finset]
  have hε : ((((-1 : ℤˣ) ^ ((T0 aL).erase 0).card : ℤˣ) : ℤ) : Qb) = (-1) ^ ((T0 aL).erase 0).card := by
    push_cast; rfl
  rw [hε]
  exact main

end DworkFamily.DworkMonodromyAllRanks

end
end
section

open scoped Classical
open Polynomial Finset CharactersWithLocalConditions AutomorphyLiftingStatement NumberField DworkFamily.M DworkFamily.M.FiniteSubfieldCharSum

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank
open DworkFamily.M

section
variable {P : Ideal Zb} [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field

theorem label_zero_val₂ {N n u : ℕ} : (DworkFamily.lab (N + 1) n u ((0 : ℕ) : ZMod (N + 1))).val = 0 := by
  simp [DworkFamily.lab]

theorem core {M n u Q : ℕ} (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hs : Std (2 * (M + 1)) P Q) :
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * DworkFamily.cnt (M + 1) n u P (s ^ (Q - 2)) 1 Q =
      chr 2 P Q (-(((M + 1 : ℕ) : Zb ⧸ P))) * DworkFamily.fermatJacobiTwistedCount (2 * (M + 1)) (M + 1 + 1)
        (fun i : Fin (M + 1 + 1) => 1 * if i.val < M + 1 then
          2 * ((DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1)))
          else -((M + 1 : ℕ) : ZMod (2 * (M + 1)))) P Q := by
  have hNpos : 0 < M + 1 := Nat.succ_pos M
  have D := dat P (m := 2 * (M + 1)) (by omega) hs
  have : IsAlgClosed (Zb ⧸ P) := algClosed P
  have hQ := D.hQ
  have hQ0 := D.Q0
  obtain ⟨g, R⟩ := rho_ex hNpos hs
  have hmP := hs.2.1
  have hNP := (not_mem_of_mul P hmP).1
  have hN : ((M + 1 : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hNP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h
  have h2 : ((2 * (M + 1) : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hmP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  have hne : NeZero (2 * (M + 1)) := ⟨by omega⟩
  set A : Fin (M + 1 + 1) → ZMod (2 * (M + 1)) := fun i => 1 * if i.val < M + 1 then
          2 * ((DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1)))
          else -((M + 1 : ℕ) : ZMod (2 * (M + 1))) with hAdef
  set r : Fin (M + 1 + 1) → ℕ := fun i => if i.val < M + 1 then
    2 * (DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val + (M + 1) else M + 1 with hrdef
  have hA : ∀ i, A i = (r i : ZMod (2 * (M + 1))) := by
    intro i
    simp only [hAdef, hrdef, one_mul]
    by_cases c : i.val < M + 1
    · simp only [if_pos c]
      push_cast
      rfl
    · simp only [if_neg c]
      have : ((M + 1 : ℕ) : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1))) = 0 := by
        rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left this).symm
  have hodd : ∀ i, Odd (r i) := by
    intro i
    simp only [hrdef]
    split_ifs
    · exact (even_two_mul _).add_odd hp.odd
    · exact hp.odd
  have aval : ∀ i, (A i).val = r i % (2 * (M + 1)) := fun i => by rw [hA, ZMod.val_natCast]
  have apos : ∀ i, 0 < (A i).val := by
    intro i
    rw [aval]
    refine Nat.pos_of_ne_zero fun c => ?_
    have h1 : 2 ∣ r i := (Dvd.intro _ rfl : 2 ∣ 2 * (M + 1)).trans (Nat.dvd_of_mod_eq_zero c)
    exact (hodd i).not_two_dvd_nat h1
  have alt : ∀ i, (A i).val < 2 * (M + 1) := fun i => ZMod.val_lt _
  have hpv : ∀ (c : Qb), c ^ (2 * (M + 1)) = 1 → ∀ i, c ^ (A i).val = c ^ r i := by
    intro c hc i
    rw [aval]
    conv_rhs => rw [← Nat.div_add_mod (r i) (2 * (M + 1))]
    rw [pow_add, pow_mul, hc, one_pow, one_mul]
  have hr : ∀ y, y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1) → y ∈ rt (Zb ⧸ P) (Q - 1) := fun y hy => by
    rw [rootFinset_eq_rootsOfUnityFinset hQ0]
    exact hy
  have hc1 : ∀ y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1),
      tch (2 * (M + 1)) P (y ^ ((Q - 1) / (2 * (M + 1)))) ^ (2 * (M + 1)) = 1 :=
    fun y hy => D.chi_pow (hr y hy)
  have hinv : ∀ y ∈ RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1),
      (tch (2 * (M + 1)) P (y ^ ((Q - 1) / (2 * (M + 1)))) ^ (M + 1))⁻¹ = chr 2 P Q y := by
    intro y hy
    rw [← chr_eq hNpos hs hy]
    exact inv_eq_of_mul_eq_one_left (R.sq y hy)
  have main := dwork_jacobi_count_identity (M := M) (K := Zb ⧸ P) (E := Qb) R hQ D.add hN h2 hp.odd D.dvd
    (tch (2 * (M + 1)) P) (tch (M + 1) P) (DworkFamily.labelNat (M + 1) n u)
    (by simp only [DworkFamily.labelNat]; exact label_zero_val₂)
    (fun i => (A i).val)
    (fun i => by
      rw [← rootFinset_eq_rootsOfUnityFinset (by omega)]
      exact D.sum_t (apos i) (alt i))
    (fun y hy => by
      rw [hpv _ (hc1 y hy)]
      simp only [hrdef, Fin.val_last, lt_irrefl, if_false]
      exact hinv y hy)
    (fun y hy => by
      rw [hpv _ (hc1 y hy)]
      have : r 0 = M + 1 := by
        simp only [hrdef, Fin.val_zero, hNpos, if_true, label_zero_val₂]
        omega
      rw [this]
      exact hinv y hy)
    (fun k y hy => by
      rw [hpv _ (hc1 y hy)]
      have : r k.succ.castSucc = 2 * DworkFamily.labelNat (M + 1) n u k.succ + (M + 1) := by
        have hlt : k.succ.castSucc.val < M + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        simp only [hrdef, if_pos hlt, DworkFamily.labelNat]
        rfl
      rw [this, teichmullerLift_pow_div_eq_sq hNpos hs hy, pow_add, pow_mul, mul_inv, hinv y hy, mul_comm])
  have hF : FQx P Q = ↑(RootsOfUnityFinset₃ (Zb ⧸ P) (Q - 1)) := by
    ext x
    simp only [FQx, Set.mem_ofPred_eq, Finset.mem_coe, mem_rootsOfUnityFinset_pred_iff hQ]
    exact and_comm
  rw [hF, finsum_mem_coe_finset]
  exact main
end

end DworkFamily.DworkMonodromyAllRanks.CharSumAnyRank

namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M

theorem dworkCharacterSumEvaluation_holds : DworkCharacterSumEvaluation := by
  intro N n u hp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hp.three; omega⟩
  refine ⟨1, -((M + 1 : ℕ) : ℤ), 1, Or.inl rfl, fun P Q hs => ?_⟩
  have : P.IsMaximal := hs.1
  have hc : (((-((M + 1 : ℕ) : ℤ) : ℤ)) : Zb ⧸ P) = -(((M + 1 : ℕ) : Zb ⧸ P)) := by
    push_cast
    rfl
  rw [hc]
  simp only [Units.val_one, Int.cast_one, one_mul]
  exact (CharSumAnyRank.core hp hs).trans (by simp only [one_mul])

end DworkFamily.DworkMonodromyAllRanks

end
end
