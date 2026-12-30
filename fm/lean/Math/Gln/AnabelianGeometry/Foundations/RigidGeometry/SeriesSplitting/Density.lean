import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Uniqueness
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section E
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] (D : PolarGapData r O) (L : Lr r S K)
  (ι : O →+* S)

theorem ultrametric_norm_natCast_le_one₅ (hS : IsCompleteUltrametricRing S) (n : ℕ) : ‖(n : S)‖ ≤ 1 := by
  haveI := hS.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih hS.2.2)

theorem ultrametric_norm_intCast_le_one (hS : IsCompleteUltrametricRing S) (n : ℤ) : ‖(n : S)‖ ≤ 1 := by
  cases n with
  | ofNat n => simpa using ultrametric_norm_natCast_le_one₅ hS n
  | negSucc n => rw [Int.cast_negSucc, norm_neg]; exact ultrametric_norm_natCast_le_one₅ hS _

theorem exists_polarBasis_coeff_eq_zero_of_le (p : PolarIndex r) : ∃ N : ℤ, ∀ j, ∀ n ≤ N, D.a p j n = 0 := by
  by_cases hp : p ∈ D.Γ
  · exact ⟨0, fun j n _ => by rw [(D.ec p).1 hp]; rfl⟩
  set M : ℕ := D.Γ.sup (fun q => q.2) ⊔ p.2
  refine ⟨-(M : ℤ) - 2, fun j n hn => ?_⟩
  set k : ℕ := (-n - 1).toNat
  have hk : n = -((k : ℤ) + 1) := by omega
  have hkM : M < k := by omega
  have h1 : (j, k) ∉ D.Γ := fun h => by
    have := Finset.le_sup (f := fun q : PolarIndex r => q.2) h
    simp only at this
    omega
  have h2 : (j, k) ≠ p := fun h => by
    have : p.2 = k := by rw [← h]
    omega
  have := (D.ec p).2.2.1 (j, k) h1 hp
  rw [if_neg h2] at this
  unfold po at this
  rw [hk]; exact this

theorem tendsto_polarBasis_coeff_atBot (p : PolarIndex r) (j : Fin (r + 1)) : Tendsto (fun n => ι (D.a p j n)) atBot (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_polarBasis_coeff_eq_zero_of_le D p
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot N] with n hn
  rw [hN j n hn, map_zero]

variable (hι : ∀ c, ‖ι c‖ ≤ ‖c‖)
include hι

theorem norm_polarBasis_coeff_le_one (p : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) : ‖ι (D.a p j n)‖ ≤ 1 :=
  (hι _).trans ((D.ec p).2.2.2 j n)

def PolarBasisSeries (p : PolarIndex r) : K := L.of fun j n => ι (D.a p j n)

theorem coeff_polarBasisSeries (p : PolarIndex r) (j : Fin (r + 1)) (n : ℤ) : L.co (PolarBasisSeries D L ι p) j n = ι (D.a p j n) := by
  unfold PolarBasisSeries
  rw [co_of_eq_of_bounded_of_tendsto L ⟨1, fun j n => norm_polarBasis_coeff_le_one D ι hι p j n⟩ (fun j => tendsto_polarBasis_coeff_atBot D ι p j)]

def HasPolarBasisExpansion (x : K) : Prop :=
  ∀ j n, HasSum (fun p => po (L.co x) p * ι (D.a p j n)) (L.co x j n - if n = 0 then L.co x 0 0 else 0)

def PolarBasisTruncation (x : K) (F : Finset (PolarIndex r)) : K :=
  L.c (L.co x 0 0) + ∑ p ∈ F, L.c (po (L.co x) p) * PolarBasisSeries D L ι p

theorem coeff_polarBasisTruncation (x : K) (F : Finset (PolarIndex r)) (j : Fin (r + 1)) (n : ℤ) :
    L.co (PolarBasisTruncation D L ι x F) j n = (if n = 0 then L.co x 0 0 else 0) + ∑ p ∈ F, po (L.co x) p * ι (D.a p j n) := by
  unfold PolarBasisTruncation
  rw [map_add, map_sum]
  simp only [Pi.add_apply, Finset.sum_apply, L.cs, coeff_const_mul_splitting, coeff_polarBasisSeries D L ι hι]

omit hι in
theorem exists_finset_norm_polar_coeff_le (x : K) (ε : ℝ) (hε : 0 < ε) : ∃ F : Finset (PolarIndex r), ∀ p ∉ F, ‖po (L.co x) p‖ ≤ ε := by
  have : ∀ j, ∃ N : ℤ, ∀ n ≤ N, ‖L.co x j n‖ ≤ ε := fun j => by
    have ht := ((L.rg (L.co x)).1 ⟨x, rfl⟩).2 j
    rw [(Metric.nhds_basis_closedBall).tendsto_right_iff] at ht
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.1 (ht ε hε)
    exact ⟨N, fun n hn => by simpa using hN n hn⟩
  choose N hN using this
  refine ⟨Finset.univ ×ˢ Finset.range (Finset.univ.sup fun j => (-N j).toNat), fun p hp => ?_⟩
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, not_lt] at hp
  unfold po
  apply hN
  have h3 : (-N p.1).toNat ≤ Finset.univ.sup fun j => (-N j).toNat := Finset.le_sup (f := fun j => (-N j).toNat) (Finset.mem_univ p.1)
  omega

theorem exists_norm_sub_polarBasisTruncation_le (x : K) (hx : HasPolarBasisExpansion D L ι x) (ε : ℝ) (hε : 0 < ε) :
    ∃ F, ‖x - PolarBasisTruncation D L ι x F‖ ≤ ε := by
  have := L.ul.1
  obtain ⟨F, hF⟩ := exists_finset_norm_polar_coeff_le L x ε hε
  refine ⟨F, (L.nr _ ε hε.le).2 fun j n => ?_⟩
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, coeff_polarBasisTruncation D L ι hι]
  set f := fun p => po (L.co x) p * ι (D.a p j n) with hf
  have h2 : HasSum (fun p => if p ∈ F then 0 else f p) ((L.co x j n - if n = 0 then L.co x 0 0 else 0) - ∑ p ∈ F, f p) := by
    have := (hx j n).sub (hasSum_sum_of_ne_finset_zero (f := fun p => if p ∈ F then f p else 0) (s := F) (fun p hp => if_neg hp))
    rw [Finset.sum_congr rfl fun p hp => if_pos hp] at this
    have hfun : (fun p => if p ∈ F then 0 else f p) = (fun b => po (L.co x) b * ι (D.a b j n) - if b ∈ F then f b else 0) := by
      funext p; split_ifs <;> simp [hf]
    rw [hfun]; exact this
  have e : L.co x j n - ((if n = 0 then L.co x 0 0 else 0) + ∑ p ∈ F, f p) =
      (L.co x j n - if n = 0 then L.co x 0 0 else 0) - ∑ p ∈ F, f p := by ring
  rw [e, ← h2.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε.le fun p => ?_
  split_ifs with h
  · simpa using hε.le
  · calc ‖f p‖ ≤ ‖po (L.co x) p‖ * ‖ι (D.a p j n)‖ := norm_mul_le _ _
      _ ≤ ε * 1 := mul_le_mul (hF p h) (norm_polarBasis_coeff_le_one D ι hι p j n) (norm_nonneg _) hε.le
      _ = ε := mul_one ε
end E
end PadicSections.G.LocalCurveModels
