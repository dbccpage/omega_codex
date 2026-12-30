import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Defs
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.Algebraic
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.RiemannRochLowerBound

noncomputable section

open Polynomial

namespace PadicSections
namespace H

open PadicSections.K PadicSections.K.RiemannRochSubspace₂ Classical

def ArtinSchreierHyperellipticCurve (q : ℕ) [hq : Fact q.Prime] (k : Type) [Field k] [IsDomain (ArtinSchreierRing q k)] :
    KCurve k (ArtinSchreierFunctionField q k) (X ^ q - X) where
  x := ArtinSchreierRoot q k
  y := ArtinSchreierBaseCoord q k
  eq := by
    have h := artinSchreier_root_pow_sub_sub_sq_eq_zero q k
    simp only [map_sub, map_pow, aeval_X]
    linear_combination -h
  tr := by
    intro hs
    apply transcendental_artinSchreierBaseCoord q k hq.out.two_le
    have h1 : IsIntegral k (ArtinSchreierRoot q k ^ q - ArtinSchreierRoot q k) :=
      (hs.isIntegral.pow q).sub hs.isIntegral
    have h2 : ArtinSchreierRoot q k ^ q - ArtinSchreierRoot q k = ArtinSchreierBaseCoord q k ^ 2 := by
      have h := artinSchreier_root_pow_sub_sub_sq_eq_zero q k
      linear_combination h
    rw [h2] at h1
    exact IsAlgebraic.of_pow (by norm_num) h1.isAlgebraic
  gen := by
    rw [Set.pair_comm]
    exact artinSchreier_adjoin_eq_top q k

theorem kSmooth_X_pow_sub_X (q : ℕ) [hq : Fact q.Prime] (k : Type) [Field k] [CharP k q]
    (h2 : q ≠ 2) : KSmooth (X ^ q - X : k[X]) ((q - 1) / 2) := by
  have hq2 := hq.out.two_le
  have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.out.odd_of_ne_two h2)
  refine ⟨by omega, fun h => ?_, (galois_poly_separable q q dvd_rfl).squarefree, Or.inl ?_⟩
  · have : ((2 : ℕ) : k) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff k q] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  · rw [FiniteField.X_pow_card_sub_X_natDegree_eq k (by omega)]
    omega

theorem finiteDimensional_LS_of_effective {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {f : K[X]} {g : ℕ} (C : KCurve K F f) (hs : KSmooth f g) (E : B.HDiv K F)
    (hE : ∀ V, 0 ≤ E V) : FiniteDimensional K (RiemannRochSpace₃ E) := by
  have hdeg : ∀ V : B.HPlace K F, V.deg = 1 := hyperellipticPlaceDegreeOne_holds.{0} K F f g C hs
  have hE0 : 0 ≤ B.HDiv.deg E := PadicSections.K.HyperellipticInfinityDivisor.deg_nonneg E hE
  have hc : RiemannRochSpace₃ (0 : B.HDiv K F) ≤ Submodule.span K {(1 : F)} := by
    intro h hh
    obtain ⟨c, rfl⟩ := hyperellipticPolelessConstant_of placeAtSomeChartPoint_holds.{0} hyperellipticUniformizers_holds.{0} K F f g C hs h hh
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hc1 : Module.finrank K (Submodule.span K {(1 : F)}) ≤ 1 := (finrank_span_singleton (one_ne_zero (α := F))).le
  have hrk : Module.rank K (RiemannRochSpace₃ E) ≤ ((B.HDiv.deg E).toNat + 1 : ℕ) := by
    apply rank_le
    intro s hli
    let b : s → F := fun i => ((i : RiemannRochSpace₃ E) : F)
    have hb : LinearIndependent K b := hli.map' (RiemannRochSpace₃ E).subtype (Submodule.ker_subtype _)
    let W : Submodule K F := Submodule.span K (Set.range b)
    have hW : W ≤ RiemannRochSpace₃ E := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (i : RiemannRochSpace₃ E).2)
    have hWr : Module.finrank K W = s.card := by
      rw [finrank_span_eq_card hb, Fintype.card_coe]
    have hch := PadicSections.K.RiemannRochDimensionChain.chain hdeg 0 (B.HDiv.deg E).toNat E W (FiniteDimensional.span_of_finite K (Set.finite_range b))
      (fun V => by simpa using hE V) (by rw [show B.HDiv.deg (0 : B.HDiv K F) = 0 from (B.degHom K F).map_zero]; omega) hW
    have h3 : Module.finrank K (W ⊓ RiemannRochSpace₃ 0 : Submodule K F) ≤ 1 :=
      (Submodule.finrank_mono (inf_le_right.trans hc)).trans hc1
    omega
  exact Module.rank_lt_aleph0_iff.1 (hrk.trans_lt (Cardinal.natCast_lt_aleph0))

end H
end PadicSections

end
