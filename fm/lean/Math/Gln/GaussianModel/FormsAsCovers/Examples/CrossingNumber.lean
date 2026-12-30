import Gln.GaussianModel.FormsAsCovers.NearClass.CycleDegrees.PowerSums
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums
import Gln.GaussianModel.AllRanks.AmbientModel.Existence
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.Main

namespace FormsAsCovers.Near.Number.CrossingNumberExamples
open Filter Tests Tests.Space Tests.Global Tests.Global.StructureSheafExamples Tests.Box Grand Grand.Limit NumberField IsDedekindDomain RamanujanBound.Statement
open FormsAsCovers.Graph (graph band step PairPlaces pair leg Realises Joined tropical)
open FormsAsCovers.Tests.Cusp (weight IsTame)

open Polynomial ComplexConjugate in
theorem exists_power {k : ℕ} (pos : k ≠ 0) {α : Fin k → ℂ} (ne : ∀ i, α i ≠ 0) : ∃ j ≠ 0, (∑ i, α i ^ j).re ≠ 0 := by
  by_contra! h
  have key (p : ℂ[X]) : ∑ i, (p.eval (α i) + p.eval (conj (α i))) = 2 * k * p.eval 0 := by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [eval_add, Finset.sum_add_distrib] at a b ⊢; linear_combination a + b
    | monomial j c =>
      obtain rfl | z := eq_or_ne j 0
      · simp; ring
      have e := Complex.add_conj (∑ i, α i ^ j)
      rw [h j z, map_sum] at e
      simp only [map_pow, mul_zero, Complex.ofReal_zero] at e
      simp only [eval_monomial, Finset.sum_add_distrib, ← Finset.mul_sum, zero_pow z]
      linear_combination c * e
  have := key (∏ i, (X - C (α i)) * (X - C (conj (α i))))
  rw [Finset.sum_eq_zero fun i _ => by
    rw [eval_prod, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), Finset.prod_eq_zero (Finset.mem_univ i) (by simp), add_zero]] at this
  simp [eval_prod, Finset.prod_eq_zero_iff, pos, ne] at this

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)]

theorem closed (three : 3 ≤ frank n) {S₀ α} {f : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} (form : Grand.Cusp.IsForm S₀ α f) (ne : f ≠ 0) :
    ∃ (N : ℕ) (_ : NeZero N) (φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ) (P : Type) (_ : PairPlaces n P)
      (K : Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N) (σ : ℝ),
      ∀ v ∉ S₀, (N : 𝓞 (Fld n)) ∉ v.asIdeal → ∃ j : ℕ,
      letI S := {p : P | (pair p).chain.z = 0}
      letI W := strict N S (fun p => (pair p).chain) (fun p => (pair p).det) (wide σ)
      letI B (p : S) := band (pair p.1).det fun t => wide σ (t + j * step v)
      letI z := fibre S (fun p => (pair p).chain) v
      ∀ Q : Sheaves S → Prop, (∀ᶠ T in (space S).rich, Q T) → ∃ (T : Sheaves S) (χ : _) (O : T.Formal z) (F : T.Formal (z + B)), Q T ∧ IsTrue χ v W O F ∧
        ∑ c ∈ {1, Complex.I}, F.signed B (T.act (T.todd W) (K.net.test T (weight N φ fun t => c * narrow σ (t + j * step v)) (W ⊓ z)
          (K.net.test T (weight N φ fun t => c * narrow σ t) (W ⊓ z) χ))) ≠ 0 := by
  obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
  obtain ⟨N, z, φ, c, tame, ne⟩ := FormsAsCovers.Tests.Cusp.exists_tame form ne
  have : NeZero N := ⟨z⟩
  replace ne : φ ≠ 0 := Function.ne_iff.2 ⟨g, ne⟩
  have cusp : IsCuspForm φ := Grand.Cusp.isCuspForm_iff.2 ⟨ne, c.toIsCusp⟩
  obtain ⟨L, _, ⟨_⟩⟩ := Grand.exists_arith
  obtain ⟨J⟩ : Nonempty (Joined L n) := inferInstance
  obtain ⟨-, P, _, h⟩ := J.equation (by omega)
  have p := Box.places h (by omega)
  obtain ⟨K⟩ : Nonempty (Charts {p : P | (pair p).chain.z = 0} (fun p => (pair p).chain) (fun p => graph (pair p).det) N) :=
    (exists_charts p.units (by omega) (fun p _ => (pair p).fixed) (fun _ => id) (fun p _ => h.mem p) one_pos).nonempty
  obtain ⟨σ, I, big, k⟩ := exists_number h K three tame cusp ne
  refine ⟨N, this, φ, P, _, K, σ, fun v out good => ?_⟩
  obtain ⟨j, pos, re⟩ := exists_power (by omega) (α := α v) (RamanujanBound.Cusp.satake_ne_zero cusp (c.satake v out))
  refine ⟨j, fun Q q => ?_⟩
  obtain ⟨T, χ, O, F, q, t, e⟩ := k v _ j good (c.satake v out) pos Q q
  refine ⟨T, χ, O, F, q, t, e.trans_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero big FormsAsCovers.Graph.GraphBandOrders.step_pos.ne') (pow_ne_zero _ ?_)) re)⟩
  simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot

end FormsAsCovers.Near.Number.CrossingNumberExamples
