import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Linearity
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.DimensionStatement
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.LargeReducedDivisor
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelsAntitone
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.FrobeniusRegularFunctions
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelRaising
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.BoundedPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.Dimension
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Reduction
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

private theorem deg_nonneg_of_zero_or_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (S : HDiv k F) (hS : ∀ V, S V = 0 ∨ S V = 1) : 0 ≤ S.deg := by
  unfold HDiv.deg Finsupp.sum
  refine Finset.sum_nonneg fun V _ => mul_nonneg ?_ (Nat.cast_nonneg _)
  rcases hS V with h | h <;> simp [h]

theorem inducedDetTrivial_of_spanTop (hAbs : AbstractDetTrivial) (hGen : FrobeniusDifferencesSpanTop) :
    InducedDetTrivial := by
  have hAnti := levelsAntitone_holds
  have hLev := frobenius_twist_maps_level
  have hPole := pole_lowers_level_bounded_charP
  have hFrR := frobeniusPreservesRegularOff_holds
  have hH0 := dualCohomologyDimension_holds
  intro k F _ _ _ _ p a s C hS S D H hA hD M hM _ A hAf
  obtain ⟨hp, hch, ha, hFF, hs, _, hCf, hCn, _⟩ := hS
  obtain ⟨hS01, hS0, _, hSst, _, _, _⟩ := hA
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : ExpChar F p := ExpChar.prime hp
  obtain ⟨g, hg⟩ := exists_nat_isGenus (ka := k) (K := F) hFF
  let U : ℕ → Submodule k F := fun j =>
    if j = 0 then riemannRochAddLocalSubmodule k C (-D) else riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S))
  have hU : ∀ j, U j = riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S)) := by
    intro j; rcases j with _ | j
    · simp [U]
    · simp only [U]; rw [if_neg (Nat.succ_ne_zero j)]
  have hSdeg := deg_nonneg_of_zero_or_one S hS01
  have hFD : ∀ j, FiniteDimensional k (F ⧸ U j) := by
    intro j
    rw [hU j]
    refine (hH0 k F hFF g hg C hCf hCn _ ?_).1
    rw [divisor_deg_add₈, divisor_deg_zsmul₅]
    have : (0 : ℤ) ≤ (j : ℤ) * S.deg := mul_nonneg (Nat.cast_nonneg _) hSdeg
    omega
  have hQ : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hanti : Antitone U := by
    refine antitone_nat_of_succ_le fun j => ?_
    rw [hU, hU]
    refine hAnti k F C S D (fun V => ?_) j
    rcases hS01 V with h | h <;> simp [h]
  obtain ⟨hadd, hsmul⟩ := frobeniusOperatorLinear_holds k F p a s C ⟨hp, hch, ha, hFF, hs, ‹_›, hCf, hCn, ‹_›⟩ H
  let Φ : F →ₗ[k] F :=
    { toFun := grdFr s (p ^ a) H
      map_add' := hadd
      map_smul' := hsmul }
  let fr : F →+* F := (iterateFrobenius F p a).comp s.σ.symm.toRingHom
  have hfr : ∀ x, fr x = grdFr s (p ^ a) 1 x := by
    intro x; simp [fr, grdFr, iterateFrobenius_def]
  let R := regularOffSubalgebra S
  let σ : R →+* R := RingHom.codRestrict (fr.comp (R.val : R →ₐ[k] F).toRingHom) R (fun r => by
    change fr (r : F) ∈ R
    rw [hfr]
    exact hFrR k F p a s C ⟨hp, hch, ha, hFF, hs, ‹_›, hCf, hCn, ‹_›⟩ S hSst r r.2)
  have hσ : ∀ (i : ℕ) (z : R), (((⇑σ)^[i] z : R) : F) = (grdFr s (p ^ a) 1)^[i] (z : F) := by
    intro i
    induction i with
    | zero => intro z; rfl
    | succ i ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hfr]
      rfl
  refine hAbs k F R U hanti (p ^ a) hQ Φ ?_ ?_ ?_ σ ?_ M ?_ A ?_
  · intro j v hv
    rw [hU] at hv ⊢
    exact hLev k F p a s C ⟨hp, hch, ha, hFF, hs, ‹_›, hCf, hCn, ‹_›⟩ S D H
      ⟨hS01, hS0, ‹_›, hSst, ‹_›, ‹_›, ‹_›⟩ j v hv
  · intro c r v
    change c • ((r : F) * v) = (r : F) * (c • v)
    exact (mul_smul_comm c (r : F) v).symm
  · intro r
    obtain ⟨m, hm⟩ := hPole k F p hp hch hFF C S D hS01 r r.2
    refine ⟨m, fun j v hv => ?_⟩
    rw [hU] at hv ⊢
    rw [Subalgebra.smul_def]
    exact hm j v hv
  · intro r v
    change H * (s.σ.symm ((r : F) * v)) ^ (p ^ a) =
      (fr (r : F)) * (H * (s.σ.symm v) ^ (p ^ a))
    rw [hfr]
    unfold grdFr
    rw [map_mul, mul_pow]; ring
  · intro i hi1 hiM
    obtain ⟨n, x, y, hxy, hsum⟩ := hGen k F p a s C ⟨hp, hch, ha, hFF, hs, ‹_›, hCf, hCn, ‹_›⟩ S D H
      ⟨hS01, hS0, ‹_›, hSst, ‹_›, ‹_›, ‹_›⟩ i hi1 (fun P hP => hM P hP i hi1 hiM)
    refine ⟨n, fun j => ⟨x j, (hxy j).1⟩, fun j => ⟨y j, (hxy j).2⟩, ?_⟩
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, hσ,
      OneMemClass.coe_one]
    exact hsum
  · intro v
    exact hAf v

theorem detTrivial_of_spanTop (hAbs : AbstractDetTrivial) (hGen : FrobeniusDifferencesSpanTop) : DeterminantTrivialOfNoFixedPlace :=
  detTrivial_of_dualCohomologyDimension dualCohomologyDimension_holds (frobeniusOperatorPreservesLevel_of levelsAntitone_holds frobenius_twist_maps_level)
    (inducedDetTrivial_of_spanTop hAbs hGen)

end G
end PadicSections
