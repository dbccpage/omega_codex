import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PointCount.FieldPullback
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.PointCountSum
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.ConstantExtensionLemmas
import Gln.AnabelianGeometry.Foundations.Curves.PointsOverFiniteFields.ValueAtPoint
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.ValuationPullback

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PadicSections
namespace G
namespace PointFiberCount

open KummerReductionSourceData ConstantBaseChange

theorem pts_finite (k F : Type) [Field k] [Finite k] [Field F] [Algebra k F] (hF : B.IsFunField k F)
    (S : Set (ValuationSubring F)) (m : ℕ) (hm : 1 ≤ m) :
    (KummerReductionSourceData.Pts (K := F) k S (Nat.card k ^ m)).Finite := by
  classical
  have hP := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds k F hF
  have hdeg := FunctionFieldLFunctionRoots.one_le_place_deg₂ hP
  obtain ⟨C, hC⟩ := hP.2.2
  have hPfin : {v : B.HPlace k F | v.deg ∣ m}.Finite := by
    refine ((Nat.divisors m).finite_toSet.biUnion fun n _ => (hC n).1).subset ?_
    intro v hv
    exact Set.mem_biUnion (Nat.mem_divisors.2 ⟨hv, by omega⟩) rfl
  rw [PointCountSumOverPlaces.pts_eq S m hdeg]
  exact hPfin.biUnion fun v _ =>
    ((ResidueFieldEmbeddings.em_finite_card v (hdeg v) m).1.subset fun φ h => h.2).image _

section push

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F] (s : B.ConstantPreservingAut₃ kb F)

theorem push_mem_iter (V : B.HPlace kb F) (m : ℕ) (x : F) :
    x ∈ ((B.HPlace.push s)^[m] V).1 ↔ (⇑s.σ.symm)^[m] x ∈ V.1 := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    change s.σ.symm x ∈ ((B.HPlace.push s)^[m] V).1 ↔ _
    exact ih _

theorem fixed_iff (V : B.HPlace kb F) (m : ℕ) :
    (B.HPlace.push s)^[m] V = V ↔ ∀ y : F, ((⇑s.σ)^[m] y ∈ V.1 ↔ y ∈ V.1) := by
  have hl : Function.LeftInverse (⇑s.σ.symm)^[m] (⇑s.σ)^[m] :=
    Function.LeftInverse.iterate (fun y => s.σ.symm_apply_apply y) m
  have hr : Function.RightInverse (⇑s.σ.symm)^[m] (⇑s.σ)^[m] :=
    Function.RightInverse.iterate (fun y => s.σ.apply_symm_apply y) m
  constructor
  · intro h y
    have := push_mem_iter s V m ((⇑s.σ)^[m] y)
    rw [h, hl y] at this
    exact this
  · intro h
    apply Subtype.ext
    ext x
    rw [push_mem_iter, ← h, hr x]

end push

theorem pow_close {E : Type} [Field E] (V : ValuationSubring E) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (h : V.valuation (x - y) < 1) (n : ℕ) (hn : 1 ≤ n) : V.valuation (x ^ n - y ^ n) < 1 := by
  have e := (Commute.all x y).geom_sum₂_mul n
  rw [← e, map_mul]
  have hs : V.valuation (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ 1 :=
    (V.valuation_le_one_iff _).2 (V.sum_mem fun i _ => V.mul_mem _ _ (V.pow_mem hx _) (V.pow_mem hy _))
  calc V.valuation (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) * V.valuation (x - y)
      ≤ 1 * V.valuation (x - y) := mul_le_mul' hs le_rfl
    _ = V.valuation (x - y) := one_mul _
    _ < 1 := h

section fixed

open HE HR

theorem fixed_pts (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K]
    [Algebra k K] (hK : B.IsFunField k K) (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (h : IsConstantBaseChange k K (Nat.card k ^ n) F ι s) (m : ℕ) (V : B.HPlace (AlgebraicClosure k) F)
    (hfix : (B.HPlace.push s)^[m] V = V) (hS : V.1.comap ι ∉ S) :
    (⟨V.1.comap ι, ResidueFieldEmbeddingOfPlace ι (isFunField_of_isConstantBaseChange k K _ F ι s hK h) V⟩ :
        Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k) ∈
      KummerReductionSourceData.Pts (K := K) k S (Nat.card k ^ (n * m)) := by
  have hF := isFunField_of_isConstantBaseChange k K _ F ι s hK h
  have hiter := fun V m => iterate_push_comap_and_placeValue ι s (Nat.card k ^ n) h.2.2.1 h.2.2.2 hF V m
  have hcompat : ∀ (V : B.HPlace (AlgebraicClosure k) F) (a : k),
      ResidueFieldEmbeddingOfPlace ι hF V (resid (V.1.comap ι) (algebraMap k K a)) =
        algebraMap k (AlgebraicClosure k) a := fun V a => by
    rw [residueFieldEmbeddingOfPlace_resid ι hF V _ (by rw [h.1 a]; exact V.2.1 _), h.1 a]
    exact placeValue_eq (by simp)
  refine ⟨comap_mem_of_isConstantBaseChange k K _ F ι s h V, hS, hcompat V, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  rw [pow_mul]
  change PlaceValue V (ι z) ^ (Nat.card k ^ n) ^ m = PlaceValue V (ι z)
  have := (hiter V m).2 z z.2
  rw [hfix] at this
  exact this.symm

theorem fixed_finite (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K]
    [Algebra k K] (hK : B.IsFunField k K) (S : Set (ValuationSubring K)) (n : ℕ) (hn : 1 ≤ n)
    (F : Type) [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (h : IsConstantBaseChange k K (Nat.card k ^ n) F ι s) (m : ℕ) (hm : 1 ≤ m) :
    {V : B.HPlace (AlgebraicClosure k) F | (B.HPlace.push s)^[m] V = V ∧ V.1.comap ι ∉ S}.Finite := by
  have hPf := pts_finite k K hK S (n * m) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  refine (hPf.biUnion fun x hx => (constantBaseChange_places_over_place k K _ F ι s hK h x.1 hx.1).1).subset ?_
  intro V hV
  exact Set.mem_biUnion (fixed_pts p k K hK S n F ι s h m V hV.1 hV.2) rfl

end fixed

theorem phFix_iff {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (B.HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S) (σ : L ≃+* L)
    (hph : ∀ x : L, ((ph (algebraMap L (twT k L A l S) x) : twT k L A l S) : A) = algebraMap L A (σ x))
    (V : B.HPlace k L) : CurveTraceFormula.phFix ph V ↔ ∀ x : L, (x ∈ V.1 ↔ σ x ∈ V.1) := by
  constructor
  · intro h x
    refine h x (σ x) (Subtype.ext ?_)
    rw [hph]; rfl
  · intro h a b hab
    have e1 := congrArg Subtype.val hab
    rw [hph] at e1
    have e : σ a = b := (algebraMap L A).injective (e1.trans rfl)
    rw [← e]; exact h a

section transfer

open HE HR

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]
  (Lb : Type) [Field Lb] [Algebra (kF (K := K) p) Lb] {k : Type} [Field k]
  (ι : kF (K := K) p ≃+* AlgebraicClosure k)

theorem const_mem (W : ValuationSubring Lb) (d : kF (K := K) p) : algebraMap (kF (K := K) p) Lb d ∈ W := by
  obtain ⟨n, hn, h⟩ := ConstantExtensionLift.mem_kSet p d
  have h2 : 2 ≤ p ^ n := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  refine ConstantExtensionComap.mem_of_pow W h2 ?_
  rw [← map_pow]; congr 1; exact Subtype.ext (by simpa using h)

theorem ncard_transfer (P : ValuationSubring Lb → Prop) :
    {V : @B.HPlace (AlgebraicClosure k) Lb _ _ (ConstantExtensionLift.algebraOverAlgebraicClosure p Lb ι) | P V.1}.ncard =
      {V : B.HPlace (kF (K := K) p) Lb | P V.1}.ncard := by
  letI := ConstantExtensionLift.algebraOverAlgebraicClosure p Lb ι
  refine Set.ncard_congr (fun V _ => (⟨V.1, fun d => const_mem p Lb V.1 d, V.2.2⟩ : B.HPlace (kF (K := K) p) Lb))
    (fun V hV => hV) (fun V W _ _ e => Subtype.ext (congrArg (fun x : B.HPlace (kF (K := K) p) Lb => x.1) e)) ?_
  intro V hV
  exact ⟨⟨V.1, fun c => const_mem p Lb V.1 (ι.symm c), V.2.2⟩, hV, rfl⟩

end transfer

end PointFiberCount
end G
end PadicSections
