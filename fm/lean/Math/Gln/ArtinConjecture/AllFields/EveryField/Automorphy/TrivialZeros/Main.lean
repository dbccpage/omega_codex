import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Span
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}

theorem eventually_conditionSolutionIdeal_le₂ (B : Bases O A) : ∀ᶠ S in far A, conditionSolutionIdeal O 0 D.F (Bases.zCond D 0 (2 * D.b) 0) S ≤ B.Z 0 (2 * D.b) 0 S :=
  (Lo.eventually_far_un (B.isBase 0 (2 * D.b + 2 * D.b + 1))).mono fun _ U => (U.isLocus (Lo.par_z (by omega)) (Lo.z_core.trans U.core)).min.1.2

theorem eventually_mostly_tests_zeta {ζ : OrdinaryEigenvalueData 𝔜} {V} (ok : Ok C ζ.toKind) (H : Auto C B 𝔈 ζ V) : ∀ᶠ S in high A, CriticalPoints₂.Mostly fun v₀ : _ →ₐ[O] C => ζ.HasTestPoints S B V v₀ := by
  have s : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩
  have lv : ∀ᶠ S in far A, D.IsLevel A.set S := eventually_map.2 (.of_forall fun S => S.2)
  choose σ hσ using fun u : {u : DistinguishedWildPrimes D // up u.1.1 = ζ.dual} => exists_site C B 𝔈 ok u.2
  filter_upwards [eventually_all.2 fun u => H.crit (σ u), eventually_all.2 fun u => H.ord (σ u),
    (lv.and ((CriticalPoints₂.mostly_fibre (C := C) B).and ((eventually_conditionSolutionIdeal_le₂ B).and (𝔜.base 0 (2 * D.b + 2 * D.b + 1)).eventually_isUnobstructed))).filter_mono (inf_le_left : high A ≤ _)]
  rintro S cr od ⟨lv, fib, fl, U⟩
  choose X cX cr using cr
  choose Y cY od using od
  have cZ := Set.countable_iUnion fun u => (cX u).union (cY u)
  obtain ⟨g, hg, fib⟩ := fib _ cZ
  refine ⟨g, hg, fun v₀ gen ne => ⟨(⋃ u, X u ∪ Y u) \ B.P 0 (2 * D.b) 0 S, cZ.mono Set.diff_subset,
    fun 𝔓 h => Set.disjoint_left.2 fun a m e => m.2 ((fib v₀ gen ne 𝔓 h).2 a m.1 e), ?_⟩⟩
  intro N z y v mem le sp t ap ga gy u side e
  have G {y : _ →ₐ[O] N.Λ} (h : B.General S v₀ ((⋃ u, X u ∪ Y u) \ B.P 0 (2 * D.b) 0 S) y) {Z} (l : Z ⊆ X ⟨u, side⟩ ∪ Y ⟨u, side⟩) : IsGen S B Z y := by
    obtain ⟨𝔓, m, k⟩ := h.mem
    exact ⟨(fib v₀ gen ne 𝔓 m).1.trans k, fun f m e => by_contra fun n => h.ne f ⟨Set.mem_iUnion.2 ⟨_, l m⟩, n⟩ e⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 * D.h 0 + 2 ≤ if ζ.dual then -(p ^ e * j) else p ^ e * j := by
    have := (le_abs_self (2 * D.h 0 + 2)).trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n := e) (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)))
    exact ⟨if ζ.dual then -|2 * D.h 0 + 2| else |2 * D.h 0 + 2|, by split_ifs <;> simpa using this⟩
  refine ⟨j, fun z' ap' l m r R x pt sol h π i hi => ?_⟩
  obtain ⟨ι, po, eq⟩ := ok.gauss N
  let P : Pt S N B := ⟨z, v, mem, lv, le, fl.trans le, sp, t, ap, ι, po, eq⟩
  obtain ⟨b, hb, cr, od⟩ := ((eventually_ge_atTop (D.h 0 + 2)).and ((cr ⟨u, side⟩ N P (G ga Set.subset_union_left)).and
    (od ⟨u, side⟩ N P y (G ga Set.subset_union_right) (G gy Set.subset_union_right)
      (AlgHom.ext fun a => Subtype.ext (DFunLike.congr_fun (gy.comps.trans ga.comps.symm) a)) _ z' hj ap' l))).exists
  refine hσ ⟨u, side⟩ S N P R x i b pt sol (fun η jet c => ?_) π
  obtain ⟨a, via, gr, ft, cr, od, aim⟩ := ((frequently_via ok _ P).and_eventually ((green (𝔈 := 𝔈) ok c hb jet).and
    ((fits ok _ P r).and ((cr i hi c m).and ((od i hi c).and (GreenLemma.eventually_isJetTarget S N _)))))).exists
  exact gr via fun τ on => mem_Γ ok jet aim via on (ft via τ on) h (not_root _ P U via on ap' l) (od via τ on) (cr via τ on)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
