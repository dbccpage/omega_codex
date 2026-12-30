import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open AutomorphicRepresentationsGL.Lt hiding seg_rec sc_rec exists_segment_with_parameter seg_ex expo mem_iff sub_iff linked_iff not_linked_iff_unlinked
open AutomorphicRepresentationsGL.CM (good_iso)
variable {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι] {r : RecFun x}
theorem rk_of (W : WeilGroupTheorems) (P : LocalLanglandsGL) (Z : ZelevinskySegmentProducts) (Z7 : ZelevinskyGenericUnlinked) (x : Pt) : ReciprocityProperties x (rec' x) :=
  have R := isRec P x
  ⟨(W.laws x).dim_pos, R.iso, R.inj, R.dim, R.surj, Red.rec_tw W P, fun g _ _ => Lt.expo W P g, R.sc, R.seg, R.lang,
    fun n β π a h m => ((Z x n β π).2 a h m).2, _, (W.psi.std x).2, fun n ρ _ g => (Z7 x n ρ _ g (W.psi.std x).2).1⟩
variable (W : WeilGroupTheorems) (R : IsRec' x r)
include W R
theorem sc_rec (Δ : Sg x.v) : ∃ a t, r _ Δ.σ = {((a, 0), t)} :=
  (R.sc _ _ ⟨⟨0, Δ.sc.1⟩⟩ Δ.sc.2.1).1 Δ.sc.2.2
theorem exists_segment_of_param (a t k) : ∃ Δ : Sg x.v, Δ.k = k ∧ Δ.m = (locOf x).dim (a, 0) ∧ r _ Δ.σ = {((a, 0), t)} := by
  obtain ⟨σ, g, e⟩ := R.surj (Fin ((locOf x).dim (a, 0))) {((a, 0), t)} (by simp [parameterDim])
  have := (W.laws x).dim_pos (a, 0)
  exact ⟨⟨_, σ, k, this, g, (R.sc _ σ ⟨⟨0, this⟩⟩ g).2 ⟨a, t, e⟩⟩, rfl, rfl, e⟩
theorem mem_iff {Δ : Sg x.v} {a t} (e : r _ Δ.σ = {((a, 0), t)}) {d} {τ : Rp (GLv (Fin d) x.v)} :
    Δ.Mem d τ ↔ τ.Good ∧ ∃ p ∈ SegmentPoints a (t - Δ.k / 2) Δ.k, r _ τ = {((p.1, 0), p.2)} := by
  have g := fun z => good_tw Δ.sc.2.1 z
  have k : ∀ i : ℕ, r _ (Δ.σ.tw (i - Δ.k / 2)) = {((a, 0), t - Δ.k / 2 + i)} := fun i => by
    rw [Ld.r_tw R W Δ.sc.2.1, e, show (i - Δ.k / 2 : ℂ) = ((i - Δ.k / 2 : ℝ) : ℂ) by simp, twistParameter_singleton, tw1,
      Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero]
    congr 2; ring
  constructor
  · rintro ⟨f, i, hi, h⟩
    exact ⟨good_iso (RIso.symm h) (good_reidx f (g _)), _, ⟨i, hi, rfl⟩,
      (Ld.r_iso R (good_reidx f (g _)) h).symm.trans ((Ld.correspondence_reidx R f (g _)).trans (k i))⟩
  · rintro ⟨h, _, ⟨i, hi, rfl⟩, r⟩
    let f := Fintype.equivOfCardEq ((R.dim _ _ h).symm.trans
      ((congrArg parameterDim (r.trans (k i).symm)).trans (R.dim _ _ (g _))))
    exact ⟨f, i, hi, R.inj _ _ _ (good_reidx f (g _)) h ((Ld.correspondence_reidx R f (g _)).trans ((k i).trans r.symm))⟩
theorem sub_iff {Δ Δ' Δ'' : Sg x.v} {a t a' t' a'' t''} (e : r _ Δ.σ = {((a, 0), t)})
    (e' : r _ Δ'.σ = {((a', 0), t')}) (e'' : r _ Δ''.σ = {((a'', 0), t'')}) :
    (∀ d τ, Δ''.Mem d τ → Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints a'' (t'' - Δ''.k / 2) Δ''.k ⊆ SegmentPoints a (t - Δ.k / 2) Δ.k ∪ SegmentPoints a' (t' - Δ'.k / 2) Δ'.k := by
  simp only [mem_iff W R e, mem_iff W R e', mem_iff W R e'']
  refine ⟨fun h p hp => ?_, fun h d τ ⟨g, p, hp, r⟩ => (h hp).imp (⟨g, p, ·, r⟩) (⟨g, p, ·, r⟩)⟩
  obtain ⟨D, -, -, r0⟩ := exists_segment_of_param W R p.1 p.2 0
  have k : ∀ q : BoundedIrreducibleWeilCharacter x.k x.P × ℝ, r _ D.σ = {((q.1, 0), q.2)} → q = p := fun q h => by
    have := Multiset.singleton_inj.1 (h.symm.trans r0)
    simp only [Prod.mk.injEq, and_true] at this
    exact Prod.ext this.1 this.2
  exact (h _ _ ⟨D.sc.2.1, p, hp, r0⟩).imp (fun ⟨_, q, hq, s⟩ => k q s ▸ hq) fun ⟨_, q, hq, s⟩ => k q s ▸ hq
theorem linked_iff {Δ Δ' : Sg x.v} {a b : IrrF x × ℝ} (k : Δ.k = a.1.2 ∧ r _ Δ.σ = {((a.1.1, 0), a.2)})
    (k' : Δ'.k = b.1.2 ∧ r _ Δ'.σ = {((b.1.1, 0), b.2)}) :
    Δ.Linked Δ' ↔ ZelevinskySegmentPrecedes (l := locOf x) a b ∨ ZelevinskySegmentPrecedes (l := locOf x) b a := by
  have s : ∀ {D D' : Sg x.v} {a t a' t'}, r _ D.σ = {((a, 0), t)} → r _ D'.σ = {((a', 0), t')} →
      (D.Sub D' ↔ SegmentPoints a (t - D.k / 2) D.k ⊆ SegmentPoints a' (t' - D'.k / 2) D'.k) := fun e e' => by
    simpa [Sg.Sub] using sub_iff W R e' e' e
  have u : ∀ {D : Sg x.v} {c t}, r _ D.σ = {((c, 0), t)} → ((∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints c (t - D.k / 2) D.k = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k) := fun e => by
    rw [Set.Subset.antisymm_iff, Set.union_subset_iff, ← sub_iff W R k.2 k'.2 e, ← s k.2 e, ← s k'.2 e]
    exact ⟨fun h => ⟨fun d τ => (h d τ).1, fun d τ m => (h d τ).2 (.inl m), fun d τ m => (h d τ).2 (.inr m)⟩,
      fun h d τ => ⟨h.1 d τ, fun m => m.elim (h.2.1 d τ) (h.2.2 d τ)⟩⟩
  have v : ∀ c t l, SegmentPoints c t l = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k →
      ∃ D : Sg x.v, ∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ := fun c t l h => by
    obtain ⟨D, rfl, -, r⟩ := exists_segment_of_param W R c (t + l / 2) l
    exact ⟨D, (u r).2 (by simpa using h)⟩
  rw [Sg.Linked, s k.2 k'.2, s k'.2 k.2, prec_iff, prec_iff, ← k.1, ← k'.1]
  constructor
  · rintro ⟨h1, h2, D, h⟩
    obtain ⟨c, t, r⟩ := sc_rec W R D
    have h := (u r).1 h
    exact (h.le (add_mem_segmentPoints_iff.2 (Nat.zero_le _))).imp (of_start h1 h2 h) (of_start h2 h1 (h.trans (Set.union_comm _ _)))
  · rintro (h | h) <;> obtain ⟨h1, h2, l, h3⟩ := segmentPoints_linked_of_precedes h
    exacts [⟨h1, h2, v _ _ _ h3⟩, ⟨h2, h1, v _ _ _ (h3.trans (Set.union_comm _ _))⟩]
theorem segments_not_linked_iff_unlinked {N} {Δ : Fin N → Sg x.v} {a : Fin N → IrrF x × ℝ}
    (k : ∀ i, (Δ i).k = (a i).1.2 ∧ r _ (Δ i).σ = {(((a i).1.1, 0), (a i).2)}) :
    (∀ i j, ¬ (Δ i).Linked (Δ j)) ↔ Unlinked (l := locOf x) (∑ i, {a i}) := by
  simp only [linked_iff W R (k _) (k _), Unlinked, AutomorphicComparison.sum_sing, Multiset.forall_mem_map_iff, Finset.mem_val,
    Finset.mem_univ, true_imp_iff, not_or]
  exact ⟨fun h i j => (h i j).1, fun h i j => ⟨h i j, h j i⟩⟩
theorem seg_ex {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {a : IrrF x × ℝ} (e : r _ ρ = {a}) :
    ∃ Δ : Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin ρ) ∧ Δ.k = a.1.2 ∧ r _ Δ.σ = {((a.1.1, 0), a.2)} :=
  let ⟨m, σ, s, h⟩ := Ld.seg_ex R (W.laws x) (a := a.1.1) (k := a.1.2) (t := a.2) (good_reidx _ g) ((Ld.r_fin R g).trans e)
  ⟨⟨m, σ, _, s.1⟩, s, rfl, h⟩
theorem rk_of' (Z : SegmentProductGenericity) (Z' : GenericEqUnlinkedSegmentProduct) : ReciprocityProperties x r := by
  refine ⟨(W.laws x).dim_pos, R.iso, R.inj, R.dim, R.surj, Ld.r_tw R W, fun g _ _ => Ld.expo R W g, R.sc, R.seg, R.lang,
    fun n β π a h m => ?_, _, (W.psi.std x).2, fun n ρ hn g w => ?_⟩
  · choose Δ s k using fun i => seg_ex W R (h i).1 (h i).2
    rw [(Z x n β π Δ s).2, segments_not_linked_iff_unlinked W R k]
  · obtain ⟨β, π, Δ, s, u, e, he⟩ := Z' x n ρ _ hn g (W.psi.std x).2 w
    choose a t h using fun i => sc_rec W R (Δ i)
    have u := (segments_not_linked_iff_unlinked W R (a := fun i => ((a i, (Δ i).k), t i)) fun i => ⟨rfl, h i⟩).1 u
    have gi := fun i => good_fin (s i).2.1
    rwa [R.lang n β π _ ρ (fun i => ⟨gi i, (Ld.r_fin R (gi i)).symm.trans (Ld.seg_rec R (s i) (h i))⟩)
      (fun i j _ => u _ (AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)) g (AutomorphicComparison.quo_of _ e.toLinearMap e.surjective he)]
end LocalHarmonicAnalysis.SquareIntegrableExponents
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc SquareIntegrableExponents
theorem zelevinskySquareIntegrable_of_genericUnlinked (W : WeilGroupTheorems) (ht : LocalLanglandsGL) (z1 : ZelevinskySegmentProducts) (z97 : ZelevinskyGenericUnlinked) : ZelevinskySquareIntegrable := fun x ι _ _ ρ ne g =>
  core (rk_of W ht z1 z97 x) ne g
theorem zelevinskyDiscreteSeriesSegmentClassification_of_generic (W : WeilGroupTheorems) (ht : LocalLanglandsExistsPerField) (za : SegmentProductGenericity) (zb : GenericEqUnlinkedSegmentProduct) : ZelevinskyDiscreteSeriesSegmentClassification := fun x ι _ _ ρ ne g => by
  obtain ⟨r, R⟩ := ht x
  rw [core (rk_of' W R za zb) ne g]
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨Δ, s, -, h⟩ := seg_ex W R g e
    exact ⟨Δ, s, fun ω c z => by simpa using Ld.expo R W Δ.sc.2.1 h ω c z⟩
  · rintro ⟨Δ, s, u⟩
    obtain ⟨a, t, h⟩ := sc_rec W R Δ
    obtain ⟨ω, c⟩ := Lt.exists_isLocalCentralCharacter Δ.sc.2.1
    obtain ⟨z, z0, z1⟩ : ∃ z : x.K, 0 < ‖z‖ ∧ ‖z‖ < 1 := NormedField.exists_norm_lt_one _
    have := (Ld.expo R W Δ.sc.2.1 h ω c (Units.mk0 z (norm_pos_iff.1 z0))).symm.trans
      ((u ω c _).trans (Real.rpow_zero ‖z‖).symm)
    obtain rfl : t = 0 := by simpa [Δ.sc.1.ne'] using (Real.rpow_right_inj z0 z1.ne).1 this
    exact ⟨_, (Ld.r_fin R g).symm.trans (Ld.seg_rec R s h)⟩
end LocalHarmonicAnalysis
