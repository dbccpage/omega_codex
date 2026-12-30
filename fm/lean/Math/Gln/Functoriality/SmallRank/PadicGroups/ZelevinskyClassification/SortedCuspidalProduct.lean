import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GenericRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.TwistsAndDuals
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.JacquetModulePairing
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GelfandKazhdanLemma
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.LinkedSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable {φ φ' c d : Cl x} {ψ : AddChar x.K Circle} (C : DescendingProductExponents.CuspIrr) (K : ClassTwistDual.GKg) (G : GoodPsi x ψ) (gφ : IsGenericClass ψ φ)
open ClassTwistDual (twistClass)
include C K G gφ
theorem swap {A B} (hc : Cu c) (hd : Cu d) (h : twistClass c 1 ≠ d) (e : ClassEmbedsInProduct φ (A ++ d :: c :: B)) : ClassEmbedsInProduct φ (A ++ c :: d :: B) := by
  obtain ⟨α, s1, s2⟩ := ClassEmbedsInProduct.grp (φ := φ) (A := A) (B := B) (M := [d, c]) (by simpa using e) (by simp)
  have gα := s2.sq.gp G gφ α (by simp)
  suffices k : ClassEmbedsInProduct α [c, d] by simpa using s2.ins k
  obtain ⟨M, m1, m2⟩ := cs (s2.dim.2 α (by simp))
  have p := Multiset.coe_eq_coe.1 ((m2.sq.supp_eq_of_subquotient_supercuspidal m1).symm.trans (s1.supp_eq_of_subquotient_supercuspidal (by simp [hc, hd])))
  rcases List.perm_pair.1 p with rfl | rfl
  swap; · exact m2
  by_cases k : twistClass d 1 = c
  swap; · exact ClassTwistDual.comm G C K hd hc k h m2
  obtain ⟨γ, a1, a2, a3, -⟩ := ClassTwistDual.seg_ex G hc 1
  have : ClassTwistDual.dsc c 1 = [c, d] := by
    subst k; simp [ClassTwistDual.dsc, List.range_succ, ClassTwistDual.twistClass_zero, ClassTwistDual.twistClass_twistClass]
  rw [this] at a1 a2
  rwa [sub_quo G a2 m2 gα a3]
theorem move {u w : List (Cl x)} (hc : Cu c) (h : ∀ d ∈ u, Cu d ∧ twistClass c 1 ≠ d) :
    ∀ A, ClassEmbedsInProduct φ (A ++ (u ++ c :: w)) → ClassEmbedsInProduct φ (A ++ c :: (u ++ w)) := by
  induction u with
  | nil => exact fun _ => id
  | cons d u ih =>
    intro A e
    exact swap C K G gφ hc (h d (by simp)).1 (h d (by simp)).2 (by
      simpa using ih (fun d hd => h d (by simp [hd])) (A ++ [d]) (by simpa using e))
theorem sort {l' : List (Cl x)} (h : l'.Pairwise fun a b => ClassTwistDual.ex b ≤ ClassTwistDual.ex a) : ∀ A (l : List (Cl x)), (∀ c ∈ l, Cu c) →
    l.Perm l' → ClassEmbedsInProduct φ (A ++ l) → ClassEmbedsInProduct φ (A ++ l') := by
  induction l' with
  | nil => intro A l _ p; rw [p.eq_nil]; exact id
  | cons c t ih =>
    intro A l c0 p e
    obtain ⟨u, w, rfl⟩ := List.append_of_mem (p.mem_iff.2 List.mem_cons_self)
    have := move C K G gφ (c0 c (by simp)) (fun d hd => ⟨c0 d (by simp [hd]), fun k => by
      have := ClassTwistDual.ex_tw (c0 c (by simp)) 1
      rw [k] at this
      rcases List.mem_cons.1 (p.mem_iff.1 (List.mem_append_left _ hd)) with rfl | k
      · linarith
      · linarith [(List.pairwise_cons.1 h).1 d k]⟩) A e
    simpa using ih (List.pairwise_cons.1 h).2 (A ++ [c]) (u ++ w) (fun d hd => c0 d (by grind))
      (List.perm_middle.symm.trans p).cons_inv (by simpa using this)
omit G gφ in
theorem gu : GenericDeterminedBySupport := fun x ψ φ φ' G g g' e => by
  classical
  have cs' : ∀ {φ : Cl x}, IsGenericClass ψ φ → ∃ M, (∀ c ∈ M, Cu c) ∧ ClassEmbedsInProduct φ M := fun h => let ⟨M, a, b⟩ := (ClassTwistDual.isIrreducibleClass_of_generic h).cs; ⟨M, b, a⟩
  obtain ⟨M, a, b⟩ := cs' g
  obtain ⟨M', a', b'⟩ := cs' g'
  have p := Multiset.coe_eq_coe.1 ((b'.sq.supp_eq_of_subquotient_supercuspidal a').symm.trans (e.symm.trans (b.sq.supp_eq_of_subquotient_supercuspidal a)))
  let le := fun a b : Cl x => decide (ClassTwistDual.ex b ≤ ClassTwistDual.ex a)
  have s : (M.mergeSort le).Pairwise fun a b => ClassTwistDual.ex b ≤ ClassTwistDual.ex a := by
    simpa [le] using List.pairwise_mergeSort (le := le) (fun a b c h1 h2 => by
      simp only [le, decide_eq_true_eq] at *; exact h2.trans h1) (fun a b => by simpa [le] using le_total _ _) M
  exact isGenericClass_embedding_unique G (sort C K G g s [] M a (List.mergeSort_perm _ _).symm b)
    (sort C K G g' s [] M' a' (p.trans (List.mergeSort_perm _ _).symm) b') g g'
end LocalHarmonicAnalysis.LinkedSegments
end
end
section
namespace LocalHarmonicAnalysis.LinkedSegments
open AutomorphicRepresentationsGL
theorem gu' : GenericDeterminedBySupport := gu DescendingProductExponents.cuspIrr fun _ _ _ _ _ => DescendingProductExponents.gelfand_kazhdan_generic_dual
theorem genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible (Z : UnlinkedSegmentsIrreducible) : GenericEqUnlinkedSegmentProduct := genericEqUnlinkedSegmentProduct_of_support gu' Z
theorem quasiSquareIntegrableIffSegment_of_unlinkedIrreducible (Z : UnlinkedSegmentsIrreducible) : QuasiSquareIntegrableIffSegment := quasiSquareIntegrableIffSegment_of_generic (genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible Z)
theorem exists_embedding_segment_product_monotone (Z : QuasiSquareIntegrableIffSegment) {x : WeilDeligneTheory.Pt} {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) :
    ∃ (β : SymplecticTransfer.Blocks n) (π : _) (Δ : _) (e : Fin β.r → ℝ), IsSegmentQuotientFamily β π Δ ∧ Monotone e ∧ (∀ i, InD (π i) (e i)) ∧
      Lc.Emb (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ := by
  obtain ⟨β, d, e, m, h, E⟩ := exists_embedding_essentiallySquareIntegrable_product n0 g
  choose Δ hΔ using fun i => (Z x _ (d i) (Lc.ne_B β i) (h i).1).1 ⟨_, (h i).2⟩
  exact ⟨β, d, Δ, e, hΔ, m, fun i => (h i).2, E⟩
end LocalHarmonicAnalysis.LinkedSegments
end
