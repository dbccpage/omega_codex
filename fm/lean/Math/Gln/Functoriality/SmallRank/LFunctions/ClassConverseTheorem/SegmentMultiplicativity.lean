import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.CommonSubquotient
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.Statement
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)
variable {x : Pt} {ψ : AddChar x.K Circle}

def cv2 (p : Cl x × ℕ) : Sg x := (twistClass p.1 (p.2 / 2), p.2)

theorem segmentClass_isSegment (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {p : Sg x} (hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1) : LocalHarmonicAnalysis.GeometricLemma.IsSegmentClassOf (Q ψ p) (twistClass p.1 (-(p.2 / 2 : ℝ))) p.2 := by
  obtain ⟨m, σ0, s0, e0⟩ := hp
  set t0 : ℝ := -(p.2 / 2 : ℝ)
  have s : SC (σ0.tw t0) := AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw s0 _
  obtain ⟨Δ, hΔ⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.seg_ex (k := p.2) s rfl
  obtain ⟨a, -, g, -⟩ := LocalHarmonicAnalysis.ClassTwistDual.seg_cl H.G hΔ
  have top : twistClass (cl (σ0.tw t0)) (p.2 / 2) = p.1 := by
    rw [← LocalHarmonicAnalysis.ClassTwistDual.twistClass_cl, LocalHarmonicAnalysis.ClassTwistDual.twistClass_twistClass, show t0 + p.2 / 2 = 0 by simp [t0], LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero, e0]
  rw [top] at a
  have hp : LocalHarmonicAnalysis.ClassTwistDual.Cu p.1 := ⟨m, σ0, s0, e0⟩
  have e : cl Δ = Q ψ p := LocalHarmonicAnalysis.ClassTwistDual.Q_eq H hp g (LocalHarmonicAnalysis.ClassTwistDual.sup_eq a.sq (LocalHarmonicAnalysis.ClassTwistDual.cus_dsc hp))
  refine ⟨_, _, Δ, _, hΔ, e, ?_⟩
  rw [← LocalHarmonicAnalysis.ClassTwistDual.twistClass_cl, e0]

theorem segmentClass_convert (H : LocalHarmonicAnalysis.ClassTwistDual.RankOneResults x ψ) {p : Cl x × ℕ} (h : LocalHarmonicAnalysis.LinkedSegments.Cu p.1) : Q ψ (cv2 p) = qs p := by
  have hp : LocalHarmonicAnalysis.ClassTwistDual.Cu (cv2 p).1 := LocalHarmonicAnalysis.ClassTwistDual.Cu.tw _ h
  have := segmentClass_isSegment H hp
  simp only [cv2, LocalHarmonicAnalysis.ClassTwistDual.twistClass_twistClass, add_neg_cancel, LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero] at this
  exact (AutomorphicTensorProduct.segmentClass_eq_of_isSegment this).symm

theorem centre_convert {p : Cl x × ℕ} (h : LocalHarmonicAnalysis.LinkedSegments.Cu p.1) : cen (cv2 p) = LocalHarmonicAnalysis.ClassTwistDual.ex p.1 := by
  simp only [cen, cv2]; rw [LocalHarmonicAnalysis.ClassTwistDual.ex_tw h]; ring

theorem cuspidal_cv2_fst {p : Cl x × ℕ} (h : LocalHarmonicAnalysis.LinkedSegments.Cu p.1) : LocalHarmonicAnalysis.ClassTwistDual.Cu (cv2 p).1 := LocalHarmonicAnalysis.ClassTwistDual.Cu.tw _ h

theorem localLPolyMultiset_singleton (T : Multiset (Cl x)) (c : Cl x) : LpM ψ {c} T = (T.map fun b => InverseLocalLPolynomial ψ c b).prod := by
  simp [AutomorphicTensorProduct.LpM]

theorem Lp_eq_prod_of_unlinkedSegmentProduct (G : GoodPsi x ψ) {a b : Cl x} (h : 0 < dm a) (hb : 0 < dm b) (wb : IsGenericClass ψ b)
    {M : Multiset (Cl x × ℕ)} (hs : IsUnlinkedSegmentProduct a M) : InverseLocalLPolynomial ψ a b = (M.map fun p => InverseLocalLPolynomial ψ (qs p) b).prod := by
  obtain ⟨M', hs'⟩ := AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G hb wb
  rw [AutomorphicTensorProduct.lPolynomial_eq_prod_segments G h hb hs hs', AutomorphicTensorProduct.LpM, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  have c := hs.cu p hp
  rw [AutomorphicTensorProduct.lPolynomial_eq_prod_segments G (AutomorphicTensorProduct.dm_qs_pos c) hb (AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton c) hs', Function.comp_apply, AutomorphicTensorProduct.LpM]
  simp
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem rank_eq_sum_of_unlinkedSegmentProduct {a : Cl x} {M : Multiset (Cl x × ℕ)} (hs : IsUnlinkedSegmentProduct a M) : dm a = (M.map fun p => dm (qs p)).sum := by
  have e := (AutomorphicTensorProduct.IsUnlinkedSegmentProduct.el (l := M.toList) (by rw [Multiset.coe_toList]; exact hs)).1
  rw [e.dim.1, List.map_map]
  conv_rhs => rw [← Multiset.coe_toList M]
  rfl

theorem loc_data (G : GoodPsi x ψ) {n : ℕ} (D : Multiset (Cl x)) (hD : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a)
    (hn : (D.map dm).sum = n) :
    ∃ (Ms : Cl x → Multiset (Cl x × ℕ)) (f : SymplecticTransfer.Fam n x.v) (c : Fin f.β.r → Sg x),
      (∀ a ∈ D, IsUnlinkedSegmentProduct a (Ms a)) ∧ ((List.ofFn c : Multiset (Sg x)) = (D.bind Ms).map cv2) ∧
      (List.ofFn c).Pairwise (fun p q => cen q ≤ cen p) ∧ (∀ i, LocalHarmonicAnalysis.ClassTwistDual.Cu (c i).1) ∧
      Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) ((List.ofFn c).map (Q ψ)) := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  choose! Ms hM using fun a (ha : a ∈ D) => AutomorphicTensorProduct.exists_isUnlinkedSegmentProduct G (hD a ha).1 (hD a ha).2
  let le : Sg x → Sg x → Bool := fun p q => decide (cen q ≤ cen p)
  set ps := (((D.bind Ms).map cv2).toList).mergeSort le
  have pe : (ps : Multiset (Sg x)) = (D.bind Ms).map cv2 := by
    rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Multiset.coe_toList]
  have sorted : ps.Pairwise (fun p q => cen q ≤ cen p) := by
    have := List.pairwise_mergeSort (le := le) (fun a b c h h' => by
        simp only [le, decide_eq_true_eq] at *; linarith) (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) ((D.bind Ms).map cv2).toList
    exact this.imp fun h => by simpa [le] using h
  have mem : ∀ p ∈ ps, ∃ q, (∃ a ∈ D, q ∈ Ms a) ∧ cv2 q = p := fun p hp => by
    have : p ∈ (D.bind Ms).map cv2 := pe ▸ Multiset.mem_coe.2 hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 this
    exact ⟨q, Multiset.mem_bind.1 hq, rfl⟩
  have cu : ∀ p ∈ ps, LocalHarmonicAnalysis.ClassTwistDual.Cu p.1 := fun p hp => by
    obtain ⟨q, ⟨a, ha, hq⟩, rfl⟩ := mem p hp
    exact cuspidal_cv2_fst ((hM a ha).cu q hq)
  have dims : ((ps.map (Q ψ)).map dm).sum = n := by
    have e1 : ((ps.map (Q ψ)).map dm).sum = (((D.bind Ms).map cv2).map fun p => dm (Q ψ p)).sum := by
      rw [← pe, Multiset.map_coe, Multiset.sum_coe, List.map_map]; rfl
    rw [e1, Multiset.map_map, ← hn, Multiset.map_bind, Multiset.sum_bind]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    rw [rank_eq_sum_of_unlinkedSegmentProduct (hM a ha)]
    refine congrArg _ (Multiset.map_congr rfl fun q hq => ?_)
    simp only [Function.comp_apply, segmentClass_convert H ((hM a ha).cu q hq)]
  obtain ⟨f, c, hc, dat⟩ := loc_fam H ps cu dims
  refine ⟨Ms, f, c, hM, by rw [hc, pe], hc ▸ sorted, fun i => cu _ (hc ▸ List.mem_ofFn.2 ⟨i, rfl⟩), hc ▸ dat⟩
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem evalAtQ_map_prod {I : Type*} (u : Multiset I) (F : I → Polynomial ℂ) (s : ℂ) :
    evq x.v (u.map F).prod s = (u.map fun i => evq x.v (F i) s).prod := by
  simp only [evq, Polynomial.eval_multiset_prod, Multiset.map_map]; rfl

structure DatumSegmentClasses (ψ : AddChar x.K Circle) {n : ℕ} (f : SymplecticTransfer.Fam n x.v) (c : Fin f.β.r → Sg x) (i : Fin f.β.r) : Prop where
  cu : LocalHarmonicAnalysis.ClassTwistDual.Cu (c i).1
  eq : Q ψ (c i) = tw (nu x (cen (c i))) (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))))
  pos : 0 < dm (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))))
  gp : IsGenericClass ψ (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))))
  good : (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))).Good

theorem datumSegmentClasses_of_datum (G : GoodPsi x ψ) {n : ℕ} {f : SymplecticTransfer.Fam n x.v} {c : Fin f.β.r → Sg x} (cu : ∀ i, LocalHarmonicAnalysis.ClassTwistDual.Cu (c i).1)
    (dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) ((List.ofFn c).map (Q ψ))) (i) :
    DatumSegmentClasses ψ f c i := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have hq : cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) = Q ψ (c i) := by
    have := congrArg (fun l => l[i.val]?) dat.2
    simpa [List.getElem?_ofFn] using this
  have e : Q ψ (c i) = tw (nu x (cen (c i))) (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) := by
    rw [AutomorphicRepresentationsGL.reindexToFin, LocalHarmonicAnalysis.ClassTwistDual.cl_rx', BaseChangeAndInduction.tw_nu, hq]
  have g : (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))).Good := LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _).symm (AutomorphicComparison.sq_good _)
  have gq : IsGenericClass ψ (Q ψ (c i)) := (LocalHarmonicAnalysis.ClassTwistDual.segmentClass_spec H (cu i)).2.1
  have gp : IsGenericClass ψ (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) := by
    have := gq.tw (χ := nu x (-(cen (c i) : ℂ))) (BaseChangeAndInduction.nu_cont _)
    rwa [e, BaseChangeAndInduction.tw_tw, ← BaseChangeAndInduction.nu_add, neg_add_cancel, BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one] at this
  exact ⟨cu i, e, by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; exact Fintype.card_pos_iff.2 ⟨⟨0, by
    have := AutomorphicRepresentationsGL.Lc.ne_B f.β i; exact Fintype.card_pos⟩⟩, gp, g⟩

theorem generic_twist₂ {a : Cl x} (h : 0 < dm a ∧ IsGenericClass ψ a) {χ : Chr x} (k : Continuous χ) : 0 < dm (tw χ a) ∧ IsGenericClass ψ (tw χ a) :=
  ⟨by rw [BaseChangeAndInduction.rank_class_twist k]; exact h.1, h.2.tw k⟩

theorem posGeneric_contragredient (G : GoodPsi x ψ) {a : Cl x} (h : 0 < dm a ∧ IsGenericClass ψ a) : 0 < dm (mirrorClass a) ∧ IsGenericClass ψ (mirrorClass a) :=
  ⟨by rw [BaseChangeAndInduction.rank_classDual]; exact h.1, h.2.dualClass_generic G⟩

theorem rank_qs_pos_and_generic (G : GoodPsi x ψ) {p : Cl x × ℕ} (h : LocalHarmonicAnalysis.LinkedSegments.Cu p.1) : 0 < dm (qs p) ∧ IsGenericClass ψ (qs p) :=
  ⟨AutomorphicTensorProduct.dm_qs_pos h, AutomorphicTensorProduct.gp_qs_of_goodPsi G h⟩

theorem lp_seg (G : GoodPsi x ψ) {N : ℕ} {τ : Rp (GLv (Fin N) x.v)} (hN : 0 < N) (gτ : τ.Good) (wτ : Generic τ ψ)
    {n : ℕ} {f : SymplecticTransfer.Fam n x.v} {c : Fin f.β.r → Sg x} {i : Fin f.β.r} (S : DatumSegmentClasses ψ f c i) {P Pd : Polynomial ℂ}
    {ε : ℂ → ℂ} (hL : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ P Pd ε) (s : ℂ) :
    evq x.v (InverseLocalLPolynomial ψ (cl τ) (Q ψ (c i))) s = evq x.v P (s + cen (c i)) ∧
    evq x.v (InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass (Q ψ (c i)))) s = evq x.v Pd (s - cen (c i)) := by
  have ob : 0 < dm (cl τ) ∧ IsGenericClass ψ (cl τ) := ⟨by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gτ]; simpa using hN, (BaseChangeAndInduction.generic_class_iff_generic gτ).2 wτ⟩
  have od : 0 < dm (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) ∧ IsGenericClass ψ (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) := ⟨S.pos, S.gp⟩
  obtain ⟨l1, l2⟩ := AutomorphicTensorProduct.lp_le G hN (Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B _ i)) gτ S.good wτ ((BaseChangeAndInduction.generic_class_iff_generic S.good).1 S.gp) hL
  have k := BaseChangeAndInduction.nu_cont (x := x) (cen (c i) : ℂ)
  have k' := BaseChangeAndInduction.nu_cont (x := x) (-(cen (c i) : ℂ))
  constructor
  · rw [S.eq, AutomorphicTensorProduct.lp_comm G ob.1 (generic_twist₂ od k).1 ob.2 (generic_twist₂ od k).2, AutomorphicTensorProduct.evq_Lp_tw_nu_eq_shift G od.1 ob.1 od.2 ob.2,
      AutomorphicTensorProduct.lp_comm G od.1 ob.1 od.2 ob.2, l1]
  · have ot := posGeneric_contragredient G ob
    have od' := posGeneric_contragredient G od
    rw [S.eq, BaseChangeAndInduction.classDual_twist, ← BaseChangeAndInduction.nu_neg, AutomorphicTensorProduct.lp_comm G ot.1 (generic_twist₂ od' k').1 ot.2 (generic_twist₂ od' k').2,
      AutomorphicTensorProduct.evq_Lp_tw_nu_eq_shift G od'.1 ot.1 od'.2 ot.2, AutomorphicTensorProduct.lp_comm G od'.1 ot.1 od'.2 ot.2, l2, sub_eq_add_neg]

theorem mult_L (G : GoodPsi x ψ) {N : ℕ} {τ : Rp (GLv (Fin N) x.v)} (hN : 0 < N) (gτ : τ.Good) (wτ : Generic τ ψ)
    {D : Multiset (Cl x)} (hD : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a) {Ms : Cl x → Multiset (Cl x × ℕ)}
    (hM : ∀ a ∈ D, IsUnlinkedSegmentProduct a (Ms a)) {n : ℕ} {f : SymplecticTransfer.Fam n x.v} {c : Fin f.β.r → Sg x}
    (hc : (List.ofFn c : Multiset (Sg x)) = (D.bind Ms).map cv2) (S : ∀ i, DatumSegmentClasses ψ f c i)
    {P Pd : Fin f.β.r → Polynomial ℂ} {ε : Fin f.β.r → ℂ → ℂ}
    (hL : ∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ (P i) (Pd i) (ε i))
    {P' Pd' : Cl x → Polynomial ℂ} {ε' : Cl x → ℂ → ℂ}
    (hL' : ∀ a ∈ D, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ a.out.2 ψ (P' a) (Pd' a) (ε' a)) (s : ℂ) :
    (D.map fun a => evq x.v (P' a) s).prod = ∏ i, evq x.v (P i) (s + cen (c i)) ∧
    (D.map fun a => evq x.v (Pd' a) s).prod = ∏ i, evq x.v (Pd i) (s - cen (c i)) := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have ob : 0 < dm (cl τ) ∧ IsGenericClass ψ (cl τ) := ⟨by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gτ]; simpa using hN, (BaseChangeAndInduction.generic_class_iff_generic gτ).2 wτ⟩
  have hle : ∀ a ∈ D, InverseLocalLPolynomial ψ (cl τ) a = P' a ∧ InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass a) = Pd' a := fun a ha => by
    obtain ⟨g, e⟩ := BaseChangeAndInduction.out_good (hD a ha).1
    have := AutomorphicTensorProduct.lp_le G hN (e ▸ (hD a ha).1) gτ g wτ ((BaseChangeAndInduction.generic_class_iff_generic g).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact (hD a ha).2)) (hL' a ha)
    rwa [LocalHarmonicAnalysis.LinkedSegments.cl_out] at this
  have rhs : ∀ F : Cl x → ℂ, (((D.bind Ms).map cv2).map fun q => F (Q ψ q)).prod = ∏ i, F (Q ψ (c i)) := fun F => by
    rw [← hc, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  have lhs : ∀ F : Cl x → ℂ, (((D.bind Ms).map cv2).map fun q => F (Q ψ q)).prod =
      (D.map fun a => ((Ms a).map fun p => F (qs p)).prod).prod := fun F => by
    rw [Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => congrArg _ (Multiset.map_congr rfl fun p hp => ?_))
    simp only [Function.comp_apply, segmentClass_convert H ((hM a ha).cu p hp)]
  constructor
  · have h1 := rhs (fun c => evq x.v (InverseLocalLPolynomial ψ (cl τ) c) s)
    have h2 := lhs (fun c => evq x.v (InverseLocalLPolynomial ψ (cl τ) c) s)
    try simp only at h1 h2
    rw [← Finset.prod_congr rfl fun i _ => (lp_seg G hN gτ wτ (S i) (hL i) s).1, ← h1, h2]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    rw [← (hle a ha).1, AutomorphicTensorProduct.lp_comm G ob.1 (hD a ha).1 ob.2 (hD a ha).2, Lp_eq_prod_of_unlinkedSegmentProduct G (hD a ha).1 ob.1 ob.2 (hM a ha),
      evalAtQ_map_prod]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    have oq := rank_qs_pos_and_generic G ((hM a ha).cu p hp)
    rw [AutomorphicTensorProduct.lp_comm G oq.1 ob.1 oq.2 ob.2]
  · have h1 := rhs (fun c => evq x.v (InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass c)) s)
    have h2 := lhs (fun c => evq x.v (InverseLocalLPolynomial ψ (mirrorClass (cl τ)) (mirrorClass c)) s)
    try simp only at h1 h2
    rw [← Finset.prod_congr rfl fun i _ => (lp_seg G hN gτ wτ (S i) (hL i) s).2, ← h1, h2]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    have ot := posGeneric_contragredient G ob
    have oa := posGeneric_contragredient G (hD a ha)
    rw [← (hle a ha).2, AutomorphicTensorProduct.lp_comm G ot.1 oa.1 ot.2 oa.2,
      Lp_eq_prod_of_unlinkedSegmentProduct G oa.1 ot.1 ot.2 ((hM a ha).isUnlinkedSegmentProduct_dual_class (hD a ha).1), evalAtQ_map_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    have cp := (hM a ha).cu p hp
    have oq := posGeneric_contragredient G (rank_qs_pos_and_generic G cp)
    simp only [Function.comp_apply]
    rw [AutomorphicTensorProduct.qs_thc_eq_thc_qs cp, AutomorphicTensorProduct.lp_comm G oq.1 ot.1 oq.2 ot.2]
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem gamma_eqM_prod_of_unlinkedSegmentProduct (G : GoodPsi x ψ) {a b : Cl x} (ha : 0 < dm a ∧ IsGenericClass ψ a) (hb : 0 < dm b ∧ IsGenericClass ψ b)
    {M : Multiset (Cl x × ℕ)} (hs : IsUnlinkedSegmentProduct a M) :
    MeromorphicEq (gam b a ψ) fun s => (M.map fun p => gam b (qs p) ψ s).prod := by
  have e := (AutomorphicTensorProduct.IsUnlinkedSegmentProduct.el (l := M.toList) (by rw [Multiset.coe_toList]; exact hs)).1
  rw [BaseChangeAndInduction.gam_comm G hb.1 ha.1 hb.2 ha.2]
  refine (BaseChangeAndInduction.gam_sq G e.sq ha.1 hb.1 ha.2 hb.2).trans (MeromorphicEq.of_eq fun s => ?_)
  simp only [multisetGammaFactor, Multiset.map_singleton, Multiset.prod_singleton]
  rw [Multiset.map_coe, Multiset.prod_coe]
  conv_rhs => rw [← Multiset.coe_toList M, Multiset.map_coe, Multiset.prod_coe]
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun p hp => ?_)
  have c := hs.cu p (Multiset.mem_toList.1 hp)
  simp only [Function.comp_apply]
  rw [BaseChangeAndInduction.gam_comm G (AutomorphicTensorProduct.dm_qs_pos c) hb.1 (AutomorphicTensorProduct.gp_qs_of_goodPsi G c) hb.2]

theorem seg_prod (G : GoodPsi x ψ) {D : Multiset (Cl x)} {Ms : Cl x → Multiset (Cl x × ℕ)}
    (hM : ∀ a ∈ D, IsUnlinkedSegmentProduct a (Ms a)) {n : ℕ} {f : SymplecticTransfer.Fam n x.v} {c : Fin f.β.r → Sg x}
    (hc : (List.ofFn c : Multiset (Sg x)) = (D.bind Ms).map cv2) (F : Cl x → ℂ) :
    (D.map fun a => ((Ms a).map fun p => F (qs p)).prod).prod = ∏ i, F (Q ψ (c i)) := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have rhs : (((D.bind Ms).map cv2).map fun q => F (Q ψ q)).prod = ∏ i, F (Q ψ (c i)) := by
    rw [← hc, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl
  rw [← rhs, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => congrArg _ (Multiset.map_congr rfl fun p hp => ?_))
  simp only [Function.comp_apply, segmentClass_convert H ((hM a ha).cu p hp)]

theorem mult_E (G : GoodPsi x ψ) {N : ℕ} {τ : Rp (GLv (Fin N) x.v)} (hN : 0 < N) (gτ : τ.Good) (wτ : Generic τ ψ)
    {D : Multiset (Cl x)} (hD : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a) {Ms : Cl x → Multiset (Cl x × ℕ)}
    (hM : ∀ a ∈ D, IsUnlinkedSegmentProduct a (Ms a)) {n : ℕ} {f : SymplecticTransfer.Fam n x.v} {c : Fin f.β.r → Sg x}
    (hc : (List.ofFn c : Multiset (Sg x)) = (D.bind Ms).map cv2) (S : ∀ i, DatumSegmentClasses ψ f c i)
    {P Pd : Fin f.β.r → Polynomial ℂ} {ε : Fin f.β.r → ℂ → ℂ}
    (hL : ∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i))) ψ (P i) (Pd i) (ε i))
    {P' Pd' : Cl x → Polynomial ℂ} {ε' : Cl x → ℂ → ℂ}
    (hL' : ∀ a ∈ D, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ a.out.2 ψ (P' a) (Pd' a) (ε' a)) (s : ℂ) :
    (D.map fun a => ε' a s).prod = ∏ i, ε i (s + cen (c i)) := by
  have ob : 0 < dm (cl τ) ∧ IsGenericClass ψ (cl τ) := ⟨by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gτ]; simpa using hN, (BaseChangeAndInduction.generic_class_iff_generic gτ).2 wτ⟩
  have iτ : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric ψ τ := BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class ob.1 ob.2
  have gdA : ∀ a ∈ D, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (cl τ) a (P' a) (Pd' a) (ε' a) := fun a ha =>
    ⟨N, _, τ, a.out.2, iτ, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact (hD a ha).1)
      (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact (hD a ha).2), rfl, LocalHarmonicAnalysis.LinkedSegments.cl_out a, hL' a ha⟩
  have gd0 : ∀ i, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (cl τ) (cl (reindexToFin (AutomorphicComparison.squareIntegrableRep (f.δ i)))) (P i) (Pd i) (ε i) := fun i =>
    ⟨N, _, τ, _, iτ, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (S i).pos (S i).gp, rfl, rfl, hL i⟩
  have gdS : ∀ i, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (cl τ) (Q ψ (c i)) (Ld.sh x.v (cen (c i)) (P i)) (Ld.sh x.v (-(cen (c i) : ℂ)) (Pd i))
      fun s => ε i (s + cen (c i)) := fun i => by
    have := (gd0 i).tw (χ := 1) (χ' := nu x (cen (c i))) (z := cen (c i)) (MonoidHom.ext fun u => by simp) continuous_const (BaseChangeAndInduction.nu_cont _)
    rwa [BaseChangeAndInduction.tw_one, ← (S i).eq] at this
  have eqA : MeromorphicEq (fun s => (D.map fun a => gam (cl τ) a ψ s).prod) (fun s => ∏ i, gam (cl τ) (Q ψ (c i)) ψ s) :=
    (MeromorphicEq.mprod D fun a ha => gamma_eqM_prod_of_unlinkedSegmentProduct G (hD a ha) ob (hM a ha)).trans
      (MeromorphicEq.of_eq fun s => seg_prod G hM hc fun b => gam (cl τ) b ψ s)
  set R : ℂ → ℂ := fun s => (∏ i, evq x.v (P i) (s + cen (c i))) / ∏ i, evq x.v (Pd i) ((1 - cen (c i)) - s)
  have eL : (fun s => (D.map fun a => gam (cl τ) a ψ s).prod) = fun s => (D.map fun a => ε' a s).prod * R s := by
    funext s
    have m1 := (mult_L G hN gτ wτ hD hM hc S hL hL' s).1
    have m2 := (mult_L G hN gτ wτ hD hM hc S hL hL' (1 - s)).2
    rw [Multiset.map_congr rfl fun a ha => congrFun ((gdA a ha).gam G) s, Multiset.prod_map_div,
      Multiset.prod_map_mul, m1, m2]
    simp only [R, mul_div_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i _ => by congr 1; ring
  have eR : (fun s => ∏ i, gam (cl τ) (Q ψ (c i)) ψ s) = fun s => (∏ i, ε i (s + cen (c i))) * R s := by
    funext s
    rw [Finset.prod_congr rfl fun i _ => congrFun ((gdS i).gam G) s, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    simp only [R, mul_div_assoc, Ld.evalQPowNeg_shift]
    congr 2
    exact Finset.prod_congr rfl fun i _ => by congr 1; ring
  have mR : IsMeromorphicNowhereLocallyZero R := IsMeromorphicNowhereLocallyZero.div (IsMeromorphicNowhereLocallyZero.prod _ fun i _ => (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow ((gd0 i).one).1).shift _)
    (IsMeromorphicNowhereLocallyZero.prod _ fun i _ => (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow ((gd0 i).one).2).refl _)
  rw [eL, eR] at eqA
  have := (eqA.cancel_right mR).eq_of_cont
    (continuous_multiset_prod _ fun a ha => (BaseChangeAndInduction.G.mono_diff ((gdA a ha).mono G)).continuous)
    (continuous_finsetProd _ fun i _ => (BaseChangeAndInduction.G.mono_diff ((gd0 i).mono G)).continuous.comp (continuous_add_const _))
  exact congrFun this s
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)

theorem _root_.BaseChangeAndInduction.segU (Gl : BaseChangeAndInduction.Glob) (E : BaseChangeAndInduction.LocalExponentBounds) : BaseChangeAndInduction.UnitaryCuspSegmentsUnlinked := by
  intro k _ n π v ψ hn hu G hg hw
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  obtain ⟨M, hs, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global Gl E k (AutomorphicTensorProduct.cf π hn) v hu
  have cen_lt : ∀ p ∈ M, LocalHarmonicAnalysis.LinkedSegments.Cu p.1 ∧ |cen (cv2 p)| < 1 / 2 := fun p hp => by
    obtain ⟨c, t, et, lt⟩ := sm p hp
    rw [centre_convert c, ex_of_cc (LocalHarmonicAnalysis.LinkedSegments.Cu.pos c) et]
    exact ⟨c, lt⟩
  refine ⟨M.toList.map cv2, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_map, Multiset.mem_toList]; rintro _ ⟨p, hp, rfl⟩; exact cuspidal_cv2_fst (cen_lt p hp).1
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    simp only [List.mem_map, Multiset.mem_toList] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    refine unlinked_of_abs_centre_sub_lt_one (cuspidal_cv2_fst (cen_lt p hp).1) (cuspidal_cv2_fst (cen_lt q hq).1) ?_
    have h1 := (cen_lt p hp).2
    have h2 := (cen_lt q hq).2
    rw [abs_lt] at *; constructor <;> linarith
  · have e := (AutomorphicTensorProduct.IsUnlinkedSegmentProduct.el (l := M.toList) (by rw [Multiset.coe_toList]; exact hs)).1
    rw [List.map_map]
    have : M.toList.map (Q ψ ∘ cv2) = M.toList.map qs :=
      List.map_congr_left fun p hp => segmentClass_convert H (hs.cu p (Multiset.mem_toList.1 hp))
    rw [this]; exact e
  · simp only [List.mem_map, Multiset.mem_toList]; rintro _ ⟨p, hp, rfl⟩; exact (cen_lt p hp).2
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem fam_unr (G : GoodPsi x ψ) {D : Multiset (Cl x)} (hD : ∀ a ∈ D, ∃ z : ℂ, a = ch (nu x z))
    {Ms : Cl x → Multiset (Cl x × ℕ)} (hM : ∀ a ∈ D, IsUnlinkedSegmentProduct a (Ms a)) {n : ℕ} {f : SymplecticTransfer.Fam n x.v}
    {c : Fin f.β.r → Sg x} (hc : (List.ofFn c : Multiset (Sg x)) = (D.bind Ms).map cv2)
    (dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) ((List.ofFn c).map (Q ψ))) : f.Unr := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have key : ∀ i, ∃ z : ℂ, cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) = ch (nu x z) := fun i => by
    have m : c i ∈ (D.bind Ms).map cv2 := hc ▸ Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 m
    obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨z, rfl⟩ := hD a ha
    have cu : LocalHarmonicAnalysis.LinkedSegments.Cu (ch (nu x z)) := BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z) |>.imp fun _ h => h
    have s1 : IsUnlinkedSegmentProduct (ch (nu x z)) {(ch (nu x z), 0)} := by
      have := AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton (p := (ch (nu x z), 0)) cu
      rwa [AutomorphicTensorProduct.segmentClass_zero cu] at this
    have : Ms (ch (nu x z)) = {(ch (nu x z), 0)} := ((hM _ ha).uniq s1).symm
    rw [this, Multiset.mem_singleton] at hp
    subst hp
    have hq : cl ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) = Q ψ (c i) := by
      have := congrArg (fun l => l[i.val]?) dat.2
      simpa [List.getElem?_ofFn] using this
    refine ⟨z, hq.trans ?_⟩
    rw [← e]
    simp only [cv2, Nat.cast_zero, zero_div, LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero]
    exact LocalHarmonicAnalysis.ClassTwistDual.Q_zero H cu
  refine ⟨fun a b e => ?_, fun i k hk => ?_⟩
  · obtain ⟨z, hz⟩ := key (f.β.blk a)
    have g : ((AutomorphicComparison.squareIntegrableRep (f.δ (f.β.blk a))).tw (cen (c (f.β.blk a)) : ℝ)).Good := AutomorphicRepresentationsGL.Lc.good_tw (AutomorphicComparison.sq_good _) _
    have d1 : Fintype.card (f.β.B (f.β.blk a)) = 1 := by
      have := congrArg dm hz
      rwa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont z)] at this
    have : (⟨a, rfl⟩ : f.β.B (f.β.blk a)) = ⟨b, e.symm⟩ := Fintype.card_le_one_iff.1 d1.le _ _
    exact congrArg Subtype.val this
  · obtain ⟨z, hz⟩ := key i
    rw [BaseChangeAndInduction.ch] at hz
    obtain ⟨e, T, hT⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 hz
    let g : GL (Fin 1) x.K := Units.map (Matrix.reindexAlgEquiv x.K x.K e.symm).toMulEquiv.toMonoidHom k
    have hg : Units.map (Matrix.reindexAlgEquiv x.K x.K e).toMulEquiv.toMonoidHom g = k := by
      ext a b; simp [g, Matrix.coe_reindexAlgEquiv]
    have dk : ‖(k.val.det : x.K)‖ = 1 := SymplecticTransfer.norm_det_integralGLSubgroup hk
    have dg : g.val.det = k.val.det := by
      show (Matrix.reindexAlgEquiv x.K x.K e.symm k.val).det = k.val.det
      rw [Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self]
    refine LinearMap.ext fun y => T.injective ?_
    have := hT g y
    have l : (reidx e ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ))).π g y = (f.δ i).π k y := by
      show ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)).π (Units.map (Matrix.reindexAlgEquiv x.K x.K e).toMulEquiv.toMonoidHom g) y = _
      rw [hg]
      change (((‖(k.val.det)‖ : ℂ) ^ ((cen (c i) : ℝ) : ℂ)) • (f.δ i).π k) y = (f.δ i).π k y
      rw [dk]; simp
    have r : (LocalCoefficients.chr x (nu x z)).π g (T y) = T y := by
      have u : nu x z (GeneralLinearGroup.det g) = 1 := WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one z (DefiniteUnitaryGroup.v_of_norm (by
        show ‖(g.val.det : x.K)‖ = 1; rw [dg]; exact dk))
      change (((nu x z (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • (1 : Module.End ℂ ℂ)) (T y) = T y
      rw [u]; simp; rfl
    rw [l, r] at this
    simpa using this
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM)
variable {x : Pt} {ψ : AddChar x.K Circle}

structure Pkg (ψ : AddChar x.K Circle) (D : Multiset (Cl x)) (n : ℕ) where
  Ms : Cl x → Multiset (Cl x × ℕ)
  f : SymplecticTransfer.Fam n x.v
  c : Fin f.β.r → Sg x
  isUnlinkedSegmentProduct₂ : ∀ a ∈ D, IsUnlinkedSegmentProduct a (Ms a)
  hc : (List.ofFn c : Multiset (Sg x)) = (D.bind Ms).map cv2
  sorted : (List.ofFn c).Pairwise (fun p q => cen q ≤ cen p)
  cu : ∀ i, LocalHarmonicAnalysis.ClassTwistDual.Cu (c i).1
  dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (cen (c i) : ℝ)) ((List.ofFn c).map (Q ψ))

theorem pkg_ne (G : GoodPsi x ψ) {D : Multiset (Cl x)} (hD : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a) {n : ℕ}
    (hn : (D.map dm).sum = n) : Nonempty (Pkg ψ D n) :=
  let ⟨Ms, f, c, a, b, d, e, g⟩ := loc_data G D hD hn; ⟨⟨Ms, f, c, a, b, d, e, g⟩⟩

variable {D : Multiset (Cl x)} {n : ℕ}

theorem Pkg.anti (p : Pkg ψ D n) : Antitone fun i => ((cen (p.c i) : ℝ) : ℂ).re := by
  intro i j h
  rcases h.lt_or_eq with h | rfl
  · simpa using List.pairwise_ofFn.1 p.sorted h
  · exact le_rfl

theorem Pkg.mem (p : Pkg ψ D n) (i) : ∃ a ∈ D, ∃ q ∈ p.Ms a, p.c i = cv2 q := by
  have m : p.c i ∈ (D.bind p.Ms).map cv2 := p.hc ▸ Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
  obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 m
  obtain ⟨a, ha, hq⟩ := Multiset.mem_bind.1 hq
  exact ⟨a, ha, q, hq, e.symm⟩

theorem Pkg.bd (p : Pkg ψ D n) {b : ℝ}
    (hb : ∀ a ∈ D, ∀ c ∈ supp a, ∃ t : ℝ, |t| ≤ b ∧ ∀ u : x.Kˣ, ‖(BaseChangeAndInduction.cc c u : ℂ)‖ = ‖(u : x.K)‖ ^ (dm c * t)) (i) :
    |cen (p.c i)| ≤ b := by
  obtain ⟨a, ha, q, hq, e⟩ := p.mem i
  have cq := (p.isUnlinkedSegmentProduct₂ a ha).cu q hq
  rw [e, centre_convert cq]
  have pt : ∀ j : ℕ, j ≤ q.2 → LocalHarmonicAnalysis.ClassTwistDual.ex q.1 + (j - q.2 / 2) ∈ Set.Icc (-b) b := fun j hj => by
    have m : LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass q.1 (j - q.2 / 2) ∈ supp a := by
      rw [(p.isUnlinkedSegmentProduct₂ a ha).supp]; exact Multiset.mem_bind.2 ⟨q, hq, AutomorphicTensorProduct.mem_str.2 ⟨j, hj, rfl⟩⟩
    obtain ⟨t, ht, hc⟩ := hb a ha _ m
    have c2 : LocalHarmonicAnalysis.ClassTwistDual.Cu (LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass q.1 (j - q.2 / 2)) := LocalHarmonicAnalysis.ClassTwistDual.Cu.tw _ cq
    have := ex_of_cc (LocalHarmonicAnalysis.LinkedSegments.Cu.pos c2) hc
    rw [← realTwist_eq, LocalHarmonicAnalysis.ClassTwistDual.ex_tw cq] at this
    rw [this]; exact abs_le.1 ht
  have h0 := pt 0 (Nat.zero_le _)
  have h1 := pt q.2 le_rfl
  simp only [Nat.cast_zero, Set.mem_Icc] at h0 h1
  rw [abs_le]; constructor <;> linarith

theorem Pkg.unr (p : Pkg ψ D n) (G : GoodPsi x ψ) (hD : ∀ a ∈ D, ∃ z : ℂ, a = ch (nu x z)) : p.f.Unr :=
  fam_unr G hD p.isUnlinkedSegmentProduct₂ p.hc p.dat

theorem Pkg.mult (p : Pkg ψ D n) (G : GoodPsi x ψ) {N : ℕ} {τ : Rp (GLv (Fin N) x.v)} (hN : 0 < N) (gτ : τ.Good)
    (wτ : Generic τ ψ) (hD : ∀ a ∈ D, 0 < dm a ∧ IsGenericClass ψ a)
    {P Pd : Fin p.f.β.r → Polynomial ℂ} {ε : Fin p.f.β.r → ℂ → ℂ}
    (hL : ∀ i, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ (reindexToFin (AutomorphicComparison.squareIntegrableRep (p.f.δ i))) ψ (P i) (Pd i) (ε i))
    {P' Pd' : Cl x → Polynomial ℂ} {ε' : Cl x → ℂ → ℂ}
    (hL' : ∀ a ∈ D, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors τ a.out.2 ψ (P' a) (Pd' a) (ε' a)) (s : ℂ) :
    (D.map fun a => evq x.v (P' a) s).prod = ∏ i, evq x.v (P i) (s + cen (p.c i)) ∧
    (D.map fun a => evq x.v (Pd' a) s).prod = ∏ i, evq x.v (Pd i) (s - cen (p.c i)) ∧
    (D.map fun a => ε' a s).prod = ∏ i, ε i (s + cen (p.c i)) :=
  have S := datumSegmentClasses_of_datum G p.cu p.dat
  ⟨(mult_L G hN gτ wτ hD p.isUnlinkedSegmentProduct₂ p.hc S hL hL' s).1, (mult_L G hN gτ wτ hD p.isUnlinkedSegmentProduct₂ p.hc S hL hL' s).2,
    mult_E G hN gτ wτ hD p.isUnlinkedSegmentProduct₂ p.hc S hL hL' s⟩
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM ψv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {n : ℕ}

def pk (φ : CD S n) (v : SymplecticTransfer.Pf k S) : Pkg (ψv v.1) (φ.D v.1) n :=
  Classical.choice (pkg_ne (WeilDeligneTheory.F.psi_good _) (φ.gen v.1 v.2).1 (φ.gen v.1 v.2).2)

theorem abs_segmentCentre_le {φ : CD S n} {b : ℝ} (h : φ.Bd b) (v : SymplecticTransfer.Pf k S) (i) : |cen ((pk φ v).c i)| ≤ b :=
  (pk φ v).bd (h v.1 v.2) i

theorem eventually_pk_unramified (φ : CD S n) : ∀ᶠ v : SymplecticTransfer.Pf k S in cofinite, (pk φ v).f.Unr := by
  obtain ⟨b, hb⟩ := φ.unr
  filter_upwards [(Subtype.val_injective.tendsto_cofinite (f := fun v : SymplecticTransfer.Pf k S => v.1)).eventually hb] with v hv
  exact (pk φ v).unr (WeilDeligneTheory.F.psi_good _) fun a ha => (hv a ha).imp fun z h => h.2

variable [IsCMField k]

def datum (φ : CD S n) (b0 : ℝ) (hb : ∀ v i, |cen ((pk φ v).c i)| ≤ b0) : AutomorphicTensorProduct.Datum S n b0 where
  fam v := (pk φ v).f
  z v i := (cen ((pk φ v).c i) : ℂ)
  lang v := (pk φ v).anti
  bd v i := by simpa using hb v i
  unr := eventually_pk_unramified φ

theorem le_ex (Gl : BaseChangeAndInduction.Glob) {N : ℕ} (hN : 0 < N) (τ : Cusp k (Fin N)) {v : AutomorphicTensorProduct.Pl k} {a : Cl (ptV k v)}
    (ha : 0 < dm a ∧ IsGenericClass (ψv v) a) : ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) P Pd ε := by
  obtain ⟨g, w, G, d, gp, -⟩ := Gl k N τ v hN
  obtain ⟨P, Pd, ε, h⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (by rw [d]; exact hN) ha.1 gp ha.2
  obtain ⟨ga, -⟩ := BaseChangeAndInduction.out_good ha.1
  rw [← LocalHarmonicAnalysis.LinkedSegments.cl_out a] at h
  exact ⟨P, Pd, ε, h.any g ga⟩

theorem nice_of (Gl : BaseChangeAndInduction.Glob) {m : ℕ} {T : AutomorphicTensorProduct.Types k (2 * m + 1)} {l : AutomorphicTensorProduct.ArithProgressionWeights k} (φ : CD T.S n) {x₀ b0 : ℝ}
    (hx : x₀ ≤ b0 + 2) (hb : ∀ v i, |cen ((pk φ v).c i)| ≤ b0) (h : IsNiceConverseDatum T l φ x₀) :
    AutomorphicTensorProduct.Nice T l (datum φ b0 hb) := by
  obtain ⟨g, κ, hg⟩ := h
  refine ⟨g, κ, fun τ z hz => ?_⟩
  obtain ⟨E, dE, pE, fE⟩ := hg τ z hz
  refine ⟨E, dE, pE, fun P Pd ε hL s hs => ?_⟩
  have hN : 0 < 2 * m + 1 := by omega
  let t : ∀ v (a : Cl (ptV k v)), Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) := fun v a =>
    Classical.epsilon fun t => AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) t.1 t.2.1 t.2.2
  have ht : ∀ v ∉ T.S, ∀ a ∈ φ.D v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) (t v a).1 (t v a).2.1 (t v a).2.2 :=
    fun v hv a ha => Classical.epsilon_spec (p := fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) =>
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) a.out.2 (ψv v) t.1 t.2.1 t.2.2)
      (let ⟨P, Pd, ε, h⟩ := le_ex Gl hN τ ((φ.gen v hv).1 a ha); ⟨(P, Pd, ε), h⟩)
  obtain ⟨d, h1, h2, h3⟩ := fE (fun v a => (t v a).1) (fun v a => (t v a).2.1) (fun v a => (t v a).2.2) ht s
    (by linarith)
  have M : ∀ (v : SymplecticTransfer.Pf k T.S) (s : ℂ), _ := fun v s => (pk φ v).mult (WeilDeligneTheory.F.psi_good _) hN
    (Gl k _ τ v.1 hN).1 (Gl k _ τ v.1 hN).2.1 (φ.gen v.1 v.2).1 (hL v) (fun a ha => ht v.1 v.2 a ha) s
  refine ⟨d, ?_, ?_, ?_⟩
  · convert h1 using 2 with v
    exact congrArg Inv.inv (M v s).1.symm
  · convert h2 using 2 with v
    exact congrArg Inv.inv (M v s).2.1.symm
  · rw [h3]
    congr 2
    exact finprod_congr fun v => (M v (1 - s)).2.2
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q IsUnlinkedSegmentList Un twistClass mirrorClass)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM ψv)
variable {x : Pt} {ψ : AddChar x.K Circle} {D : Multiset (Cl x)} {n : ℕ}

theorem Pkg.sum (p : Pkg ψ D n) (G : GoodPsi x ψ) {M : Type*} [AddCommMonoid M] (F : Cl x → M) :
    ∑ i, F (Q ψ (p.c i)) = (D.map fun a => ((p.Ms a).map fun q => F (qs q)).sum).sum := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have rhs : (((D.bind p.Ms).map cv2).map fun q => F (Q ψ q)).sum = ∑ i, F (Q ψ (p.c i)) := by
    rw [← p.hc, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; rfl
  rw [← rhs, Multiset.map_map, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => congrArg _ (Multiset.map_congr rfl fun q hq => ?_))
  simp only [Function.comp_apply, segmentClass_convert H ((p.isUnlinkedSegmentProduct₂ a ha).cu q hq)]

theorem Pkg.supp_sum (p : Pkg ψ D n) (G : GoodPsi x ψ) : ∑ i, supp (Q ψ (p.c i)) = D.bind supp := by
  rw [p.sum G supp, Multiset.bind]
  simp only [Multiset.join]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  rw [(p.isUnlinkedSegmentProduct₂ a ha).supp, Multiset.bind]
  simp only [Multiset.join]
  exact congrArg _ (Multiset.map_congr rfl fun q hq => AutomorphicTensorProduct.supp_qs_eq_str ((p.isUnlinkedSegmentProduct₂ a ha).cu q hq))

theorem Pkg.supp_eq (p : Pkg ψ D n) (G : GoodPsi x ψ) {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)}
    {zz : Fin β'.r → ℂ} (gd : ∀ i, (π' i).Good) {T}
    (hT : SymplecticTransfer.NzMap (p.f.FamilyWhittakerModel ψ fun i => ((cen (p.c i) : ℝ) : ℂ)) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) :
    D.bind supp = ∑ i, supp (cl ((π' i).tw (zz i))) := by
  have d' : Dat β' (fun i => (π' i).tw (zz i)) (List.ofFn fun i => cl ((π' i).tw (zz i))) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (gd i) _, rfl⟩
  obtain ⟨J, h1, h2⟩ := exists_common_subquotient_of_nonzero_map p.f _ p.dat d' hT
  have e1 := LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp h1
  have e2 := LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp h2
  rw [List.map_map, List.map_ofFn, List.sum_ofFn] at e1
  rw [List.map_ofFn, List.sum_ofFn] at e2
  rw [← p.supp_sum G]
  exact e1.symm.trans e2

theorem Pkg.irrM (p : Pkg ψ D n) (G : GoodPsi x ψ) (hn : 0 < n) {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)}
    {zz : Fin β'.r → ℂ} (gd : ∀ i, (π' i).Good) (gp : ∀ i, IsGenericClass ψ (cl ((π' i).tw (zz i))))
    (irr : IrrFn (ParabolicInducedSpace β' π' zz)) {T}
    (hT : SymplecticTransfer.NzMap (p.f.FamilyWhittakerModel ψ fun i => ((cen (p.c i) : ℝ) : ℂ)) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) : BaseChangeAndInduction.IrrM ψ D := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have q := QL_induced_of_nonzero_whittaker_map p.f _ p.dat (fun i => AutomorphicRepresentationsGL.Lc.good_tw (gd i) _) irr hT
  have irr0 : IrrFn (ParabolicInducedSpace β' (fun i => (π' i).tw (zz i)) 0) := by rw [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq]; exact irr
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β' fun i => (π' i).tw (zz i)).Good := ⟨AutomorphicRepresentationsGL.Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 irr0⟩
  have d' : Dat β' (fun i => (π' i).tw (zz i)) (List.ofFn fun i => cl ((π' i).tw (zz i))) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (gd i) _, rfl⟩
  have gg : IsGenericClass ψ (cl (AutomorphicRepresentationsGL.parabolicProduct β' fun i => (π' i).tw (zz i))) :=
    ⟨n, _, gX, rfl, d'.gn G (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact gp i)⟩
  have g0 : 0 < dm (cl (AutomorphicRepresentationsGL.parabolicProduct β' fun i => (π' i).tw (zz i))) := by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gX]; simpa using hn
  have ok := unlinked_of_generic_langlands_quotient H (fun q hq => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq; exact p.cu i) p.sorted q gg g0
  refine irrM_of_unlinked_segments H (sg := fun a => (p.Ms a).toList.map cv2) (ps := List.ofFn p.c) (fun a ha => ?_) ?_ ok
  · have e := (AutomorphicTensorProduct.IsUnlinkedSegmentProduct.el (l := (p.Ms a).toList) (by rw [Multiset.coe_toList]; exact p.isUnlinkedSegmentProduct₂ a ha)).1
    have : ((p.Ms a).toList.map cv2).map (Q ψ) = (p.Ms a).toList.map qs := by
      rw [List.map_map]
      exact List.map_congr_left fun q hq => segmentClass_convert H ((p.isUnlinkedSegmentProduct₂ a ha).cu q (Multiset.mem_toList.1 hq))
    rw [this]; exact e
  · rw [p.hc, Multiset.map_bind]
    exact Multiset.bind_congr fun a _ => by rw [← Multiset.map_coe, Multiset.coe_toList]
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open AutomorphicTensorProduct (ψv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {n n' : ℕ}

def _root_.BaseChangeAndInduction.CD.add (φ : CD S n) (ψ : CD S n') : CD S (n + n') where
  D v := φ.D v + ψ.D v
  gen v hv := ⟨fun a ha => (Multiset.mem_add.1 ha).elim ((φ.gen v hv).1 a) ((ψ.gen v hv).1 a),
    by simp [BaseChangeAndInduction.rk, Multiset.map_add, Multiset.sum_add, ← (φ.gen v hv).2, ← (ψ.gen v hv).2]⟩
  unr := by
    obtain ⟨b, hb⟩ := φ.unr
    obtain ⟨b', hb'⟩ := ψ.unr
    refine ⟨max b b', (hb.and hb').mono fun v h a ha => (Multiset.mem_add.1 ha).elim (fun ha => ?_) fun ha => ?_⟩
    · obtain ⟨z, hz, e⟩ := h.1 a ha; exact ⟨z, hz.trans (le_max_left _ _), e⟩
    · obtain ⟨z, hz, e⟩ := h.2 a ha; exact ⟨z, hz.trans (le_max_right _ _), e⟩

theorem poly_mul {f g : ℂ → ℂ} (hf : RankinSelbergTheory.Poly f) (hg : RankinSelbergTheory.Poly g) : RankinSelbergTheory.Poly fun s => f s * g s := fun a b => by
  obtain ⟨C, N, h⟩ := hf a b
  obtain ⟨C', N', h'⟩ := hg a b
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  rw [norm_mul, pow_add]
  calc ‖f s‖ * ‖g s‖ ≤ (C * (1 + |s.im|) ^ N) * (C' * (1 + |s.im|) ^ N') :=
        mul_le_mul (h s h1 h2) (h' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (h s h1 h2))
    _ = _ := by ring

theorem nice_add_converseDatum [IsCMField k] (EF : BaseChangeAndInduction.EpsFin) {m : ℕ} {T : AutomorphicTensorProduct.Types k (2 * m + 1)} {l : AutomorphicTensorProduct.ArithProgressionWeights k}
    (φ : CD T.S n) (ψ : CD T.S n') {x₀ x₁ : ℝ} (h1 : IsNiceConverseDatum T l φ x₀) (h2 : IsNiceConverseDatum T l ψ x₁) :
    IsNiceConverseDatum T l (φ.add ψ) (max x₀ x₁) := by
  obtain ⟨g1, κ1, H1⟩ := h1
  obtain ⟨g2, κ2, H2⟩ := h2
  refine ⟨fun s => g1 s * g2 s, κ1 + κ2, fun τ z hz => ?_⟩
  obtain ⟨E1, d1, p1, f1⟩ := H1 τ z hz
  obtain ⟨E2, d2, p2, f2⟩ := H2 τ z hz
  refine ⟨fun s => E1 s * E2 s, d1.mul d2, poly_mul p1 p2, fun P Pd ε hL s hs => ?_⟩
  have hL1 : φ.LE τ P Pd ε := fun v hv a ha => hL v hv a (Multiset.mem_add.2 (.inl ha))
  have hL2 : ψ.LE τ P Pd ε := fun v hv a ha => hL v hv a (Multiset.mem_add.2 (.inr ha))
  obtain ⟨e1, a1, b1, c1⟩ := f1 P Pd ε hL1 s ((le_max_left _ _).trans hs)
  obtain ⟨e2, a2, b2, c2⟩ := f2 P Pd ε hL2 s ((le_max_right _ _).trans hs)
  have hN : 0 < 2 * m + 1 := by omega
  refine ⟨e1 * e2, ?_, ?_, ?_⟩
  · convert a1.mul a2 using 1
    funext v; simp only [BaseChangeAndInduction.CD.add, Multiset.map_add, Multiset.prod_add, mul_inv]
  · convert b1.mul b2 using 1
    funext v; simp only [BaseChangeAndInduction.CD.add, Multiset.map_add, Multiset.prod_add, mul_inv]
  · have F1 := EF k T.S n φ _ τ P Pd ε hN hL1 (1 - s)
    have F2 := EF k T.S n' ψ _ τ P Pd ε hN hL2 (1 - s)
    have fp : (∏ᶠ v : {v // v ∉ T.S}, (((φ.add ψ).D v).map fun a => ε v a (1 - s)).prod) =
        (∏ᶠ v : {v // v ∉ T.S}, ((φ.D v).map fun a => ε v a (1 - s)).prod) *
          ∏ᶠ v : {v // v ∉ T.S}, ((ψ.D v).map fun a => ε v a (1 - s)).prod := by
      rw [← finprod_mul_distrib F1 F2]
      exact finprod_congr fun v => by simp only [BaseChangeAndInduction.CD.add, Multiset.map_add, Multiset.prod_add]
    simp only at c1 c2 ⊢
    rw [c1, c2, fp]
    have q : ∀ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-(((κ1 + κ2) w : ℤ) * z w)) =
        (SymplecticTransfer.qv w : ℂ) ^ (-((κ1 w : ℤ) * z w)) * (SymplecticTransfer.qv w : ℂ) ^ (-((κ2 w : ℤ) * z w)) := fun w _ => by
      rw [← Complex.cpow_add _ _ (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne')]
      congr 1; simp only [Pi.add_apply]; push_cast; ring
    rw [Finset.prod_congr rfl q, Finset.prod_mul_distrib]
    ring
end BaseChangeAndInduction.Cv
end
end
