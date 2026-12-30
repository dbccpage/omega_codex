import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.ParahoricFixedVectors
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ConjugateParameter
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂ IsIrreducibleProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf IsSegmentClass IsStandardList unramifiedTwistClass twistClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a a' b c c' g φ : Cl x} {χ χ' : Chr x} {S T D D' : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L L' A B : List (Cl x)}
  {P Pd Q : ℂ[X]} {ε : ℂ → ℂ} {M M' : Multiset (Cl x × ℕ)} {p q : Cl x × ℕ} {l l' : List (Cl x × ℕ)} {t : ℝ}
open LocalHarmonicAnalysis.ClassTwistDual (hy DU_thc_of_GP genericProduct_th)
def AllIrreducibleSubmodulesGeneric (ψ : AddChar x.K Circle) (L : List (Cl x)) : Prop := ∀ φ, ClassEmbedsInProduct φ L → IsGenericClass ψ φ
def AllQuotientsGeneric (ψ : AddChar x.K Circle) (L : List (Cl x)) : Prop := ∀ φ, IsQuotientOfProduct₂ φ L → IsGenericClass ψ φ
def IR (ψ : AddChar x.K Circle) (L : List (Cl x)) : Prop := AllIrreducibleSubmodulesGeneric ψ L ∧ AllIrreducibleSubmodulesGeneric ψ L.reverse
theorem pos_of_sq (ne : L ≠ []) (s : ClassSubquotientOfProduct φ L) : 0 < dm φ := by
  obtain ⟨b, m⟩ := List.exists_mem_of_ne_nil _ ne
  exact s.dim.1 ▸ (s.dim.2 b m).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem m))
theorem AllClassesGenericPosDim.mono (h : AllClassesGenericPosDim ψ S) (l : T ≤ S) : AllClassesGenericPosDim ψ T := fun a m => h a (Multiset.mem_of_le l m)
theorem ag_iff_ag_flatMap {f : Cl x → List (Cl x)} (h : ∀ a ∈ L, ClassEmbedsInProduct a (f a) ∧ IsIrreducibleProduct (f a) ∧ f a ≠ []) : AllIrreducibleSubmodulesGeneric ψ L ↔ AllIrreducibleSubmodulesGeneric ψ (L.flatMap f) := by
  rw [List.flatMap_def]
  refine ⟨fun a φ e => ?_, fun a φ e => a φ (e.stage (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a m => (h a m).1)))⟩
  obtain ⟨L', s, e⟩ := e.coarsen (List.forall_mem_map.2 fun a m => (h a m).2.2)
  have : List.Forall₂ Eq L L' := ((List.forall₂_and_left _ _).2 ⟨h, (List.forall₂_map_right_iff.1 s).flip⟩).imp
    fun a b k => k.1.2.1.eq k.1.1.sq k.2
  exact a φ (List.forall₂_eq_eq_eq.le _ _ this ▸ e)
variable (G : GoodPsi x ψ)
include G
theorem forall2_dual_of_generic (h : AllClassesGenericPosDim ψ L) : List.Forall₂ IsDualClass₂ L (L.map mirrorClass) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a m => DU_thc_of_GP (hy G) (h a m).2)
theorem AllIrreducibleSubmodulesGeneric.aq (h : AllClassesGenericPosDim ψ L) (a : AllIrreducibleSubmodulesGeneric ψ L.reverse) : AllQuotientsGeneric ψ L := fun φ q => by
  obtain ⟨φ', d⟩ := (LocalHarmonicAnalysis.ClassTwistDual.ProductRelation.gd q).du
  have := LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.th (LocalHarmonicAnalysis.ClassTwistDual.IsQuotientOfProduct.du (forall2_dual_of_generic G h) d q)
  simp only [List.map_map, Function.comp_def, mirrorClass_mirrorClass, List.map_id'] at this
  exact d.symm.gp (hy G) (mirrorClass_mirrorClass φ' ▸ genericProduct_th (a _ this))
theorem AllQuotientsGeneric.ag (h : AllClassesGenericPosDim ψ L) (a : AllQuotientsGeneric ψ L) : AllIrreducibleSubmodulesGeneric ψ L.reverse := fun φ e => by
  have e' := LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.th e
  rw [List.map_reverse, List.reverse_reverse] at e'
  obtain ⟨φ', d⟩ := (LocalHarmonicAnalysis.ClassTwistDual.ProductRelation.gd e').du
  exact mirrorClass_mirrorClass φ ▸ genericProduct_th (d.symm.gp (hy G) (a _ (LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.du ((forall2_dual_of_generic G h).flip.imp fun _ _ => IsDualClass₂.symm) d e')))
theorem IR.ir (h : AllClassesGenericPosDim ψ L) (a : IR ψ L) : IsIrreducibleProduct L := fun n β π d => LocalHarmonicAnalysis.ClassTwistDual.irr_of G d a.1 (a.2.aq G h)
theorem AllIrreducibleSubmodulesGeneric.sub (h : AllClassesGenericPosDim ψ (A ++ L ++ B :)) (a : AllIrreducibleSubmodulesGeneric ψ (A ++ L ++ B)) : AllIrreducibleSubmodulesGeneric ψ L := fun φ e => by
  by_cases z : L = []
  · exact LocalHarmonicAnalysis.ClassTwistDual.genericProduct_pts (hy G) (K := 0) (by simp [z, LocalHarmonicAnalysis.ClassTwistDual.AllCuspidalClasses]) (by simp [z]) e
  obtain ⟨φ', e'⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_class_embeds_product (L := A ++ φ :: B) fun b m => by
    simp only [List.mem_append, List.mem_cons] at m
    rcases m with m | rfl | m
    exacts [(h b (by simp [m])).1, pos_of_sq z e.sq, (h b (by simp [m])).1]
  exact e'.sq.gp G (a _ (e'.ins e)) _ (by simp)
theorem IR.sub (h : AllClassesGenericPosDim ψ (A ++ L ++ B :)) (a : IR ψ (A ++ L ++ B)) : IR ψ L :=
  ⟨a.1.sub G h, AllIrreducibleSubmodulesGeneric.sub G (A := B.reverse) (B := A.reverse) (fun c m => h c (by simp at m ⊢; tauto)) (by simpa using a.2)⟩
theorem AllIrreducibleSubmodulesGeneric.swap (h : AllClassesGenericPosDim ψ [a, b]) (i : IR ψ [a, b]) (u : AllIrreducibleSubmodulesGeneric ψ (A ++ a :: b :: B)) : AllIrreducibleSubmodulesGeneric ψ (A ++ b :: a :: B) := fun φ e => by
  obtain ⟨α, s1, s2⟩ := LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.grp (φ := φ) (A := A) (B := B) (M := [b, a]) (by simpa using e) (by simp)
  have h' : AllClassesGenericPosDim ψ [b, a] := fun c m => h c (by simp at m ⊢; tauto)
  obtain ⟨γ, k⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_class_embeds_product (L := [a, b]) fun c m => (h c m).1
  obtain rfl := LocalHarmonicAnalysis.LinkedSegments.gu' x ψ _ _ G ((IR.ir G h' ⟨i.2, i.1⟩).gp G (fun c m => (h' c m).2) s1) (i.1 _ k)
    (by simp [s1.supp, k.sq.supp, add_comm])
  exact u _ (by simpa using s2.ins k)
theorem IR.perm (p : L.Perm L') : ∀ A, AllClassesGenericPosDim ψ (A ++ L :) → IR ψ (A ++ L) → IR ψ (A ++ L') := by
  induction p with
  | nil => exact fun _ _ => id
  | cons a _ ih => exact fun A h i => by simpa using ih (A ++ [a]) (by simpa using h) (by simpa using i)
  | swap a b l =>
    intro A h i
    have h2 : AllClassesGenericPosDim ψ [b, a] := fun c m => h c (by simp at m ⊢; tauto)
    have i2 : IR ψ [b, a] := IR.sub G (A := A) (B := l) (by simpa using h) (by simpa using i)
    exact ⟨i.1.swap G h2 i2, by
      simpa using AllIrreducibleSubmodulesGeneric.swap G (A := l.reverse) (B := A.reverse) (fun c m => h2 c (by simp at m ⊢; tauto)) ⟨i2.2, i2.1⟩
        (by simpa using i.2)⟩
  | trans a b ih ih' => exact fun A h i => ih' A (Multiset.coe_eq_coe.2 (a.append_left A) ▸ h) (ih A h i)
theorem irreducible_multiset_iff (h : AllClassesGenericPosDim ψ L) : IrrM ψ L ↔ IR ψ L :=
  ⟨fun i => ⟨fun _ e => i _ rfl _ e.sq, fun _ e => i _ (Multiset.coe_reverse _) _ e.sq⟩, fun i L' e φ s =>
    (IR.ir G (e ▸ h) (IR.perm G (Multiset.coe_eq_coe.1 e.symm) [] h i)).gp G (fun c m => (h c (e ▸ m)).2) s⟩
theorem irreducible_list_of_irreducible_multiset (h : AllClassesGenericPosDim ψ L) (i : IrrM ψ L) : IsIrreducibleProduct L := ((irreducible_multiset_iff G h).1 i).ir G h
theorem irreducible_multiset_mono (h : AllClassesGenericPosDim ψ D) (i : IrrM ψ D) (l : D' ≤ D) : IrrM ψ D' := by
  obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.1 l
  induction D' using Quotient.inductionOn with | h L =>
  induction E using Quotient.inductionOn with | h B =>
  exact (irreducible_multiset_iff G (h.mono l)).2 (IR.sub G (A := []) (B := B) h ((irreducible_multiset_iff G h).1 i))
theorem irreducible_multiset_twist (h : AllClassesGenericPosDim ψ D) (i : IrrM ψ D) (k : Continuous χ) : IrrM ψ (D.map (tw χ)) := by
  have q : ∀ L : List (Cl x), Multiset.ofList L = D → AllIrreducibleSubmodulesGeneric ψ (L.map (tw χ)).reverse := fun L e =>
    AllQuotientsGeneric.ag G ((e ▸ h :).tw k) fun φ q => by
      have := quotientOfList_tw (χ := χ⁻¹) k.inv q
      simp only [List.map_map, Function.comp_def, tw_inv, List.map_id'] at this
      exact tw_inv' χ φ ▸ (i L e _ this.sq).tw k
  induction D using Quotient.inductionOn with | h L =>
  exact (irreducible_multiset_iff G (h.tw k)).2 ⟨by simpa using q L.reverse (Multiset.coe_reverse _), q L rfl⟩
theorem irrM_map_qs_iff_unlinked (c : CuspidalMultisegment M) : IrrM ψ (M.map qs) ↔ IsUnlinked M := by
  obtain ⟨l, rfl, s⟩ := sorted M
  refine ⟨fun i => ?_, fun u => (irreducible_multiset_iff G (c.gn G)).2 ⟨fun _ e => (ir_map_qs_of_unlinked c u).gp G (gp_of_mem_map_qs G c) e.sq, fun _ e => ?_⟩⟩
  · by_cases z : l = []
    · simp [z, IsUnlinked]
    obtain ⟨φ, e⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_class_embeds_product (L := l.map qs) fun a m => (c.gn G a m).1
    obtain ⟨M', h⟩ := exists_isUnlinkedSegmentProduct G (pos_of_sq (by simpa) e.sq) (i _ rfl _ e.sq)
    exact h.langlands_classification_unique c s e ▸ h.unl
  · rw [← Multiset.coe_reverse] at c u
    rw [← List.map_reverse] at e
    exact (ir_map_qs_of_unlinked c u).gp G (gp_of_mem_map_qs G c) e.sq
variable {F : Cl x → Multiset (Cl x × ℕ)}
omit G in
theorem cuspidalMultisegment_bind (f : ∀ a ∈ D, IsUnlinkedSegmentProduct a (F a)) : CuspidalMultisegment (D.bind F) := fun p m =>
  let ⟨a, u, w⟩ := Multiset.mem_bind.1 m; (f a u).cu p w
theorem irrM_iff_unlinked_bind (h : AllClassesGenericPosDim ψ D) (f : ∀ a ∈ D, IsUnlinkedSegmentProduct a (F a)) : IrrM ψ D ↔ IsUnlinked (D.bind F) := by
  have c := cuspidalMultisegment_bind f
  rw [← irrM_map_qs_iff_unlinked G c]
  replace c := c.gn G
  induction D using Quotient.inductionOn with | h L =>
  have k : ∀ a ∈ L, ∀ l : List (Cl x × ℕ), Multiset.ofList l = F a → ClassEmbedsInProduct a (l.map qs) ∧ IsIrreducibleProduct (l.map qs) ∧ l.map qs ≠ [] :=
    fun a m l e => have s : IsUnlinkedSegmentProduct a (.ofList l) := e ▸ f a m
      ⟨s.el.1, ir_map_qs_of_unlinked s.cu s.unl, fun z => (h a m).1.ne' (by simpa [z] using s.el.1.dim.1)⟩
  have e : (Multiset.bind ⟦L⟧ F).map qs = Multiset.ofList (L.flatMap fun a => (F a).toList.map qs) := by
    rw [← Multiset.coe_bind, Multiset.map_bind]; simp only [← Multiset.map_coe, Multiset.coe_toList]; rfl
  rw [e] at c ⊢
  rw [irreducible_multiset_iff G c, IR, List.reverse_flatMap, ← ag_iff_ag_flatMap fun a m => k a m _ (Multiset.coe_toList _), ← ag_iff_ag_flatMap fun a m => by
    simpa using k a (List.mem_reverse.1 m) (F a).toList.reverse (by simp)]
  exact irreducible_multiset_iff G h
theorem isUnlinkedSegmentProduct_bind (h : AllClassesGenericPosDim ψ D) (f : ∀ a ∈ D, IsUnlinkedSegmentProduct a (F a)) (i : IrrM ψ D) (w : IsGenericClass ψ g) (e : supp g = D.bind supp) :
    IsUnlinkedSegmentProduct g (D.bind F) := (isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, cuspidalMultisegment_bind f, (irrM_iff_unlinked_bind G h f).1 i, by
  rw [e, Multiset.bind_assoc]; exact Multiset.bind_congr fun a m => (f a m).supp⟩
theorem exists_fun_isUnlinkedSegmentProduct (h : AllClassesGenericPosDim ψ D) : ∃ F : Cl x → Multiset (Cl x × ℕ), ∀ a ∈ D, IsUnlinkedSegmentProduct a (F a) := by
  choose! F f using fun a m => exists_isUnlinkedSegmentProduct G (h a m).1 (h a m).2
  exact ⟨F, f⟩
theorem lp_irr (h : AllClassesGenericPosDim ψ D) (i : IrrM ψ D) (g0 : 0 < dm g) (w : IsGenericClass ψ g) (e : supp g = D.bind supp) (c0 : 0 < dm c)
    (w' : IsGenericClass ψ c) : InverseLocalLPolynomial ψ g c = LpM ψ D {c} := by
  obtain ⟨F, f⟩ := exists_fun_isUnlinkedSegmentProduct G h
  obtain ⟨M, s⟩ := exists_isUnlinkedSegmentProduct G c0 w'
  rw [lPolynomial_eq_prod_segments G g0 c0 (isUnlinkedSegmentProduct_bind G h f i w e) s, Multiset.map_bind, lPolynomialMultiset_bind_left, LpM]
  exact congrArg _ (Multiset.map_congr rfl fun a m => by simp [lPolynomial_eq_prod_segments G (h a m).1 c0 (f a m) s])
theorem irreducible_multiset_of_small_segments (h : AllClassesGenericPosDim ψ D) (s : ∀ a ∈ D, ∃ M, IsUnlinkedSegmentProduct a M ∧ Sm M) : IrrM ψ D := by
  choose! F f s using s
  exact (irrM_iff_unlinked_bind G h f).2 (Sm.unl fun p m => let ⟨a, u, w⟩ := Multiset.mem_bind.1 m; s a u p w)
omit G in
theorem sph_iff {ρ : Rp (GLv ι x.v)} : ρ.Sph ↔ Fixes ρ (ParahoricSubgroups.ParahoricSubgroup₂ x.v fun _ => 0) :=
  exists_congr fun y => and_congr_right fun _ => forall_congr' fun k => by simp [ParahoricSubgroups.mem_parahoricSubgroup₂]
theorem sph_of_irr (h : AllClassesGenericPosDim ψ D) (i : IrrM ψ D) (u : UnrS D) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (l : supp (cl ρ) ≤ D) :
    ρ.Sph := by
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
    exact ⟨y, y0, fun k _ => by rw [show k = 1 from Units.ext (Subsingleton.elim _ _)]; simp⟩
  obtain ⟨L, c, e⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by simpa [dm_class_eq_card g])
  rw [e.sq.supp_eq_of_subquotient_supercuspidal c] at l
  have ir := irreducible_list_of_irreducible_multiset G (h.mono l) (irreducible_multiset_mono G h i l)
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (n := n) e.dim.2 (by simpa [dm_class_eq_card g] using e.dim.1.symm)
  refine Red.sph_iso (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso (a := parabolicProduct β π) ⟨Red.smooth_induced_rep, ir n β π d⟩ g ((Red.sq_iff _).1 (e.sq.any g d)))
    (sph_iff.2 (ParahoricSubgroups.sec (κ := fun _ => 0) fun j => ?_))
  obtain ⟨z, e⟩ := u _ (Multiset.mem_of_le l (d.mem j))
  obtain ⟨y, y0⟩ := @exists_ne _ (d.1 j).2.1 0
  exact ⟨y, y0, fun k hk => by rw [ParahoricSubgroups.nu_pi e, SymplecticTransfer.norm_det_integralGLSubgroup hk.1]; simp⟩
theorem spherical_segments_are_points {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (w : Generic ρ ψ) (s : ρ.Sph) :
    ∃ M, IsUnlinkedSegmentProduct (cl ρ) M ∧ ∀ p ∈ M, p.2 = 0 := by
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x n ρ ψ n0 g G w
  refine ⟨_, ⟨n, ρ, β, π, Δ, g, rfl, q, u, i, rfl⟩, Multiset.forall_mem_map_iff.2 fun j _ => ?_⟩
  obtain ⟨_, f⟩ := ParahoricSubgroups.mackey.1 (sph_iff.1 (Red.sph_iso (sy i) s))
  have := Fintype.card_le_one_iff.2 fun a b => ParahoricSubgroups.injective_of_segment_fixes_parahoric _ (q j) ((ParahoricSubgroups.fixes_reindex_parahoricSubgroup_iff _).2 (f j)) (a₁ := a) (a₂ := b) rfl
  rw [Fintype.card_fin, (LocalHarmonicAnalysis.DescendingProductExponents.seg_dual (q j)).1] at this
  have := (Δ j).sc.1
  show (Δ j).k = 0
  nlinarith
theorem irr_of_sph {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (w : Generic ρ ψ) (s : ρ.Sph) : IrrM ψ (supp (cl ρ)) := by
  obtain ⟨M, h, z⟩ := spherical_segments_are_points G n0 g w s
  have := (irrM_map_qs_iff_unlinked G h.cu).2 h.unl
  rwa [← Multiset.bind_singleton, ← Multiset.bind_congr (f := str) fun p m => by
    rw [← supp_qs_eq_str (h.cu p m), show p = (p.1, 0) from Prod.ext rfl (z p m), segmentClass_zero (h.cu p m), (h.cu p m).supp], ← h.supp] at this
omit G
theorem irreducibleProductProperties_holds : IrreducibleProductProperties := fun x ψ D G h => ⟨fun i _ _ => lp_irr G h i, irreducible_multiset_of_small_segments G h, fun i _ => irreducible_multiset_twist G h i,
  fun i u _ _ g _ => sph_of_irr G h i u g, fun _ _ => irr_of_sph G⟩
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Matrix Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂ IsIrreducibleProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf IsSegmentClass IsStandardList unramifiedTwistClass twistClass_cl)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {a a' b c c' g φ : Cl x} {χ χ' : Chr x} {S T D D' : Multiset (Cl x)} {ψ : AddChar x.K Circle} {L L' A B : List (Cl x)}
  {P Pd Q : ℂ[X]} {ε : ℂ → ℂ} {M M' : Multiset (Cl x × ℕ)} {p q : Cl x × ℕ} {l l' : List (Cl x × ℕ)} {t : ℝ}
open LocalHarmonicAnalysis.ClassTwistDual (hy DU_thc_of_GP)
open LocalHarmonicAnalysis.GeometricLemma (unramifiedTwistClass_add unramifiedTwistClass_zero nx_twc_eq_add)
open AutomorphicRepresentationsGL.Ex (IsComplexConjugateRep cj isComplexConjugateRep_conj ofC)
def cjs (p : Cl x × ℕ) : Cl x × ℕ := (tw (nu x (2 * nx p.1 : ℝ)) (mirrorClass p.1), p.2)
theorem nx_thc_eq_neg (h : Cu c) : nx (mirrorClass c) = -nx c := by
  obtain ⟨n, ρ, ρ', g, g', rfl, e, d⟩ := LocalHarmonicAnalysis.ClassTwistDual.Cu.du h
  rw [← e, ← LocalHarmonicAnalysis.GeometricLemma.dl_cl_eq_cl_of_isDual g g' d, LocalHarmonicAnalysis.GeometricLemma.nx_dl_eq_neg h.pos]
theorem nx_cjs_fst_eq (h : Cu p.1) : nx (cjs p).1 = nx p.1 := by rw [cjs, tw_re, nx_twc_eq_add h.dualClass_supercuspidal.pos, nx_thc_eq_neg h]; ring
theorem cu_cjs_fst (h : Cu p.1) : Cu (cjs p).1 := h.dualClass_supercuspidal.tw (nu_cont _)
theorem exists_conj_segment {ρ : Rp (GLv ι x.v)} (h : Cu p.1) (e : cl ρ = qs p) : ∃ ρ', IsComplexConjugateRep ρ ρ' ∧ cl ρ' = qs (cjs p) := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  obtain ⟨n, m, Δ, σ, s, e', -⟩ := SG_qs_of_cu h
  obtain ⟨t, i⟩ := LocalHarmonicAnalysis.DescendingProductExponents.essentiallySquareIntegrable_of_isSeg s
  obtain ⟨f, j⟩ := cl_eq.1 (e'.trans e.symm)
  replace i := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso f j i
  have : Nonempty ι := ⟨f.symm ⟨0, LocalHarmonicAnalysis.DescendingProductExponents.seg_pos s⟩⟩
  obtain rfl : nx p.1 = t := by rw [← nx_qs_eq_nx_fst h, ← e]; exact (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ i).2
  obtain ⟨δ, i⟩ := i
  refine ⟨_, ((isComplexConjugateRep_conj (AutomorphicComparison.squareIntegrableRep δ)).tw _).iso i, ?_⟩
  have g := AutomorphicComparison.sq_good δ
  have d : IsDual (AutomorphicComparison.squareIntegrableRep δ) (cj (AutomorphicComparison.squareIntegrableRep δ)) := ⟨(δ.ip.comp (ofC _)).flip, fun z => by
    obtain ⟨y, hy⟩ := @exists_ne _ δ.irr.1 0
    have := δ.ip_pos y hy
    rw [show δ.ip y y = 0 from LinearMap.congr_fun (LinearMap.congr_fun z y) y] at this
    simp at this, fun g y y' => δ.ip_inv _ _ _⟩
  have e1 : cl (AutomorphicComparison.squareIntegrableRep δ) = tw (nu x (-nx p.1 : ℝ)) (qs p) := by
    rw [← e, class_eq_of_iso i, ← twistClass_cl, tw_re, unramifiedTwistClass_add]; simp [unramifiedTwistClass_zero]
  rw [← tw_nu, (LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual g ((isComplexConjugateRep_conj _).good g) d).uniq (DU_thc_of_GP (hy G) (e1 ▸ (gp_qs_of_goodPsi G h).tw (nu_cont _))), e1, classDual_twist, ← nu_neg,
    tw_nu_nu, cjs, segmentClass_twist (p := (mirrorClass p.1, p.2)) (nu_cont _) h.dualClass_supercuspidal, qs_thc_eq_thc_qs h]
  congr 2; push_cast; ring
theorem isDual_conj_of_unitary {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (u : LocalHarmonicAnalysis.Ms.Un ρ.π) : IsDual ρ (cj ρ) :=
  let ⟨B, _, pd, iv⟩ := u
  ⟨(B.comp (ofC _)).flip, fun z => let ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    hy (pd y (LinearMap.congr_fun (LinearMap.congr_fun z y) y)), fun h a b => iv h b a⟩
theorem hermitian_segments_symmetric {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (d : IsDual ρ (cj ρ)) (s : IsUnlinkedSegmentProduct (cl ρ) M) (m : p ∈ M) :
    (tw (nu x (-(2 * nx p.1 : ℝ))) p.1, p.2) ∈ M := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  have g' := (isComplexConjugateRep_conj ρ).good g
  have e := (LocalHarmonicAnalysis.ClassTwistDual.isDualClass_of_isDual g g' d).uniq (DU_thc_of_GP (hy G) (s.gp G))
  have s' := s.isUnlinkedSegmentProduct_dual_class (by simpa [dm_class_eq_card g])
  obtain ⟨l, rfl, o⟩ := sorted M
  have c : CuspidalMultisegment (.ofList (l.map cjs)) := List.forall_mem_map.2 fun p m => cu_cjs_fst (s.cu p m)
  have o' : (l.map cjs).Pairwise fun p q => nx p.1 ≤ nx q.1 := List.pairwise_map.2 (o.imp_of_mem fun m m' e => by
    rwa [nx_cjs_fst_eq (s.cu _ m), nx_cjs_fst_eq (s.cu _ m')])
  have sr : IsUnlinkedSegmentProduct (cl ρ) (.ofList l.reverse) := by rwa [Multiset.coe_reverse]
  have q : IsQuotientOfProduct₂ (mirrorClass (cl ρ)) ((l.map cjs).map qs).reverse := by
    obtain ⟨n', ρ1, β, π, g1, e1, D, q⟩ := sr.el.2
    obtain rfl : n' = n := by simpa [dm_class_eq_card g, dm_class_eq_card g1] using congrArg dm e1
    obtain ⟨u, hu, k⟩ := D.fn
    choose π' a b using fun i => exists_conj_segment (sr.cu (u i) (hu ▸ List.mem_ofFn.2 ⟨i, rfl⟩)) (k i)
    exact ⟨_, _, β, π', g', e, ⟨fun i => (a i).good (D.1 i), by
      rw [← List.map_reverse, ← List.map_reverse, ← hu, List.map_ofFn, List.map_ofFn]; exact congrArg _ (funext b)⟩,
      AutomorphicRepresentationsGL.Ex.quotient_induced_complexConjugate a ((isComplexConjugateRep_conj ρ).iso (iso_of_class_eq₂ g1 g e1)) q⟩
  have := s'.langlands_classification_unique c o' (by
    simpa using LocalHarmonicAnalysis.GeometricLemma.EL_reverse_of_QL_of_Sd LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ LocalHarmonicAnalysis.ClassTwistDual.comm_all (by rw [List.reverse_reverse]; exact standard_map_segmentClass c o') q)
  obtain ⟨r, mr, k⟩ := Multiset.mem_map.1 (Multiset.subset_of_le this.le (List.mem_map_of_mem (f := cjs) m))
  obtain ⟨k1, k2⟩ := Prod.ext_iff.1 k
  convert mr using 1
  refine Prod.ext ?_ k2.symm
  rw [← mirrorClass_mirrorClass r.1, show mirrorClass r.1 = _ from k1, cjs, classDual_twist, mirrorClass_mirrorClass, nu_neg]
theorem small_of_lPolynomial_ne_zero (G : GoodPsi x ψ) {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) (d : IsDual ρ (cj ρ)) (s : IsUnlinkedSegmentProduct (cl ρ) M)
    (z : ∀ s : ℂ, 1 ≤ s.re → evq x.v (InverseLocalLPolynomial ψ (cl ρ) (mirrorClass (cl ρ))) s ≠ 0) : Sm M := by
  have h : 0 < dm (cl ρ) := by simpa [dm_class_eq_card g]
  have h' := rank_classDual (cl ρ) ▸ h
  have k : ∀ p ∈ M, -(1 / 2) < nx p.1 := fun p m => lt_of_not_ge fun l => by
    refine z (-(2 * nx p.1 : ℝ)) (by simp; linarith) ((evq_eq_zero_iff_rootMultiplicity_ne_zero (ne0 (lp_one G h h' (s.gp G) ((s.gp G).dualClass_generic G))) _).2 ?_)
    rw [segmentPairLFactors_holds x ψ _ _ _ _ G h h' (s.gp G) ((s.gp G).dualClass_generic G) s (s.isUnlinkedSegmentProduct_dual_class h)]
    intro e
    have := Finset.sum_eq_zero_iff.1 (Multiset.sum_eq_zero_iff.1 (Multiset.sum_eq_zero_iff.1 e _ (Multiset.mem_map_of_mem _ m)) _
      (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (hermitian_segments_symmetric n0 g d s m)))) p.2 (by simp)
    simp [twistDualCount_singleton, mirrorClass_mirrorClass] at this
  refine small_iff_abs_exponent_lt_half.2 fun p m => ⟨s.cu p m, abs_lt.2 ⟨k p m, ?_⟩⟩
  have := k _ (hermitian_segments_symmetric n0 g d s m)
  rw [← Complex.ofReal_neg, tw_re, nx_twc_eq_add (s.cu p m).pos] at this
  linarith
theorem unitaryCuspSmallCentres_of_global (H : BaseChangeAndInduction.Glob) (E : BaseChangeAndInduction.LocalExponentBounds) : UnitaryCuspSmallCentres := fun k _ π v u => by
  obtain ⟨g, w, G, d, gp, du, -⟩ := H k _ π.f v π.2
  obtain ⟨g', w', -⟩ := H k _ π.f.dual v π.2
  have h : 0 < dm (localComponentClass π.f v) := d.symm ▸ π.2
  obtain ⟨M, s⟩ := exists_isUnlinkedSegmentProduct G h gp
  refine ⟨M, s, small_of_lPolynomial_ne_zero G π.2 g (isDual_conj_of_unitary (x := ptV k v) g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc u (LocalHarmonicAnalysis.locAll.1 k _ π.f v).1)) s fun z l => ?_⟩
  obtain ⟨Pd, ε, D⟩ := lp_spec G h (by rwa [rank_classDual]) gp (gp.dualClass_generic G)
  exact ((E k _ π.f v π.2 u).2.1 _ π.f.dual _ Pd ε π.2 ((AutomorphicRepresentationsGL.cusps k _ π.f).2.2.2.2.2.1 u)
    (IsClassRankinSelbergData.any (x := ptV k v) g g' (by rwa [show cl (x := ptV k v) (π.f.dual.loc v) = _ from du])) z l).1
theorem unitaryCuspSmallCentres_of_inputs (I : In) : UnitaryCuspSmallCentres := unitaryCuspSmallCentres_of_global I.glob I.exp
end AutomorphicTensorProduct
end
end
