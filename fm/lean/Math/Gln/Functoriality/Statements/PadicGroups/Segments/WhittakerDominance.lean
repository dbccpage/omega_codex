import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.ConverseWithDominance
import Gln.Functoriality.Statements.Statements.AdmissibleFields.TensorDominance
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.ShiftedData
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.CMFields
section
open NumberField Filter Matrix
noncomputable section
namespace AdmissibleField.WhittakerMapDominance
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass IsQuotientOfProduct₂ ClassSubquotientOfProduct Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Q)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct)
open BaseChangeAndInduction.Cv (cv2 cen Pkg)
open CyclicBaseChange.ConverseTheoremDominance (un un_cv2_eq_self exists_quotient_subquotient_of_nonzero_map)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified LineDom)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem sum_map_bind {α β : Type*} (l : List α) (f : α → Multiset β) : (l.map f).sum = (l : Multiset α).bind f := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, ← Multiset.cons_coe]

theorem supp_pkg {D : Multiset (Cl x)} {M : Cl x → Multiset (Cl x × ℕ)} (hs : ∀ a ∈ D, IsUnlinkedSegmentProduct a (M a))
    {l : List (Cl x × ℕ)} (hl : (l : Multiset _) = D.bind M) (hc : ∀ q ∈ l, LocalHarmonicAnalysis.LinkedSegments.Cu q.1) {J : Cl x}
    (hq : IsQuotientOfProduct₂ J (l.map qs)) : supp J = D.bind supp := by
  have e1 : ((l.map qs).map supp).sum = (l : Multiset _).bind AutomorphicTensorProduct.str := by
    rw [List.map_map, ← sum_map_bind]
    exact congrArg List.sum (List.map_congr_left fun q h => AutomorphicTensorProduct.supp_qs_eq_str (hc q h))
  rw [hq.sq.supp, e1, hl, Multiset.bind_assoc]
  exact (Multiset.bind_congr fun a ha => (hs a ha).supp).symm

theorem dim_centre_eq_one_of_unlinked {a : Cl x} {M : Multiset (Cl x × ℕ)} (h : IsUnlinkedSegmentProduct a M) (ps : ∀ c ∈ supp a, dm c = 1) {q} (hq : q ∈ M) :
    dm q.1 = 1 := by
  have m : LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass q.1 (((0 : ℕ) : ℝ) - q.2 / 2) ∈ supp a := by
    rw [h.supp]; exact Multiset.mem_bind.2 ⟨q, hq, AutomorphicTensorProduct.mem_str.2 ⟨0, Nat.zero_le _, rfl⟩⟩
  have d := ps _ m
  obtain ⟨n, σ, c, e⟩ := h.cu q hq
  rw [← e] at d ⊢
  rw [LocalHarmonicAnalysis.GeometricLemma.twistClass_cl, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (AutomorphicRepresentationsGL.Lc.good_tw c.2.1 _)] at d
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card c.2.1]; exact d

theorem dominance_at_place_unramified_lines (h : LineDom) (G : GoodPsi x ψ) {D : Multiset (Cl x)} {n : ℕ} (p : Pkg ψ D n)
    {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ} {a : Fin β'.r → Cl x}
    (gd : ∀ i, ((π' i).tw (zz i)).Good) (e : ∀ i, cl ((π' i).tw (zz i)) = a i) (gn : ∀ i, 0 < dm (a i) ∧ IsGenericClass ψ (a i)) {T}
    (hT : SymplecticTransfer.NzMap (p.f.FamilyWhittakerModel ψ fun i => ((cen (p.c i) : ℝ) : ℂ)) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T)
    (ps : BaseChangeAndInduction.PS (D.bind supp)) (ind : RamifiedProductsRamified (D.bind supp)) :
    CyclicBaseChange.CentresDominated (unramifiedSegments (D.bind CMBaseChange.sg)) (unramifiedSegments ((List.ofFn a : Multiset (Cl x)).bind CMBaseChange.sg)) := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have hm : ∀ c ∈ List.ofFn p.c, ∃ b ∈ D, ∃ q ∈ p.Ms b, c = cv2 q ∧ LocalHarmonicAnalysis.LinkedSegments.Cu q.1 := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨b, hb, q, hq, e⟩ := p.mem i
    exact ⟨b, hb, q, hq, e, (p.isUnlinkedSegmentProduct₂ b hb).cu q hq⟩
  have d' : Dat β' (fun i => (π' i).tw (zz i)) (List.ofFn a) := ⟨gd, congrArg _ (funext e)⟩
  obtain ⟨J, hq, hs⟩ := exists_quotient_subquotient_of_nonzero_map p.f _ p.dat d' hT
  have e1 : ((List.ofFn p.c).map un).map qs = (List.ofFn p.c).map (Q ψ) := by
    rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨_, _, q, _, rfl, cu⟩ := hm c hc
    simp only [Function.comp_apply, un_cv2_eq_self, BaseChangeAndInduction.Cv.segmentClass_convert H cu]
  have hn : ∀ c ∈ List.ofFn p.c, LocalHarmonicAnalysis.GeometricLemma.nx (un c).1 = cen c := fun c hc => by
    obtain ⟨_, _, q, _, rfl, cu⟩ := hm c hc
    rw [un_cv2_eq_self, BaseChangeAndInduction.Cv.centre_convert cu, BaseChangeAndInduction.Cv.exponent_eq_normalizedExponent cu.pos]
  have e3 : (((List.ofFn p.c).map un : List _) : Multiset (Cl x × ℕ)) = D.bind p.Ms := by
    rw [← Multiset.map_coe, p.hc, Multiset.map_map]
    have : (un ∘ cv2 : Cl x × ℕ → Cl x × ℕ) = id := funext un_cv2_eq_self
    rw [this, Multiset.map_id]
  have cl' : ∀ q ∈ (List.ofFn p.c).map un, LocalHarmonicAnalysis.LinkedSegments.Cu q.1 ∧ dm q.1 = 1 := fun q hq => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    obtain ⟨b, hb, q, hq', rfl, cu⟩ := hm c hc
    rw [un_cv2_eq_self]
    exact ⟨cu, dim_centre_eq_one_of_unlinked (p.isUnlinkedSegmentProduct₂ b hb) (fun c m => ps c (Multiset.mem_bind.2 ⟨b, hb, m⟩)) hq'⟩
  have sJ : supp J = D.bind supp := supp_pkg p.isUnlinkedSegmentProduct₂ e3 (fun q hq => (cl' q hq).1) (e1 ▸ hq)
  have r := h x ((List.ofFn p.c).map un) (List.ofFn a) CMBaseChange.sg J cl'
    (List.pairwise_map.2 (p.sorted.imp_of_mem fun {b c} hb hc l => by rwa [hn b hb, hn c hc]))
    (fun b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      exact CMBaseChange.isUnlinkedSegmentProduct_sg_of_GP G (gn i).1 (gn i).2) (e1 ▸ hq) hs (sJ ▸ ind)
  have e2 : (((List.ofFn p.c).map un : List _) : Multiset (Cl x × ℕ)) = D.bind CMBaseChange.sg :=
    e3.trans (Multiset.bind_congr fun b hb => (CMBaseChange.sg_eq_of_isUnlinkedSegmentProduct (p.isUnlinkedSegmentProduct₂ b hb)).symm)
  rwa [e2] at r

end AdmissibleField.WhittakerMapDominance
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace AdmissibleField.WhittakerMapDominance
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (ψv)
open BaseChangeAndInduction BaseChangeAndInduction.Cv
open CyclicBaseChange.ConverseTheoremDominance (hg_add members_split)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified LineDom)

open scoped Classical in
theorem unramifiedPart_add {x : Pt} (M N : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl x × ℕ)) : unramifiedSegments (M + N) = unramifiedSegments M + unramifiedSegments N := Multiset.filter_add _ _ _

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}

theorem pad_unr (v : AutomorphicTensorProduct.Pl k) (A : ℕ → ℝ) (p : ℕ) : ∀ a ∈ pads v A p, IsUnramifiedCharacterClass a ∧ dm a = 1 := fun a ha => by
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ha
  exact ⟨⟨_, rfl⟩, BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont _)⟩

theorem ps_pad (v : AutomorphicTensorProduct.Pl k) (A : ℕ → ℝ) (p : ℕ) {D : Multiset (Cl (ptV k v))} (ps : PS (D.bind supp)) :
    PS ((D + pads v A p).bind supp) := fun a ha => by
  rw [Multiset.add_bind, pads_supp, Multiset.mem_add] at ha
  exact ha.elim (ps a) fun h => (pad_unr v A p a h).2

open scoped Classical in
theorem ramifiedProductsRamified_add_pads (v : AutomorphicTensorProduct.Pl k) (A : ℕ → ℝ) (p : ℕ) {D : Multiset (Cl (ptV k v))} (ind : RamifiedProductsRamified (D.bind supp)) :
    RamifiedProductsRamified ((D + pads v A p).bind supp) := fun T hT => by
  have e : (pads v A p).filter (¬ IsUnramifiedCharacterClass ·) = 0 :=
    Multiset.filter_eq_nil.2 fun a ha => not_not.2 (pad_unr v A p a ha).1
  rw [Multiset.add_bind, pads_supp, Multiset.filter_add, e, add_zero] at hT
  exact ind T hT

theorem conclusion_and_unramified_line_dominance (h : LineDom) (Gl : BaseChangeAndInduction.Glob) (Ex : BaseChangeAndInduction.LocalExponentBounds) {n p : ℕ} (hn : 1 ≤ n) {φ : CD S n} {b : ℝ} (hb : φ.Bd b)
    {A : ℕ → ℝ} {L : ℝ} (hL : 2 ≤ L) (hR : ((n + p : ℕ) : ℝ) / 2 + 1 ≤ L) (gA : ∀ j < p, b + L < A j)
    (gAA : ∀ j < p, ∀ j' < p, j ≠ j' → L < |A j - A j'|) [IsCMField k] {b0 : ℝ}
    (hb0 : ∀ v i, |cen ((pk (paddedConverseDatum φ A p) v).c i)| ≤ b0) (C : UnitaryConverseTheorem.Concl (datum (paddedConverseDatum φ A p) b0 hb0).P) :
    ∃ B : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.rank B = n ∧ φ.Concl B ∧ ∀ v ∉ S, PS ((φ.D v).bind supp) → RamifiedProductsRamified ((φ.D v).bind supp) →
      CyclicBaseChange.CentresDominated (unramifiedSegments ((φ.D v).bind CMBaseChange.sg)) (unramifiedSegments (CMBaseChange.isobaricSegments B v)) := by
  obtain ⟨l', ρ, z, hu, hT⟩ := C
  have hs : ∀ v ∉ S, (φ.D v + pads v A p).bind supp = ∑ i, supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun v hv => by
    obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    rw [← paddedConverseDatum_local_eq_add]; exact members_supp Gl _ hb0 l' ρ z ⟨v, hv⟩ h
  obtain ⟨J, rk, hJ⟩ := pad_removal Gl Ex hb hL hR gA gAA l' ρ z hu hs
  have ps := lev_pos l'
  have tc : ∀ v i, AutomorphicTensorProduct.localComponentClass ((ρ i).twAbs (z i)) v = tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v) := fun v i =>
    (Gl k _ (ρ i) v (ps i)).2.2.2.2.2.2.1 (z i)
  refine ⟨J.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ps i), ?_, fun v hv => ⟨?_, fun un => ?_, fun un => ?_⟩, fun v hv pS ind => ?_⟩
  · rw [AutomorphicTensorProduct.rank, Multiset.map_map]; exact rk
  · rw [AutomorphicTensorProduct.isobaricSupport, Multiset.bind_map, (hJ v hv).1]
    exact Finset.sum_congr rfl fun i _ => congrArg supp (tc v i)
  · obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have U := (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).unr G fun a ha => by
      rw [paddedConverseDatum_local_eq_add, Multiset.mem_add] at ha
      exact ha.elim (un a) fun ha => let ⟨j, _, e⟩ := Multiset.mem_map.1 ha; ⟨_, e.symm⟩
    have s := spherical_of_nonzero_whittaker_map (x := ptV k v) G _ _ U (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).anti h i
    have s' := AutomorphicRepresentationsGL.Lc.sph_tw (x := ptV k v) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s) (z i)
    exact AutomorphicRepresentationsGL.Red.sph_iso (x := ptV k v) (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_tw (Gl k _ (ρ i) v (ps i)).1 _)
      (Gl k _ ((ρ i).twAbs (z i)) v (ps i)).1 ((tc v i).trans (BaseChangeAndInduction.tw_nu (x := ptV k v) _ _)).symm) s'
  · obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have gd := fun i => AutomorphicRepresentationsGL.Lc.good_reidx (l'.e i).toEquiv (Gl k _ (ρ i) v (ps i)).1
    have gn : ∀ i, 0 < dm (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) ∧ IsGenericClass (ψv v) (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun i =>
      ⟨(dim_twist_localComponentClass Gl l' ρ z v i).symm ▸ ps i, (Gl k _ (ρ i) v (ps i)).2.2.2.2.1.tw (BaseChangeAndInduction.nu_cont _)⟩
    have irr := irr_members (x := ptV k v) G gd (member_cl l' ρ z v) gn fun i => by
      by_cases hi : i ∈ J
      · left; rw [← tc]
        exact AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global Gl Ex k (AutomorphicTensorProduct.cf _ (ps i)) v (un _ (Multiset.mem_map_of_mem _ hi))
      · obtain ⟨j, hj, e⟩ := (hJ v hv).2 i hi
        rw [e]
        refine .inr ⟨BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _), fun i' d hd ne => ?_⟩
        have := (pad_far hb hL gA gAA hv hj).2 d (by rw [hs v hv]; exact Multiset.mem_sum.2 ⟨i', Finset.mem_univ _, hd⟩) ne
        rw [exponent_character_nu_neg, sub_neg_eq_add]; linarith
    have := (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).irrM G (by omega) gd (fun i => (member_cl l' ρ z v i).symm ▸ (gn i).2) irr h
    exact AutomorphicTensorProduct.irreducible_multiset_mono G ((paddedConverseDatum φ A p).gen v hv).1 this (by rw [paddedConverseDatum_local_eq_add]; exact Multiset.le_add_right _ _)
  · obtain ⟨T, hh⟩ := hT ⟨v, hv⟩
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have gd := fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_reidx (l'.e i).toEquiv (Gl k _ (ρ i) v (ps i)).1) (z i)
    have gn : ∀ i, 0 < dm (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) ∧ IsGenericClass (ψv v) (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun i =>
      ⟨(dim_twist_localComponentClass Gl l' ρ z v i).symm ▸ ps i, (Gl k _ (ρ i) v (ps i)).2.2.2.2.1.tw (BaseChangeAndInduction.nu_cont _)⟩
    have d := dominance_at_place_unramified_lines h G (pk (paddedConverseDatum φ A p) ⟨v, hv⟩) gd (member_cl l' ρ z v) gn hh
      (by rw [paddedConverseDatum_local_eq_add]; exact ps_pad v A p pS) (by rw [paddedConverseDatum_local_eq_add]; exact ramifiedProductsRamified_add_pads v A p ind)
    have e := members_split J (fun i => tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) (hs v hv) (pads_supp v A p) (hJ v hv).1
      fun i hi => by
        obtain ⟨j, -, e⟩ := (hJ v hv).2 i hi
        simp only [e]; exact LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _))
    have e' : CMBaseChange.isobaricSegments (J.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ps i)) v =
        (J.val.map fun i => tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)).bind CMBaseChange.sg := by
      rw [CMBaseChange.isobaricSegments, AutomorphicTensorProduct.isobaricLocalClasses, Multiset.map_map]
      exact congrArg (fun M => Multiset.bind M CMBaseChange.sg) (Multiset.map_congr rfl fun i _ => tc v i)
    intro θ
    have d := d θ
    rw [paddedConverseDatum_local_eq_add, ← Fin.univ_val_map, e, Multiset.add_bind, Multiset.add_bind, unramifiedPart_add, unramifiedPart_add, hg_add, hg_add] at d
    rw [e']; linarith

end AdmissibleField.WhittakerMapDominance
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace AdmissibleField.WhittakerMapDominance
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicTensorProduct (ψv)
open BaseChangeAndInduction BaseChangeAndInduction.Cv
open AdmissibleField.UnramifiedLineDominance (LineDom)

theorem converse_theorem_line_dominance_of_inputs (h : LineDom) (Cv : AutomorphicTensorProduct.Conv) (Gl : Glob) (Ex : LocalExponentBounds) (PN : PadNice) (EF : EpsFin) : AdmissibleField.In.ConvL := by
  intro k _ _ m n T b x₀ hU h1 hnm hp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnm
  set L : ℝ := ((n + p : ℕ) : ℝ) / 2 + 2
  have L2 : 2 ≤ L := by have : (0 : ℝ) ≤ ((n + p : ℕ) : ℝ) / 2 := by positivity
                        simp only [L]; linarith
  set c : ℝ := |b| + L + 1
  have c0 : L < c := by have := abs_nonneg b; simp only [c]; linarith
  let A : ℕ → ℝ := fun j => c * (j + 1)
  have Ac : ∀ j, c ≤ A j := fun j => le_mul_of_one_le_right (by linarith) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have A0 : ∀ j, 0 ≤ A j := fun j => by have := Ac j; linarith
  set X : ℝ := ∑ j ∈ Finset.range p, (A j + 2)
  have X0 : 0 ≤ X := Finset.sum_nonneg fun j _ => by linarith [A0 j]
  have hb := abs_nonneg b
  have hx := abs_nonneg x₀
  obtain ⟨κ0, hκ⟩ := Cv k (n + p) T (|b| + |x₀| + X) hU (by omega) hp (by linarith)
  refine ⟨κ0, fun l hl φ bd nice => ?_⟩
  have bd' : (paddedConverseDatum φ A p).Bd (|b| + |x₀| + X) := paddedConverseDatum_exponent_bound bd A p (by linarith [le_abs_self b]) fun j hj => by
    have : A j + 2 ≤ X := Finset.single_le_sum (f := fun j => A j + 2) (fun j _ => by linarith [A0 j]) (Finset.mem_range.2 hj)
    rw [abs_of_nonneg (A0 j)]; linarith
  refine conclusion_and_unramified_line_dominance h Gl Ex h1 bd L2 (by simp only [L]; linarith) (fun j _ => ?_) (fun j _ j' _ ne => ?_) (abs_segmentCentre_le bd')
    (hκ l hl _ (nice_of Gl _ (by linarith) _ (nice_paddedConverseDatum EF PN hU (by omega) hp nice A A0 p)))
  · have := Ac j; have := le_abs_self b; simp only [c] at *; linarith
  · have e : A j - A j' = c * ((j - j' : ℤ) : ℝ) := by simp only [A]; push_cast; ring
    have : (1 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
      have h : (1 : ℤ) ≤ |(j : ℤ) - j'| := Int.one_le_abs (by omega)
      rw [← Int.cast_abs]; exact_mod_cast h
    rw [e, abs_mul, abs_of_pos (by linarith)]
    exact c0.trans_le (le_mul_of_one_le_right (by linarith) this)
end AdmissibleField.WhittakerMapDominance
namespace AdmissibleField
open RankinSelbergTheory.Main BaseChangeAndInduction.Main in
theorem converse_theorem_of_lineDominance (h : AdmissibleField.UnramifiedLineDominance.LineDom) : AdmissibleField.In.ConvL :=
  WhittakerMapDominance.converse_theorem_line_dominance_of_inputs h (UnitaryConverseTheorem.convergence_of_unitaryLift (UnitaryBaseChange.uLift isobaricStrongMultiplicityOne_holds₂ glob ms h2)) glob exponentBounds_holds
    (BaseChangeAndInduction.padNice glob sha part ent localFactorsHaveNoPoles_holds fe twistComponentsAgree_holds) (BaseChangeAndInduction.epsFin glob sha)
end AdmissibleField
end
end
