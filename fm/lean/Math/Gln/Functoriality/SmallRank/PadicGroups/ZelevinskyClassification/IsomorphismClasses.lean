import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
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
def st (x : Pt) : Setoid (Σ n, Rp (GLv (Fin n) x.v)) := ⟨fun a b => ∃ e : Fin b.1 ≃ Fin a.1, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e a.2) b.2,
  fun a => ⟨.refl _, reidx_perm_iso _ _⟩, fun ⟨e, h⟩ => ⟨e.symm, tr (iso_reidx_of_iso _ (sy h)) (reidx_reidx_iso _ _ _)⟩,
  fun ⟨e, h⟩ ⟨f, k⟩ => ⟨f.trans e, tr (sy (rx2 e f _ _)) (tr (iso_reidx_of_iso f h) k)⟩⟩
def Cl (x : Pt) : Type 1 := Quotient (st x)
def cl (ρ : Rp (GLv ι x.v)) : Cl x := Quotient.mk (st x) ⟨_, reindexToFin ρ⟩
theorem cl_eq {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} : cl ρ = cl ρ' ↔ ∃ e : ι' ≃ ι, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ρ) ρ' :=
  ⟨fun h => let ⟨e, h⟩ := Quotient.exact h
    ⟨((Fintype.equivFin ι').trans e).trans (Fintype.equivFin ι).symm, tr (sy (tr (rx2 e (Fintype.equivFin ι') ((Fintype.equivFin ι').trans e) _)
      (rx2 _ _ _ _))) (tr (iso_reidx_of_iso _ h) (reidx_reidx_iso _ _ _))⟩, fun ⟨e, h⟩ => Quotient.sound (AutomorphicRepresentationsGL.ZelevinskyClassification.exists_reindexToFin_iso e h)⟩
theorem class_reindex (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (_ : ρ.Good) : cl (reidx e ρ) = cl ρ := (cl_eq.2 ⟨e, RIso.refl⟩).symm
theorem cl_eq_of_rIso {ρ ρ' : Rp (GLv ι x.v)} (_ : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : cl ρ = cl ρ' := cl_eq.2 ⟨.refl _, tr (reidx_perm_iso _ _) e⟩
theorem iso_of_class_eq₂ {ρ ρ' : Rp (GLv ι x.v)} (_ : ρ.Good) (_ : ρ'.Good) (e : cl ρ = cl ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  let ⟨e, h⟩ := cl_eq.1 e; tr (sy (reidx_perm_iso e _)) h
theorem good_cl {ρ : Rp (GLv ι x.v)} {ρ' : Rp (GLv ι' x.v)} (e : cl ρ = cl ρ') (g : ρ.Good) : ρ'.Good :=
  let ⟨e, h⟩ := cl_eq.1 e; AutomorphicRepresentationsGL.CM.good_iso (sy h) (good_reidx _ g)
open Classical in
def dm (φ : Cl x) : ℕ := if φ.out.2.Good then φ.out.1 else 0
theorem cl_mk (a : Σ n, Rp (GLv (Fin n) x.v)) : cl a.2 = Quotient.mk (st x) a :=
  Quotient.sound (s := st x) ⟨Fintype.equivFin _, reidx_reidx_iso (Fintype.equivFin _).symm (Fintype.equivFin _) a.2⟩
theorem cl_out (φ : Cl x) : cl φ.out.2 = φ := (cl_mk _).trans (Quotient.out_eq φ)
theorem dm_class_eq_card {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : dm (cl ρ) = Fintype.card ι := by
  have e := cl_out (cl ρ)
  rw [dm, if_pos (good_cl e.symm g)]
  obtain ⟨f, -⟩ := cl_eq.1 e
  simpa using (Fintype.card_congr f).symm
theorem cl_surj (ι : Type) [Fintype ι] [DecidableEq ι] (φ : Cl x) (h : 0 < dm φ) (e : dm φ = Fintype.card ι) :
    ∃ ρ : Rp (GLv ι x.v), ρ.Good ∧ cl ρ = φ := by
  unfold dm at h e
  split_ifs at h e with g
  · exact ⟨_, good_reidx (Fintype.equivFinOfCardEq e.symm) g, (class_reindex _ g).trans (cl_out φ)⟩
  · exact (h.false).elim
def Dat (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (L : List (Cl x)) : Prop :=
  (∀ i, (π i).Good) ∧ List.ofFn (fun i => cl (π i)) = L
def ClassProductRelation (q : ∀ {n} (β : Blocks n), (∀ i, Rp (GLv (β.B i) x.v)) → Rp (GLv (Fin n) x.v) → Prop) (φ : Cl x) (L : List (Cl x)) : Prop :=
  ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : Blocks n) (π : _), ρ.Good ∧ cl ρ = φ ∧ Dat β π L ∧ q β π ρ
abbrev ClassEmbedsInProduct : Cl x → List (Cl x) → Prop := ClassProductRelation fun β π ρ => Emb (ParabolicInducedSpace β π 0) ρ
abbrev ClassSubquotientOfProduct : Cl x → List (Cl x) → Prop := ClassProductRelation fun β π ρ => AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ
abbrev IsQuotientOfProduct₂ : Cl x → List (Cl x) → Prop := ClassProductRelation fun β π ρ => Quo (ParabolicInducedSpace β π 0) ρ
theorem ClassEmbedsInProduct.sq {φ : Cl x} {L} : ClassEmbedsInProduct φ L → ClassSubquotientOfProduct φ L := fun ⟨n, ρ, β, π, a, b, c, d⟩ => ⟨n, ρ, β, π, a, b, c, d.subquotient_of_embedding⟩
theorem IsQuotientOfProduct₂.sq {φ : Cl x} {L} : IsQuotientOfProduct₂ φ L → ClassSubquotientOfProduct φ L := fun ⟨n, ρ, β, π, a, b, c, d⟩ =>
  ⟨n, ρ, β, π, a, b, c, subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) d⟩
theorem blocks_list {α : Type*} (l : List α) (d : α → ℕ) (hd : ∀ a ∈ l, 0 < d a) (hn : (l.map d).sum = n) :
    ∃ (β : Blocks n) (a : Fin β.r → α), List.ofFn a = l ∧ ∀ i, Fintype.card (β.B i) = d (a i) := by
  classical
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin l.length)) (fun i => d l[i]) (fun i => -(i : ℝ))
    (fun i _ => hd _ (by simp)) (by rw [← hn, Fin.univ_val_map, Multiset.sum_coe, ← List.ofFn_getElem_eq_map]; rfl)
  have : List.ofFn a = List.finRange l.length := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_ofFn.2 fun i j h => by simpa using m h.le)
      (List.pairwise_le_finRange _) (Multiset.coe_eq_coe.1 ?_)
    rw [← Fin.univ_val_map, ← AutomorphicComparison.sum_sing, ← e]; rfl
  exact ⟨β, fun i => l[a i], by rw [show (fun i => l[a i]) = (fun j : Fin l.length => l[j]) ∘ a from rfl, ← List.map_ofFn, this]; simp, c⟩
theorem ofFn_refinement_eq_flatten {β : Blocks n} {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o f} (R : Ref e β' γ o f)
    {α : Type*} (g : ∀ i, Fin (β' i).r → α) : List.ofFn (fun k => g (o k).1 (o k).2) = (List.ofFn fun i => List.ofFn (g i)).flatten := by
  classical
  have : List.ofFn o = (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i, Fin (β' i).r)).flatten := by
    have p2 : (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i, Fin (β' i).r)).flatten.Pairwise fun a b => o.symm a < o.symm b := by
      simp only [List.pairwise_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
      exact ⟨fun i a b h => by rw [R.h2, o.apply_symm_apply, o.apply_symm_apply]; exact .inr ⟨rfl, h⟩,
        fun i j h _ _ => by rw [R.h2, o.apply_symm_apply, o.apply_symm_apply]; exact .inl h⟩
    have p1 : (List.ofFn o).Pairwise fun a b => o.symm a < o.symm b := List.pairwise_ofFn.2 fun i j h => by simpa using h
    refine List.Perm.eq_of_pairwise (fun a b _ _ h k => (h.not_gt k).elim) p1 p2 ((List.perm_ext_iff_of_nodup
      (p1.imp fun h e => by simp [e] at h) (p2.imp fun h e => by simp [e] at h)).2 fun a => ?_)
    simp only [List.mem_flatten, List.mem_ofFn]
    exact iff_of_true (o.surjective a) ⟨_, ⟨a.1, rfl⟩, by simp⟩
  have := congrArg (List.map fun k => g k.1 k.2) this
  simpa [List.map_ofFn, List.map_flatten, Function.comp_def] using this
variable {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {L : List (Cl x)} {φ : Cl x}
theorem Dat.sum (h : Dat β π L) : (L.map dm).sum = n := by
  rw [← h.2, List.map_ofFn, List.sum_ofFn]; exact (Finset.sum_congr rfl fun i _ => dm_class_eq_card (h.1 i)).trans (sum_card β)
theorem Dat.pos (h : Dat β π L) : ∀ a ∈ L, 0 < dm a := by
  rw [← h.2, List.forall_mem_ofFn_iff]; intro i; rw [dm_class_eq_card (h.1 i)]; exact Fintype.card_pos_iff.2 (ne_B β i)
theorem exists_dat (h : ∀ a ∈ L, 0 < dm a) (hn : (L.map dm).sum = n) : ∃ (β : Blocks n) (π : _), Dat β π L := by
  obtain ⟨β, a, e, c⟩ := blocks_list L dm h hn
  choose π g hπ using fun i => cl_surj (β.B i) (a i) (h _ (e ▸ List.mem_ofFn.2 ⟨i, rfl⟩)) (c i).symm
  exact ⟨β, π, g, by simp only [hπ, e]⟩
theorem Dat.le (h : Dat β π L) (h' : Dat β' π' L) : EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace β' π' 0) := by
  have e := h.2.trans h'.2.symm
  obtain ⟨r, b, m, s⟩ := β
  obtain ⟨r', b', m', s'⟩ := β'
  obtain rfl : r = r' := by simpa using congrArg List.length e
  have e := congrFun (List.ofFn_injective e)
  have f := fun i => Fintype.equivOfCardEq ((dm_class_eq_card (h.1 i)).symm.trans (e i ▸ dm_class_eq_card (h'.1 i)))
  have k : b = b' ∘ Equiv.ofFiberEquiv f := funext fun a => (Equiv.ofFiberEquiv_map f a).symm
  obtain rfl : b = b' := k.trans (Tuple.unique_monotone (τ := 1) (k ▸ m) m')
  exact le_iso fun i => iso_of_class_eq₂ (h.1 i) (h'.1 i) (e i)
theorem ClassProductRelation.dim {q} : ClassProductRelation q φ L → dm φ = (L.map dm).sum ∧ ∀ a ∈ L, 0 < dm a := fun ⟨n, ρ, β, π, a, b, c, _⟩ =>
  ⟨by rw [← b, dm_class_eq_card a, c.sum , Fintype.card_fin], c.pos ⟩
theorem ClassEmbedsInProduct.any {ρ} (g : Rp.Good ρ) (d : Dat β π L) : ClassEmbedsInProduct (cl ρ) L → Emb (ParabolicInducedSpace β π 0) ρ := fun ⟨m, ρ', β', π', a, b, c, e⟩ => by
  obtain rfl : m = n := (c.sum ).symm.trans (d.sum )
  exact emb_iso (emb_le (c.le d) e) (iso_of_class_eq₂ a g b)
theorem ClassSubquotientOfProduct.any {ρ} (g : Rp.Good ρ) (d : Dat β π L) : ClassSubquotientOfProduct (cl ρ) L → AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ := fun ⟨m, ρ', β', π', a, b, c, e⟩ => by
  obtain rfl : m = n := (c.sum ).symm.trans (d.sum )
  exact subquotient_of_iso ((c.le d).subquotient_mono e) (iso_of_class_eq₂ a g b)
theorem exists_class_embeds_product (h : ∀ a ∈ L, 0 < dm a) : ∃ φ, ClassEmbedsInProduct φ L :=
  let ⟨β, π, d⟩ := exists_dat h rfl
  let ⟨ρ, a, b⟩ := exists_sub d.1
  ⟨_, _, ρ, β, π, a, rfl, d, b⟩
theorem self_aux (h : 0 < dm φ) : ClassEmbedsInProduct φ [φ] ∧ ∀ φ', ClassSubquotientOfProduct φ' [φ] → φ' = φ := by
  obtain ⟨ρ, g, e⟩ := cl_surj (Fin (dm φ)) φ h (by simp)
  obtain ⟨β, f, hr, T, a, b⟩ := one_blk h g
  have d : Dat β (fun i => reidx (f i) ρ) [φ] := ⟨fun i => good_reidx _ g, by
    simp only [class_reindex _ g, e, List.ofFn_const, hr]; rfl⟩
  refine ⟨⟨_, ρ, β, _, g, e, d, (emb_of _).2 ⟨T, a, b.1⟩⟩, ?_⟩
  rintro _ ⟨m, ρ', β', π', g', rfl, c, s⟩
  obtain rfl : m = dm φ := by simpa using (c.sum ).symm
  exact ((cl_eq_of_rIso g (sq_iso g g' (SubQ.trans ⟨⊤, T, inv_top, by simpa [LinearMap.range_eq_top] using b.2, a⟩
    ((sq_iff _).1 ((c.le d).subquotient_mono s))))).symm).trans e
theorem productDatum_refinement_flatten {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o f} (R : Ref e β' γ o f)
    {σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)} {M : Fin β.r → List (Cl x)} (h : ∀ i, Dat (β' i) (σ i) (M i)) :
    Dat γ (fl f σ) (List.ofFn M).flatten := ⟨fun k => good_reidx _ ((h _).1 _), by
  simp only [class_reindex _ ((h _).1 _)]
  rw [ofFn_refinement_eq_flatten R fun i j => cl (σ i j)]; simp only [(h _).2]⟩
theorem fam (g : ∀ i, (π i).Good) {M : Fin β.r → List (Cl x)} (h : ∀ i, ClassEmbedsInProduct (cl (π i)) (M i)) :
    ∃ (β' : ∀ i, Blocks (Fintype.card (β.B i))) (σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)), (∀ i, Dat (β' i) (σ i) (M i)) ∧
      ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (reidx (monoEquivOfFin (β.B i) rfl).toEquiv (π i)) := by
  choose β' σ d using fun i => exists_dat ((h i).dim ).2 (((h i).dim ).1.symm.trans (dm_class_eq_card (g i)))
  exact ⟨β', σ, d, fun i => ClassEmbedsInProduct.any (good_reidx _ (g i)) (d i) (by rw [class_reindex _ (g i)]; exact h i)⟩
theorem Dat.stage (d : Dat β π L) {Ms} (h : List.Forall₂ ClassEmbedsInProduct L Ms) :
    ∃ (γ : Blocks n) (σ : _), Dat γ σ Ms.flatten ∧ EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ σ 0) := by
  obtain ⟨g, rfl⟩ := d
  obtain ⟨M, rfl⟩ : ∃ M : Fin β.r → _, List.ofFn M = Ms := ⟨fun i => Ms[i.val]'(by simp [← h.length_eq]), List.ext_getElem
    (by simp [← h.length_eq]) (by simp)⟩
  obtain ⟨β', σ, d, e⟩ := fam g (M := M) fun i => by simpa using h.get (i := i) (by simp) (by simp)
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨Q, Q0, hQ⟩ := R.stage σ g e
  obtain ⟨S, a, -, c⟩ := R.le g Q0 hQ
  exact ⟨γ, _, productDatum_refinement_flatten R d, Q.compLeft _, fun φ h => (show Q.compLeft _ φ = S ⟨φ, h⟩ from funext fun g => (a ⟨φ, h⟩ g).symm) ▸ (S _).2,
    fun φ h e => congrArg Subtype.val (c (a₁ := ⟨φ, h⟩) (a₂ := 0) (Subtype.ext (funext fun g => (a _ g).trans (by simpa using congrFun e g)))),
    fun _ _ => rfl⟩
theorem ClassEmbedsInProduct.stage {Ms} (h : List.Forall₂ ClassEmbedsInProduct L Ms) : ClassEmbedsInProduct φ L → ClassEmbedsInProduct φ Ms.flatten := fun ⟨n, ρ, _, _, a, b, c, e⟩ =>
  let ⟨γ, σ, d, l⟩ := c.stage h; ⟨n, ρ, γ, σ, a, b, d, emb_le l e⟩
theorem ClassSubquotientOfProduct.stage {Ms} (h : List.Forall₂ ClassEmbedsInProduct L Ms) : ClassSubquotientOfProduct φ L → ClassSubquotientOfProduct φ Ms.flatten := fun ⟨n, ρ, _, _, a, b, c, e⟩ =>
  let ⟨γ, σ, d, l⟩ := c.stage h; ⟨n, ρ, γ, σ, a, b, d, l.subquotient_mono e⟩
theorem ClassEmbedsInProduct.coarsen {Ms : List (List (Cl x))} (ne : ∀ M ∈ Ms, M ≠ []) (h : ClassEmbedsInProduct φ Ms.flatten) : ∃ L, List.Forall₂ ClassSubquotientOfProduct L Ms ∧ ClassEmbedsInProduct φ L := by
  have p := (h.dim ).2
  obtain ⟨n, ρ, γ', π', g, rfl, d, e⟩ := id h
  obtain ⟨β, M, rfl, c⟩ := blocks_list (n := n) Ms (fun M => (M.map dm).sum) (fun M hM => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ne M hM)
    exact (p a (List.mem_flatten.2 ⟨M, hM, ha⟩)).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem ha)))
    (by rw [← d.sum , List.map_flatten, List.sum_flatten, List.map_map]; rfl)
  choose β' σ d' using fun i => exists_dat (L := M i) (fun a ha => p a (List.mem_flatten.2 ⟨_, by simp, ha⟩)) (c i).symm
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨α, gα, a, b⟩ := R.coarsen (fun i => (d' i).1) g (ClassEmbedsInProduct.any g (productDatum_refinement_flatten R d') h)
  refine ⟨_, List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩, n, ρ, β, α, g, rfl, ⟨gα, rfl⟩, a⟩
  simp only [List.get_ofFn]
  exact ⟨_, _, _, _, good_reidx _ (gα _), class_reindex _ (gα _), d' _, b _⟩
theorem forall2_embeds_singleton (h : ∀ a ∈ L, 0 < dm a) : List.Forall₂ ClassEmbedsInProduct L (L.map fun a => [a]) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha => (self_aux (h a ha)).1)
theorem ClassEmbedsInProduct.ins {A B M : List (Cl x)} {ψ} (h : ClassEmbedsInProduct φ (A ++ ψ :: B)) (k : ClassEmbedsInProduct ψ M) : ClassEmbedsInProduct φ (A ++ M ++ B) := by
  have p := (h.dim ).2
  have := h.stage (List.rel_append (forall2_embeds_singleton fun a ha => p a (by simp [ha])) (.cons k (forall2_embeds_singleton fun a ha => p a (by simp [ha]))))
  simpa [← List.flatMap_def] using this
theorem ClassEmbedsInProduct.grp {A B M : List (Cl x)} (h : ClassEmbedsInProduct φ (A ++ M ++ B)) (ne : M ≠ []) : ∃ ψ, ClassSubquotientOfProduct ψ M ∧ ClassEmbedsInProduct φ (A ++ ψ :: B) := by
  have p := (h.dim ).2
  obtain ⟨L, a, b⟩ := ClassEmbedsInProduct.coarsen (φ := φ) (Ms := A.map (fun a => [a]) ++ M :: B.map fun a => [a]) (by simp [ne]; grind)
    (by simpa [← List.flatMap_def] using h)
  have k : ∀ {L A : List (Cl x)}, (∀ a ∈ A, 0 < dm a) → List.Forall₂ ClassSubquotientOfProduct L (A.map fun a => [a]) → L = A := fun {L A} p h =>
    List.forall₂_eq_eq_eq.le _ _ ((List.forall₂_and_left _ _).2 ⟨p, (List.forall₂_map_right_iff.1 h).flip⟩ |>.imp
      (fun a b h => ((self_aux h.1).2 _ h.2).symm)) |>.symm
  have a1 := List.forall₂_take_append _ _ _ a
  have a2 := List.forall₂_drop_append _ _ _ a
  rw [← List.take_append_drop (A.map fun a => [a]).length L, k (fun a ha => p a (by simp [ha])) a1] at b
  obtain ⟨ψ, L', c, d, e⟩ := List.forall₂_cons_right_iff.1 a2
  exact ⟨ψ, c, by rwa [e, k (fun a ha => p a (by simp [ha])) d] at b⟩

end LocalHarmonicAnalysis.LinkedSegments
