import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ParameterListCalculus
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {r : RecFun x}
structure Rc (x : Pt) (r : RecFun x) : Prop where
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → r ι ρ = r ι ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ, Rp.Good ρ → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (φ : Par x), parameterDim φ = Fintype.card ι → ∃ ρ, Rp.Good ρ ∧ r ι ρ = φ
theorem Rc.rec_eq_of_iso (P : Rc x r) {ρ ρ' : Rp (GLv ι x.v)} (h : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : r ι ρ = r ι ρ' :=
  P.iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : AutomorphicRepresentationsGL.Lc.rx (.refl ι) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
theorem Rc.rx (P : Rc x r) (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : r ι' (reidx e ρ) = r ι ρ :=
  (P.iso ι ι' e ρ _ h AutomorphicRepresentationsGL.Lc.RIso.refl).symm
variable (P : Rc x r)
include P
theorem dim_rec_eq_card {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : parameterDim (r _ ρ) = Fintype.card ι := P.dim _ ρ g
theorem iso_of_rec_eq {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (g' : ρ'.Good) (e : r _ ρ = r _ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  P.inj _ ρ ρ' g g' e
variable {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {L : List (Par x)} {φ : Par x}
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Dat.sum_dimP_eq_rank (h : Dat r β π L) : (L.map parameterDim).sum = n := by
  rw [← h.2, List.map_ofFn, List.sum_ofFn]; exact (Finset.sum_congr rfl fun i _ => dim_rec_eq_card P (h.1 i)).trans (sum_card β)
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Dat.dimP_pos_of_mem (h : Dat r β π L) : ∀ a ∈ L, 0 < parameterDim a := by
  rw [← h.2, List.forall_mem_ofFn_iff]; intro i; rw [dim_rec_eq_card P (h.1 i)]; exact Fintype.card_pos_iff.2 (ne_B β i)
theorem exists_dat (h : ∀ a ∈ L, 0 < parameterDim a) (hn : (L.map parameterDim).sum = n) : ∃ (β : Blocks n) (π : _), Dat r β π L := by
  obtain ⟨β, a, e, c⟩ := blocks_list L parameterDim h hn
  choose π g hπ using fun i => P.surj (β.B i) (a i) (c i).symm
  exact ⟨β, π, g, by simp only [hπ, e]⟩
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Dat.leW (h : Dat r β π L) (h' : Dat r β' π' L) : EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace β' π' 0) := by
  have e := h.2.trans h'.2.symm
  obtain ⟨r, b, m, s⟩ := β
  obtain ⟨r', b', m', s'⟩ := β'
  obtain rfl : r = r' := by simpa using congrArg List.length e
  have e := congrFun (List.ofFn_injective e)
  have f := fun i => Fintype.equivOfCardEq ((dim_rec_eq_card P (h.1 i)).symm.trans (e i ▸ dim_rec_eq_card P (h'.1 i)))
  have k : b = b' ∘ Equiv.ofFiberEquiv f := funext fun a => (Equiv.ofFiberEquiv_map f a).symm
  obtain rfl : b = b' := k.trans (Tuple.unique_monotone (τ := 1) (k ▸ m) m')
  exact le_iso fun i => iso_of_rec_eq P (h.1 i) (h'.1 i) (e i)
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.InducedParameterRelation.dimP_eq_sum_and_pos {q} : InducedParameterRelation r q φ L → parameterDim φ = (L.map parameterDim).sum ∧ ∀ a ∈ L, 0 < parameterDim a := fun ⟨n, ρ, β, π, a, b, c, _⟩ =>
  ⟨by rw [← b, dim_rec_eq_card P a, c.sum_dimP_eq_rank P, Fintype.card_fin], c.dimP_pos_of_mem P⟩
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.embedding_induced_of_listEmbedding {ρ} (g : Rp.Good ρ) (d : Dat r β π L) : EmbedsInInducedParameters r (r _ ρ) L → Emb (ParabolicInducedSpace β π 0) ρ := fun ⟨m, ρ', β', π', a, b, c, e⟩ => by
  obtain rfl : m = n := (c.sum_dimP_eq_rank P).symm.trans (d.sum_dimP_eq_rank P)
  exact emb_iso (emb_le (c.leW P d) e) (iso_of_rec_eq P a g b)
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SubquotientOfInducedParameters.subquotient_induced_of_listSubquotient {ρ} (g : Rp.Good ρ) (d : Dat r β π L) : SubquotientOfInducedParameters r (r _ ρ) L → AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ := fun ⟨m, ρ', β', π', a, b, c, e⟩ => by
  obtain rfl : m = n := (c.sum_dimP_eq_rank P).symm.trans (d.sum_dimP_eq_rank P)
  exact subquotient_of_iso ((c.leW P d).subquotient_mono e) (iso_of_rec_eq P a g b)
theorem exists_listEmbedding (h : ∀ a ∈ L, 0 < parameterDim a) : ∃ φ, EmbedsInInducedParameters r φ L :=
  let ⟨β, π, d⟩ := exists_dat P h rfl
  let ⟨ρ, a, b⟩ := exists_sub d.1
  ⟨_, _, ρ, β, π, a, rfl, d, b⟩
theorem self_aux (h : 0 < parameterDim φ) : EmbedsInInducedParameters r φ [φ] ∧ ∀ φ', SubquotientOfInducedParameters r φ' [φ] → φ' = φ := by
  obtain ⟨ρ, g, e⟩ := P.surj (Fin (parameterDim φ)) φ (by simp)
  obtain ⟨β, f, hr, T, a, b⟩ := one_blk h g
  have d : Dat r β (fun i => reidx (f i) ρ) [φ] := ⟨fun i => good_reidx _ g, by
    simp only [P.rx _ g, e, List.ofFn_const, hr]; rfl⟩
  refine ⟨⟨_, ρ, β, _, g, e, d, (emb_of _).2 ⟨T, a, b.1⟩⟩, ?_⟩
  rintro _ ⟨m, ρ', β', π', g', rfl, c, s⟩
  obtain rfl : m = parameterDim φ := by simpa using (c.sum_dimP_eq_rank P).symm
  exact ((P.rec_eq_of_iso g (sq_iso g g' (SubQ.trans ⟨⊤, T, inv_top, by simpa [LinearMap.range_eq_top] using b.2, a⟩
    ((sq_iff _).1 ((c.leW P d).subquotient_mono s))))).symm).trans e
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Ref.dat_flatten {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o f} (R : Ref e β' γ o f)
    {σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)} {M : Fin β.r → List (Par x)} (h : ∀ i, Dat r (β' i) (σ i) (M i)) :
    Dat r γ (fl f σ) (List.ofFn M).flatten := ⟨fun k => good_reidx _ ((h _).1 _), by
  simp only [P.rx _ ((h _).1 _)]
  rw [R.flat fun i j => r _ (σ i j)]; simp only [(h _).2]⟩
theorem fam (g : ∀ i, (π i).Good) {M : Fin β.r → List (Par x)} (h : ∀ i, EmbedsInInducedParameters r (r _ (π i)) (M i)) :
    ∃ (β' : ∀ i, Blocks (Fintype.card (β.B i))) (σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)), (∀ i, Dat r (β' i) (σ i) (M i)) ∧
      ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (reidx (monoEquivOfFin (β.B i) rfl).toEquiv (π i)) := by
  choose β' σ d using fun i => exists_dat P ((h i).dimP_eq_sum_and_pos P).2 (((h i).dimP_eq_sum_and_pos P).1.symm.trans (dim_rec_eq_card P (g i)))
  exact ⟨β', σ, d, fun i => EmbedsInInducedParameters.embedding_induced_of_listEmbedding P (good_reidx _ (g i)) (d i) (by rw [P.rx _ (g i)]; exact h i)⟩
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Dat.stageW (d : Dat r β π L) {Ms} (h : List.Forall₂ (EmbedsInInducedParameters r) L Ms) :
    ∃ (γ : Blocks n) (σ : _), Dat r γ σ Ms.flatten ∧ EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ σ 0) := by
  obtain ⟨g, rfl⟩ := d
  obtain ⟨M, rfl⟩ : ∃ M : Fin β.r → _, List.ofFn M = Ms := ⟨fun i => Ms[i.val]'(by simp [← h.length_eq]), List.ext_getElem
    (by simp [← h.length_eq]) (by simp)⟩
  obtain ⟨β', σ, d, e⟩ := fam P g (M := M) fun i => by simpa using h.get (i := i) (by simp) (by simp)
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨Q, Q0, hQ⟩ := R.stage σ g e
  obtain ⟨S, a, -, c⟩ := R.le g Q0 hQ
  exact ⟨γ, _, R.dat_flatten P d, Q.compLeft _, fun φ h => (show Q.compLeft _ φ = S ⟨φ, h⟩ from funext fun g => (a ⟨φ, h⟩ g).symm) ▸ (S _).2,
    fun φ h e => congrArg Subtype.val (c (a₁ := ⟨φ, h⟩) (a₂ := 0) (Subtype.ext (funext fun g => (a _ g).trans (by simpa using congrFun e g)))),
    fun _ _ => rfl⟩
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.stageW {Ms} (h : List.Forall₂ (EmbedsInInducedParameters r) L Ms) : EmbedsInInducedParameters r φ L → EmbedsInInducedParameters r φ Ms.flatten := fun ⟨n, ρ, _, _, a, b, c, e⟩ =>
  let ⟨γ, σ, d, l⟩ := c.stageW P h; ⟨n, ρ, γ, σ, a, b, d, emb_le l e⟩
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SubquotientOfInducedParameters.stageW {Ms} (h : List.Forall₂ (EmbedsInInducedParameters r) L Ms) : SubquotientOfInducedParameters r φ L → SubquotientOfInducedParameters r φ Ms.flatten := fun ⟨n, ρ, _, _, a, b, c, e⟩ =>
  let ⟨γ, σ, d, l⟩ := c.stageW P h; ⟨n, ρ, γ, σ, a, b, d, l.subquotient_mono e⟩
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.coarsenW {Ms : List (List (Par x))} (ne : ∀ M ∈ Ms, M ≠ []) (h : EmbedsInInducedParameters r φ Ms.flatten) : ∃ L, List.Forall₂ (SubquotientOfInducedParameters r) L Ms ∧ EmbedsInInducedParameters r φ L := by
  have p := (h.dimP_eq_sum_and_pos P).2
  obtain ⟨n, ρ, γ', π', g, rfl, d, e⟩ := id h
  obtain ⟨β, M, rfl, c⟩ := blocks_list (n := n) Ms (fun M => (M.map parameterDim).sum) (fun M hM => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ne M hM)
    exact (p a (List.mem_flatten.2 ⟨M, hM, ha⟩)).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem ha)))
    (by rw [← d.sum_dimP_eq_rank P, List.map_flatten, List.sum_flatten, List.map_map]; rfl)
  choose β' σ d' using fun i => exists_dat P (L := M i) (fun a ha => p a (List.mem_flatten.2 ⟨_, by simp, ha⟩)) (c i).symm
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨α, gα, a, b⟩ := R.coarsen (fun i => (d' i).1) g (EmbedsInInducedParameters.embedding_induced_of_listEmbedding P g (R.dat_flatten P d') h)
  refine ⟨_, List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩, n, ρ, β, α, g, rfl, ⟨gα, rfl⟩, a⟩
  simp only [List.get_ofFn]
  exact ⟨_, _, _, _, good_reidx _ (gα _), P.rx _ (gα _), d' _, b _⟩
theorem forall2_singleton_self (h : ∀ a ∈ L, 0 < parameterDim a) : List.Forall₂ (EmbedsInInducedParameters r) L (L.map fun a => [a]) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha => (self_aux P (h a ha)).1)
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.expansion_list_substitute {A B M : List (Par x)} {ψ} (h : EmbedsInInducedParameters r φ (A ++ ψ :: B)) (k : EmbedsInInducedParameters r ψ M) : EmbedsInInducedParameters r φ (A ++ M ++ B) := by
  have p := (h.dimP_eq_sum_and_pos P).2
  have := h.stageW P (List.rel_append (forall2_singleton_self P fun a ha => p a (by simp [ha])) (.cons k (forall2_singleton_self P fun a ha => p a (by simp [ha]))))
  simpa [← List.flatMap_def] using this
theorem _root_.LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.exists_listSubquotient_listEmbedding_group {A B M : List (Par x)} (h : EmbedsInInducedParameters r φ (A ++ M ++ B)) (ne : M ≠ []) : ∃ ψ, SubquotientOfInducedParameters r ψ M ∧ EmbedsInInducedParameters r φ (A ++ ψ :: B) := by
  have p := (h.dimP_eq_sum_and_pos P).2
  obtain ⟨L, a, b⟩ := EmbedsInInducedParameters.coarsenW P (φ := φ) (Ms := A.map (fun a => [a]) ++ M :: B.map fun a => [a]) (by simp [ne]; grind)
    (by simpa [← List.flatMap_def] using h)
  have k : ∀ {L A : List (Par x)}, (∀ a ∈ A, 0 < parameterDim a) → List.Forall₂ (SubquotientOfInducedParameters r) L (A.map fun a => [a]) → L = A := fun {L A} p h =>
    List.forall₂_eq_eq_eq.le _ _ ((List.forall₂_and_left _ _).2 ⟨p, (List.forall₂_map_right_iff.1 h).flip⟩ |>.imp
      (fun a b h => ((self_aux P h.1).2 _ h.2).symm)) |>.symm
  have a1 := List.forall₂_take_append _ _ _ a
  have a2 := List.forall₂_drop_append _ _ _ a
  rw [← List.take_append_drop (A.map fun a => [a]).length L, k (fun a ha => p a (by simp [ha])) a1] at b
  obtain ⟨ψ, L', c, d, e⟩ := List.forall₂_cons_right_iff.1 a2
  exact ⟨ψ, c, by rwa [e, k (fun a ha => p a (by simp [ha])) d] at b⟩

end LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ParameterListCalculus
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ZelevinskyClassification
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open CM (good_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (dl1 du0 sum_card s1 ml EmbedsInInducedParameters SubquotientOfInducedParameters Dat)
open Lt (SegmentPoints add_mem_segmentPoints_iff of_start prec_iff)
variable {x : Pt} {n : ℕ} {s : ∀ n, Rp (GLv (Fin n) x.v) → (x.W →* WeilDeligneTheory.Mat n ℂ)} {φ : WeilDeligneTheory.Par x} (H : SupercuspidalParamHypotheses x s)
include H
theorem wk : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ParameterListCalculus.Rc x (rc s) := ⟨fun _ _ _ _ _ _ e _ _ => rc_iso H e, fun _ _ _ _ _ => rc_inj H, fun _ _ _ _ => rc_dim H,
  fun _ _ _ => rc_surj H⟩
theorem mem_iff {Δ : AutomorphicRepresentationsGL.Sg x.v} {a t} (e : rc s _ Δ.σ = {((a, 0), t)}) {d} {τ : Rp (GLv (Fin d) x.v)} :
    Δ.Mem d τ ↔ τ.Good ∧ ∃ p ∈ SegmentPoints a (t - Δ.k / 2) Δ.k, rc s _ τ = {((p.1, 0), p.2)} := by
  have P := wk H
  have g := fun z => good_tw Δ.sc.2.1 z
  have k : ∀ i : ℕ, rc s _ (Δ.σ.tw (i - Δ.k / 2)) = {((a, 0), t - Δ.k / 2 + i)} := fun i => by
    rw [show (i - Δ.k / 2 : ℂ) = ((i - Δ.k / 2 : ℝ) : ℂ) by simp, rc_tw_eq_shift H Δ.sc.2.1, e]
    exact congrArg (fun u => ({((a, 0), u)} : WeilDeligneTheory.Par x)) (by ring)
  constructor
  · rintro ⟨f, i, hi, h⟩
    exact ⟨good_iso (sy h) (good_reidx f (g _)), _, ⟨i, hi, rfl⟩,
      (P.rec_eq_of_iso (good_reidx f (g _)) h).symm.trans ((P.rx f (g _)).trans (k i))⟩
  · rintro ⟨h, _, ⟨i, hi, rfl⟩, r⟩
    let f := Fintype.equivOfCardEq ((P.dim _ _ h).symm.trans
      ((congrArg parameterDim (r.trans (k i).symm)).trans (P.dim _ _ (g _))))
    exact ⟨f, i, hi, P.inj _ _ _ (good_reidx f (g _)) h ((P.rx f (g _)).trans ((k i).trans r.symm))⟩
theorem sub_iff {Δ Δ' Δ'' : AutomorphicRepresentationsGL.Sg x.v} {a t a' t' a'' t''} (e : rc s _ Δ.σ = {((a, 0), t)})
    (e' : rc s _ Δ'.σ = {((a', 0), t')}) (e'' : rc s _ Δ''.σ = {((a'', 0), t'')}) :
    (∀ d τ, Δ''.Mem d τ → Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints a'' (t'' - Δ''.k / 2) Δ''.k ⊆ SegmentPoints a (t - Δ.k / 2) Δ.k ∪ SegmentPoints a' (t' - Δ'.k / 2) Δ'.k := by
  simp only [mem_iff H e, mem_iff H e', mem_iff H e'']
  refine ⟨fun h p hp => ?_, fun h d τ ⟨g, p, hp, r⟩ => (h hp).imp (⟨g, p, ·, r⟩) (⟨g, p, ·, r⟩)⟩
  obtain ⟨m, σ, c⟩ := cuspidalParameter_surjective H.S p
  have r1 := c.rc H
  have k : ∀ q : BoundedIrreducibleWeilCharacter x.k x.P × ℝ, rc s _ σ = {((q.1, 0), q.2)} → q = p := fun q h => by
    have := Multiset.singleton_inj.1 (h.symm.trans r1)
    simp only [Prod.mk.injEq, and_true] at this
    exact Prod.ext this.1 this.2
  exact (h _ _ ⟨c.1.2.1, p, hp, r1⟩).imp (fun ⟨_, q, hq, s⟩ => k q s ▸ hq) fun ⟨_, q, hq, s⟩ => k q s ▸ hq
theorem precedes_of_linked {Δ Δ' : AutomorphicRepresentationsGL.Sg x.v} {a b : IrrF x × ℝ} (k : Δ.k = a.1.2 ∧ rc s _ Δ.σ = {((a.1.1, 0), a.2)})
    (k' : Δ'.k = b.1.2 ∧ rc s _ Δ'.σ = {((b.1.1, 0), b.2)}) :
    Δ.Linked Δ' → ZelevinskySegmentPrecedes (l := locOf x) a b ∨ ZelevinskySegmentPrecedes (l := locOf x) b a := by
  have s' : ∀ {D D' : AutomorphicRepresentationsGL.Sg x.v} {a t a' t'}, rc s _ D.σ = {((a, 0), t)} → rc s _ D'.σ = {((a', 0), t')} →
      (D.Sub D' ↔ SegmentPoints a (t - D.k / 2) D.k ⊆ SegmentPoints a' (t' - D'.k / 2) D'.k) := fun e e' => by
    simpa [AutomorphicRepresentationsGL.Sg.Sub] using sub_iff H e' e' e
  have u : ∀ {D : AutomorphicRepresentationsGL.Sg x.v} {c t}, rc s _ D.σ = {((c, 0), t)} → ((∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints c (t - D.k / 2) D.k = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k) := fun e => by
    rw [Set.Subset.antisymm_iff, Set.union_subset_iff, ← sub_iff H k.2 k'.2 e, ← s' k.2 e, ← s' k'.2 e]
    exact ⟨fun h => ⟨fun d τ => (h d τ).1, fun d τ m => (h d τ).2 (.inl m), fun d τ m => (h d τ).2 (.inr m)⟩,
      fun h d τ => ⟨h.1 d τ, fun m => m.elim (h.2.1 d τ) (h.2.2 d τ)⟩⟩
  rw [AutomorphicRepresentationsGL.Sg.Linked, s' k.2 k'.2, s' k'.2 k.2, prec_iff, prec_iff, ← k.1, ← k'.1]
  rintro ⟨h1, h2, D, h⟩
  obtain ⟨c, p⟩ := exists_cuspidalParameter H.S D.sc
  have h := (u (p.rc H)).1 h
  exact (h.le (add_mem_segmentPoints_iff.2 (Nat.zero_le _))).imp (of_start h1 h2 h) (of_start h2 h1 (h.trans (Set.union_comm _ _)))
theorem eq_of_listEmbedding_of_monotone {l : List (IrrF x × ℝ)} (h : l.Pairwise fun a b => a.2 ≤ b.2) : EmbedsInInducedParameters (rc s) φ (l.map s1) → φ = ml l := by
  rintro ⟨n, ρ, β, π, g, rfl, d, e⟩
  obtain ⟨a, rfl, ha⟩ := d.fn
  exact (rc_langlands_subrep_eq_sum H (fun i => segmentParameter_of_rc_eq_singleton H (d.1 i) (ha i)) (monotone_iff_forall_lt.2 fun i j l => List.pairwise_ofFn.1 h l) g e).trans
    ((AutomorphicComparison.sum_sing a).trans (Fin.univ_val_map a))
variable (Z : UnlinkedSegmentsIrreducible)
include Z
theorem sq_two {a b : IrrF x × ℝ} (h1 : ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes a b) (h2 : ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes b a) : SubquotientOfInducedParameters (rc s) φ ([a, b].map s1) → φ = ml [a, b] := by
  rintro ⟨n, ρ, β, π, g, rfl, d, A, l, i, q⟩
  obtain ⟨c, e, hc⟩ := d.fn
  have sp := fun i => segmentParameter_of_rc_eq_singleton H (d.1 i) (hc i)
  choose m σ u p using id sp
  have mem : ∀ i, c i = a ∨ c i = b := fun i => by
    have : c i ∈ [a, b] := e ▸ List.mem_ofFn.2 ⟨i, rfl⟩
    simpa using this
  have ir := Z x n β π (fun i => ⟨m i, σ i, _, (p i).1⟩) u fun i j k => by
    have := precedes_of_linked H ⟨rfl, (p i).rc H⟩ ⟨rfl, (p j).rc H⟩ k
    rcases mem i with e | e <;> rcases mem j with e' | e' <;> rw [e, e'] at this
    exacts [this.elim (fun k => (prec_lt k).false) fun k => (prec_lt k).false, this.elim h1 h2, this.elim h2 h1,
      this.elim (fun k => (prec_lt k).false) fun k => (prec_lt k).false]
  have := g.2.1
  obtain rfl : A = _ := (ir.2 A l i).resolve_left fun z => by
    obtain ⟨T, t, -⟩ := q
    rw [z, Submodule.map_bot] at t; exact bot_ne_top t
  rw [← e, show ml (List.ofFn c) = ∑ i, {c i} from ((AutomorphicComparison.sum_sing c).trans (Fin.univ_val_map c)).symm]
  rcases le_total a.2 b.2 with k | k
  · exact rc_langlands_subrep_eq_sum H sp (monotone_iff_forall_lt.2 fun i j l => List.pairwise_ofFn (R := fun a b : IrrF x × ℝ => a.2 ≤ b.2).1
      (by rw [e]; exact List.pairwise_pair (R := fun a b : IrrF x × ℝ => a.2 ≤ b.2).2 k) l) g (quo_emb i ir q)
  · exact rc_langlands_quotient_eq_sum H sp (antitone_iff_forall_lt.2 fun i j l => List.pairwise_ofFn (R := fun a b : IrrF x × ℝ => b.2 ≤ a.2).1
      (by rw [e]; exact List.pairwise_pair (R := fun a b : IrrF x × ℝ => b.2 ≤ a.2).2 k) l) g q
theorem listEmbedding_swap {A B} {c d : IrrF x × ℝ} (h1 : ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes c d) (h2 : ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes d c) (e : EmbedsInInducedParameters (rc s) φ (A ++ s1 d :: s1 c :: B)) :
    EmbedsInInducedParameters (rc s) φ (A ++ s1 c :: s1 d :: B) := by
  have P := wk H
  obtain ⟨α, a, b⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.EmbedsInInducedParameters.exists_listSubquotient_listEmbedding_group P (φ := φ) (A := A) (B := B) (M := [d, c].map s1) (by simpa using e) (by simp)
  obtain ⟨α', k⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ParameterListCalculus.exists_listEmbedding P (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dims H.W [c, d])
  obtain rfl : α = α' := (sq_two H Z h2 h1 a).trans ((Multiset.cons_swap _ _ 0).trans (sq_two H Z h1 h2 k.sq).symm)
  simpa using b.expansion_list_substitute P k
theorem listEmbedding_move_front {c : IrrF x × ℝ} {u w : List (IrrF x × ℝ)} (h : ∀ d ∈ u, ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes d c) :
    ∀ A, EmbedsInInducedParameters (rc s) φ (A ++ (u ++ c :: w).map s1) → EmbedsInInducedParameters (rc s) φ (A ++ (c :: (u ++ w)).map s1) := by
  induction u with
  | nil => exact fun _ => id
  | cons d u ih =>
    intro A e
    exact listEmbedding_swap H Z (h d (by simp)).1 (h d (by simp)).2 (by
      simpa using ih (fun d hd => h d (by simp [hd])) (A ++ [s1 d]) (by simpa using e))
theorem embedsInProduct_sort {l' : List (IrrF x × ℝ)} (h : l'.Pairwise fun a b => a.2 ≤ b.2) : ∀ A (l : List (IrrF x × ℝ)),
    (l.Pairwise fun a b => ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes b a) → l.Perm l' → EmbedsInInducedParameters (rc s) φ (A ++ l.map s1) → EmbedsInInducedParameters (rc s) φ (A ++ l'.map s1) := by
  induction l' with
  | nil => intro A l _ p; rw [p.eq_nil]; exact id
  | cons c t ih =>
    intro A l c0 p e
    obtain ⟨u, w, rfl⟩ := List.append_of_mem (p.mem_iff.2 List.mem_cons_self)
    have := listEmbedding_move_front H Z (fun d hd => ⟨(List.pairwise_append.1 c0).2.2 d hd c List.mem_cons_self, fun k => by
      rcases List.mem_cons.1 (p.mem_iff.1 (List.mem_append_left _ hd)) with rfl | k'
      exacts [(prec_lt k).false, (prec_lt k).not_ge ((List.pairwise_cons.1 h).1 d k')]⟩) A e
    simpa using ih (List.pairwise_cons.1 h).2 (A ++ [s1 c]) (u ++ w) (c0.sublist (by simp))
      (List.perm_middle.symm.trans p).cons_inv (by simpa using this)
theorem eq_of_listEmbedding_of_not_precedes_via_langlands {l : List (IrrF x × ℝ)} (h : l.Pairwise fun a b => ¬ LocalHarmonicAnalysis.BernsteinZelevinskyTheory.SegmentPrecedes b a) (e : EmbedsInInducedParameters (rc s) φ (l.map s1)) : φ = ml l := by
  have p := List.mergeSort_perm l fun a b => a.2 ≤ b.2
  have m : (l.mergeSort fun a b => a.2 ≤ b.2).Pairwise fun a b => a.2 ≤ b.2 := by
    simpa using List.pairwise_mergeSort (le := fun a b : IrrF x × ℝ => a.2 ≤ b.2) (fun a b c => by simpa using le_trans)
      (fun a b => by simpa using le_total _ _) l
  exact (eq_of_listEmbedding_of_monotone H m (embedsInProduct_sort H Z m [] l h p.symm e)).trans (Multiset.coe_eq_coe.2 p)
theorem rc_lang {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {a : Fin β.r → IrrF x × ℝ} {ρ}
    (h : ∀ i, (π i).Good ∧ rc s _ (π i) = {a i}) (p : ∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j))
    (g : Rp.Good ρ) (q : Quo (ParabolicInducedSpace β π 0) ρ) : rc s _ ρ = ∑ i, {a i} := by
  choose π' g1 d1 using fun i => exists_dual (h i).1
  obtain ⟨τ, g2, d2, q2⟩ := quo_dual (fun i => (h i).1) g1 d1 g q
  have := eq_of_listEmbedding_of_not_precedes_via_langlands H Z (l := List.ofFn fun i => dl1 (a i)) (List.pairwise_ofFn.2 fun i j l k => p i j l (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.segmentPrecedes_of_segmentDual H.W k))
    ⟨n, τ, β, π', g2, rfl, ⟨g1, by
      rw [List.map_ofFn]; exact congrArg _ (funext fun i => by rw [rc_dual H (h i).1 (g1 i) (d1 i), (h i).2]; rfl)⟩, q2⟩
  rw [rc_dual H g2 g (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dual_symm d2), this, ← LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dual_dual H.W (∑ i, {a i}), dual_sum]
  exact congrArg _ ((AutomorphicComparison.sum_sing _).trans (Fin.univ_val_map _)).symm
theorem isRec : IsRec' x (rc s) where
  iso := (wk H).iso
  inj := (wk H).inj
  dim := (wk H).dim
  surj := (wk H).surj
  gl1 _ := rc_gl_one_charTwist H
  pairL _ _ _ _ _ _ a b c d := rc_pair H a b ▸ H.S.pairL _ _ _ _ _ _ a b c d
  pairE _ _ _ _ _ _ _ _ a b c d := rc_pair H a b ▸ H.S.pairE _ _ _ _ _ _ _ _ a b c d
  tw _ _ _ _ _ g k := rc_tw H g k
  cc _ _ _ _ _ _ _ g c _ e := rc_cc H g c e
  dual _ _ _ _ _ := rc_dual H
  sc _ _ _ _ _ := rc_sc H
  seg _ _ _ _ _ _ := rc_seg H
  lang _ _ _ _ _ := rc_lang H Z
end AutomorphicRepresentationsGL.ZelevinskyClassification
theorem AutomorphicRepresentationsGL.localLanglands_of_supercuspidal (W : AutomorphicRepresentationsGL.WeilGroupTheorems) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (B : AutomorphicRepresentationsGL.PadicLanglandsClassification) (Z1 : AutomorphicRepresentationsGL.ZelevinskySegmentUniqueQuotient) (Z3 : AutomorphicRepresentationsGL.QuasiSquareIntegrableIffSegment) (Z7 : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible) : AutomorphicRepresentationsGL.LocalLanglandsExistsPerField :=
  fun x => let ⟨_, h⟩ := S x; ⟨_, AutomorphicRepresentationsGL.ZelevinskyClassification.isRec ⟨W, h, B, Z1, Z3⟩ Z7⟩
end
end
