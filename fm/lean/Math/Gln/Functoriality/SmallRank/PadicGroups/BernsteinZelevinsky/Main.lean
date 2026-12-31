import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {r : RecFun x}
open AutomorphicRepresentationsGL (reindexToFin parabolicProduct)
open AutomorphicRepresentationsGL.Lt (good_fin)
theorem ex_psi (x : Pt) (W : WeilGroupTheorems) : ∃ ψ, GoodPsi x ψ := ⟨psi x, (W.psi.std x).2⟩
theorem seg_par (P : Rc x r) {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v} (s : AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ) :
    ∃ a : Fin β.r → Sg x, (∀ i, (π i).Good ∧ r _ (π i) = {a i}) ∧
      ∀ i, (Δ i).k = (a i).1.2 ∧ r _ (Δ i).σ = {(((a i).1.1, 0), (a i).2)} := by
  choose a t e using fun i => sc_rec P (Δ i)
  have gi := fun i => good_fin (s i).2.1
  exact ⟨fun i => ((a i, (Δ i).k), t i), fun i => ⟨gi i, (P.rx _ (gi i)).symm.trans (seg_rec P (s i) (e i))⟩, fun i => ⟨rfl, e i⟩⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
namespace LocalHarmonicAnalysis
open BernsteinZelevinskyTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
theorem zelevinskySegmentProducts_of_localLanglandsGL (W : WeilGroupTheorems) (H : LocalLanglandsGL) : ZelevinskySegmentProducts := fun x _ _ _ =>
  ⟨fun _ _ h => ex_quo fun i => (h i).1, fun _ h _ => ⟨ex_quo fun i => (h i).1,
    let ⟨_, G⟩ := ex_psi x W; (prod_seg W (rc_of W (Lc.isRec H x)) G h).1⟩⟩
theorem zelevinskyGenericUnlinked_of_localLanglandsGL (W : WeilGroupTheorems) (H : LocalLanglandsGL) : ZelevinskyGenericUnlinked := fun x _ _ _ g G =>
  have P := rc_of W (Lc.isRec H x)
  Red.gen_iff.trans ((show _ ↔ IsGenericRepresentation _ _ from Iff.rfl).trans ((generic_iff_isGenericParameter P g).trans (GP_iff_unlinked W P G)))
theorem segmentProductGenericity_of_localLanglands (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : SegmentProductGenericity := fun x _ β π Δ s => by
  obtain ⟨r, R⟩ := H x
  have P := rc_of' W R
  obtain ⟨a, h, k⟩ := seg_par P s
  obtain ⟨_, G⟩ := ex_psi x W
  exact ⟨fun ψ G => (prod_seg W P G h).2.1, (prod_seg W P G h).1.trans (forall_not_linked_iff_unlinked W P k).symm⟩
theorem genericEqUnlinkedSegmentProduct_of_localLanglands (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : GenericEqUnlinkedSegmentProduct := fun x n ρ ψ _ g G w => by
  obtain ⟨r, R⟩ := H x
  have P := rc_of' W R
  have u := (GP_iff_unlinked W P G).1 ((generic_iff_isGenericParameter P g).1 (Red.gen_iff.1 w))
  obtain ⟨l, e, -⟩ := sorted (r _ ρ)
  obtain ⟨β, π, d⟩ := exists_dat P (n := n) (dims W l) (by
    have := dim_reciprocity_eq_card P g
    rw [e, Fintype.card_fin] at this
    rw [← this, List.map_map]; simp [parameterDim, s1, Function.comp_def]; rfl)
  obtain ⟨a, rfl, ha⟩ := d.fn
  choose Δ s k using fun i => seg_ex W P (d.1 i) (ha i)
  have e : r _ ρ = ∑ i, {a i} := e.trans ((AutomorphicComparison.sum_sing a).trans (Fin.univ_val_map a)).symm
  rw [e] at u
  have gi : (parabolicProduct β π).Good := ⟨Red.smooth_induced_rep, irr_fn.1 ((prod_seg W P G fun i => ⟨d.1 i, ha i⟩).1.2 u)⟩
  exact ⟨β, π, Δ, s, (forall_not_linked_iff_unlinked W P k).2 u, iso_of_reciprocity_eq P gi g ((P.lang n β π a _ (fun i => ⟨d.1 i, ha i⟩)
    (fun i j _ => u _ (by simp) _ (by simp)) gi (AutomorphicComparison.quo_self _)).trans e.symm)⟩
theorem z98 (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : SegmentProductWhittakerType := fun x _ β π ψ G s => by
  obtain ⟨r, R⟩ := H x
  have P := rc_of' W R
  choose m σ k s using s
  obtain ⟨a, h, -⟩ := seg_par P (Δ := fun i => ⟨m i, σ i, k i, (s i).1⟩) s
  obtain ⟨-, ⟨l, l0, hl⟩, w⟩ := prod_seg W P G h
  exact ⟨l, l0, hl, fun l' h' => w l l' hl h' l0⟩
end LocalHarmonicAnalysis
