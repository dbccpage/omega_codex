import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.LocalParameterResInd
variable {x y : LF} {l m n : ℕ}

def chosenModel (x : LF) : LocalFieldModel x := (LocalCorrespondence.Fin0.modelNonempty_holds x).some
def par (V : WD x n) : WeilDeligneTheory.Par (chosenModel x).pt := (chosenModel x).par V

theorem dim_par (M : LocalFieldModel x) (V : WD x n) : SymmetricPowerDeduction.Loc.parameterDim (M.par V) = n := (((WeilDeligneDictionary.flat x M).2 _).1 V).2.1
theorem iso_iff (V U : WD x n) : V.Iso U ↔ par V = par U := (WeilDeligneDictionary.pIso x (chosenModel x) n).1 V U
theorem iso_iff_model_par_eq (M : LocalFieldModel x) (V U : WD x n) : V.Iso U ↔ M.par V = M.par U := (WeilDeligneDictionary.pIso x M n).1 V U
theorem par_ex (φ : WeilDeligneTheory.Par (chosenModel x).pt) (h : SymmetricPowerDeduction.Loc.parameterDim φ = n) : ∃ V : WD x n, par V = φ :=
  (WeilDeligneDictionary.pIso x (chosenModel x) n).2 φ h

theorem exists_model_over_chosenModel (e : Ext x y) : ∃ M' : LocalFieldModel y, LocalCorrespondence.ModelLiesOver e (chosenModel x) M' 1 := by
  obtain ⟨pt', c', t'⟩ := LocalCorrespondence.dw4.2 y
  obtain ⟨ι', H'⟩ := LocalCorrespondence.dw4.1 y pt' c' t'
  obtain ⟨pt, s, σ, F, -, -, H⟩ := LocalCorrespondence.Fin0.mv y pt' c' ι' (e.up (chosenModel x).ι) H'
  obtain ⟨z, c'', l1, -, -, Hz, -⟩ := LocalCorrespondence.Fin0.finite_extension_statement_holds WeilDeligneDictionary.Fin1.ovFact x y e _ _ _ pt _ (chosenModel x).pre H
  exact ⟨Hz.toModel₂ LocalCorrespondence.Fin0.dw3, l1.1, one_mem _, fun z => rfl⟩

def up (e : Ext x y) : LocalFieldModel y := (exists_model_over_chosenModel e).choose
theorem up_over_chosenModel (e : Ext x y) : LocalCorrespondence.ModelLiesOver e (chosenModel x) (up e) 1 := (exists_model_over_chosenModel e).choose_spec
theorem up_le (e : Ext x y) : (chosenModel x).pt.IsLocalExtension (up e).pt :=
  ⟨(up_over_chosenModel e).1, (by simpa using (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel e)).1.eq.symm)⟩
theorem up_im (e : Ext x y) (w' : y.W) (w : x.W) :
    e.Im w' w ↔ ((up e).θ w' : CharactersWithLocalConditions.G) = (chosenModel x).θ w := by
  simpa using (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel e)).2.2 w' w
theorem up_deg (e : Ext x y) : e.deg = (up e).pt.W.relIndex (chosenModel x).pt.W := by
  have h := (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel e)).2.1
  rw [← (up_le e).2] at h
  exact h

theorem exists_over_of_embedding_eq (e e' : Ext x y) (h : e.f = e'.f) : ∃ s, LocalCorrespondence.ModelLiesOver e' (chosenModel x) (up e) s := by
  obtain ⟨t, ht⟩ := WeilDeligneDictionary.indep.1 _ (e'.b.toRingHom.comp (chosenModel x).ι) (up e).ι
  refine ⟨t, (up_over_chosenModel e).1, IntermediateField.mem_fixingSubgroup_iff _ _ |>.2 fun a ha => ?_, ht⟩
  apply (up e).ι.injective
  refine (ht a).symm.trans ?_
  show e'.b ((chosenModel x).ι a) = _
  have h1 := (up_over_chosenModel e).2.2 a
  simp only [AlgEquiv.one_apply] at h1
  rw [← h1, (chosenModel x).alg ⟨a, ha⟩, e.comm, e'.comm, h]

theorem res_iff (e : Ext x y) (V : WD x n) (U : WD y n) :
    WD.IsRes e V U ↔ (up e).par U = AutomorphicRepresentationsGL.resP (chosenModel x).pt (up e).pt 1 (par V) :=
  WeilDeligneDictionary.Fin1.pRes x y e (chosenModel x) (up e) 1 (up_over_chosenModel e) n V U

theorem res_indep {e e' : Ext x y} (h : e.f = e'.f) {V : WD x n} {U : WD y n} (hr : WD.IsRes e V U) :
    WD.IsRes e' V U := by
  obtain ⟨s, hs⟩ := exists_over_of_embedding_eq e e' h
  refine (WeilDeligneDictionary.Fin1.pRes x y e' (chosenModel x) (up e) s hs n V U).2 ?_
  rw [(WeilDeligneDictionary.indep.2.1 _ _ s 1 (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ hs).1 (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel e)).1).1]
  exact (res_iff e V U).1 hr

theorem res_cong (e : Ext x y) {V V' : WD x n} {U U' : WD y n} (hV : V.Iso V') (hU : U.Iso U')
    (h : WD.IsRes e V U) : WD.IsRes e V' U' := by
  rw [res_iff, ← (iso_iff_model_par_eq (up e) _ _).1 hU, ← (iso_iff _ _).1 hV]
  exact (res_iff e V U).1 h

theorem res_uniq (e : Ext x y) {V : WD x n} {U U' : WD y n} (h : WD.IsRes e V U) (h' : WD.IsRes e V U') :
    U.Iso U' := (iso_iff_model_par_eq (up e) _ _).2 (((res_iff e V U).1 h).trans ((res_iff e V U').1 h').symm)

variable {ι : Type} [Fintype ι] {z : ι → LF}

theorem ind_iff (e : ∀ i, Ext x (z i)) (V : ∀ i, WD (z i) m) (U : WD x n) :
    WD.IsInd e V U ↔ par U = ∑ i, AutomorphicRepresentationsGL.indP (chosenModel x).pt (up (e i)).pt 1 ((up (e i)).par (V i)) :=
  WeilDeligneDictionary.Fin1.pInd x (chosenModel x) ι z e (fun i => up (e i)) (fun _ => 1) (fun i => up_over_chosenModel (e i)) m n V U

theorem ind_indep {e e' : ∀ i, Ext x (z i)} (h : ∀ i, (e i).f = (e' i).f) {V : ∀ i, WD (z i) m} {U : WD x n}
    (hi : WD.IsInd e V U) : WD.IsInd e' V U := by
  choose s hs using fun i => exists_over_of_embedding_eq (e i) (e' i) (h i)
  refine (WeilDeligneDictionary.Fin1.pInd x (chosenModel x) ι z e' (fun i => up (e i)) s hs m n V U).2 ?_
  refine ((ind_iff e V U).1 hi).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [(WeilDeligneDictionary.indep.2.1 _ _ (s i) 1 (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (hs i)).1
    (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel (e i))).1).2]

theorem ind_equiv {κ : Type} [Fintype κ] (σ : κ ≃ ι) {e : ∀ i, Ext x (z i)} {V : ∀ i, WD (z i) m} {U : WD x n}
    (h : WD.IsInd e V U) : WD.IsInd (fun k => e (σ k)) (fun k => V (σ k)) U := by
  rw [ind_iff, (ind_iff e V U).1 h]
  exact (σ.sum_comp fun i => AutomorphicRepresentationsGL.indP (chosenModel x).pt (up (e i)).pt 1 ((up (e i)).par (V i))).symm

theorem ind_uniq {e : ∀ i, Ext x (z i)} {V : ∀ i, WD (z i) m} {U U' : WD x n}
    (h : WD.IsInd e V U) (h' : WD.IsInd e V U') : U.Iso U' :=
  (iso_iff _ _).2 (((ind_iff e V U).1 h).trans ((ind_iff e V U').1 h').symm)

theorem ind_cong {e : ∀ i, Ext x (z i)} {V : ∀ i, WD (z i) m} {U U' : WD x n}
    (h : WD.IsInd e V U) (hU : U.Iso U') : WD.IsInd e V U' := by
  rw [ind_iff, ← (iso_iff _ _).1 hU]
  exact (ind_iff e V U).1 h

theorem dim_induced_parameter (e : Ext x y) (V : WD y m) :
    SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.indP (chosenModel x).pt (up e).pt 1 ((up e).par V)) = e.deg * m := by
  obtain ⟨hov, hdeg, him⟩ := WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel e)
  obtain ⟨U', j, hf, hw, hsp⟩ := WeilDeligneDictionary.inducedWeilDeligneExistence_holds (chosenModel x).pt (up e).pt 1 m ((up e).fl V) hov
    (((WeilDeligneDictionary.flat y (up e)).2 m).1 V).1
  obtain ⟨Ui, hUi⟩ := ((WeilDeligneDictionary.flat x (chosenModel x)).2 _).2 U' hf
  rw [← hUi] at hw hsp
  have hm := WeilDeligneDictionary.WeilDeligneInductionTransport.intertwines_of_wmap him hw
  rw [WeilDeligneDictionary.WeilDeligneInductionTransport.iSup_range_flat] at hsp
  have h : WD.IsInd (fun _ : Fin 1 => e) (fun _ => V) Ui :=
    ⟨by simp [hdeg], fun _ => j, by simpa [iSup_unique] using hsp, fun _ => ⟨hm.1, hm.2⟩⟩
  have := (ind_iff _ _ _).1 h
  rw [Fin.sum_univ_one] at this
  rw [← this, hdeg]
  exact dim_par _ _

theorem ind_ex (e : ∀ i, Ext x (z i)) (V : ∀ i, WD (z i) m) (hn : n = ∑ i, (e i).deg * m) :
    ∃ U : WD x n, WD.IsInd e V U := by
  obtain ⟨U, hU⟩ := par_ex (n := n) (∑ i, AutomorphicRepresentationsGL.indP (chosenModel x).pt (up (e i)).pt 1 ((up (e i)).par (V i))) (by
    rw [WeilDeligneDictionary.WeilDeligneInductionTransport.parameterDim_sum, hn]
    exact Finset.sum_congr rfl fun i _ => dim_induced_parameter (e i) (V i))
  exact ⟨U, (ind_iff e V U).2 hU⟩

end ArtinGaloisProofs.LocalParameterResInd
