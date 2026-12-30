import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismSmallness
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
set_option autoImplicit false
open NumberField SymmetricPowerDeduction.Loc
noncomputable section
namespace ArtinGaloisProofs.SmallParameterTransport

theorem sum_single {α : Type} (l : List α) : ∑ i : Fin l.length, ({l.get i} : Multiset α) = (l : Multiset α) := by
  rw [Finset.sum_eq_multiset_sum]
  rw [show (Finset.univ.val.map fun i : Fin l.length => ({l.get i} : Multiset α)) =
    (Finset.univ.val.map l.get).map (fun a => ({a} : Multiset α)) by rw [Multiset.map_map]; rfl]
  rw [Multiset.sum_map_singleton, Fin.univ_val_map, List.ofFn_get]

theorem smallParameter_model_independent (x : LocalCorrespondence.LF) (M M' : LocalCorrespondence.LocalFieldModel x) {n : ℕ} (U : LocalCorrespondence.WD x n) (h : LocalLanglandsCorrespondence.SmP (M'.par U)) :
    LocalLanglandsCorrespondence.SmP (M.par U) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (M'.par U)
  let a : Fin l.length → WeilDeligneTheory.IrrF M'.pt × ℝ := l.get
  let d : Fin l.length → ℕ := fun i => parameterDim (l := WeilDeligneTheory.locOf M'.pt) {((a i).1, (0 : ℝ))}
  have ex : ∀ i, ∃ V : LocalCorrespondence.WD x (d i), M'.par V = {((a i).1, (0 : ℝ))} := fun i =>
    (WeilDeligneDictionary.pIso x M' (d i)).2 {((a i).1, 0)} rfl
  choose V hV using ex
  let s : Fin l.length → ℝ := fun i => (a i).2
  have e' : M'.par U = ∑ i, shift (s i) (M'.par (V i)) := by
    have hi : ∀ i, shift (s i) (M'.par (V i)) = {a i} := fun i => by
      rw [hV]
      show ({((a i).1, 0 + (a i).2)} : Multiset (WeilDeligneTheory.IrrF M'.pt × ℝ)) = {a i}
      rw [zero_add]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hi i, ← hl]
    exact (sum_single l).symm
  have hs := (WeilDeligneDictionary.Fin1.pSum x M' (Fin l.length) d V s n U).2 e'
  have e := (WeilDeligneDictionary.Fin1.pSum x M (Fin l.length) d V s n U).1 hs
  intro b hb
  rw [e, Multiset.mem_sum] at hb
  obtain ⟨i, -, hi⟩ := hb
  have hE : (V i).IsEssentiallyDiscreteParameter 0 := ((WeilDeligneDictionary.Fin1.pSp x M').2.2 (d i) (V i) 0).2 ⟨_, hV i⟩
  obtain ⟨c, hc⟩ := ((WeilDeligneDictionary.Fin1.pSp x M).2.2 (d i) (V i) 0).1 hE
  rw [hc] at hi
  obtain rfl : b = (c, 0 + s i) := by simpa [shift] using hi
  have hm : a i ∈ M'.par U := by
    rw [← hl]; exact List.get_mem l i
  simpa [s] using h _ hm

end ArtinGaloisProofs.SmallParameterTransport
