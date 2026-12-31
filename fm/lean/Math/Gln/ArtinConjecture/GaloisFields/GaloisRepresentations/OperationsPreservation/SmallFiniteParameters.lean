import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.RestrictionToWeilGroup
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par SymmetricPowerDeduction.Loc
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false

variable {l : SymmetricPowerDeduction.Loc}

def IsSmallSymmetricParameter (P : l.Par) : Prop := SymmetricPowerDeduction.Loc.Small P ∧ P.map (fun a => (a.1, -a.2)) = P

theorem map_sum' {α β ι : Type} (s : Finset ι) (f : α → β) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := map_sum (Multiset.mapAddMonoidHom f) g s

theorem IsSmallSymmetricParameter.sum {ι : Type} (s : Finset ι) (g : ι → l.Par) (h : ∀ i ∈ s, IsSmallSymmetricParameter (g i)) : IsSmallSymmetricParameter (∑ i ∈ s, g i) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi, hm⟩ := Multiset.mem_sum.1 ha
    exact (h i hi).1 a hm
  · rw [map_sum']
    exact Finset.sum_congr rfl fun i hi => (h i hi).2

theorem IsSmallSymmetricParameter.dual {P : l.Par} (h : IsSmallSymmetricParameter P) : IsSmallSymmetricParameter (dualP P) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simpa using h.1 b hb
  · conv_rhs => rw [← h.2]
    simp [dualP, Multiset.map_map, Function.comp_def]

theorem small_parameter_bind {l' : SymmetricPowerDeduction.Loc} {P : l.Par} (h : IsSmallSymmetricParameter P) (f : l.Irr → Multiset l'.Irr) :
    IsSmallSymmetricParameter (l := l') (P.bind fun a => (f a.1).map fun c => (c, a.2)) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.1 ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hc
    exact h.1 b hb
  · conv_rhs => rw [← h.2]
    simp [Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]

theorem IsSmallSymmetricParameter.tensor₉ {P C : l.Par} (h : IsSmallSymmetricParameter P) (h0 : ∀ a ∈ C, a.2 = 0) : IsSmallSymmetricParameter (tenP P C) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, c, hc, -, e⟩ := mem_tensorParameter.1 ha
    rw [e, h0 c hc, add_zero]
    exact h.1 b hb
  · conv_rhs => rw [tenP, ← h.2]
    simp only [tenP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
    refine Multiset.bind_congr fun b _ => Multiset.bind_congr fun c hc => Multiset.map_congr rfl fun d _ => ?_
    simp [h0 c hc]

theorem IsSmallSymmetricParameter.single {c : l.Irr × ℝ} (h : IsSmallSymmetricParameter {c}) : c.2 = 0 := by
  have e := h.2
  rw [Multiset.map_singleton, Multiset.singleton_inj] at e
  have := congrArg Prod.snd e
  simp only at this
  linarith

theorem exists_fin (P : l.Par) : ∃ (k : ℕ) (a : Fin k → l.Irr × ℝ), P = ∑ i, {a i} := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, by simp⟩
  | cons b P ih =>
    obtain ⟨k, a, rfl⟩ := ih
    exact ⟨k + 1, Fin.cons b a, by rw [Fin.sum_univ_succ]; simp⟩

variable {x : LF} {n : ℕ}

theorem smallF_iff (M : LocalFieldModel x) (U : WD x n) : SmallF U ↔ IsSmallSymmetricParameter (M.par U) := by
  constructor
  · intro h
    refine ⟨ArtinGaloisProofs.SmallParameterTraceDetermination.small_par M U h, ?_⟩
    obtain ⟨k, d, V, t, hV, hs, hs'⟩ := h
    have e := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) d V t n U).1 hs
    have e' := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) d V (fun i => -t i) n U).1 (by simpa using hs')
    conv_rhs => rw [e']
    rw [e, map_sum']
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := ((WeilDeligneDictionary.Fin1.pSp x M).2.2 (d i) (V i) 0).1 (hV i).1
    simp [hb, shift]
  · rintro ⟨h1, h2⟩
    obtain ⟨k, a, e⟩ := exists_fin (M.par U)
    choose V hV using fun i => (WeilDeligneDictionary.pIso x M (parameterDim (l := WeilDeligneTheory.locOf M.pt) {((a i).1, (0 : ℝ))})).2 {((a i).1, 0)} rfl
    refine ⟨k, _, V, fun i => (a i).2, fun i => ⟨((WeilDeligneDictionary.Fin1.pSp x M).2.2 _ (V i) 0).2 ⟨_, hV i⟩,
      h1 (a i) (by rw [e, Multiset.mem_sum]; exact ⟨i, Finset.mem_univ _, Multiset.mem_singleton_self _⟩)⟩,
      (WeilDeligneDictionary.Fin1.pSum x M (Fin k) _ V _ n U).2 ?_, ?_⟩
    · rw [e]
      exact Finset.sum_congr rfl fun i _ => by simp [hV i, shift]
    · have := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) _ V (fun i => -(a i).2) n U).2 (by
        rw [← h2, e, map_sum']
        exact Finset.sum_congr rfl fun i _ => by simp [hV i, shift])
      simpa using this

theorem small_dual {m : ℕ} {U : WD x n} {V : WD x m} (h : ∃ e : m = n, WD.IsDual (e ▸ V : WD x n) U)
    (hV : SmallF V) : SmallF U := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [smallF_iff M, (WeilDeligneDictionary.Fin1.pDual x M _ V U).1 h]
  exact ((smallF_iff M V).1 hV).dual

theorem smallF_tensor_character {l m : ℕ} {V : WD x n} {c : WD x m} {U : WD x l} (hm : m = 1) (h : V.IsTensorProductWD c U)
    (hV : SmallF V) (hc : SmallF c) : SmallF U := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [smallF_iff M, (WeilDeligneDictionary.Fin1.parameterTensorCompat_holds x M _ _ _ V c U).1 h]
  refine ((smallF_iff M V).1 hV).tensor₉ ?_
  subst hm
  have hI : c.Irr := ⟨one_pos, fun S _ => by
    rcases eq_or_ne S ⊥ with h0 | h0
    · exact Or.inl h0
    · refine Or.inr (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le S) ?_))
      have : Module.finrank ℂ S ≠ 0 := fun h1 => h0 (Submodule.finrank_eq_zero.1 h1)
      rw [Module.finrank_fin_fun]
      omega⟩
  obtain ⟨a, t, e⟩ := (WeilDeligneDictionary.pIrr WeilDeligneDictionary.flat x M 1 c).1 hI
  intro b hb
  have hs := (smallF_iff M c).1 hc
  rw [e] at hb hs
  rw [Multiset.mem_singleton.1 hb]
  exact hs.single

theorem small_res {y : LF} (e : Ext x y) {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) (hV : SmallF V) :
    SmallF U := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', ho⟩ := WeilDeligneDictionary.exists_model_extension x y e M
  rw [smallF_iff M', (WeilDeligneDictionary.Fin1.pRes x y e M M' 1 ho n V U).1 h]
  exact small_parameter_bind ((smallF_iff M V).1 hV) _

theorem small_ind {ι : Type} [Fintype ι] {y : ι → LF} (e : ∀ i, Ext x (y i)) {m : ℕ} {V : ∀ i, WD (y i) m}
    {U : WD x n} (h : WD.IsInd e V U) (hV : ∀ i, SmallF (V i)) : SmallF U := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  choose M' ho using fun i => WeilDeligneDictionary.exists_model_extension x (y i) (e i) M
  rw [smallF_iff M, (WeilDeligneDictionary.Fin1.pInd x M ι y e M' (fun _ => 1) ho m n V U).1 h]
  exact IsSmallSymmetricParameter.sum _ _ fun i _ => small_parameter_bind ((smallF_iff (M' i) (V i)).1 (hV i)) _

end ArtinGaloisProofs.SmallnessUnderOperations
