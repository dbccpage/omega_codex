import Gln.AnabelianGeometry.Foundations.Combinatorics.IncidenceCohomology.CoboundaryKernel

namespace PadicSections
namespace G

def nontrivialClasses {V Cl E : Type} (pi : E → V × Cl) : Set Cl :=
  {c | 1 < Nat.card {e // (pi e).2 = c}}

abbrev NontrivialClassElement {V Cl E : Type} (pi : E → V × Cl) : Type := {e // (pi e).2 ∈ nontrivialClasses pi}

def nontrivialClassIncidence {V Cl E : Type} (pi : E → V × Cl) : NontrivialClassElement pi → V × nontrivialClasses pi :=
  fun e => ((pi e.1).1, ⟨(pi e.1).2, e.2⟩)

theorem eq_of_class_notMem_nontrivialClasses {V Cl E : Type} {pi : E → V × Cl} (hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite)
    (e e' : E) (h : (pi e).2 = (pi e').2) (hn : (pi e).2 ∉ nontrivialClasses pi) : e = e' := by
  have : Finite {e'' // (pi e'').2 = (pi e).2} := (hfin _).to_subtype
  have hle : Nat.card {e'' // (pi e'').2 = (pi e).2} ≤ 1 := not_lt.mp hn
  have := Finite.card_le_one_iff_subsingleton.mp hle
  have := Subsingleton.elim (⟨e, rfl⟩ : {e'' // (pi e'').2 = (pi e).2}) ⟨e', h.symm⟩
  exact congrArg Subtype.val this

theorem incidenceConnected_nontrivialClassIncidence {V Cl E : Type} {pi : E → V × Cl} (hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite)
    (hc : incidenceConnected pi) : incidenceConnected (nontrivialClassIncidence pi) := by
  intro V1 hV1
  apply hc V1
  intro e e' h
  by_cases hb : (pi e).2 ∈ nontrivialClasses pi
  · exact hV1 ⟨e, hb⟩ ⟨e', h ▸ hb⟩ (Subtype.ext h)
  · rw [eq_of_class_notMem_nontrivialClasses hfin e e' h hb]

theorem exists_nontrivialClassIncidence_snd_eq {V Cl E : Type} {pi : E → V × Cl} (c : nontrivialClasses pi) :
    ∃ e, (nontrivialClassIncidence pi e).2 = c := by
  obtain ⟨c, hc⟩ := c
  have hpos : 0 < Nat.card {e // (pi e).2 = c} := lt_trans Nat.zero_lt_one hc
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨⟨e, he ▸ hc⟩, Subtype.ext he⟩

theorem finite_nontrivialClassElement {V Cl E : Type} {pi : E → V × Cl} (hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite)
    (hB : (nontrivialClasses pi).Finite) : Finite (NontrivialClassElement pi) := by
  have : {e | (pi e).2 ∈ nontrivialClasses pi}.Finite :=
    (hB.biUnion fun c _ => hfin c).subset (by
      intro e he
      simp only [Set.mem_iUnion]
      exact ⟨_, he, rfl⟩)
  exact this.to_subtype

theorem range_incidenceDifferenceMap_comap (l : ℕ) [Fact l.Prime] {V Cl E : Type} {pi : E → V × Cl}
    (hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite) (hne : ∀ c : Cl, ∃ e, (pi e).2 = c) :
    LinearMap.range (incidenceDifferenceMap l pi) = (LinearMap.range (incidenceDifferenceMap l (nontrivialClassIncidence pi))).comap
      (LinearMap.funLeft (ZMod l) (ZMod l) (Subtype.val : NontrivialClassElement pi → E)) := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(x.1, fun c => x.2 c.1), by funext e; rfl⟩
  · rintro ⟨y, hy⟩
    classical
    refine ⟨(y.1, fun c => if h : c ∈ nontrivialClasses pi then y.2 ⟨c, h⟩
      else y.1 (pi (hne c).choose).1 - f (hne c).choose), ?_⟩
    funext e
    show y.1 (pi e).1 - (if h : (pi e).2 ∈ nontrivialClasses pi then y.2 ⟨(pi e).2, h⟩
      else y.1 (pi (hne (pi e).2).choose).1 - f (hne (pi e).2).choose) = f e
    split_ifs with hb
    · exact congrFun hy ⟨e, hb⟩
    · have hs := (hne (pi e).2).choose_spec
      have := eq_of_class_notMem_nontrivialClasses hfin _ e hs (by rw [hs]; exact hb)
      rw [this]
      exact sub_sub_cancel _ _

noncomputable def cokerEquivNontrivialClasses (l : ℕ) [Fact l.Prime] {V Cl E : Type} {pi : E → V × Cl}
    (hfin : ∀ c : Cl, {e | (pi e).2 = c}.Finite) (hne : ∀ c : Cl, ∃ e, (pi e).2 = c) :
    ((E → ZMod l) ⧸ LinearMap.range (incidenceDifferenceMap l pi)) ≃ₗ[ZMod l]
      ((NontrivialClassElement pi → ZMod l) ⧸ LinearMap.range (incidenceDifferenceMap l (nontrivialClassIncidence pi))) :=
  (Submodule.quotEquivOfEq _ _ (by
      rw [range_incidenceDifferenceMap_comap l hfin hne, LinearMap.ker_comp, Submodule.ker_mkQ])).trans
    (((LinearMap.range (incidenceDifferenceMap l (nontrivialClassIncidence pi))).mkQ ∘ₗ
      LinearMap.funLeft (ZMod l) (ZMod l) (Subtype.val : NontrivialClassElement pi → E)).quotKerEquivOfSurjective
      ((Submodule.mkQ_surjective _).comp
        (LinearMap.funLeft_surjective_of_injective (ZMod l) (ZMod l) _ Subtype.val_injective)))

end G
end PadicSections
