import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.CommonSubquotient
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Bx
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem fin_bd {α : Type*} {s : Set α} (hs : s.Finite) {Q : α → ℝ → Prop}
    (mono : ∀ a b b', b ≤ b' → Q a b → Q a b') (h : ∀ a ∈ s, ∃ b, Q a b) : ∃ b, ∀ a ∈ s, Q a b := by
  choose! f hf using h
  obtain ⟨B, hB⟩ := (hs.image f).bddAbove
  exact ⟨B, fun a m => mono a _ _ (hB ⟨a, m, rfl⟩) (hf a m)⟩

theorem exists_exponent_of_cuspidal {x : Pt} {c : Cl x} (h : Cu c) : ∃ t, Ex c t := by
  obtain ⟨n, σ, s, rfl⟩ := h
  obtain ⟨t, ht⟩ := BaseChangeAndInduction.Cv.exists_exponent_of_supercuspidal s
  exact ⟨t, (ex_cl s.2.1).2 ht⟩

theorem bd_cl {x : Pt} {a : Cl x} (h : 0 < dm a) : ∃ b : ℝ, ∀ c ∈ supp a, ∃ t : ℝ, |t| ≤ b ∧ Ex c t := by
  obtain ⟨b, hb⟩ := fin_bd (Q := fun c b => ∃ t : ℝ, |t| ≤ b ∧ Ex c t) (supp a).toFinset.finite_toSet
    (fun _ _ _ l ⟨t, i, e⟩ => ⟨t, i.trans l, e⟩)
    fun c m => let ⟨t, e⟩ := exists_exponent_of_cuspidal (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp h c (by simpa using m)); ⟨|t|, t, le_rfl, e⟩
  exact ⟨b, fun c m => hb c (by simpa using m)⟩

theorem exponent_support_unramifiedChar {x : Pt} {z : ℂ} {c : Cl x} (m : c ∈ supp (ch (nu x z))) : Ex c z.re := by
  have k := nu_cont (x := x) z
  rw [(cuspidal_charClass k).supp, Multiset.mem_singleton] at m
  subst m
  intro u
  rw [centralChar_charClass k, dim_charClass k, norm_nu]
  simp
end BaseChangeAndInduction.Bx
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem bdEx : BdEx := by
  intro k _ S n φ
  obtain ⟨b0, h0⟩ := φ.unr
  let Q : AutomorphicTensorProduct.Pl k → ℝ → Prop := fun v b => v ∉ S → ∀ a ∈ φ.D v, ∀ c ∈ supp a, ∃ t : ℝ, |t| ≤ b ∧ Ex c t
  have mono : ∀ v b b', b ≤ b' → Q v b → Q v b' := fun v b b' l q hv a m c mc =>
    let ⟨t, i, e⟩ := q hv a m c mc; ⟨t, i.trans l, e⟩
  have each : ∀ v, ∃ b, Q v b := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h => absurd hv h⟩
    · have gv := (φ.gen v hv).1
      obtain ⟨B, hB⟩ := Bx.fin_bd (Q := fun a b => a ∈ φ.D v → ∀ c ∈ supp a, ∃ t : ℝ, |t| ≤ b ∧ Ex c t)
        (φ.D v).toFinset.finite_toSet
        (fun a b b' l q m c mc => let ⟨t, i, e⟩ := q m c mc; ⟨t, i.trans l, e⟩)
        fun a m => let ⟨b, h⟩ := Bx.bd_cl (gv a (by simpa using m)).1; ⟨b, fun _ => h⟩
      exact ⟨B, fun _ a m => hB a (by simpa using m) m⟩
  obtain ⟨b1, h1⟩ := Bx.fin_bd (Filter.eventually_cofinite.1 h0) mono fun v _ => each v
  refine ⟨max b0 b1, fun v hv a m c mc => ?_⟩
  have : ∃ t : ℝ, |t| ≤ max b0 b1 ∧ Ex c t := by
    by_cases e : ∀ a ∈ φ.D v, ∃ z : ℂ, |z.re| ≤ b0 ∧ a = ch (nu _ z)
    · obtain ⟨z, hz, rfl⟩ := e a m
      exact ⟨z.re, hz.trans (le_max_left _ _), Bx.exponent_support_unramifiedChar mc⟩
    · obtain ⟨t, i, x⟩ := h1 v e hv a m c mc
      exact ⟨t, i.trans (le_max_right _ _), x⟩
  obtain ⟨t, i, x⟩ := this
  exact ⟨t, i, x⟩
end BaseChangeAndInduction
end
end
