import Gln.Functoriality.SmallRank.Statements.CMFields.Halving
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.TwistActionPoleCount
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem dbl_comm (t : Multiset ℂ) (a b : ℂ) : (t + t.map (a * ·)) + (t + t.map (a * ·)).map (· * b) =
    (t + t.map (b * ·)) + (t + t.map (b * ·)).map (· * a) := by
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def]
  have e1 : (fun x => a * x * b) = fun x => b * x * a := by funext x; ring
  have e2 : (fun x => x * b) = (b * ·) := by funext x; ring
  have e3 : (fun x => x * a) = (a * ·) := by funext x; ring
  rw [e1, e2, e3]; abel
theorem dbl_tw (t : Multiset ℂ) {a : ℂ} (h : a ^ 2 = 1) : (t + t.map (a * ·)).map (· * a) = t + t.map (a * ·) := by
  simp only [Multiset.map_add, Multiset.map_map, Function.comp_def]
  have e1 : (fun x => a * x * a) = fun x => x := by funext x; linear_combination x * h
  have e2 : (fun x => x * a) = (a * ·) := by funext x; ring
  rw [e1, e2, Multiset.map_id']; abel
theorem swap_split {α : Type} (X : Multiset α) (τ : α → α) (s : α → Prop) (inv : ∀ x, τ (τ x) = x)
    (nsw : ∀ x, s x → ¬ s (τ x)) (cov : ∀ x ∈ X, s x ∨ s (τ x)) (hS : X.map τ = X) :
    X = X.filter s + (X.filter s).map τ := by
  have h1 : X.filter s = (X.filter fun x => s (τ x)).map τ := by
    conv_lhs => rw [← hS]
    rw [Multiset.filter_map]; rfl
  have e : (X.filter s).map τ = X.filter fun x => ¬ s x := by
    conv_lhs => rw [h1]
    rw [Multiset.map_map]
    simp only [Function.comp_def, inv, Multiset.map_id']
    exact Multiset.filter_congr fun x hx => ⟨fun a b => nsw _ b a, fun a => (cov x hx).resolve_left a⟩
  rw [e, Multiset.filter_add_not]
variable {k : Fld} [NumberField k]
theorem satakeOfIsobaric_add (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) : satI (A + B) v = satI A v + satI B v := Multiset.add_bind _ _ _
theorem eventually_satake_twist (hG : Glob) (χ : Hecke k) (A : Isob k) : ∀ᶠ v in cofinite,
    satI (twI χ A) v = (satI A v).map (· * (lch χ v (SymplecticTransfer.unif v) : ℂ)) := by
  have ev : ∀ᶠ v in cofinite, ∀ y ∈ A.toFinset, (y.f.loc v).Sph ∧ ((y.f.tw χ).loc v).Sph :=
    (Filter.eventually_all_finset _).2 fun y _ => (UnitarityOfLifts.glob_sph hG y).and (UnitarityOfLifts.glob_sph hG (cf (y.f.tw χ) y.2))
  filter_upwards [ev] with v hv
  unfold satI twI
  rw [Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun y hy => ?_
  have hs := hv y (Multiset.mem_toFinset.2 hy)
  exact SupportCharacterSeparation.sat_tw hG y.f y.2 χ hs.1 hs.2
theorem unr_of_sph (hG : Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (χ : Hecke k) {v : AutomorphicTensorProduct.Pl k}
    (s : (π.loc v).Sph) (s' : ((π.tw χ).loc v).Sph) : χ.Unr v := by
  obtain ⟨Z, -, a⟩ := SupportCharacterSeparation.sat_ex hG π hn s
  obtain ⟨Z', -, a'⟩ := SupportCharacterSeparation.sat_ex hG (π.tw χ) hn s'
  obtain ⟨-, -, -, d, -, -, -, t, -⟩ := hG k n π v hn
  have c : Continuous (lch χ v) := χ.loc_cont v
  have ne : supp (localComponentClass π v) ≠ 0 := LocalHarmonicAnalysis.DescendingProductExponents.supp_ne (hn.trans_eq d.symm)
  rw [(t χ).1, supp_tw c (hn.trans_eq d.symm)] at a'
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero ne
  have hb' := hb
  rw [a] at hb'
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hb'
  have m : tw (lch χ v) (ch (nu (ptV k v) z)) ∈ Z'.map fun z => ch (nu (ptV k v) z) := by
    rw [← a']; exact Multiset.mem_map_of_mem _ hb
  obtain ⟨z', -, e⟩ := Multiset.mem_map.1 m
  rw [twist_charClass] at e
  have e' := charClass_injective e
  have u : QuadraticCharacterInduction.Unr (lch χ v) := by
    have h2 := QuadraticCharacterInduction.unr_mul (⟨z', rfl⟩ : QuadraticCharacterInduction.Unr (nu (ptV k v) z')) (QuadraticCharacterInduction.unr_inv (⟨z, rfl⟩ : QuadraticCharacterInduction.Unr (nu (ptV k v) z)))
    rw [e', mul_inv_cancel_right (G := Chr (ptV k v))] at h2
    exact h2
  intro x hx
  exact QuadraticCharacterInduction.unr_iff.1 u x (F.mem_completionUnits_iff_ord.2 (LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := ptV k v) (k := 0) (by rw [neg_zero, zpow_zero]; exact hx)))
theorem half_step (SM : IsobaricStrongMultiplicityOne) (hG : Glob) {t : AutomorphicTensorProduct.Pl k → Multiset ℂ} {χ2 χ3 : Hecke k} {X2 X3 : Isob k}
    (d2 : Dbl t χ2 X2) (d3 : Dbl t χ3 X3) {p : AutomorphicTensorProduct.Pl k} (hs : SphI X3 p) (hp : ¬ χ2.Unr p) :
    ∃ U, U ≤ X3 ∧ X2 = U + twI χ2 U := by
  have q2 : ∀ x, (χ2.χ x : ℂ) ^ 2 = 1 := fun x => by
    have := congrArg Units.val (d2.1 x)
    simpa using this
  have hE : X2 + twI χ3 X2 = X3 + twI χ2 X3 := SM k _ _ (by
    filter_upwards [d2.2, d3.2, eventually_satake_twist hG χ3 X2, eventually_satake_twist hG χ2 X3] with v a b c d
    rw [satakeOfIsobaric_add, satakeOfIsobaric_add, c, d, a, b]
    exact dbl_comm _ _ _)
  have hS : twI χ2 X2 = X2 := SM k _ _ (by
    filter_upwards [d2.2, eventually_satake_twist hG χ2 X2] with v a c
    rw [c, a]
    exact dbl_tw _ (loc_sq q2 v _))
  let τ : CF k → CF k := fun π => cf (π.f.tw χ2) π.2
  let s : CF k → Prop := fun π => (π.f.loc p).Sph
  have inv : ∀ x, τ (τ x) = x := fun x => by
    show cf ((x.f.tw χ2).tw χ2) x.2 = x
    rw [PotentialAutomorphyCyclicTowers.tw_tw, PotentialAutomorphyCyclicTowers.tw_one]; · rfl
    intro y
    show (χ2.mul χ2).χ y = 1
    show χ2.χ y * χ2.χ y = 1
    rw [← sq]; exact d2.1 y
  have nsw : ∀ x, s x → ¬ s (τ x) := fun x a b => hp (unr_of_sph hG x.f x.2 χ2 a b)
  have cov : ∀ x ∈ X2, s x ∨ s (τ x) := fun x hx => by
    have m : x ∈ X3 + twI χ2 X3 := hE ▸ Multiset.mem_add.2 (Or.inl hx)
    rcases Multiset.mem_add.1 m with h | h
    · exact Or.inl (hs x h)
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 h
      right
      show s (τ (τ y))
      rw [inv]; exact hs y hy
  refine ⟨X2.filter s, ?_, swap_split X2 τ s inv nsw cov hS⟩
  have f : (X2 + twI χ3 X2).filter s = X3 := by
    rw [hE, Multiset.filter_add, Multiset.filter_eq_self.2 hs, Multiset.filter_eq_nil.2 ?_, add_zero]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact nsw y (hs y hy)
  calc X2.filter s ≤ (X2 + twI χ3 X2).filter s := Multiset.monotone_filter_left s (Multiset.le_add_right _ _)
    _ = X3 := f
theorem half (hG : BaseChangeAndInduction.Glob) : Half := by
  intro SM k _ t P anti H
  obtain ⟨χ3, X3, d3, -, -, -⟩ := H ∅
  have ev : ∀ᶠ v in cofinite, SphI X3 v := by
    have : ∀ᶠ v in cofinite, ∀ y ∈ X3.toFinset, (y.f.loc v).Sph :=
      (Filter.eventually_all_finset _).2 fun y _ => UnitarityOfLifts.glob_sph hG y
    filter_upwards [this] with v hv y hy using hv y (Multiset.mem_toFinset.2 hy)
  have fin : {v | ¬ SphI X3 v}.Finite := Filter.eventually_cofinite.1 ev
  by_contra hne
  have hno : ∀ U : Isob k, ∃ B : Finset (AutomorphicTensorProduct.Pl k), ¬ ∃ χ, (∀ v ∈ B, TrivAt χ v) ∧ Dbl t χ (U + twI χ U) ∧ P B (U + twI χ U) :=
    fun U => not_forall.1 (not_exists.1 hne U)
  choose f hf using hno
  obtain ⟨χ2, X2, d2, p2, tr, p, hpB, hpr⟩ := H (fin.toFinset ∪ X3.powerset.toFinset.biUnion f)
  have hs : SphI X3 p := by
    by_contra h
    exact hpB (Finset.mem_union_left _ (fin.mem_toFinset.2 h))
  obtain ⟨U, hU, e⟩ := half_step SM hG d2 d3 hs hpr
  have hm : f U ⊆ fin.toFinset ∪ X3.powerset.toFinset.biUnion f := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨U, Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hU), hv⟩)
  rw [e] at d2 p2
  exact hf U ⟨χ2, fun v hv => tr v (hm hv), d2, anti _ _ _ hm p2⟩
end TotallyRealFunctoriality
