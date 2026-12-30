import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.FixedVectorFactorization
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section triv
variable {G : Type} [Group G] {R : Rp G} {J : Subgroup G}

abbrev tr0 : Rp Unit := ⟨ℂ, 1⟩

theorem sch_tr0_holds : IsSchurIrreducible tr0 := by
  refine ⟨⟨inferInstance, fun W _ => eq_bot_or_eq_top W⟩, fun T _ => ⟨T 1, fun x => ?_⟩⟩
  have : x = x • (1 : ℂ) := by simp
  show T x = T 1 • x
  rw [this, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  simp

def triv (v₀ : R.Y) (h0 : v₀ ≠ 0) : LocalComponentDatum R J where
  Γ := Unit
  σ := tr0
  i := 1
  p := 1
  Jv := ⊤
  placeCondition₂ := ⟨fun _ => rfl, fun _ _ _ => Commute.one_left _, fun _ _ => one_mem _, fun _ _ => trivial⟩
  sch := sch_tr0_holds
  fd := inferInstance
  j := LinearMap.toSpanSingleton ℂ R.Y v₀
  hj := fun a y => by simp
  j0 := fun e => h0 (by simpa using LinearMap.congr_fun e (1 : ℂ))

theorem finrank_fixed_trivialRep : Module.finrank ℂ (UnitaryBaseChange.fx tr0 (⊤ : Subgroup Unit)) = 1 := by
  have : UnitaryBaseChange.fx tr0 (⊤ : Subgroup Unit) = ⊤ := eq_top_iff.2 fun y _ => mem_fx_iff₂.2 fun _ _ => by simp
  rw [this, finrank_top]
  exact Module.finrank_self ℂ

end triv

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)} {F : Frame N B C S}

theorem c_one (H : FrameFacts F) {h : FiniteAdelicUnitaryGroup₄ B C} {w : AutomorphyLiftingStatement.Pl k} (hw : prG C w h = 1) :
    prG C (AutomorphyLiftingStatement.conjPlace k w) h = 1 := by
  have e : pr B w (h.1.1 - 1) = 0 := by
    have : (pr B w h.1.1) = 1 := congrArg Units.val hw
    rw [map_sub, this, map_one, sub_self]
  have := H.dagger_local w _ e
  rw [map_sub, dagger_one, dagger_eq_inv_of_unitary, map_sub, map_one, sub_eq_zero] at this
  have h2 : prG C (AutomorphyLiftingStatement.conjPlace k w) h⁻¹ = 1 := Units.ext this
  simpa using h2

theorem c_eq (H : FrameFacts F) {g h : FiniteAdelicUnitaryGroup₄ B C} {w : AutomorphyLiftingStatement.Pl k} (hw : prG C w g = prG C w h) :
    prG C (AutomorphyLiftingStatement.conjPlace k w) g = prG C (AutomorphyLiftingStatement.conjPlace k w) h := by
  have := c_one H (h := g⁻¹ * h) (w := w) (by simp [hw])
  simpa [inv_mul_eq_one] using this

def io (H : FrameFacts F) (w : AutomorphyLiftingStatement.Pl k) (hw : AutomorphyLiftingStatement.conjPlace k w ≠ w) : (LocalAlgebraAt B w)ˣ →* FiniteAdelicUnitaryGroup₄ B C := (H.iota w hw).choose

theorem placeInclusion_spec (H : FrameFacts F) (w : AutomorphyLiftingStatement.Pl k) (hw : AutomorphyLiftingStatement.conjPlace k w ≠ w) :
    (io H w hw).range = LocalUnitarySubgroup₂ B C w ∧ (∀ x, prG C w (io H w hw x) = x) ∧
      ∀ x, io H w hw x ∈ F.K ↔ (x : LocalAlgebraAt B w) ∈ F.O w ∧ ((x⁻¹ : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) ∈ F.O w :=
  (H.iota w hw).choose_spec.2

def Cov (p u : AutomorphyLiftingStatement.Pl k) : Prop := u = p ∨ u = AutomorphyLiftingStatement.conjPlace k p

def Sup (p : AutomorphyLiftingStatement.Pl k) (f : FiniteAdelicUnitaryGroup₄ B C → FiniteAdelicUnitaryGroup₄ B C) : Prop :=
  ∀ g u, prG C u (f g) = if Cov p u then prG C u g else 1

theorem sup_io_prG (H : FrameFacts F) (w : AutomorphyLiftingStatement.Pl k) (hw : AutomorphyLiftingStatement.conjPlace k w ≠ w) :
    Sup w (fun g : FiniteAdelicUnitaryGroup₄ B C => io H w hw (prG C w g)) := by
  intro g u
  have s := placeInclusion_spec H w hw
  split_ifs with hu
  · rcases hu with rfl | rfl
    · exact s.2.1 _
    · exact c_eq H (s.2.1 _)
  · have mem : io H w hw (prG C w g) ∈ LocalUnitarySubgroup₂ B C w := s.1 ▸ ⟨_, rfl⟩
    exact mem_Gv'.1 mem u (not_or.1 hu).1 (not_or.1 hu).2

variable (act : AutomorphyLiftingStatement.Pl k → Prop) (rep : AutomorphyLiftingStatement.Pl k → AutomorphyLiftingStatement.Pl k) (E : AutomorphyLiftingStatement.Pl k → FiniteAdelicUnitaryGroup₄ B C → FiniteAdelicUnitaryGroup₄ B C)

structure IsPlaceDecomposition : Prop where
  r1 : ∀ u, act (rep u) ∧ Cov (rep u) u
  r2 : ∀ p u, act p → Cov p u → p = rep u
  sup : ∀ p, act p → Sup p (E p)
  one : ∀ p, ¬ act p → ∀ g, E p g = 1

variable {act rep E}

theorem IsPlaceDecomposition.ec (P : IsPlaceDecomposition act rep E) (H : FrameFacts F) :
    ∀ p q, p ≠ q → ∀ g g', Commute (E p g) (E q g') := fun p q ne g g' => by
  by_cases ap : act p
  · by_cases aq : act q
    · refine H.comm fun u => ?_
      by_cases hp : Cov p u
      · have hq : ¬ Cov q u := fun hq => ne ((P.r2 p u ap hp).trans (P.r2 q u aq hq).symm)
        right; rw [P.sup q aq g' u, if_neg hq]
      · left; rw [P.sup p ap g u, if_neg hp]
    · rw [P.one q aq]; exact Commute.one_right _
  · rw [P.one p ap]; exact Commute.one_left _

theorem IsPlaceDecomposition.prod (P : IsPlaceDecomposition act rep E) (l : List (AutomorphyLiftingStatement.Pl k)) (nd : l.Nodup) (g : FiniteAdelicUnitaryGroup₄ B C) (u : AutomorphyLiftingStatement.Pl k) :
    prG C u ((l.map fun p => E p g).prod) = if rep u ∈ l then prG C u g else 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp, nd'⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, List.prod_cons, map_mul, ih nd']
    by_cases h : rep u = p
    · have a1 : act p := h ▸ (P.r1 u).1
      have a2 : Cov p u := h ▸ (P.r1 u).2
      rw [P.sup p a1 g u, if_pos a2, if_neg (h ▸ hp), if_pos (h ▸ List.mem_cons_self), mul_one]
    · have e : prG C u (E p g) = 1 := by
        by_cases ap : act p
        · rw [P.sup p ap g u, if_neg fun c => h (P.r2 p u ap c).symm]
        · rw [P.one p ap, map_one]
      rw [e, one_mul]
      by_cases m : rep u ∈ l
      · rw [if_pos m, if_pos (List.mem_cons_of_mem _ m)]
      · rw [if_neg m, if_neg fun c => (List.mem_cons.1 c).elim h m]

variable (F) in
def Jof (T₁ : Finset (AutomorphyLiftingStatement.Pl k)) (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  F.K ⊓ ⨅ u ∈ T₁, (Q u).comap (prG C u)

theorem mem_Jof (H : FrameFacts F) {T₁ : Finset (AutomorphyLiftingStatement.Pl k)} {Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ} {g : FiniteAdelicUnitaryGroup₄ B C} :
    g ∈ Jof F T₁ Q ↔ (∀ u, (prG C u g : LocalAlgebraAt B u) ∈ F.O u) ∧ ∀ u ∈ T₁, prG C u g ∈ Q u := by
  simp only [Jof, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, H.mem_K]

theorem IsPlaceDecomposition.dec (P : IsPlaceDecomposition act rep E) (H : FrameFacts F) (T₁ : Finset (AutomorphyLiftingStatement.Pl k))
    (Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ) :
    ∀ g, ∃ S' : Finset (AutomorphyLiftingStatement.Pl k), ∀ l : List (AutomorphyLiftingStatement.Pl k), l.Nodup → (∀ p ∈ S', p ∈ l) →
      ∃ j ∈ Jof F T₁ Q, g = (l.map fun p => E p g).prod * j := fun g => by
  have fin := H.ae g.1.1
  refine ⟨(fin.toFinset ∪ T₁).image rep, fun l nd hl => ⟨_, (mem_Jof H).2 ⟨fun u => ?_, fun u hu => ?_⟩,
    (mul_inv_cancel_left _ g).symm⟩⟩
  · rw [map_mul, map_inv, P.prod l nd]
    split_ifs with h
    · rw [inv_mul_cancel]; exact one_mem _
    · rw [inv_one, one_mul]
      by_contra c
      exact h (hl _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ (fin.mem_toFinset.2 c))))
  · have h := hl _ (Finset.mem_image_of_mem rep (Finset.mem_union_right _ hu))
    rw [map_mul, map_inv, P.prod l nd, if_pos h, inv_mul_cancel]
    exact one_mem _

end glob
end ArtinGaloisProofs.UnitaryFormDimension
