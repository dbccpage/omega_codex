import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.EichlerShimura.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.FarTestBounds

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.Empty
open FormsAsCovers FormsAsCovers.Summit FormsAsCovers.Summit.Fibres

section
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Global FormsAsCovers.Period Filter Finset NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph IsGauss)
open GaussianFoundations.Ideles (Place pnorm)

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {P ι : Type} [Divisors P] {Y : GaussianFoundations.Flow} {B : Boxes (Fld n) Y ι}
  {𝒯 : AddSubmonoid (Y → ℝ)} {D : Base B (total P) 𝒯} {S : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {pr : P → Pair n} {𝔭 : Place (Fld n)}
  [IsGauss (Fld n)] [Countable 𝒯] {α : Fin (frank n) → ℂ}

theorem recurs (tame : FormsAsCovers.Tests.Cusp.IsTame N φ) (good : 𝔭 ∉ S) (satake : RamanujanBound.Statement.HasSatake 𝔭 φ α) (h : IsFactor N D S pr) :
    Fibres.SatisfiesRecurrence₂ D d 𝔭 (fun s T => Fibres.test pr T (weightAt N φ 1 s) (D.special 𝔭)) (heckePoly α) := by
  have sp := h.isSpecial good
  refine sp.1.of_inner ?_
  obtain ⟨G, rfl⟩ := h.liesOver.good 𝔭 good
  have w (s) := (isShort_weightAt tame 1 s).rapid sp.charts
  filter_upwards [eventually_inner_of_rich (h.liesOver.decomposes tame G satake sp.charts), inner_decomposes D G.v,
    eventually_forall_of_round_congr (q := fun _ => True) (fun s _ => sp.inner_test (d := d) (w s).1 (w s).2) fun _ _ e => by simp only [weightAt, e]] with I dec out eq χ Λ test ignores
  have key (L : ℂ →L[ℝ] ℝ) := ignores (frank n + frank n + 1) (∑ j ∈ range (frank n + frank n + 1), L ((heckePoly α).coeff j) • fun s =>
    Fibres.test pr I.S (weightAt N φ 1 (s + j * Real.log (pnorm G.v))) (D.special G.v) (χ s)) fun s => by
      rw [Finset.sum_apply]
      exact mem_nulls.2 (out (dec I.angles (I.isTest_iff.2 (test s).choose_spec) L s) fun j M => congrArg (L _ * ·) (eq _ trivial (test s).choose_spec M))
  rw [pairing_apply, sum_subset (Polynomial.supp_subset_range (Nat.lt_succ_of_le (natDegree_heckePoly α))) (by simp +contextual)]
  exact Complex.ext (by simpa using key Complex.reCLM) (by simpa using key Complex.imCLM)

theorem recurs_one (tame : FormsAsCovers.Tests.Cusp.IsTame N φ) (good : 𝔭 ∉ S) (satake : RamanujanBound.Statement.HasSatake 𝔭 φ α) {x : (P → Pair n) × ℂ} (h : IsFactor N D S x.1) :
    Fibres.SatisfiesRecurrence₂ D d 𝔭 (Fibres.factorTestProduct N φ [x] (D.special 𝔭)) (heckePoly α) :=
  recurs (d := d) (tame_smul tame x.2) good (satake_smul satake x.2) h

end

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField MeasureTheory
open Grand (HasField Fld frank Arith thetaCode Chain)
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (Place DegOne)
open GaussianFoundations.Integers (Realisation)

variable {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero N]
  {L : Lin} [World L] [Arith L] {Z : Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ}
  {α : Place (Fld n) → Fin (frank n) → ℂ} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ}

set_option maxHeartbeats 1600000 in
theorem exists_density (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (tame : FormsAsCovers.Tests.Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1) :
    ∀ᶠ S : Finset (Place (Fld n)) in atTop,
    ∀ ⦃Y⦄ ⦃M : GaussianFoundations.Integers.Cover (thetaCode L) Y⦄ ⦃Γ : LanglandsGroupTheory.Labels M (Fld n)⦄ ⦃q : flow Λ →ₜ* flow Γ⦄, Fast.IsRestriction q → Y.Lie →
    ∀ ⦃L' : Lin⦄ [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] ⦃R : Realisation M L'⦄ ⦃P : Type⦄ [Divisors P] ⦃Fr' c⦄
      (X : FormsAsCovers.Summit.Cover.Bands (P := P) (n := Graph.base n) R Γ S Fr' c),
    ∀ ⦃x : (P → Pair n) × ℂ⦄, IsFamily x.1 → (∀ p, (x.1 p).det = c p) → ∀ (d : ℕ) [NeZero d], ∀ᶠ T in theories P d, ∀ ⦃a χ V⦄,
      T.IsTest (fun _ => True) a χ → (∀ J, X.base.IsThick T V J) →
        X.legs.Nonempty ∧ ∃ g, IsDensity (n := n) N X.base φ [x] T χ V g ∧ IsSolution (Period.recurrence (n := n) α ramanujan) Fr S (g ∘ q) := by
  have few := Ideal.finite_factors (I := .span {(N : 𝓞 (Fld n))}) (by simp [NeZero.ne])
  filter_upwards [FormsAsCovers.Cover.exists_solution (n := Graph.base n) (Fast.isOrdinary (n := Graph.base n) abs (FormsAsCovers.Cover.isTrue_base true)) frob, eventually_ge_atTop few.toFinset]
    with S sol big
  have level : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal := fun 𝔭 => mt fun m => big (by simpa using m)
  intro Y M Γ q res lie L' _ _ _ R P _ Fr' c X x fam det d _
  have := X.countable.1.to_subtype; have := X.countable.2
  have h := X.isFactor fam det rank level
  filter_upwards [(areFibreIndependent_factorTestProduct (d := d) (l := [x]) tame (List.forall_mem_singleton.2 h) X.supply).rules X.supply (fun J => X.good J J.2) fun v => heckePoly (α v)]
    with T rules a χ V test thick
  replace rules := rules test thick
  obtain ⟨u, loc, extend, density⟩ := FormsAsCovers.Cover.exists_extend rules.1 X.enough
  exact (sol res lie (FormsAsCovers.Cover.group_eq_fixing (n := Graph.base n) abs (FormsAsCovers.Cover.isTrue_base true) res).1 R (Period.recurrence (n := n) α ramanujan) loc <|
    (Subtype.val_injective.tendsto_cofinite.eventually (S.eventually_cofinite_notMem.and satake)).mono fun v k => extend _ _ (rules.2 v k.1
      (recurs_one tame k.1 k.2 h))).imp_right (.imp fun f => .imp_left (density f))

variable (N Fr φ) in
def Vanishes (S : Finset (Place (Fld n))) : Prop := ∀ (C : LieCover Λ) {P : Type} [Divisors P] {pr : P → Pair n}
  (X : FormsAsCovers.Summit.Cover.Bands (n := Graph.base n) C.R C.labels S (C.q ∘ Fr) fun p => (pr p).det) {x : (P → Pair n) × ℂ}, Near.IsSquare pr x.1 →
    ∀ (d : ℕ) [NeZero d] (lines : List (P → ℝ)) (Ψ : flow C.labels → ℝ), Continuous Ψ ∧ HasCompactSupport Ψ →
      ((0 : PolarisedTester P), Ψ) ∈ integrals (n := n) N d φ X.base [x] lines

theorem eventually_vanishes (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (tame : FormsAsCovers.Tests.Cusp.IsTame N φ)
    (satake : ∀ᶠ v in cofinite, RamanujanBound.Statement.HasSatake v φ (α v)) (ramanujan : ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1)
    (empty : ∀ (C : LieCover Λ) (f : _ → ℝ), (Period.recurrence (n := n) α ramanujan).Holds (C.q ∘ Fr) f → f = 0) : ∀ᶠ S in atTop, Vanishes N Fr φ S := by
  filter_upwards [exists_density abs true frob rank tame satake ramanujan] with S all
  intro C P _ pr X x sq d _ lines Ψ k
  refine ⟨k, ?_⟩
  filter_upwards [all C.restricts C.lie X sq.snd sq.det d] with T dens H a χ V g _ test thick one
  obtain ⟨_, t⟩ := thick_top.exists_op test (points lines)
  obtain ⟨⟨J, m⟩, g', two, sol⟩ := dens t thick.slack
  have z : g' = 0 := empty C g' ((holds_onto _ C.onto.surjective).1 sol.holds)
  have e : g = g' := HasDensity.unique one two X.supply (by norm_num) (J := ⟨J, m⟩) trivial
  rw [e, z]
  simp

variable {S : Finset (Place (Fld n))} {P : Type} [Divisors P] {pr : P → Pair n} {d : ℕ} [NeZero d] {h : Recurrence (Fld n)} {B : TowerBands Fr S pr} {K : FactorListData P n}
  {x : (P → Pair n) × ℂ}

theorem Vanishes.gives (v : Vanishes N Fr φ S) (e : K.forms = [x]) (sq : Near.IsSquare pr x.1) {y} (m : y ∈ B.gives N d φ h K) : (0, y.2) ∈ B.gives N d φ h K :=
  ⟨m.1, m.2.mono fun j k i => (k i).imp fun Ψ => .imp_left fun a => by
    have := v (B.C j) (B.X j) sq d K.lines Ψ a.1
    rw [e]
    exact this⟩

def Vanishes.zero (v : Vanishes N Fr φ S) (e : K.forms = [x]) (sq : Near.IsSquare pr x.1) {y 𝓛 𝓜} (F : Flight d N φ h B K y 𝓛) (z : 0 ∈ 𝓜) : Flight d N φ h B K y 𝓜 where
  J := F.J
  countable := F.countable
  x j := (0, (F.x j).2)
  c := F.c
  mem j := ⟨v.gives e sq (F.mem j).1, z⟩
  gives p := by
    have := v.gives e sq (F.gives p)
    simpa [Finsupp.linearCombination_apply] using this

theorem Vanishes.zero_test (v : Vanishes N Fr φ S) (e : K.forms = [x]) (sq : Near.IsSquare pr x.1) {y 𝓛 𝓜} (F : Flight d N φ h B K y 𝓛) (z : 0 ∈ 𝓜) (ψ) :
    (v.zero e sq F z).test ψ = 0 := by
  simp [Flight.test, Vanishes.zero, Finsupp.linearCombination_apply]

end UnramifiedPlaces.PotentialAutomorphy.Empty
