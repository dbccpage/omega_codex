import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.LocalDefs
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
def MatrixAlgebraWithInvolution₂ (n : ℕ) (A : Type) : Type := Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A
section ms
variable {n : ℕ} {A : Type} [CommRing A] [StarRing A]
instance : Ring (MatrixAlgebraWithInvolution₂ n A) := inferInstanceAs (Ring (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A))
instance {R : Type} [CommRing R] [Algebra R A] : Algebra R (MatrixAlgebraWithInvolution₂ n A) := inferInstanceAs (Algebra R (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A))
instance [TopologicalSpace A] : TopologicalSpace (MatrixAlgebraWithInvolution₂ n A) := inferInstanceAs (TopologicalSpace (Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A))
abbrev MatrixAlgebraWithInvolution₂.m (x : MatrixAlgebraWithInvolution₂ n A) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A := x
instance : StarRing (MatrixAlgebraWithInvolution₂ n A) where
  star x := OddFormMatrix n A * x.mᴴ * OddFormMatrix n A
  star_involutive x := by
    show OddFormMatrix n A * (OddFormMatrix n A * x.mᴴ * OddFormMatrix n A)ᴴ * OddFormMatrix n A = x.m
    simp only [Matrix.conjTranspose_mul, UnitaryLift.oddFormMatrix_conjTranspose, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self,
      Matrix.mul_one]
    rw [← Matrix.mul_assoc, UnitaryLift.oddFormMatrix_mul_self, Matrix.one_mul]
  star_mul x y := by
    show OddFormMatrix n A * (x.m * y.m)ᴴ * OddFormMatrix n A = OddFormMatrix n A * y.mᴴ * OddFormMatrix n A * (OddFormMatrix n A * x.mᴴ * OddFormMatrix n A)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (OddFormMatrix n A) (OddFormMatrix n A), UnitaryLift.oddFormMatrix_mul_self, Matrix.one_mul]
  star_add x y := by
    show OddFormMatrix n A * (x.m + y.m)ᴴ * OddFormMatrix n A = OddFormMatrix n A * x.mᴴ * OddFormMatrix n A + OddFormMatrix n A * y.mᴴ * OddFormMatrix n A
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
end ms
def DoubleCosetSet₃ {G : Type} [Group G] (J : Subgroup G) (t : G) : Set G := {x | ∃ a ∈ J, ∃ b ∈ J, x = a * t * b}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
section loc
variable (n) (v : V E)
abbrev LocalInvolutionMatrixUnits : Type := (MatrixAlgebraWithInvolution₂ n (SemilocalCompletion v))ˣ
def EntrywiseCongruenceSubgroup (e : OddUnitaryIndex n → OddUnitaryIndex n → ℕ) : Subgroup (LocalInvolutionMatrixUnits n v) := Subgroup.closure {g | g ∈ UnitaryLift.SemilocalIntegralGL (OddUnitaryIndex n) v ∧
  ∀ a b, ‖(g.val.m - 1) a b‖ ≤ (UnitaryLift.residueCardAbove v)⁻¹ ^ e a b}
abbrev IntegralLevelSubgroup : Subgroup (LocalInvolutionMatrixUnits n v) := EntrywiseCongruenceSubgroup n v 0
abbrev PrincipalLevelSubgroup (j : ℕ) : Subgroup (LocalInvolutionMatrixUnits n v) := EntrywiseCongruenceSubgroup n v fun _ _ => j
abbrev IwH : Subgroup (LocalInvolutionMatrixUnits n v) := EntrywiseCongruenceSubgroup n v fun a b => if ixE n b < ixE n a then 1 else 0
variable {n v}
def Kind (J : Subgroup (LocalInvolutionMatrixUnits n v)) (t : LocalInvolutionMatrixUnits n v) : Prop := (J = IntegralLevelSubgroup n v ∧ t = 1) ∨
  ∃ τ : OddUnitaryIndex n → (SemilocalCompletion v)ˣ, t.val.m = Matrix.diagonal (fun a => (τ a).val) ∧
    ((J = IwH n v ∧ ∀ a b, ixE n a < ixE n b → ‖(τ a).val‖ < ‖(τ b).val‖) ∨
     ((∃ j, 1 ≤ j ∧ J = PrincipalLevelSubgroup n v j) ∧ (∀ a b, ixE n a ≤ ixE n b → ‖(τ a).val‖ ≤ ‖(τ b).val‖) ∧
      (∀ a b, ‖(τ a).val‖ = ‖(τ b).val‖ → τ a = τ b) ∧ τ (.inr ()) = 1 ∧
      ∀ a b, τ a = τ b → τ (Sum.map Sum.swap id a) = τ (Sum.map Sum.swap id b)))
def fK (J : Subgroup (LocalInvolutionMatrixUnits n v)) (t g : LocalInvolutionMatrixUnits n v) : ℂ := if g ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t) then 1 else 0
def φK (J : Subgroup (LocalInvolutionMatrixUnits n v)) (t x : LocalInvolutionMatrixUnits n v) : ℂ := if x ∈ DoubleCosetSet₃ J t then 1 else 0
end loc
def InertPointwiseMatching : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E), UnitaryLift.Unr E → ¬ Split v → 1 ≤ n →
  ∀ J (t : LocalInvolutionMatrixUnits n v), Kind J t → IsOpen (J : Set (LocalInvolutionMatrixUnits n v)) ∧ IsCompact (J : Set (LocalInvolutionMatrixUnits n v)) ∧ Lev J (fK J t) ∧
  ∀ γ : LocalInvolutionMatrixUnits n v, (γ.val.m.charpoly.map (evO (UnitaryLift.chosenPlaceAbove₂ v))).Separable →
    (∃ h : LocalInvolutionMatrixUnits n v, star h = h ∧ star γ * h * γ = h) →
    ∃ d, MatchingRealisedBy J (fK J t) (φK J t) γ d ∧ (J = IntegralLevelSubgroup n v → γ ∈ J → d ∈ J)
variable (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
abbrev LocalisedAlgebra (w : Pl E) : Type := Fv E w ⊗[E] 𝔅
scoped instance topologicalSpace_localAlgebra (w : Pl E) : TopologicalSpace (LocalisedAlgebra 𝔅 w) := moduleTopology (Fv E w) _
variable {𝔅}
def prW (w : Pl E) : FiniteAdelicUnits₃ E 𝔅 →* (LocalisedAlgebra 𝔅 w)ˣ :=
  Units.map (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅)).toRingHom.toMonoidHom
variable (E n 𝔅) in
structure Fr where
  SB : Finset (Pl E)
  Conj_ne_and_conj_mem : ∀ w ∈ SB, cP w ≠ w ∧ cP w ∈ SB
  div : ∀ w ∈ SB, ∀ x : LocalisedAlgebra 𝔅 w, x ≠ 0 → IsUnit x
  ψ : ∀ w, w ∉ SB → (LocalisedAlgebra 𝔅 w ≃ₐ[Fv E w] Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w))
  K : ∀ w : Pl E, Subgroup (LocalisedAlgebra 𝔅 w)ˣ
  K_spl : ∀ w hw x, x ∈ K w ↔ Units.map (ψ w hw).toRingEquiv.toRingHom.toMonoidHom x ∈ SymplecticTransfer.IntegralGLSubgroup w _
  K_div : ∀ w ∈ SB, ∀ x, x ∈ K w ↔ ‖Algebra.norm (Fv E w) x.val‖ = 1
  K_open : ∀ w, IsOpen (K w : Set (LocalisedAlgebra 𝔅 w)ˣ)
  K_cpt : ∀ w, IsCompact (K w : Set (LocalisedAlgebra 𝔅 w)ˣ)
  pr : ∀ v : V E, (∀ w ∈ v.1, w ∉ SB) → (FiniteAdelicUnits₃ E 𝔅 →* LocalInvolutionMatrixUnits n v)
  projectionStar : ∀ v hv x, pr v hv (star x) = star (pr v hv x)
  pr_eq : ∀ v hv (w : Ov v) x, Matrix.reindex (ixE n) (ixE n) ((pr v hv x).val.m.map (evO w)) =
    ψ w.1 (hv _ w.2) (prW w.1 x).val
  K_star : ∀ w (x : FiniteAdelicUnits₃ E 𝔅), prW w x ∈ K w → prW (cP w) (star x) ∈ K (cP w)
  star_loc : ∀ w (x y : FiniteAdelicUnits₃ E 𝔅), prW w x = prW w y → prW (cP w) (star x) = prW (cP w) (star y)
  cont : ∀ w : Pl E, Continuous (prW (𝔅 := 𝔅) w)
  ext : ∀ x y : FiniteAdelicUnits₃ E 𝔅, (∀ w, prW w x = prW w y) → x = y
  ae : ∀ x : FiniteAdelicUnits₃ E 𝔅, ∀ᶠ w in cofinite, prW w x ∈ K w
  glue : ∀ y : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ, (∀ᶠ w in cofinite, y w ∈ K w) → ∃ x : FiniteAdelicUnits₃ E 𝔅, ∀ w, prW w x = y w
  inc : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ →* FiniteAdelicUnits₃ E 𝔅
  inc_cont : ∀ w, Continuous (inc w)
  inc_self : ∀ w x, prW w (inc w x) = x
  inc_ne : ∀ w x u, u ≠ w → prW u (inc w x) = 1
  lev : ∀ J : ∀ w : Pl E, Subgroup (LocalisedAlgebra 𝔅 w)ˣ, (∀ w, IsOpen (J w : Set (LocalisedAlgebra 𝔅 w)ˣ) ∧ J w ≤ K w) →
    (∀ᶠ w in cofinite, J w = K w) → IsOpen {x : FiniteAdelicUnits₃ E 𝔅 | ∀ w, prW w x ∈ J w} ∧ IsCompact {x : FiniteAdelicUnits₃ E 𝔅 | ∀ w, prW w x ∈ J w}
  nhd : ∀ X ∈ 𝓝 (1 : FiniteAdelicUnits₃ E 𝔅), ∃ (S : Finset (Pl E)) (Y : ∀ w : Pl E, Set (LocalisedAlgebra 𝔅 w)ˣ), (∀ w, Y w ∈ 𝓝 1) ∧
    ∀ x, (∀ w ∈ S, prW w x ∈ Y w) → (∀ w, prW w x ∈ K w) → x ∈ X
variable (Z : Fr E n 𝔅)
theorem Fr.nS {v : V E} (hv : ¬ Split v) : ∀ w ∈ v.1, w ∉ Z.SB := fun w hw h => hv fun u e => by
  obtain ⟨y, hy⟩ := v.2
  have h1 := hw; have h2 := u.2
  simp only [hy, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have e' : cP y = y := by
    rcases h2 with h2 | h2
    · rwa [h2] at e
    · rw [h2] at e; exact e.symm.trans (AutomorphyLiftingStatement.cPl_cPl y)
  have : w = y := by rcases h1 with h1 | h1; exacts [h1, h1.trans e']
  exact (Z.Conj_ne_and_conj_mem w h).1 (this ▸ e')
abbrev Fr.prI {v : V E} (hv : ¬ Split v) : FiniteAdelicUnits₃ E 𝔅 →* LocalInvolutionMatrixUnits n v := Z.pr v (Z.nS hv)
abbrev Fr.gl {w : Pl E} (hw : w ∉ Z.SB) : (LocalisedAlgebra 𝔅 w)ˣ →* AutomorphicComparison.GLv (Fin (2 * n + 1)) w :=
  Units.map (Z.ψ w hw).toRingEquiv.toRingHom.toMonoidHom
structure FrameLevel₂ where
  Jw : ∀ w : Pl E, Subgroup (LocalisedAlgebra 𝔅 w)ˣ
  Jv : ∀ v : V E, Subgroup (LocalInvolutionMatrixUnits n v)
  op : ∀ w, IsOpen (Jw w : Set (LocalisedAlgebra 𝔅 w)ˣ) ∧ Jw w ≤ Z.K w
  ae : ∀ᶠ w in cofinite, Jw w = Z.K w
  st : ∀ w (x : FiniteAdelicUnits₃ E 𝔅), prW w x ∈ Jw w → prW (cP w) (star x) ∈ Jw (cP w)
  inert : ∀ v (hv : ¬ Split v) (w : Ov v) x, prW w.1 x ∈ Jw w.1 ↔ Z.prI hv x ∈ Jv v
variable {Z}
def FrameLevel₂.J (L : FrameLevel₂ Z) : Subgroup (FiniteAdelicUnits₃ E 𝔅) := ⨅ w, (L.Jw w).comap (prW w)
def FrameLevel₂.U (L : FrameLevel₂ Z) : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅) := L.J.subgroupOf _
structure LevelTestFunction (L : FrameLevel₂ Z) (W : UnitaryTraceComparison.Half E) where
  t : ∀ v : V E, LocalInvolutionMatrixUnits n v
  kind : ∀ v, ¬ Split v → Kind (L.Jv v) (t v)
  F : FiniteAdelicUnits₃ E 𝔅 → ℂ
  dep : ∀ x y, (∀ w ∈ W.W, prW w x = prW w y) → F x = F y
  inv : ∀ j ∈ L.J, ∀ x, F (j * x) = F x ∧ F (x * j) = F x
  fin : ∃ X : Finset (FiniteAdelicUnits₃ E 𝔅), ∀ y, F y ≠ 0 → ∃ x ∈ X, ∀ w ∈ W.W, prW w (x⁻¹ * y) ∈ L.Jw w
variable {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E}
def LevelTestFunction.f (τ : LevelTestFunction L W) (g : FiniteAdelicUnits₃ E 𝔅) : ℂ :=
  if ∀ v (hv : ¬ Split v), Z.prI hv g ∈ DoubleCosetSet₃ (L.Jv v ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (τ.t v)) then τ.F g else 0
def LevelTestFunction.φ (τ : LevelTestFunction L W) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ :=
  if (∀ v (hv : ¬ Split v), Z.prI hv x ∈ DoubleCosetSet₃ (L.Jv v) (τ.t v)) ∧ ∀ w, cP w ∈ W.W → prW w x ∈ L.Jw w then τ.F x else 0
def LevelTestFunction.Reg (τ : LevelTestFunction L W) (u : Pl E) : Prop := u ∈ W.W ∧ ∃ hu : u ∉ Z.SB,
  ∀ y, τ.F y ≠ 0 → (Z.gl hu (prW u y)).val.charpoly.Separable
def LevelTestFunction.Cusp (τ : LevelTestFunction L W) (w : Pl E) : Prop := w ∈ W.W ∧ ∃ hw : w ∉ Z.SB, ∀ y (i : _ → (LocalisedAlgebra 𝔅 w)ˣ),
  (∀ g, Z.gl hw (i g) = g) → SimpleTraceFormula.CuspLoc fun g => τ.F (y * Z.inc w (i g))
def AdelicMatchingAt (Z : Fr E n 𝔅) : Prop := ∀ (L : FrameLevel₂ Z) (W : UnitaryTraceComparison.Half E) (τ : LevelTestFunction L W),
  IsOpen (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) ∧ IsCompact (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) ∧ Lev L.J τ.f ∧
  SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f g.1) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ τ.φ ∧ SimpleTraceFormula.BiInv L.U (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f g.1) ∧ SimpleTraceFormula.BiInv L.J τ.φ ∧
  ∀ γ : 𝔅ˣ, (minpoly E γ.val).Separable → (minpoly E γ.val).natDegree = 2 * n + 1 →
    (∃ h : 𝔅ˣ, star h = h ∧ star γ * h * γ = h) → ∃ d, MatchingRealisedBy L.J τ.f τ.φ (rat γ) d
def AllF (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅], Arc (E := E) 𝔅 (2 * n + 1) → Fr E n 𝔅 → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅), UnitaryLift.Unr E → 1 ≤ n →
    P E n 𝔅 A Z
def AdelicMatchingOfLocalMatching : Prop := InertPointwiseMatching → Soft → AllF fun _ _ _ _ _ _ _ _ _ _ _ _ Z => AdelicMatchingAt Z
def IsSmoothAdmissibleUnitarisable {G : Type} [Group G] [TopologicalSpace G] (M : Rp G) : Prop := SymplecticTransfer.Smooth M.π ∧ SymplecticTransfer.Admis M.π ∧ LocalHarmonicAnalysis.IsUnitarizableSmooth M.π
structure Ident (Z : Fr E n 𝔅) (W : UnitaryTraceComparison.Half E) (ok : ∀ L : FrameLevel₂ Z, LevelTestFunction L W → Prop) (MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (MH : Rp (FiniteAdelicUnits₃ E 𝔅))
    (I : Module.End ℂ MH.Y) (a : ℂ) : Prop where
  hG : IsSmoothAdmissibleUnitarisable MG
  hH : IsSmoothAdmissibleUnitarisable MH
  ne : a ≠ 0
  int : ∀ x, I * MH.π x = MH.π (star x)⁻¹ * I
  inv : I * I = 1
  uG : ∀ μ : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant
  uH : ∀ μ : Measure (FiniteAdelicUnits₃ E 𝔅), μ.IsHaarMeasure → μ.IsMulRightInvariant
  eq : ∀ (μG : Measure (FiniteAdelicUnitaryGroup₃ E 𝔅)) (μH : Measure (FiniteAdelicUnits₃ E 𝔅)), μG.IsHaarMeasure → μH.IsHaarMeasure → ∀ L τ, ok L τ →
    a * μH.real L.J * SimpleTraceFormula.trR μG MG (fun g => τ.f g.1) = μG.real L.U * SimpleTraceFormula.finiteRankTrace₃ (I * SimpleTraceFormula.opR μH MH τ.φ)
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (Z : Fr E n 𝔅)

theorem cPP (w : Pl E) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w

include Z in
theorem prW_star_congr {w : Pl E} {x y : FiniteAdelicUnits₃ E 𝔅} (h : prW (cP w) x = prW (cP w) y) :
    prW w (star x) = prW w (star y) := by
  have := Z.star_loc (cP w) x y h; rwa [cPP] at this

theorem conjPlace_eq_of_inert {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) : cP w = w := by
  obtain ⟨y, hy⟩ := v.2
  have h : ∃ u : Ov v, cP u.1 = u.1 := by
    by_contra H; push Not at H; exact hv H
  obtain ⟨⟨u, hu⟩, e⟩ := h
  have hu' := hu; have hw' := hw
  rw [hy, Finset.mem_insert, Finset.mem_singleton] at hu' hw'
  have ey : AutomorphyLiftingStatement.conjPlace E y = y := by
    rcases hu' with rfl | rfl
    · exact e
    · rw [cPP] at e; exact e.symm
  rcases hw' with rfl | rfl
  · exact ey
  · rw [ey]; exact ey

theorem inert_eq {v : V E} (hv : ¬ Split v) {w w' : Pl E} (hw : w ∈ v.1) (hw' : w' ∈ v.1) : w = w' := by
  obtain ⟨y, hy⟩ := v.2
  have ey : AutomorphyLiftingStatement.conjPlace E y = y := conjPlace_eq_of_inert hv (show y ∈ v.1 by rw [hy]; simp)
  rw [hy, Finset.mem_insert, Finset.mem_singleton, ey, or_self] at hw hw'
  rw [hw, hw']

theorem mem_orb (w : Pl E) : w ∈ (orb w).1 := by simp [orb]

theorem orb_eq {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) : orb w = v := by
  obtain ⟨y, hy⟩ := v.2
  have hy' : y ∈ v.1 := by rw [hy]; simp
  refine Subtype.ext ?_
  show ({w, cP w} : Finset (Pl E)) = v.1
  have ey : AutomorphyLiftingStatement.conjPlace E y = y := conjPlace_eq_of_inert hv hy'
  rw [hy, conjPlace_eq_of_inert hv hw, inert_eq hv hw hy', ey]

theorem orb_inert {w : Pl E} (hw : cP w = w) : ¬ Split (orb w) := fun h => h ⟨w, mem_orb w⟩ hw

def ev' {v : V E} (w : Ov v) : LocalInvolutionMatrixUnits n v →* GL (Fin (2 * n + 1)) (Fv E w.1) :=
  (Units.map (Matrix.reindexAlgEquiv ℤ (Fv E w.1) (ixE n)).toRingEquiv.toRingHom.toMonoidHom).comp
    (UnitaryLift.gw w : LocalInvolutionMatrixUnits n v →* GL (OddUnitaryIndex n) (Fv E w.1))

theorem ev'_val {v : V E} (w : Ov v) (z : LocalInvolutionMatrixUnits n v) :
    (ev' w z).val = Matrix.reindex (ixE n) (ixE n) (z.val.m.map (evO w)) := rfl

theorem gl_prW_eq_ev_pr {v : V E} (hv : ∀ w ∈ v.1, w ∉ Z.SB) (w : Ov v) (x : FiniteAdelicUnits₃ E 𝔅) :
    Z.gl (hv w.1 w.2) (prW w.1 x) = ev' w (Z.pr v hv x) :=
  Units.ext (Z.pr_eq v hv w x).symm

theorem pr_eq_of_prW_eq {v : V E} (hv : ∀ w ∈ v.1, w ∉ Z.SB) {x y : FiniteAdelicUnits₃ E 𝔅} (h : ∀ w ∈ v.1, prW w x = prW w y) :
    Z.pr v hv x = Z.pr v hv y := by
  refine Units.ext (funext fun a => funext fun b => funext fun u => ?_)
  have e1 := gl_prW_eq_ev_pr Z hv u x
  rw [h u.1 u.2, gl_prW_eq_ev_pr Z hv u y] at e1
  have := congrArg (fun g : GL _ _ => g.val (ixE n a) (ixE n b)) e1
  simp only [ev'_val, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.map_apply] at this
  exact this.symm

theorem prW_eq_of_pr_eq {v : V E} (hv : ∀ w ∈ v.1, w ∉ Z.SB) {x y : FiniteAdelicUnits₃ E 𝔅} (h : Z.pr v hv x = Z.pr v hv y)
    {w : Pl E} (hw : w ∈ v.1) : prW w x = prW w y := by
  have e1 := gl_prW_eq_ev_pr Z hv ⟨w, hw⟩ x
  rw [h, ← gl_prW_eq_ev_pr Z hv ⟨w, hw⟩ y] at e1
  exact Units.ext ((Z.ψ w (hv w hw)).injective (congrArg Units.val e1))

theorem ev'_inj {v : V E} (hv : ¬ Split v) (w : Ov v) {z z' : LocalInvolutionMatrixUnits n v} (h : ev' w z = ev' w z') : z = z' := by
  refine Units.ext (funext fun a => funext fun b => funext fun u => ?_)
  have e : u = w := Subtype.ext (inert_eq hv u.2 w.2)
  subst e
  have := congrArg (fun g : GL _ _ => g.val (ixE n a) (ixE n b)) h
  simp only [ev'_val, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.map_apply] at this
  exact this

def psU {w : Pl E} (hw : w ∉ Z.SB) (g : GL (Fin (2 * n + 1)) (Fv E w)) : (LocalisedAlgebra 𝔅 w)ˣ :=
  Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom g

theorem gl_psU_eq_self {w : Pl E} (hw : w ∉ Z.SB) (g : GL (Fin (2 * n + 1)) (Fv E w)) : Z.gl hw (psU Z hw g) = g :=
  Units.ext (by simp [Fr.gl, psU])

theorem mem_J {L : FrameLevel₂ Z} {x : FiniteAdelicUnits₃ E 𝔅} : x ∈ L.J ↔ ∀ w, prW w x ∈ L.Jw w := by
  simp [FrameLevel₂.J, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem star_mem_J {L : FrameLevel₂ Z} {x : FiniteAdelicUnits₃ E 𝔅} (h : x ∈ L.J) : star x ∈ L.J := by
  rw [mem_J] at *
  intro w
  have := L.st (cP w) x (h _)
  rwa [cPP] at this

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (Z : Fr E n 𝔅)

theorem intM_reindex_iff {w : Pl E} (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w)) :
    SymplecticTransfer.IsIntegralMatrix₃ w (Matrix.reindex (ixE n) (ixE n) M) ↔ SymplecticTransfer.IsIntegralMatrix₃ w M :=
  ⟨fun h a b => by simpa using h (ixE n a) (ixE n b), fun h _ _ => h _ _⟩

theorem ev'_mem {v : V E} (w : Ov v) (z : LocalInvolutionMatrixUnits n v) :
    ev' w z ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (Fin (2 * n + 1)) ↔ UnitaryLift.gw w z ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (OddUnitaryIndex n) := by
  rw [SymplecticTransfer.mem_integralGLSubgroup, SymplecticTransfer.mem_integralGLSubgroup]
  exact and_congr (intM_reindex_iff _) (intM_reindex_iff ((UnitaryLift.gw w z)⁻¹).val)

theorem integralLevelSubgroup_eq_iInf (v : V E) : IntegralLevelSubgroup n v = ⨅ w : Ov v, (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin (2 * n + 1))).comap (ev' w) := by
  rw [show IntegralLevelSubgroup n v = EntrywiseCongruenceSubgroup n v 0 from rfl, EntrywiseCongruenceSubgroup]
  convert Subgroup.closure_eq (⨅ w : Ov v, (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin (2 * n + 1))).comap (ev' w)) using 2
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_iInf, Subgroup.mem_comap, ev'_mem]
  refine ⟨fun h u => Subgroup.mem_iInf.1 h.1 u, fun h => ⟨Subgroup.mem_iInf.2 fun u => h u, fun a b => ?_⟩⟩
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => ?_
  have hu := ((SymplecticTransfer.mem_integralGLSubgroup).1 (h u)).1 a b
  show ‖g.val.m a b u - (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v)) a b u‖ ≤ _
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs
  · exact (by simp : ‖(1 : Fv E u.1)‖ ≤ 1)
  · exact (by simp : ‖(0 : Fv E u.1)‖ ≤ 1)

theorem mem_integralLevelSubgroup_of_inert {v : V E} (hv : ¬ Split v) (w : Ov v) (z : LocalInvolutionMatrixUnits n v) :
    z ∈ IntegralLevelSubgroup n v ↔ ev' w z ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (Fin (2 * n + 1)) := by
  rw [integralLevelSubgroup_eq_iInf, Subgroup.mem_iInf]
  refine ⟨fun h => h w, fun h u => ?_⟩
  have e : u = w := Subtype.ext (inert_eq hv u.2 w.2)
  subst e; exact h

theorem K_iff {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) (x : FiniteAdelicUnits₃ E 𝔅) :
    prW w x ∈ Z.K w ↔ Z.prI hv x ∈ IntegralLevelSubgroup n v := by
  rw [Z.K_spl w (Z.nS hv w hw), mem_integralLevelSubgroup_of_inert hv ⟨w, hw⟩]
  exact Iff.of_eq (congrArg (· ∈ _) (gl_prW_eq_ev_pr Z (Z.nS hv) ⟨w, hw⟩ x))

theorem prI_inc_psU_eq_self {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) (z : LocalInvolutionMatrixUnits n v) :
    Z.prI hv (Z.inc w (psU Z (Z.nS hv w hw) (ev' ⟨w, hw⟩ z))) = z := by
  refine ev'_inj hv ⟨w, hw⟩ ?_
  rw [← gl_prW_eq_ev_pr Z (Z.nS hv) ⟨w, hw⟩, Z.inc_self, gl_psU_eq_self]

theorem Jv_eq_KH_of_not_split (L : FrameLevel₂ Z) {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) (h : L.Jw w = Z.K w) :
    L.Jv v = IntegralLevelSubgroup n v := by
  ext z
  rw [← prI_inc_psU_eq_self Z hv hw z, ← L.inert v hv ⟨w, hw⟩, h, K_iff Z hv hw]

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching

theorem indep_tmul {E K B : Type} [Field E] [Field K] [Algebra E K] [Ring B] [Algebra E B] (b : B) {N : ℕ}
    (hN : (minpoly E b).natDegree = N) :
    LinearIndependent K (fun i : Fin N => (1 : K) ⊗ₜ[E] (b ^ (i : ℕ))) := by
  subst hN
  have hli := linearIndependent_pow (K := E) b
  have hs := (linearIndepOn_id_range_iff hli.injective).2 hli
  have := (Algebra.TensorProduct.basis K (Module.Basis.extend hs)).linearIndependent.comp
    (fun (i : Fin (minpoly E b).natDegree) => (⟨b ^ (i : ℕ), Module.Basis.subset_extend hs (Set.mem_range_self i)⟩ : hs.extend (Set.subset_univ _)))
    (fun (i j : Fin (minpoly E b).natDegree) h => by
      have h' : b ^ (i : ℕ) = b ^ (j : ℕ) := congrArg Subtype.val h
      exact hli.injective h')
  convert this using 1
  funext i
  simp [Algebra.TensorProduct.basis_apply, Module.Basis.coe_extend]

theorem sep_charpoly {E K B : Type} [Field E] [Field K] [Algebra E K] [Ring B] [Algebra E B] {N : ℕ}
    (f : K ⊗[E] B →ₐ[K] Matrix (Fin N) (Fin N) K) (hf : Function.Injective f) (b : B)
    (hsep : (minpoly E b).Separable) (hN : (minpoly E b).natDegree = N) :
    (f (1 ⊗ₜ b)).charpoly.Separable := by
  set M := f (1 ⊗ₜ b)
  have hM : M = ((f.restrictScalars E).comp Algebra.TensorProduct.includeRight) b := rfl
  have hq : minpoly K M ∣ (minpoly E b).map (algebraMap E K) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap, hM, aeval_algHom_apply, minpoly.aeval, map_zero])
  have hint : IsIntegral K M := Algebra.IsIntegral.isIntegral M
  have hmon := minpoly.monic hint
  have hind : LinearIndependent K (fun i : Fin N => M ^ (i : ℕ)) := by
    have := (indep_tmul (K := K) b hN).map' f.toLinearMap (LinearMap.ker_eq_bot.2 hf)
    have e : (fun i : Fin N => M ^ (i : ℕ)) = ⇑f.toLinearMap ∘ fun i : Fin N => (1 : K) ⊗ₜ[E] (b ^ (i : ℕ)) := by
      funext i
      simp [M, ← map_pow, Algebra.TensorProduct.tmul_pow]
    rw [e]; exact this
  have hd : N ≤ (minpoly K M).natDegree := by
    by_contra H
    push Not at H
    have e := aeval_eq_sum_range' H M
    rw [minpoly.aeval, Finset.sum_range (fun i => (minpoly K M).coeff i • M ^ i)] at e
    have := Fintype.linearIndependent_iff.1 hind (fun i => (minpoly K M).coeff i) e.symm ⟨_, H⟩
    rw [hmon.coeff_natDegree] at this
    exact one_ne_zero this
  have e : M.charpoly = minpoly K M := eq_of_monic_of_dvd_of_natDegree_le hmon (Matrix.charpoly_monic M)
    (Matrix.minpoly_dvd_charpoly M) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hd)
  rw [e]
  exact (hsep.map).of_dvd hq

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  (Z : Fr E n 𝔅)

theorem prW_rat_val_eq_one_tmul (w : Pl E) (b : 𝔅ˣ) : (prW w (rat b)).val = (1 : Fv E w) ⊗ₜ[E] b.val := by
  simp [prW, rat]

theorem separable_charpoly_prI_rat {v : V E} (hv : ¬ Split v) (γ : 𝔅ˣ) (hsep : (minpoly E γ.val).Separable)
    (hN : (minpoly E γ.val).natDegree = 2 * n + 1) :
    ((Z.prI hv (rat γ)).val.m.charpoly.map (evO (UnitaryLift.chosenPlaceAbove₂ v))).Separable := by
  have hw := (UnitaryLift.chosenPlaceAbove₂ v).2
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_reindex (ixE n)]
  have e := congrArg Units.val (gl_prW_eq_ev_pr Z (Z.nS hv) (UnitaryLift.chosenPlaceAbove₂ v) (rat γ))
  rw [ev'_val] at e
  rw [← e]
  show (Z.ψ _ _ (prW _ (rat γ)).val).charpoly.Separable
  rw [prW_rat_val_eq_one_tmul]
  exact sep_charpoly (Z.ψ _ _).toAlgHom (Z.ψ _ _).injective _ hsep hN

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅}

theorem rat_star (b : 𝔅ˣ) : star (rat (E := E) b) = rat (star b) := Units.ext (by simp [rat])

theorem ex_d (hLM : InertPointwiseMatching) (hU : UnitaryLift.Unr E) (hn : 1 ≤ n) (L : FrameLevel₂ Z) (W : UnitaryTraceComparison.Half E) (τ : LevelTestFunction L W) (γ : 𝔅ˣ)
    (hsep : (minpoly E γ.val).Separable) (hN : (minpoly E γ.val).natDegree = 2 * n + 1)
    (hh : ∃ h : 𝔅ˣ, star h = h ∧ star γ * h * γ = h) :
    ∃ d : FiniteAdelicUnits₃ E 𝔅, (∀ w ∈ W.W, prW w d = prW w (rat γ)) ∧ (∀ w, cP w ∈ W.W → prW w d = 1) ∧
      ∀ v (hv : ¬ Split v), MatchingRealisedBy (L.Jv v) (fK (L.Jv v) (τ.t v)) (φK (L.Jv v) (τ.t v)) (Z.prI hv (rat γ))
        (Z.prI hv d) := by
  obtain ⟨h0, hs0, hg0⟩ := hh
  have loc : ∀ v (hv : ¬ Split v), ∃ d, MatchingRealisedBy (L.Jv v) (fK (L.Jv v) (τ.t v)) (φK (L.Jv v) (τ.t v))
      (Z.prI hv (rat γ)) d ∧ (L.Jv v = IntegralLevelSubgroup n v → Z.prI hv (rat γ) ∈ L.Jv v → d ∈ L.Jv v) := fun v hv =>
    (hLM E n v hU hv hn (L.Jv v) (τ.t v) (τ.kind v hv)).2.2.2 _ (separable_charpoly_prI_rat Z hv γ hsep hN)
      ⟨Z.prI hv (rat h0), by rw [← Z.projectionStar, rat_star, hs0], by
        rw [← Z.projectionStar, rat_star, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hg0]⟩
  choose dv hdv hdvK using loc
  let y : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ := fun w => if w ∈ W.W then prW w (rat γ) else if cP w ∈ W.W then 1 else
    if hi : cP w = w then psU Z (Z.nS (orb_inert hi) w (mem_orb w)) (ev' ⟨w, mem_orb w⟩ (dv (orb w) (orb_inert hi)))
    else 1
  have hy : ∀ w (hi : cP w = w), y w =
      psU Z (Z.nS (orb_inert hi) w (mem_orb w)) (ev' ⟨w, mem_orb w⟩ (dv (orb w) (orb_inert hi))) := fun w hi => by
    have h1 : w ∉ W.W := fun h => (W.spec w).2 (Or.inl h) hi
    have h2 : cP w ∉ W.W := fun h => (W.spec w).2 (Or.inr h) hi
    simp only [y, h1, hi, if_false, dif_pos]
  obtain ⟨d, hd⟩ := Z.glue y (((L.ae).and (Z.ae (rat γ))).mono fun w ⟨h1, h2⟩ => by
    by_cases a : w ∈ W.W
    · simp only [y, a, if_true]; exact h2
    by_cases b : cP w ∈ W.W
    · simp only [y, a, b, if_true, if_false]; exact one_mem _
    have hi : cP w = w := by by_contra H; exact ((W.spec w).1 H).elim a b
    have hv := orb_inert hi
    rw [hy w hi, Z.K_spl w (Z.nS hv w (mem_orb w)), gl_psU_eq_self]
    refine (mem_integralLevelSubgroup_of_inert hv ⟨w, mem_orb w⟩ _).1 ?_
    have e := Jv_eq_KH_of_not_split Z L hv (mem_orb w) h1
    have := hdvK _ hv e (by rw [e, ← K_iff Z hv (mem_orb w)]; exact h2)
    rwa [e] at this)
  have hI : ∀ v (hv : ¬ Split v), Z.prI hv d = dv v hv := fun v hv => by
    obtain ⟨w, hw⟩ : ∃ w, w ∈ v.1 := ⟨_, (UnitaryLift.chosenPlaceAbove₂ v).2⟩
    have e := orb_eq hv hw
    subst e
    refine ev'_inj hv ⟨w, hw⟩ ?_
    rw [← gl_prW_eq_ev_pr Z (Z.nS hv) ⟨w, hw⟩, hd, hy w (conjPlace_eq_of_inert hv hw), gl_psU_eq_self]
  refine ⟨d, fun w h => by rw [hd]; simp only [y, h, if_true], fun w h => by
    have a : w ∉ W.W := fun a => W.disj w a h
    rw [hd]; simp only [y, a, h, if_true, if_false], fun v hv => ?_⟩
  rw [hI]; exact hdv v hv

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
section gen
variable {R : Type} [Ring R] [StarRing R]

theorem conj_mem_doubleCosetSet {J : Subgroup Rˣ} {s u z : Rˣ} (hu : u ∈ J) (hz : z ∈ DoubleCosetSet₃ J s) : u * z * u⁻¹ ∈ DoubleCosetSet₃ J s := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  exact ⟨u * a, mul_mem hu ha, b * u⁻¹, mul_mem hb (inv_mem hu), by group⟩

theorem conj_imp {J : Subgroup Rˣ} {s j j' y : Rˣ} (hj : j ∈ J) (hj' : j' ∈ J) (e : star j * j = star j' * j')
    (h : j' * y * j'⁻¹ ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s) : j * y * j⁻¹ ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits R) s := by
  have hu : j * j'⁻¹ ∈ J ⊓ UnitarySubgroupOfUnits R := Subgroup.mem_inf.2 ⟨J.mul_mem hj (J.inv_mem hj'), by
    show star (j * j'⁻¹) * (j * j'⁻¹) = 1
    rw [star_mul, star_inv]
    calc _ = (star j')⁻¹ * (star j * j) * j'⁻¹ := by group
      _ = 1 := by rw [e]; group⟩
  have := conj_mem_doubleCosetSet hu h
  convert this using 1
  group

end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅}

theorem phi_fK_ne_zero_iff {v : V E} (J : Subgroup (LocalInvolutionMatrixUnits n v)) (t H g : LocalInvolutionMatrixUnits n v) :
    Phi J (fK J t) H g ≠ 0 ↔ ∃ j ∈ J, H = star j * j ∧ j * g * j⁻¹ ∈ DoubleCosetSet₃ (J ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ t) := by
  unfold Phi
  split_ifs with e
  · have hc := e.choose_spec
    unfold fK
    split_ifs with m
    · exact ⟨fun _ => ⟨_, hc.1, hc.2, m⟩, fun _ => one_ne_zero⟩
    · refine ⟨fun h => (h rfl).elim, fun ⟨j, hj, hH, hm⟩ => (m (conj_imp hc.1 hj ?_ hm)).elim⟩
      rw [← hc.2, hH]
  · exact ⟨fun h => (h rfl).elim, fun ⟨j, hj, hH, _⟩ => (e ⟨j, hj, hH⟩).elim⟩

theorem psU_mem_Jw_iff (L : FrameLevel₂ Z) {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) (z : LocalInvolutionMatrixUnits n v) :
    psU Z (Z.nS hv w hw) (ev' ⟨w, hw⟩ z) ∈ L.Jw w ↔ z ∈ L.Jv v := by
  rw [← Z.inc_self w (psU Z (Z.nS hv w hw) (ev' ⟨w, hw⟩ z)), L.inert v hv ⟨w, hw⟩, prI_inc_psU_eq_self]

theorem ex_j (L : FrameLevel₂ Z) (W : UnitaryTraceComparison.Half E) (H : FiniteAdelicUnits₃ E 𝔅) (hH : star H = H) (jv : ∀ v, ¬ Split v → LocalInvolutionMatrixUnits n v)
    (hjv : ∀ v hv, jv v hv ∈ L.Jv v ∧ Z.prI hv H = star (jv v hv) * jv v hv)
    (hc : ∀ w, cP w ∈ W.W → prW w H ∈ L.Jw w) :
    ∃ j ∈ L.J, H = star j * j ∧ ∀ v hv, Z.prI hv j = jv v hv := by
  let y : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ := fun w => if w ∈ W.W then 1 else if cP w ∈ W.W then prW w H else
    if hi : cP w = w then psU Z (Z.nS (orb_inert hi) w (mem_orb w)) (ev' ⟨w, mem_orb w⟩ (jv (orb w) (orb_inert hi)))
    else 1
  have hy : ∀ w (hi : cP w = w), y w =
      psU Z (Z.nS (orb_inert hi) w (mem_orb w)) (ev' ⟨w, mem_orb w⟩ (jv (orb w) (orb_inert hi))) := fun w hi => by
    have h1 : w ∉ W.W := fun h => (W.spec w).2 (Or.inl h) hi
    have h2 : cP w ∉ W.W := fun h => (W.spec w).2 (Or.inr h) hi
    simp only [y, h1, hi, if_false, dif_pos]
  have hyJ : ∀ w, y w ∈ L.Jw w := fun w => by
    by_cases a : w ∈ W.W
    · simp only [y, a, if_true]; exact one_mem _
    by_cases b : cP w ∈ W.W
    · simp only [y, a, b, if_true, if_false]; exact hc w b
    have hi : cP w = w := by by_contra H; exact ((W.spec w).1 H).elim a b
    rw [hy w hi, psU_mem_Jw_iff L (orb_inert hi) (mem_orb w)]
    exact (hjv _ _).1
  obtain ⟨j, hj⟩ := Z.glue y (Eventually.of_forall fun w => (L.op w).2 (hyJ w))
  have hI : ∀ v (hv : ¬ Split v), Z.prI hv j = jv v hv := fun v hv => by
    obtain ⟨w, hw⟩ : ∃ w, w ∈ v.1 := ⟨_, (UnitaryLift.chosenPlaceAbove₂ v).2⟩
    have e := orb_eq hv hw
    subst e
    refine ev'_inj hv ⟨w, hw⟩ ?_
    rw [← gl_prW_eq_ev_pr Z (Z.nS hv) ⟨w, hw⟩, hj, hy w (conjPlace_eq_of_inert hv hw), gl_psU_eq_self]
  refine ⟨j, (mem_J Z).2 fun w => hj w ▸ hyJ w, Z.ext _ _ fun w => ?_, hI⟩
  by_cases hi : cP w = w
  · have hv := orb_inert hi
    refine prW_eq_of_pr_eq Z (Z.nS hv) ?_ (mem_orb w)
    rw [map_mul, Z.projectionStar, hI _ hv]; exact (hjv _ hv).2
  rcases (W.spec w).1 hi with a | b
  · have b : cP w ∉ W.W := W.disj w a
    have e1 : prW w (star j) = prW w (star H) := prW_star_congr Z (by
      rw [hj]; simp only [y, cPP, a, b, if_true, if_false])
    rw [map_mul, e1, hj, hH]; simp only [y, a, if_true, mul_one]
  · have a : w ∉ W.W := fun a => W.disj w a b
    have e1 : prW w (star j) = prW w (star 1) := prW_star_congr Z (by
      rw [hj, map_one]; simp only [y, b, if_true])
    rw [map_mul, e1, star_one, map_one, one_mul, hj]; simp only [y, a, b, if_true, if_false]

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅}

theorem prI_map_star {v : V E} (hv : ¬ Split v) (x : FiniteAdelicUnits₃ E 𝔅) : Z.prI hv (star x) = star (Z.prI hv x) :=
  Z.projectionStar _ _ x

theorem prI_mem_Jv {L : FrameLevel₂ Z} {v : V E} (hv : ¬ Split v) {j : FiniteAdelicUnits₃ E 𝔅} (hj : j ∈ L.J) : Z.prI hv j ∈ L.Jv v :=
  (L.inert v hv (UnitaryLift.chosenPlaceAbove₂ v) j).1 ((mem_J Z).1 hj _)

theorem mt (L : FrameLevel₂ Z) (W : UnitaryTraceComparison.Half E) (τ : LevelTestFunction L W) (g d : FiniteAdelicUnits₃ E 𝔅)
    (hW : ∀ w ∈ W.W, prW w d = prW w g) (hc : ∀ w, cP w ∈ W.W → prW w d = 1)
    (hloc : ∀ v (hv : ¬ Split v), MatchingRealisedBy (L.Jv v) (fK (L.Jv v) (τ.t v)) (φK (L.Jv v) (τ.t v)) (Z.prI hv g)
      (Z.prI hv d)) : MatchingRealisedBy L.J τ.f τ.φ g d := by
  refine ⟨Z.ext _ _ fun w => ?_, fun h hs hg => ?_⟩
  · by_cases hi : cP w = w
    · have hv := orb_inert hi
      exact prW_eq_of_pr_eq Z (Z.nS hv) (by rw [map_mul, map_mul]; exact (hloc _ hv).1.eq) (mem_orb w)
    rcases (W.spec w).1 hi with a | b
    · rw [map_mul, map_mul, hW w a]
    · rw [map_mul, map_mul, hc w b, one_mul, mul_one]
  have hsv : ∀ v (hv : ¬ Split v), star (Z.prI hv h) = Z.prI hv h := fun v hv => by rw [← prI_map_star, hs]
  have hgv : ∀ v (hv : ¬ Split v), star (Z.prI hv g) * Z.prI hv h * Z.prI hv g = Z.prI hv h := fun v hv => by
    rw [← prI_map_star, ← map_mul, ← map_mul, hg]
  refine ⟨Z.ext _ _ fun w => ?_, fun x => ?_⟩
  · by_cases hi : cP w = w
    · have hv := orb_inert hi
      refine prW_eq_of_pr_eq Z (Z.nS hv) ?_ (mem_orb w)
      rw [map_mul, Z.projectionStar, map_mul]
      exact ((hloc _ hv).2 _ (hsv _ hv) (hgv _ hv)).1
    rcases (W.spec w).1 hi with a | b
    · have e1 : prW w (star (h * d)) = prW w (star h) := prW_star_congr Z (by
        rw [map_mul, hc (cP w) (by rw [cPP]; exact a), mul_one])
      rw [map_mul, e1, hs, map_mul, hW w a]
    · have e1 : prW w (star (h * d)) = prW w (star (h * g)) := prW_star_congr Z (by
        rw [map_mul, map_mul, hW (cP w) b])
      rw [map_mul, e1, ← map_mul, star_mul, hs, hg, map_mul (prW w) h d, hc w b, mul_one]
  obtain ⟨H, hHd⟩ : ∃ H, H = star x * h * x := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = star x * (h * d) * x := ⟨_, rfl⟩
  obtain ⟨g', hgd⟩ : ∃ g', g' = x⁻¹ * g * x := ⟨_, rfl⟩
  rw [← hHd, ← hAd, ← hgd]
  have hHs : star H = H := by rw [hHd, star_mul, star_mul, star_star, hs, mul_assoc]
  have hA : ∀ v (hv : ¬ Split v), Z.prI hv A ∈ DoubleCosetSet₃ (L.Jv v) (τ.t v) ↔ ∃ jv ∈ L.Jv v,
      Z.prI hv H = star jv * jv ∧ jv * Z.prI hv g' * jv⁻¹ ∈ DoubleCosetSet₃ (L.Jv v ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (τ.t v)) := fun v hv => by
    rw [← phi_fK_ne_zero_iff]
    have e := ((hloc v hv).2 _ (hsv _ hv) (hgv _ hv)).2 (Z.prI hv x)
    simp only [hHd, hAd, hgd, map_mul, map_inv, prI_map_star]
    rw [← e]
    unfold φK
    split_ifs with m
    · exact ⟨fun _ => one_ne_zero, fun _ => m⟩
    · exact ⟨fun h => (m h).elim, fun h => (h rfl).elim⟩
  have hcW : ∀ w, cP w ∈ W.W → prW w A = prW w H := fun w b => by
    simp only [hAd, hHd, map_mul, hc w b, mul_one]
  have C2 : ∀ j ∈ L.J, H = star j * j → ((∀ v (hv : ¬ Split v), Z.prI hv A ∈ DoubleCosetSet₃ (L.Jv v) (τ.t v)) ↔
      ∀ v (hv : ¬ Split v), Z.prI hv (j * g' * j⁻¹) ∈ DoubleCosetSet₃ (L.Jv v ⊓ UnitarySubgroupOfUnits _) (twistedNorm₂ (τ.t v))) := fun j hj hH => by
    refine forall_congr' fun v => forall_congr' fun hv => ?_
    rw [hA v hv, map_mul, map_mul, map_inv]
    refine ⟨fun ⟨jv, hjv, e, m⟩ => conj_imp (prI_mem_Jv hv hj) hjv ?_ m, fun m => ⟨_, prI_mem_Jv hv hj, ?_, m⟩⟩
    · rw [← e, ← prI_map_star, ← map_mul, hH]
    · rw [hH, map_mul, prI_map_star]
  have P1 : ((∀ v (hv : ¬ Split v), Z.prI hv A ∈ DoubleCosetSet₃ (L.Jv v) (τ.t v)) ∧ ∀ w, cP w ∈ W.W → prW w A ∈ L.Jw w) →
      ∃ j ∈ L.J, H = star j * j := fun ⟨C1, C1'⟩ => by
    have := fun v hv => (hA v hv).1 (C1 v hv)
    choose jv hjv e _ using this
    obtain ⟨j, hj, hH, _⟩ := ex_j L W H hHs jv (fun v hv => ⟨hjv v hv, e v hv⟩) fun w b => hcW w b ▸ C1' w b
    exact ⟨j, hj, hH⟩
  have FA : ∀ j ∈ L.J, H = star j * j → τ.F A = τ.F (j * g' * j⁻¹) := fun j hj hH => by
    have hsj := star_mem_J Z hj
    rw [τ.dep A (star j * (j * g' * j⁻¹) * j) fun w a => ?_, mul_assoc, (τ.inv _ hsj _).1, (τ.inv _ hj _).2]
    have e : star j * (j * g' * j⁻¹) * j = star x * h * g * x := by
      rw [show star j * (j * g' * j⁻¹) * j = (star j * j) * g' by group, ← hH, hHd, hgd]; group
    rw [e]; simp only [hAd, map_mul, hW w a, mul_assoc]
  unfold Phi LevelTestFunction.φ
  by_cases hP : ∃ j ∈ L.J, H = star j * j
  · rw [dif_pos hP]
    obtain ⟨hj, hH⟩ := hP.choose_spec
    unfold LevelTestFunction.f
    refine if_congr ⟨fun C => (C2 _ hj hH).1 C.1, fun C => ⟨(C2 _ hj hH).2 C, fun w b => ?_⟩⟩ (FA _ hj hH) rfl
    rw [hcW w b, hH]
    exact (mem_J Z).1 (mul_mem (star_mem_J Z hj) hj) w
  · rw [dif_neg hP, if_neg fun C => hP (P1 C)]

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅}

theorem glue_inert (P : Pl E → Prop) (fin : {w | P w}.Finite) (z : ∀ v, ¬ Split v → LocalInvolutionMatrixUnits n v)
    (y0 : ∀ w, (LocalisedAlgebra 𝔅 w)ˣ) (hy0 : ∀ᶠ w in cofinite, y0 w ∈ Z.K w) :
    ∃ x : FiniteAdelicUnits₃ E 𝔅, (∀ w, ¬ (cP w = w ∧ P w) → prW w x = y0 w) ∧
      ∀ v (hv : ¬ Split v) w, w ∈ v.1 → P w → Z.prI hv x = z v hv := by
  let y : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ := fun w => if h : cP w = w ∧ P w then
    psU Z (Z.nS (orb_inert h.1) w (mem_orb w)) (ev' ⟨w, mem_orb w⟩ (z (orb w) (orb_inert h.1))) else y0 w
  obtain ⟨x, hx⟩ := Z.glue y ((hy0.and fin.eventually_cofinite_notMem).mono fun w ⟨h1, h2⟩ => by
    simp only [y]; rw [dif_neg (fun h => h2 h.2)]; exact h1)
  refine ⟨x, fun w h => by rw [hx]; simp only [y, dif_neg h], fun v hv w hw hP => ?_⟩
  have e := orb_eq hv hw
  subst e
  refine ev'_inj hv ⟨w, hw⟩ ?_
  rw [← gl_prW_eq_ev_pr Z (Z.nS hv) ⟨w, hw⟩, hx]
  simp only [y, dif_pos (And.intro (conjPlace_eq_of_inert hv hw) hP), gl_psU_eq_self]

theorem mem_integralLevelSubgroup_of_mem_doubleCosetSet {v : V E} {s z z0 : LocalInvolutionMatrixUnits n v} (h0 : z0 ∈ IntegralLevelSubgroup n v) (hz0 : z0 ∈ DoubleCosetSet₃ (IntegralLevelSubgroup n v) s)
    (hz : z ∈ DoubleCosetSet₃ (IntegralLevelSubgroup n v) s) : z ∈ IntegralLevelSubgroup n v := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hz0
  have hs : s ∈ IntegralLevelSubgroup n v := by
    have := mul_mem (mul_mem (inv_mem ha) h0) (inv_mem hb)
    convert this using 1; group
  obtain ⟨a', ha', b', hb', rfl⟩ := hz
  exact mul_mem (mul_mem ha' hs) hb'

theorem supp_cpt [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] (L : FrameLevel₂ Z) (s : ∀ v, LocalInvolutionMatrixUnits n v) (S : Set (FiniteAdelicUnits₃ E 𝔅))
    (hS : ∀ z ∈ S, (∀ w, cP w ≠ w → prW w z ∈ L.Jw w) ∧ ∀ v (hv : ¬ Split v), Z.prI hv z ∈ DoubleCosetSet₃ (L.Jv v) (s v))
    (hJ : IsCompact (L.J : Set (FiniteAdelicUnits₃ E 𝔅))) : ∃ C, IsCompact C ∧ S ⊆ C := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact ⟨∅, isCompact_empty, subset_rfl⟩
  let P : Pl E → Prop := fun w => prW w z0 ∉ Z.K w ∨ L.Jw w ≠ Z.K w
  have fin : {w | P w}.Finite := (eventually_cofinite.1 (Z.ae z0)).union (eventually_cofinite.1 L.ae)
  have good : ∀ z ∈ S, ∀ w (hi : cP w = w), ¬ P w → prW w z ∈ L.Jw w := fun z hz w hi hP => by
    simp only [P, not_or, not_not] at hP
    have hv := orb_inert hi
    have e := Jv_eq_KH_of_not_split Z L hv (mem_orb w) hP.2
    rw [L.inert _ hv ⟨w, mem_orb w⟩, e]
    have h1 := (hS z hz).2 _ hv
    have h0 := (hS z0 hz0).2 _ hv
    rw [e] at h1 h0
    exact mem_integralLevelSubgroup_of_mem_doubleCosetSet ((K_iff Z hv (mem_orb w) z0).1 hP.1) h0 h1
  obtain ⟨T, hT1, hT⟩ := glue_inert (Z := Z) P fin (fun v _ => s v) (fun _ => 1) (Eventually.of_forall fun w => one_mem _)
  refine ⟨(fun p : FiniteAdelicUnits₃ E 𝔅 × FiniteAdelicUnits₃ E 𝔅 => p.1 * T * p.2) '' ((L.J : Set (FiniteAdelicUnits₃ E 𝔅)) ×ˢ (L.J : Set (FiniteAdelicUnits₃ E 𝔅))),
    (hJ.prod hJ).image (by fun_prop), fun z hz => ?_⟩
  have hab : ∀ v (hv : ¬ Split v), ∃ a ∈ L.Jv v, ∃ b ∈ L.Jv v, Z.prI hv z = a * s v * b :=
    fun v hv => (hS z hz).2 v hv
  choose a ha b hb e using hab
  obtain ⟨a', ha'1, ha'2⟩ := glue_inert P fin a (fun w => prW w z) (Z.ae z)
  obtain ⟨b', hb'1, hb'2⟩ := glue_inert (Z := Z) P fin b (fun _ => 1) (Eventually.of_forall fun w => one_mem _)
  have mem : ∀ (c : FiniteAdelicUnits₃ E 𝔅) (u : ∀ v, ¬ Split v → LocalInvolutionMatrixUnits n v), (∀ v hv, u v hv ∈ L.Jv v) →
      (∀ w, ¬ (cP w = w ∧ P w) → prW w c ∈ L.Jw w) → (∀ v (hv : ¬ Split v) w, w ∈ v.1 → P w → Z.prI hv c = u v hv) →
      c ∈ L.J := fun c u hu h1 h2 => (mem_J Z).2 fun w => by
    by_cases h : cP w = w ∧ P w
    · have hv := orb_inert h.1
      rw [L.inert _ hv ⟨w, mem_orb w⟩, h2 _ hv w (mem_orb w) h.2]; exact hu _ hv
    · exact h1 w h
  refine ⟨(a', b'), ⟨mem a' a ha (fun w h => ?_) ha'2, mem b' b hb (fun w h => by rw [hb'1 w h]; exact one_mem _) hb'2⟩,
    Z.ext _ _ fun w => ?_⟩
  · rw [ha'1 w h]
    by_cases hi : cP w = w
    · exact good z hz w hi fun hP => h ⟨hi, hP⟩
    · exact (hS z hz).1 w hi
  · by_cases h : cP w = w ∧ P w
    · have hv := orb_inert h.1
      refine prW_eq_of_pr_eq Z (Z.nS hv) ?_ (mem_orb w)
      show Z.prI hv (a' * T * b') = Z.prI hv z
      rw [map_mul, map_mul, ha'2 _ hv w (mem_orb w) h.2, hT _ hv w (mem_orb w) h.2, hb'2 _ hv w (mem_orb w) h.2,
        e]
    · show prW w (a' * T * b') = prW w z
      rw [map_mul, map_mul, ha'1 w h, hT1 w h, hb'1 w h, mul_one, mul_one]

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
section gen
variable {R : Type} [Ring R] [StarRing R]

theorem mul_left_mem_doubleCosetSet_iff {J : Subgroup Rˣ} {s k z : Rˣ} (hk : k ∈ J) : k * z ∈ DoubleCosetSet₃ J s ↔ z ∈ DoubleCosetSet₃ J s := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨k⁻¹ * a, mul_mem (inv_mem hk) ha, b, hb, ?_⟩
    rw [show k⁻¹ * a * s * b = k⁻¹ * (a * s * b) by group, ← e]; group
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨k * a, mul_mem hk ha, b, hb, by rw [e]; group⟩

theorem mul_right_mem_doubleCosetSet_iff {J : Subgroup Rˣ} {s k z : Rˣ} (hk : k ∈ J) : z * k ∈ DoubleCosetSet₃ J s ↔ z ∈ DoubleCosetSet₃ J s := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), ?_⟩
    rw [show a * s * (b * k⁻¹) = a * s * b * k⁻¹ by group, ← e]; group
  · rintro ⟨a, ha, b, hb, e⟩
    exact ⟨a, ha, b * k, mul_mem hb hk, by rw [e]; group⟩

theorem conj_mem_DC_iff {J : Subgroup Rˣ} {s u z : Rˣ} (hu : u ∈ J) : u * z * u⁻¹ ∈ DoubleCosetSet₃ J s ↔ z ∈ DoubleCosetSet₃ J s := by
  rw [mul_right_mem_doubleCosetSet_iff (inv_mem hu), mul_left_mem_doubleCosetSet_iff hu]

end gen

theorem lc_of_right {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] {K : Subgroup G}
    (hK : IsOpen (K : Set G)) {f : G → ℂ} (hf : ∀ k ∈ K, ∀ x, f (x * k) = f x) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_exists_open f).2 fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' K,
    (continuous_const.mul continuous_id).isOpen_preimage _ hK, by simp, fun y hy => by
      rw [← hf _ hy x, mul_inv_cancel_left]⟩

theorem cpt_of_lc {G : Type} [TopologicalSpace G] {f : G → ℂ} (hf : IsLocallyConstant f) {C : Set G}
    (hC : IsCompact C) (h : Function.support f ⊆ C) : HasCompactSupport f := by
  have hc : IsClosed (Function.support f) := by
    have := (hf.isClopen_fiber 0).isOpen.isClosed_compl
    convert this using 1
    ext x; simp
  exact hC.of_isClosed_subset (by rw [tsupport, hc.closure_eq]; exact hc) (by rw [tsupport, hc.closure_eq]; exact h)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅}

theorem level_isOpen_and_isCompact (L : FrameLevel₂ Z) : IsOpen (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) ∧ IsCompact (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
  have e : (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) = {x | ∀ w, prW w x ∈ L.Jw w} := Set.ext fun x => mem_J Z
  rw [e]; exact Z.lev L.Jw (fun w => L.op w) L.ae

theorem prI_mem_Jv_inf_unitary {L : FrameLevel₂ Z} {v : V E} (hv : ¬ Split v) {u : FiniteAdelicUnits₃ E 𝔅} (hu : u ∈ L.J) (hs : star u * u = 1) :
    Z.prI hv u ∈ L.Jv v ⊓ UnitarySubgroupOfUnits _ :=
  Subgroup.mem_inf.2 ⟨prI_mem_Jv hv hu, show star (Z.prI hv u) * Z.prI hv u = 1 by
    rw [← prI_map_star, ← map_mul, hs, map_one]⟩

variable {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)

theorem lev : Lev L.J τ.f := by
  refine ⟨fun j hj => star_mem_J Z hj, fun u hu hs g _ => ?_⟩
  unfold LevelTestFunction.f
  refine if_congr (forall_congr' fun v => forall_congr' fun hv => ?_) ?_ rfl
  · rw [map_mul, map_mul, map_inv]; exact conj_mem_DC_iff (prI_mem_Jv_inf_unitary hv hu hs)
  · rw [mul_assoc, (τ.inv _ hu _).1, (τ.inv _ (inv_mem hu) _).2]

theorem biJ : SimpleTraceFormula.BiInv L.J τ.φ := fun k hk x => by
  have hk' := (mem_J Z).1 hk
  unfold LevelTestFunction.φ
  constructor
  · refine if_congr (and_congr (forall_congr' fun v => forall_congr' fun hv => ?_)
      (forall_congr' fun w => imp_congr_right fun _ => ?_)) (τ.inv _ hk _).1 rfl
    · rw [map_mul]; exact mul_left_mem_doubleCosetSet_iff (prI_mem_Jv hv hk)
    · rw [map_mul]; exact Subgroup.mul_mem_cancel_left _ (hk' w)
  · refine if_congr (and_congr (forall_congr' fun v => forall_congr' fun hv => ?_)
      (forall_congr' fun w => imp_congr_right fun _ => ?_)) (τ.inv _ hk _).2 rfl
    · rw [map_mul]; exact mul_right_mem_doubleCosetSet_iff (prI_mem_Jv hv hk)
    · rw [map_mul]; exact Subgroup.mul_mem_cancel_right _ (hk' w)

theorem biU : SimpleTraceFormula.BiInv L.U (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f g.1) := fun k hk x => by
  have hk1 : k.1 ∈ L.J := Subgroup.mem_subgroupOf.1 hk
  have hs : star k.1 * k.1 = 1 := k.2
  unfold LevelTestFunction.f
  constructor
  · refine if_congr (forall_congr' fun v => forall_congr' fun hv => ?_) (τ.inv _ hk1 _).1 rfl
    show Z.prI hv (k.1 * x.1) ∈ _ ↔ _
    rw [map_mul]; exact mul_left_mem_doubleCosetSet_iff (prI_mem_Jv_inf_unitary hv hk1 hs)
  · refine if_congr (forall_congr' fun v => forall_congr' fun hv => ?_) (τ.inv _ hk1 _).2 rfl
    show Z.prI hv (x.1 * k.1) ∈ _ ↔ _
    rw [map_mul]; exact mul_right_mem_doubleCosetSet_iff (prI_mem_Jv_inf_unitary hv hk1 hs)

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅}

theorem isClosed_unitary_of_continuous_star [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] [T2Space (FiniteAdelicUnits₃ E 𝔅)] (hstar : Continuous (star : FiniteAdelicAlgebra E 𝔅 → FiniteAdelicAlgebra E 𝔅)) :
    IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) := by
  have hs : Continuous (star : FiniteAdelicUnits₃ E 𝔅 → FiniteAdelicUnits₃ E 𝔅) :=
    Units.continuous_iff.2 ⟨hstar.comp Units.continuous_val, hstar.comp Units.continuous_coe_inv⟩
  exact isClosed_singleton.preimage (hs.mul continuous_id)

theorem ex_c (Z' : Fr E n 𝔅) (W : UnitaryTraceComparison.Half E) (x0 : FiniteAdelicUnits₃ E 𝔅) :
    ∃ c : FiniteAdelicUnits₃ E 𝔅, (∀ w ∈ W.W, prW w c = prW w x0) ∧ ∀ w, w ∉ W.W → prW w c = 1 := by
  obtain ⟨c, hc⟩ := Z'.glue (fun w => if w ∈ W.W then prW w x0 else 1)
    ((Z'.ae x0).mono fun w h => by split_ifs; exacts [h, one_mem _])
  exact ⟨c, fun w h => by rw [hc]; simp [h], fun w h => by rw [hc]; simp [h]⟩

theorem notMem_half_of_inert {W : UnitaryTraceComparison.Half E} {v : V E} (hv : ¬ Split v) {w : Pl E} (hw : w ∈ v.1) : w ∉ W.W :=
  fun h => (W.spec w).2 (Or.inl h) (conjPlace_eq_of_inert hv hw)

theorem prI_eq_one_of_supported_on_half {W : UnitaryTraceComparison.Half E} {c : FiniteAdelicUnits₃ E 𝔅} (hc : ∀ w, w ∉ W.W → prW w c = 1) {v : V E} (hv : ¬ Split v) :
    Z.prI hv c = 1 := by
  rw [← map_one (Z.prI hv)]
  exact pr_eq_of_prW_eq Z (Z.nS hv) fun w hw => by rw [hc w (notMem_half_of_inert hv hw), map_one]

variable {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)

theorem locallyConstant_compactSupport_twistedTest [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ τ.φ := by
  have hJ := level_isOpen_and_isCompact L
  have hlc : IsLocallyConstant τ.φ := lc_of_right hJ.1 fun k hk x => ((biJ τ) k hk x).2
  refine ⟨hlc, ?_⟩
  obtain ⟨C, hC, hSC⟩ := supp_cpt (Z := Z) L (fun v => τ.t v) {z | (∀ w, cP w ≠ w → prW w z ∈ L.Jw w) ∧
    ∀ v (hv : ¬ Split v), Z.prI hv z ∈ DoubleCosetSet₃ (L.Jv v) (τ.t v)} (fun z hz => hz) hJ.2
  obtain ⟨X, hX⟩ := τ.fin
  choose c hcW hc1 using fun x0 : FiniteAdelicUnits₃ E 𝔅 => ex_c Z W x0
  have hK : IsCompact (⋃ x0 ∈ X, (fun z => c x0 * z) '' C) :=
    X.isCompact_biUnion fun x0 _ => hC.image (continuous_const.mul continuous_id)
  refine cpt_of_lc hlc hK ?_
  intro y hy
  have hy' : τ.φ y ≠ 0 := hy
  unfold LevelTestFunction.φ at hy'
  split_ifs at hy' with hcond
  · obtain ⟨x0, hx0, hW⟩ := hX y hy'
    refine Set.mem_iUnion₂.2 ⟨x0, hx0, (c x0)⁻¹ * y, hSC ⟨fun w hi => ?_, fun v hv => ?_⟩, by group⟩
    · rcases (W.spec w).1 hi with a | b
      · rw [map_mul, map_inv, hcW x0 w a, ← map_inv, ← map_mul]; exact hW w a
      · rw [map_mul, map_inv, hc1 x0 w fun a => W.disj w a b, inv_one, one_mul]; exact hcond.2 w b
    · rw [map_mul, map_inv, prI_eq_one_of_supported_on_half (hc1 x0) hv, inv_one, one_mul]; exact hcond.1 v hv
  · exact (hy' rfl).elim

end UnitaryBaseChange.AdelicMatching
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE orb cP Split)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.AdelicMatching
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {Z : Fr E n 𝔅} {L : FrameLevel₂ Z} {W : UnitaryTraceComparison.Half E} (τ : LevelTestFunction L W)

theorem locallyConstant_compactSupport_unitaryTest [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] [IsTopologicalGroup (FiniteAdelicUnitaryGroup₃ E 𝔅)]
    (hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅))) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f g.1) := by
  have hJ := level_isOpen_and_isCompact L
  have hUo : IsOpen (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := by
    have : (L.U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) = Subtype.val ⁻¹' (L.J : Set (FiniteAdelicUnits₃ E 𝔅)) := by
      ext g; exact Subgroup.mem_subgroupOf
    rw [this]; exact hJ.1.preimage continuous_subtype_val
  have hlc : IsLocallyConstant (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => τ.f g.1) := lc_of_right hUo fun k hk x => ((biU τ) k hk x).2
  refine ⟨hlc, ?_⟩
  obtain ⟨C, hC, hSC⟩ := supp_cpt (Z := Z) L (fun v => twistedNorm₂ (τ.t v)) {z | (∀ w, cP w ≠ w → prW w z ∈ L.Jw w) ∧
    ∀ v (hv : ¬ Split v), Z.prI hv z ∈ DoubleCosetSet₃ (L.Jv v) (twistedNorm₂ (τ.t v))} (fun z hz => hz) hJ.2
  obtain ⟨X, hX⟩ := τ.fin
  choose c hcW hc1 using fun x0 : FiniteAdelicUnits₃ E 𝔅 => ex_c Z W x0
  have hK : IsCompact (⋃ x0 ∈ X, (fun z => c x0 * (star (c x0))⁻¹ * z) '' C) :=
    X.isCompact_biUnion fun x0 _ => hC.image (continuous_const.mul continuous_id)
  refine cpt_of_lc hlc (hcl.isClosedEmbedding_subtypeVal.isCompact_preimage hK) ?_
  intro g hg
  have hg' : τ.f g.1 ≠ 0 := hg
  have hu : star g.1 * g.1 = 1 := g.2
  unfold LevelTestFunction.f at hg'
  split_ifs at hg' with hcond
  · obtain ⟨x0, hx0, hW⟩ := hX g.1 hg'
    have hs1 : ∀ w ∈ W.W, prW w (star (c x0)) = 1 := fun w a => by
      rw [prW_star_congr Z (y := 1) (by rw [hc1 x0 _ (W.disj w a), map_one]), star_one, map_one]
    have hsI : ∀ v (hv : ¬ Split v), Z.prI hv (star (c x0)) = 1 := fun v hv => by
      rw [prI_map_star, prI_eq_one_of_supported_on_half (hc1 x0) hv, star_one]
    show g.1 ∈ ⋃ x0 ∈ X, (fun z => c x0 * (star (c x0))⁻¹ * z) '' C
    refine Set.mem_iUnion₂.2 ⟨x0, hx0, (c x0 * (star (c x0))⁻¹)⁻¹ * g.1, hSC ⟨fun w hi => ?_, fun v hv => ?_⟩,
      by group⟩
    · rcases (W.spec w).1 hi with a | b
      · rw [map_mul, map_inv, map_mul, map_inv, hcW x0 w a, hs1 w a, inv_one, mul_one, ← map_inv, ← map_mul]
        exact hW w a
      · have a : w ∉ W.W := fun a => W.disj w a b
        have e1 : star (c x0) * g.1 = (star ((c x0)⁻¹ * g.1))⁻¹ := by
          rw [star_mul, star_inv, mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right hu]
        have e2 : prW w ((c x0 * (star (c x0))⁻¹)⁻¹ * g.1) = prW w (star (c x0) * g.1) := by
          simp only [map_mul, map_inv, hc1 x0 w a, inv_one, one_mul, inv_inv]
        rw [e2, e1, map_inv]
        refine inv_mem ?_
        have := L.st (cP w) ((c x0)⁻¹ * g.1) (by
          rw [map_mul, map_inv, hcW x0 _ b, ← map_inv, ← map_mul]; exact hW _ b)
        rwa [cPP] at this
    · rw [map_mul, map_inv, map_mul, map_inv, prI_eq_one_of_supported_on_half (hc1 x0) hv, hsI v hv, inv_one, mul_one, inv_one, one_mul]
      obtain ⟨a', ha, b', hb, e⟩ := hcond v hv
      exact ⟨a', (Subgroup.mem_inf.1 ha).1, b', (Subgroup.mem_inf.1 hb).1, e⟩
  · exact (hg' rfl).elim

end UnitaryBaseChange.AdelicMatching

open UnitaryBaseChange.AdelicMatching in
theorem UnitaryBaseChange.am : UnitaryBaseChange.AdelicMatchingOfLocalMatching := by
  intro hLM hSoft E _ _ _ n 𝔅 _ _ _ _ _ A Z hU hn L W τ
  obtain ⟨-, hstar, lgH, lgG, -⟩ := hSoft E 𝔅 (2 * n + 1) A (Nat.succ_pos _)
  have := lgH.toIsTopologicalGroup
  have := lgH.toT2Space
  have := lgG.toIsTopologicalGroup
  have hJ := level_isOpen_and_isCompact L
  exact ⟨hJ.1, hJ.2, lev τ, locallyConstant_compactSupport_unitaryTest τ (isClosed_unitary_of_continuous_star hstar), locallyConstant_compactSupport_twistedTest τ, biU τ, biJ τ, fun γ hsep hN hh => by
    obtain ⟨d, h1, h2, h3⟩ := ex_d hLM hU hn L W τ γ hsep hN hh
    exact ⟨d, mt L W τ _ d h1 h2 h3⟩⟩
end
end
