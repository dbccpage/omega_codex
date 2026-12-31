import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.PlacesAboveP
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.FormalSumRules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
set_option linter.unusedSectionVars false

theorem integ_zero {Y R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (μ : Set Y → R) (h : μ ∅ = 0) :
    integ μ (fun _ : Y => (0 : W)) = 0 := by
  unfold integ
  refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
  by_cases hw : w = 0
  · simp [hw]
  · have : (fun _ : Y => (0 : W)) ⁻¹' {w} = ∅ := by ext; simp [Ne.symm hw]
    rw [this, h, zero_smul]

theorem dist_empty {X B : Type} [TopologicalSpace X] [AddCommGroup B] {m : Set X → B} (h : Kron.IsDist .univ m) : m ∅ = 0 := by
  have t : Kron.IsTest (.univ : Set X) ∅ := ⟨isCompact_empty, isOpen_empty, Set.empty_subset _⟩
  have := h ∅ ∅ t t (Set.disjoint_empty _)
  simpa using this

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]

theorem mu_zero {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] {N : ℕ} [NeZero N] (𝔟 : Bd Λ A L) (F : Model 𝔈 L) (s : Bool)
    (χ : Lˣ → Aˣ) (α) : 𝔟.mu F s χ (fun _ : GL (Fin N) L => (0 : A)) α = 0 := by
  unfold Bd.mu
  simp only [smul_zero]
  refine integ_zero _ ?_
  simp [dist_empty ((isMeas F s N 𝔟.S 𝔟.Λ₀).dist α)]

variable {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  {a b : ℕ} [NeZero a] [NeZero b]

theorem isCc_indicator {G : Type} [TopologicalSpace G] [T2Space G] {U : Set G} (hU : Kron.IsTest .univ U) :
    ArtinSoluble.L.Loc.IsCc (U.indicator fun _ => (1 : A)) where
  smooth := fun s => by
    rcases Set.indicator_const_preimage U s (1 : A) with h | h | h | h <;> rw [Set.mem_singleton_iff.1 h] <;>
      first | exact isOpen_univ | exact hU.isOpen | exact hU.compact.isClosed.isOpen_compl | exact isOpen_empty
  compact := hU.compact.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (Set.support_indicator_subset) hU.compact.isClosed)

theorem rad_levi {B : Type} [CommRing B] (m : Matrix (Fin a) (Fin b) B) (l : GL (Fin a) B × GL (Fin b) B) :
    BlockTriangular (rad m * levi l).val (side a b) :=
  (blockTriangular_tri _ _).mul (blockTriangular_tri _ _)

variable {𝔰 : Stage Q K F} [Algebra ℤ_[p] A]

theorem cycle_box_eq_zero (τ : 𝔰.Twist Λ A) {c₀ : List (MatrixSiteVertex k K (a + b)) → Set (Mat K (a + b) (a + b)) → A}
    (hc : τ.IsPre c₀) (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p) {L : Type} [Fintype L]
    (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) {Yb : Set (Mat K (a + b) (a + b))} (hYb : Kron.IsTest (dom p 𝔰.j K (a + b)) Yb)
    (hgood : ∀ U ∈ inner k e, GoodOn p 𝔰.j U Yb) {Ub : ∀ v, Set (GL (Fin (a + b)) (𝒦 v))} (hUb : ∀ v, Kron.IsTest .univ (Ub v))
    (hinv : ∀ v, RadInv ((Ub v).indicator fun _ => (1 : A))) {v0 : P} (hv0 : ∀ g ∈ Ub v0, ¬ BlockTriangular g.val (side a b)) :
    ∀ᶠ n in big p, cycle (fun t => c₀ t (𝔰.box Yb Ub)) n e = 0 := by
  filter_upwards [𝔰.exists_const_J e hYb hgood] with n ⟨D', hD'⟩
  let f : ∀ v, GL (Fin (a + b)) (𝒦 v) → A := fun v => (Ub v).indicator fun _ => 1
  let χ : ∀ v, (𝒦 v)ˣ →* Aˣ := fun v => τ.ψ.comp (𝔰.X.inc v).toMonoidHom
  have hχ : ∀ v (u : (𝒦 v)ˣ), ‖(u : 𝒦 v)‖ = 1 → χ v u = (τ.𝔟 v).char u := fun v u h => τ.unit v u h
  have hf : ∀ v, ArtinSoluble.L.Loc.IsCc (f v) := fun v => isCc_indicator (hUb v)
  obtain ⟨y, hy1, hy2⟩ := Const.fsum Q τ.𝔟 τ.s hχ root hD' hf hinv
  have hA : FSum Λ (fun α => algebraMap _ Λ (cycle (𝔰.J (a + b) · Yb) n e α) •
      ∏ v, (τ.𝔟 v).mu (F v) τ.s (χ v) (f v) (poleAt v α)) (cycle (fun t => c₀ t (𝔰.box Yb Ub)) n e) := by
    simp only [cycle, cube, Kron.kuhn]
    refine formalSum_congr (formalSum_finset_sum₂ Finset.univ fun π _ => formalSum_zsmul (π.sign : ℤ) (hc.box _ Yb Ub hYb hUb)) fun α => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul, Finset.sum_smul, smul_assoc]
    rfl
  have hy0 : y = 0 := by
    refine eq_zero_of_formalSum_zero (formalSum_congr hy2 fun β => ?_)
    rw [Finset.prod_eq_zero (Finset.mem_univ v0), smul_zero]
    have hf0 : ∀ (m : Matrix (Fin a) (Fin b) (𝒦 v0)) (l : GL (Fin a) (𝒦 v0) × GL (Fin b) (𝒦 v0)), f v0 (rad m * levi l) = 0 :=
      fun m l => Set.indicator_of_notMem (fun h => hv0 _ h (rad_levi m l)) _
    simp only [hf0, cosetSum, finsum_zero, smul_zero, mu_zero]
    exact integ_zero _ (by simp [dist_empty (isKappa (F v0) τ.s a b (τ.𝔟 v0).S (τ.𝔟 v0).Λ₀ Q (root v0)).dist])
  rw [formalSum_unique₂ hA hy1, hy0]

end ArtinAllFieldsProofs.BoxDecompositionLift
