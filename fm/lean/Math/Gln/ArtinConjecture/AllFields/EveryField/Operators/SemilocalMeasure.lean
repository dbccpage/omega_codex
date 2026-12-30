import Gln.ArtinConjecture.AllFields.EveryField.Operators.Local
import Gln.ArtinConjecture.AllFieldsProofs.Operators.BoundaryPoint.ResiduallyTrivialCharacter
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaProduct.LocalKappaProduct
import Gln.ArtinConjecture.AllFieldsProofs.Operators.BoundaryMeasure.Measure
import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Operators.InvariantMeasures.Main
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]
  [Fact (7 ≤ p)] {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A]

section
variable {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]

theorem exists_bd (χ : Lˣ →* Λˣ) (one : ∀ u : Lˣ, ‖u.val‖ = 1 → (χ u).val - 1 ∈ maximalIdeal Λ) (nil : IsNilpotent (p : A))
    (ker : ∀ u : Lˣ, ‖u.val‖ = 1 → ArtinSoluble.L.Vec.logNorm u.val = 0 → IsNilpotent (algebraMap Λ A (χ u) - 1))
    (unit : ∃ u : Lˣ, ‖u.val‖ = 1 ∧ IsUnit (algebraMap Λ A (χ u) - 1)) : ∃ 𝔟 : Bd Λ A L, ∀ u : Lˣ, ‖u.val‖ = 1 → 𝔟.char u = algebraMap Λ A (χ u) :=
  ArtinAllFieldsProofs.ResiduallyTrivialBoundaryPoint.exists_bd χ one nil ker unit

theorem Bd.mu_act (𝔟 : Bd Λ A L) (F : Model 𝔈 L) (s) {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) {f : GL (Fin N) L → A} (hf : ArtinSoluble.L.Loc.IsCc f)
    (g h : GL (Fin N) L) (β) : FSum Λ (fun α => algebraMap _ Λ (toW ((𝔈.mat (F.mulMat g.1 h.1) α β : PadicAlgCl p) : ℂ_[p])) • 𝔟.mu F s χ f α)
      ((χ (g * h).det)⁻¹.val * 𝔟.mu F s χ (fun x => f (g * x * h)) β) :=
  ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_mu_equivariant 𝔟 F s hχ hf g h β
end

variable (𝔟 : ∀ v, Bd Λ A (𝒦 v)) (s : Bool) {χ : ∀ v, (𝒦 v)ˣ →* Aˣ} (hχ : ∀ v (u : (𝒦 v)ˣ), ‖u.val‖ = 1 → χ v u = (𝔟 v).char u)

include hχ in
theorem existsUnique_familySum_semilocal (D : Dual F N) {f : ∀ v, GL (Fin N) (𝒦 v) → A} (hf : ∀ v, ArtinSoluble.L.Loc.IsCc (f v)) :
    ∃! y, FSum Λ (fun α => algebraMap _ Λ (D α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) y := by
  choose B hB tB using fun v => ArtinAllFieldsProofs.FiniteSubmoduleSum.tends0_mu (𝔟 v) (F v) s (hχ v) (hf v)
  choose C hC le mem _em using fun v => (tB v).exists_mem (hB v) ∅
  have inj : Injective fun (α : Pole p (Idx F N)) v => poleAt v α := fun α β h =>
    Pole.ext (funext fun ⟨v, i⟩ => congrFun (congrArg Pole.e (congrFun h v)) i)
  obtain ⟨y, hy⟩ := ((ArtinAllFieldsProofs.FiniteSubmoduleSum.tends0_prod inj (fun v => (tB v).mono (le v)) mem).smul fun α => algebraMap _ Λ (D α)).exists_formalSum
    (ArtinAllFieldsProofs.FiniteSubmoduleSum.prod_fg _ fun v _ => hC v)
  exact ⟨y, hy, fun z hz => ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_unique₃ hz hy⟩

include hχ in
theorem fsum_action_of_isCc (𝔰 : Stage Q K F) (D : Dual F N) {f : ∀ v, GL (Fin N) (𝒦 v) → A} (hf : ∀ v, ArtinSoluble.L.Loc.IsCc (f v)) (γ : GeneralLinearOver K N × GeneralLinearOver K N) {y : A} :
    let ι v (g : GeneralLinearOver K N) : GL (Fin N) (𝒦 v) := GeneralLinearGroup.map (𝔰.X.π v) (rat g)
    FSum Λ (fun α => algebraMap _ Λ (D α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (fun x => f v (ι v γ.2 * x * ι v γ.1⁻¹)) (poleAt v α)) y →
    FSum Λ (fun α => algebraMap _ Λ (𝔰.act γ D α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) ((∏ v, χ v (ι v (γ.1 / γ.2)).det).val * y) := by
  intro ι H
  have hw : ∀ v, TestVectors₂.PartialKernel.TendsToZeroInFinite Λ Filter.cofinite ((𝔟 v).mu (F v) s (χ v) (f v)) := fun v =>
    ArtinAllFieldsProofs.FiniteSubmoduleSum.tends0_mu (𝔟 v) (F v) s (hχ v) (hf v)
  have hN : TestVectors₂.PartialKernel.TendsToZeroInFinite Λ Filter.cofinite (fun α => algebraMap _ Λ (𝔰.act γ D α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) :=
    (TestVectors₂.PartialKernel.nul_cofinite_prod_poleAt hw).smul _
  have col : ∀ v b, (TestVectors₂.PartialKernel.fs Λ fun a => TestVectors₂.PartialKernel.mx Λ (F v) (ι v γ.2) (ι v γ.1⁻¹) a b • (𝔟 v).mu (F v) s (χ v) (f v) a) =
      (χ v (ι v γ.2 * ι v γ.1⁻¹).det)⁻¹.val * (𝔟 v).mu (F v) s (χ v) (fun x => f v (ι v γ.2 * x * ι v γ.1⁻¹)) b := by
    intro v b
    apply TestVectors₂.PartialKernel.fs_eq
    refine ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ (Bd.mu_act (𝔟 v) (F v) s (hχ v) (hf v) (ι v γ.2) (ι v γ.1⁻¹) b) (fun a => ?_)
    simp only [TestVectors₂.PartialKernel.mx, ArtinAllFieldsProofs.FiniteSubmoduleSum.toWitt_coe]
  have cv : ∀ v, (χ v (ι v γ.2 * ι v γ.1⁻¹).det)⁻¹ = χ v (ι v (γ.1 / γ.2)).det := by
    intro v
    simp only [ι, map_inv, map_mul, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  have key : TestVectors₂.PartialKernel.tn Λ (𝔰.act γ D) (fun v => (𝔟 v).mu (F v) s (χ v) (f v)) = (∏ v, χ v (ι v (γ.1 / γ.2)).det).val * y := by
    rw [TestVectors₂.PartialKernel.tensorValue_act hw]
    have e : (fun v b => TestVectors₂.PartialKernel.fs Λ fun a => TestVectors₂.PartialKernel.mx Λ (F v) ((Matrix.GeneralLinearGroup.map (𝔰.X.π v)) (ArtinAllFields.Cx.rat γ.2))
        ((Matrix.GeneralLinearGroup.map (𝔰.X.π v)) (ArtinAllFields.Cx.rat γ.1⁻¹)) a b • (𝔟 v).mu (F v) s (χ v) (f v) a) =
        fun v b => (χ v (ι v (γ.1 / γ.2)).det).val * (𝔟 v).mu (F v) s (χ v) (fun x => f v (ι v γ.2 * x * ι v γ.1⁻¹)) b := by
      funext v b
      rw [← cv v]
      exact col v b
    rw [e, TestVectors₂.PartialKernel.tn]
    have H' := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_map_linear H (LinearMap.mulLeft Λ (∏ v, χ v (ι v (γ.1 / γ.2)).det).val)
    refine TestVectors₂.PartialKernel.fs_eq (ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ H' fun α => ?_)
    simp only [LinearMap.mulLeft_apply, Finset.prod_mul_distrib, Units.coe_prod, Algebra.smul_def]
    ring
  have := hN.fsum
  exact key ▸ this

variable (Q) (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p)
include Q root

variable (F a b) in
theorem isUnitDist_kappaAll : IsUnitDist (kappaAll F a b 𝔟 s) := ArtinAllFieldsProofs.KappaDistributionProduct.isUnitDist_all F a b 𝔟 s Q root

variable (F a b) in
theorem kappaAll_swap : ∃ u : ℤˣ, ∀ U, IsClopen U → kappaAll F b a 𝔟 s ((Prod.swap ∘ ·) ⁻¹' U) = u • kappaAll F a b 𝔟 s U :=
  ArtinAllFieldsProofs.KappaDistributionProduct.swap_all F a b 𝔟 s Q root

include hχ in
theorem Const.fsum [Algebra ℤ_[p] A] {D : Dual F (a + b)} {D'} (h : Const s D D') {f : ∀ v, GL (Fin (a + b)) (𝒦 v) → A} (hf : ∀ v, ArtinSoluble.L.Loc.IsCc (f v))
    (inv : ∀ v, RadInv (f v)) : ∃ y : A, FSum Λ (fun α => algebraMap _ Λ (D α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) y ∧
    FSum Λ (fun β => algebraMap _ Λ (D' β) • ∏ v, integ ((𝔟 v).φ ∘ kappa (F v) s a b (𝔟 v).S (𝔟 v).Λ₀) fun z =>
      (𝔟 v).mu (F v) s (χ v) (fun l₁ => (𝔟 v).mu (F v) s (χ v) (fun l₂ =>
        let l := (ArtinSoluble.L.Vec.cen a (F v) z.1 * l₁, ArtinSoluble.L.Vec.cen b (F v) z.2 * l₂)
        cyc l.2.val.det ^ a • cosetSum (radInt (𝒦 v) a b) fun m => f v (rad m * levi l)) (poleAt v β.2)) (poleAt v β.1)) y :=
  ArtinAllFieldsProofs.WildPlaceContraction.constantTerm_formalSum_of_contraction F s 𝔟 hχ Q root (InvariantMeasures₂.contracts F s 𝔟 hχ) h hf inv

end ArtinAllFields.EF.Op
