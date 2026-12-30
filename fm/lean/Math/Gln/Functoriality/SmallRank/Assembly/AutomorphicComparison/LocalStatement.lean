import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.NonemptinessStatement
import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.GaloisHypotheses
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
instance (K : TotallyRealSubfield) : IsTotallyReal K.K := K.tr

structure Rp (H : Type) [Group H] where
  Y : Type
  [addCommGroup₂ : AddCommGroup Y]
  [mod : Module ℂ Y]
  π : Representation ℂ H Y
attribute [instance] Rp.addCommGroup₂ Rp.mod
section rep
variable {H X : Type} [Group H] [AddCommGroup X] [Module ℂ X]
def Rp.Good [TopologicalSpace H] (ρ : Rp H) : Prop := SymplecticTransfer.Smooth ρ.π ∧ SymplecticTransfer.Irred ρ.π
def Quo (A : Submodule ℂ (H → X)) (ρ : Rp H) : Prop := ∃ T : (H → X) →ₗ[ℂ] ρ.Y,
  A.map T = ⊤ ∧ ∀ g, ∀ f ∈ A, T (SymplecticTransfer.rt g f) = ρ.π g (T f)
def IsSubquotientRep (P : Submodule ℂ (H → X)) (ρ : Rp H) : Prop := ∃ A ≤ P, SymplecticTransfer.IsRightInvariantSpace A ∧ Quo A ρ
end rep
section loc
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev GLv (ι : Type) [Fintype ι] [DecidableEq ι] (v : AdelicSymplecticBasics.Pl F) := GL ι (AdelicSymplecticBasics.Fv F v)
def Rp.tw (ρ : Rp (GLv ι v)) (z : ℂ) : Rp (GLv ι v) where
  Y := ρ.Y
  π := { toFun := fun g => (‖g.val.det‖ : ℂ) ^ z • ρ.π g
         map_one' := by simp
         map_mul' := fun g h => by
           simp only [Units.val_mul, det_mul, norm_mul, map_mul, Complex.ofReal_mul,
             Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), smul_mul_smul_comm] }
abbrev squareIntegrableRep (δ : SymplecticTransfer.SqInt v ι) : Rp (GLv ι v) := ⟨δ.V, δ.π⟩
def Rp.Sph (ρ : Rp (GLv ι v)) : Prop := ∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v ι, ρ.π k y = y
def ParabolicInducedSpace {n : ℕ} (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ) :
    Submodule ℂ (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) :=
  Submodule.span ℂ (SymplecticTransfer.Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z)
end loc

structure LocalFactorShape (W : AutomorphicData) : Prop where
  fin : ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) a, ∃ M : Multiset ℂ, (∀ α ∈ M, ‖α‖ ≤ 1) ∧
    ∀ s : ℂ, (W.loc K (.inl v)).Linv a s = (M.map fun α => 1 - α * (qv v : ℂ) ^ (-s)).prod
  unr : ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) a, (W.loc K (.inl v)).unr a → ∀ s : ℂ,
    (W.loc K (.inl v)).Linv a s = 1 - (W.loc K (.inl v)).ev a * (qv v : ℂ) ^ (-s)
  eps : ∀ (K : TotallyRealSubfield) (v : Pl K) a, ∃ (c : ℂ) (A : ℝ), 0 < A ∧ ∀ s : ℂ, (W.loc K v).eps a s = c * (A : ℂ) ^ s

structure LLC (W : AutomorphicData) where
  rec' : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι],
    Rp (GLv ι v) → (W.loc K (.inl v)).Par
  dim : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)), ρ.Good →
    parameterDim (rec' ρ) = Fintype.card ι
  inj : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ ρ' : Rp (GLv ι v)), ρ.Good →
    ρ'.Good → rec' ρ = rec' ρ' → ∃ e : ρ.Y ≃ₗ[ℂ] ρ'.Y, ∀ g y, e (ρ.π g y) = ρ'.π g (e y)
  sq : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (a : (W.loc K (.inl v)).Irr),
    Fintype.card ι = (W.loc K (.inl v)).dim a → ∃ δ : SymplecticTransfer.SqInt v ι, rec' (squareIntegrableRep δ) = {(a, 0)}
  tw : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (x : ℝ) (w : ℂ),
    ρ.Good → rec' (ρ.tw (x + w)) = shift x (rec' (ρ.tw w))
  sph : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (z : ℂ),
    ρ.Good → (Unr (rec' (ρ.tw z)) ↔ ρ.Sph)
  cft : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) a, ρ.Good →
    rec' ρ = {(a, 0)} → (W.loc K (.inl v)).unr a → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v ι, ρ.π k = 1) ∧
      ∀ g : GLv ι v, g.val.det = (SymplecticTransfer.unif v).val → ρ.π g = (W.loc K (.inl v)).ev a • 1
  supp : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ} (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) z
    (ρ : Rp (GLv (Fin n) v)), (∀ i, (π i).Good) → ρ.Good → IsSubquotientRep (ParabolicInducedSpace β π z) ρ →
    sup (rec' ρ) = sup (∑ i, rec' ((π i).tw (z i)))
  lang : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ} (𝔣 : SymplecticTransfer.Fam n v) (z : Fin 𝔣.β.r → ℂ) (ρ : Rp (GLv (Fin n) v)),
    (Antitone fun i => (z i).re) → ρ.Good → Quo (𝔣.InducedFamilySpace z) ρ →
    rec' ρ = ∑ i, rec' ((squareIntegrableRep (𝔣.δ i)).tw (z i))
  zelevinsky : ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ} (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) z,
    (∀ i, (π i).Good) → Unlinked (∑ i, rec' ((π i).tw (z i))) → ParabolicInducedSpace β π z ≠ ⊥ ∧
    (∀ I ≤ ParabolicInducedSpace β π z, SymplecticTransfer.IsRightInvariantSpace I → I = ⊥ ∨ I = ParabolicInducedSpace β π z) ∧
    ∀ ρ : Rp (GLv (Fin n) v), ρ.Good → Quo (ParabolicInducedSpace β π z) ρ → rec' ρ = ∑ i, rec' ((π i).tw (z i))

def weylVectorEval {n : ℕ} (H : Fin n → ℝ) : ℝ := ∑ i : Fin n, ((n : ℝ) - i) * H i
def InPositiveChamber {n : ℕ} (H : Fin n → ℝ) : Prop := Antitone H ∧ ∀ i, 0 ≤ H i
def LeadExp {n : ℕ} (σ : SymplecticTransfer.URep (AdelicSymplecticBasics.Sp n ℝ)) (lam : Fin n → ℕ) : Prop :=
  ∃ N : Set (Fin n → ℝ), (∀ ν ∈ N, (∃ (p : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ),
      ν = fun i => ((e i : ℤ) : ℝ) * lam (p i)) ∧ ∀ i, ∑ j ∈ Finset.Iic i, ν j < 0) ∧
    ∀ η : Fin n → ℝ, (∀ ν ∈ N, ∀ H, InPositiveChamber H → ∑ i, ν i * H i ≤ ∑ i, η i * H i) →
    ∀ u u', σ.IsKFiniteVector (SymplecticTransfer.Kre n) u → σ.IsKFiniteVector (SymplecticTransfer.Kre n) u' → ∃ (C : ℝ) (q : ℕ), ∀ H, InPositiveChamber H →
      ∀ k ∈ SymplecticTransfer.Kre n, ∀ k' ∈ SymplecticTransfer.Kre n, ‖σ.co u u' (k * SymplecticTransfer.dgR H * k')‖ ≤
        C * Real.exp (∑ i, η i * H i - weylVectorEval H) * (1 + ‖H‖) ^ q
def XiLow (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ H : Fin n → ℝ, InPositiveChamber H →
  c * Real.exp (-weylVectorEval H) ≤ SymplecticTransfer.HarishChandraXi (SymplecticTransfer.dgR H)
def DiscreteSeriesCoefficientBound : Prop := ∀ (n L : ℕ) (lam : Fin n → ℕ) (σ : SymplecticTransfer.URep (AdelicSymplecticBasics.Sp n ℝ)) (κ : ℝ), 1 ≤ n →
  SymplecticTransfer.KostantConvexity n → SymplecticTransfer.InXi n → XiLow n → Spread L lam → LeadExp σ lam → 0 ≤ κ →
  κ < 2 * L / (n * (n + 1)) → ∀ u u', σ.IsKFiniteVector (SymplecticTransfer.Kre n) u → σ.IsKFiniteVector (SymplecticTransfer.Kre n) u' →
    ∃ C, ∀ g, ‖σ.co u u' g‖ ≤ C * SymplecticTransfer.HarishChandraXi g ^ (1 + κ)
end AutomorphicComparison
