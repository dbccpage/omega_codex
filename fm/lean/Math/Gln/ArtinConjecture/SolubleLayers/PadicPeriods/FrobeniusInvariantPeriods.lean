import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CrystallineInclusion
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

noncomputable section
namespace ArtinSoluble.P.Cris
open PadicHodge TensorProduct
variable {p : ℕ} [Fact p.Prime] {m n : Type} [Fintype m] [Fintype n] {H H' : Subgroup (Γ p)}

theorem regular (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : PeriodModulesAndTowers.Regular σB K.fixingSubgroup (Module.finrank ℚ_[p] (PeriodModulesAndTowers.MaximalUnramifiedSubfield K)) :=
  PeriodModulesAndTowers.regCris (PeriodModulesAndTowers.sen p) (PeriodModulesAndTowers.frac p) K inferInstance

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B']

@[simp] theorem tensorMap_tmul (f : B →ₐ[ℤ_[p]] B) (a : Qp p) (b : B) : algClosureTensorMap f (a ⊗ₜ b) = a ⊗ₜ f b := rfl

theorem cmap_tmap_comm {f : B →ₐ[ℤ_[p]] B} {f' : B' →ₐ[ℤ_[p]] B'} {j : B →ₐ[ℤ_[p]] B'} (h : ∀ x, j (f x) = f' (j x)) (x) :
    coeffTensorMap (Qp p) j (algClosureTensorMap f x) = algClosureTensorMap f' (coeffTensorMap (Qp p) j x) := by
  induction x with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | tmul a b => exact congrArg (a ⊗ₜ ·) (h b)

theorem fixed_induction [IsDomain B] (hp : (p : B) ≠ 0) (x : Qp p ⊗[ℤ_[p]] B) (S : Submodule (Qp p) (Qp p ⊗[ℤ_[p]] B))
    (h : ∀ b, (∀ f : B →ₐ[ℤ_[p]] B, algClosureTensorMap f x = x → f b = b) → 1 ⊗ₜ b ∈ S) : x ∈ S := by
  classical
  have : FaithfulSMul ℤ_[p] B := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun a e => by
    by_contra n
    rw [PadicInt.unitCoeff_spec n, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ hp) e)
  have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  obtain ⟨N, _, e⟩ := exists_finite_submodule_left_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨y, hy⟩ := e rfl
  let b := Module.Free.chooseBasis ℤ_[p] N
  obtain ⟨c, rfl⟩ := eq_repr_basis_left b y
  rw [Finsupp.sum_fintype _ _ (by simp)] at hy
  rw [← hy, map_sum]
  refine sum_mem fun i _ => ?_
  have := S.smul_mem (b i) (h (c i) fun f e => by
    have : ∑ i, b i ⊗ₜ[ℤ_[p]] f (c i) = ∑ i, b i ⊗ₜ c i :=
      Module.Flat.rTensor_preserves_injective_linearMap _ N.injective_subtype (by simpa [← hy] using e)
    simpa [Finsupp.single_apply] using congrArg (equivFinsuppOfBasisLeft b · i) this)
  simpa [smul_tmul'] using this

end

variable (p) in
abbrev BcrisScalarExtension : Type := Qp p ⊗[ℤ_[p]] Bcris p

def Per (H : Subgroup (Γ p)) (r : Γ p → Matrix n n (Qp p)) : Prop :=
  ∃ x : n → BcrisScalarExtension p, x ≠ 0 ∧ algClosureTensorMap φB ∘ x = x ∧ ∀ g ∈ H, mvec (r g) (algClosureTensorMap (σB g) ∘ x) = x

theorem hasBePeriod_iff {U : Type} [AddCommGroup U] [Module (Qp p) U] {ρ : Γ p → Module.End (Qp p) U}
    (b : Module.Basis n (Qp p) U) {r : Γ p → Matrix n n (Qp p)} (h : ∀ g ∈ H, ∀ i j, b.repr (ρ g (b j)) i = r g i j) :
    HasBePeriod H ρ ↔ Per H r := by
  classical
  have := (regular (⊥ : PadicCoeffField p)).dom
  have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  let ψ (i : n) : BcrisScalarExtension p →ₗ[Qp p] BdRScalarExtension p ⊗[Qp p] U := (TensorProduct.mk _ _ _).flip (b i) ∘ₗ (coeffTensorMap (Qp p) (incl p)).toLinearMap
  obtain ⟨Ψ, e⟩ : ∃ Ψ : (n → BcrisScalarExtension p) →ₗ[Qp p] BdRScalarExtension p ⊗[Qp p] U, ∀ x, Ψ x = ∑ i, coeffTensorMap (Qp p) (incl p) (x i) ⊗ₜ b i :=
    ⟨∑ i, ψ i ∘ₗ .proj i, fun x => LinearMap.sum_apply ..⟩
  have inj : Function.Injective Ψ := fun x y k => funext fun i => by
    refine Module.Flat.lTensor_preserves_injective_linearMap (incl p).toLinearMap incl_injective
      (show coeffTensorMap (Qp p) (incl p) (x i) = coeffTensorMap (Qp p) (incl p) (y i) from ?_)
    simpa [e, Finsupp.single_apply] using congrArg (equivFinsuppOfBasisRight b · i) k
  have eq : ∀ g ∈ H, ∀ x, deRhamTensorRep ρ g (Ψ x) = Ψ (mvec (r g) (algClosureTensorMap (σB g) ∘ x)) := fun g hg x => by
    simp only [e, mvec, map_sum, sum_tmul, map_smul, smul_tmul, Function.comp, cmap_tmap_comm (incl_σ g), ← h g hg]
    rw [Finset.sum_comm]
    simp only [← tmul_sum, b.sum_repr]; rfl
  constructor
  · rintro ⟨y, y1, y2, y3⟩
    have le : per U (BcrisFrobeniusInvariants p) ≤ (LinearMap.eqLocus ((algClosureTensorMap (φB (p := p))).toLinearMap.compLeft n) .id).map Ψ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, m, u, rfl⟩
      obtain ⟨c, f, rfl⟩ := mem_bcrisFrobeniusInvariants_iff.1 m
      refine ⟨fun i => b.repr u i • (1 : Qp p) ⊗ₜ c, funext fun i => by simp [f], ?_⟩
      simp only [e, map_smul, smul_tmul, ← tmul_sum, b.sum_repr]; rfl
    obtain ⟨x, f, rfl⟩ := le y1
    exact ⟨x, (map_ne_zero_iff _ inj).1 y2, f, fun g hg => inj (by rw [← eq g hg, y3 g hg])⟩
  · rintro ⟨x, x1, x2, x3⟩
    refine ⟨Ψ x, ?_, (map_ne_zero_iff _ inj).2 x1, fun g hg => by rw [eq g hg, x3 g hg]⟩
    rw [e]
    exact sum_mem fun i _ => fixed_induction PeriodModulesAndTowers.PeriodRingRegularity.isUnit_p_bcris.ne_zero (x i) ((per U (BcrisFrobeniusInvariants p)).comap (ψ i)) fun c k =>
      Submodule.mem_comap.2 (Submodule.subset_span ⟨_, mem_bcrisFrobeniusInvariants_iff.2 ⟨c, k _ (congrFun x2 i), rfl⟩, b i, rfl⟩)

variable [DecidableEq n] {r : Γ p → Matrix n n (Qp p)}

theorem ofMatrix_iff : HasBePeriod H (ofMatrix r) ↔ Per H r :=
  hasBePeriod_iff (Pi.basisFun _ n) fun g _ i j => by simp [ofMatrix]

theorem generic_iff : Generic H (ofMatrix r) ↔ ¬ Per H fun g => (epsL g : Qp p) • (r g⁻¹).transpose :=
  not_congr (hasBePeriod_iff (Pi.basisFun _ n).dualBasis fun g _ i j => by simp [ofMatrix, twist])

omit [Fintype m] [DecidableEq n] in
theorem algHom_comp_mulVec (f : BcrisScalarExtension p →ₐ[Qp p] BcrisScalarExtension p) (A : Matrix m n (Qp p)) (x) : f ∘ mvec A x = mvec A (f ∘ x) := by
  ext; simp [mvec]

theorem σ_φ (g : Γ p) (x : BcrisScalarExtension p) : algClosureTensorMap (σB g) (algClosureTensorMap φB x) = algClosureTensorMap φB (algClosureTensorMap (σB g) x) := cmap_tmap_comm (W.galois_frobenius_comm_bcris g) x

theorem σ_mul (g h : Γ p) (x : BcrisScalarExtension p) : algClosureTensorMap (σB g) (algClosureTensorMap (σB h) x) = algClosureTensorMap (σB (g * h)) x := by
  induction x using TensorProduct.induction_on <;> simp_all [(regular (⊥ : PadicCoeffField p)).mul]

theorem σ_one (x : BcrisScalarExtension p) : algClosureTensorMap (σB (1 : Γ p)) x = x := by induction x using TensorProduct.induction_on <;> simp_all [(regular (⊥ : PadicCoeffField p)).one]

theorem Per.transport (h : Per H r) (s : Γ p) {r' : Γ p → Matrix m m (Qp p)} {A : Matrix m n (Qp p)} {A' : Matrix n m (Qp p)}
    (i : A' * A = 1) (e : ∀ g ∈ H', s⁻¹ * g * s ∈ H ∧ r' g * A = A * r (s⁻¹ * g * s)) : Per H' r' := by
  obtain ⟨x, x1, x2, x3⟩ := h
  refine ⟨mvec A (algClosureTensorMap (σB s) ∘ x), fun z => x1 (funext fun k => ?_), ?_, fun g hg => ?_⟩
  · have := congrArg (fun y => algClosureTensorMap (σB s⁻¹) (mvec A' y k)) z
    simp only [← matVec_mul, i, matVec_one] at this
    simpa [mvec, σ_mul, σ_one] using this
  · conv_rhs => rw [← x2]
    rw [algHom_comp_mulVec]; simp only [Function.comp_def, σ_φ]
  · conv_rhs => rw [← x3 _ (e g hg).1]
    simp only [algHom_comp_mulVec, ← matVec_mul, (e g hg).2]
    simp only [Function.comp_def, σ_mul, mul_assoc, mul_inv_cancel_left]

end ArtinSoluble.P.Cris
