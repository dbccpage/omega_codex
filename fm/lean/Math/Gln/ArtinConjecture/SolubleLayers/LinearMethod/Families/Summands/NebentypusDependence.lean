import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.KernelMatrix
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.CoefficientLattice
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open Z.K (cob cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open ZetaEigenvalues (coboundaryLinearMap co bd)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {N b : ℕ} {δ δ' : Type} [Fintype δ] [DecidableEq δ] [Fintype δ']
  [DecidableEq δ'] {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {σ : U →* Matrix δ δ ℂ_[p]} {σ' : U →* Matrix δ' δ' ℂ_[p]}

def tw (e : FiniteAdelicGeneralLinear₂ K N → ℂ_[p]) (A : Matrix δ δ' ℂ_[p]) : AdelicCochain K N ℂ_[p] δ →ₗ[ℂ_[p]] AdelicCochain K N ℂ_[p] δ' :=
  ⟨⟨fun η s a => η s a ᵥ* (e a • A), fun _ _ => by funext s a; simp only [Pi.add_apply, add_vecMul]⟩,
    fun _ _ => by funext s a; simp only [Pi.smul_apply, smul_vecMul, RingHom.id_apply]⟩

theorem tw_apply (e : FiniteAdelicGeneralLinear₂ K N → ℂ_[p]) (A : Matrix δ δ' ℂ_[p]) (η : AdelicCochain K N ℂ_[p] δ) (s a) : tw e A η s a = η s a ᵥ* (e a • A) := rfl

theorem cob_tw (e : FiniteAdelicGeneralLinear₂ K N → ℂ_[p]) (A : Matrix δ δ' ℂ_[p]) (η) : cob (tw e A η) = tw e A (cob η) := funext₂ fun s a => by
  simp only [cob_apply, tw_apply]; exact (map_cob (e a • A).vecMulLinear _ _).symm

theorem isCo_tw (e : FiniteAdelicGeneralLinear₂ K N →* ℂ_[p]) {A : Matrix δ δ' ℂ_[p]} (g : ∀ γ, e (iK K N γ) = 1) (h : ∀ u, A * σ' u = e u • (σ u * A)) {η}
    (m : Level.IsCo ⟨U, hU, σ⟩ η) : Level.IsCo ⟨U, hU, σ'⟩ (tw e A η) :=
  ⟨by ext; simp [tw_apply, m.nil], by simp [tw_apply, m.left, g], fun u s a => by
    simp only [tw_apply, m.right u, vecMul_vecMul, Matrix.mul_smul, Matrix.smul_mul, h u, map_mul, mul_smul]⟩

namespace Conj
variable {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} {ρ : FiniteAdelicGeneralLinear₂ K N → Matrix δ' δ' ℂ_[p]} (c : Conj b V ρ) {k : Ker K N ℂ_[p] δ' δ'}

def e : FiniteAdelicGeneralLinear₂ K N →* ℂ_[p] := c.E.comp GeneralLinearGroup.det

theorem e_ne (a) : c.e a ≠ 0 := ((Group.isUnit a).map _).ne_zero

theorem character_rationalPoint_eq_one (γ) : c.e (iK K N γ) = 1 := (congrArg c.E (GeneralLinearGroup.map_det _ γ)).trans (c.global _)

def ker (d : ℂ_[p]) (x : FiniteAdelicGeneralLinear₂ K N) (k : Ker K N ℂ_[p] δ' δ') : Ker K N ℂ_[p] δ δ :=
  fun τ a a' => (d * c.e (a' / a)) • (c.A * k τ (a * x) a' * c.A')

variable (h : ∀ u : U, c.A * σ' u * c.A' = c.e u • σ u)
include h

theorem left (u) : c.A * σ' u = c.e u • (σ u * c.A) := by rw [← Matrix.smul_mul, ← h, Matrix.mul_assoc, c.inv', Matrix.mul_one]

theorem right (u) : σ' u * c.A' = c.e u • (c.A' * σ u) := by simp only [← Matrix.mul_smul, ← h, ← Matrix.mul_assoc, c.inv', Matrix.one_mul]

theorem isCoc (d) {x : FiniteAdelicGeneralLinear₂ K N} (hx : ∀ y, y * x = x * y) (H : IsCoc ⟨U, hU, σ'⟩ k) : IsCoc ⟨U, hU, σ⟩ (c.ker d x k) := by
  refine ⟨⟨fun t n => by ext; simp [ker, H.1.deg t n], fun t n => by ext; simp [ker, H.1.rel t n], fun γ t a a' => ?_, fun (u : U) (u' : U) t a a' => ?_⟩, ?_⟩
  · simp only [ker, mul_assoc, H.1.left, map_div, map_mul, character_rationalPoint_eq_one, one_mul]
  · have : c.A * σ' u' * (k t (a * x * u) (a' * u') * c.A') = c.A * k t (a * x) a' * (σ' u * c.A') := by
      simpa only [Matrix.mul_assoc] using congrArg (c.A * · * c.A') (H.1.right u u' t (a * x) a')
    rw [c.left h, c.right h, mul_assoc a, ← hx, ← mul_assoc a] at this
    have := congrArg ((d * c.e (a' / a) / c.e u) • ·) this
    simp only [ker, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul, div_mul_cancel₀ _ (c.e_ne _), map_div, map_mul] at this ⊢
    rw [← this]; congr 1; ring
  · funext t a a'
    have := congrArg ((d * c.e (a' / a)) • mulRightLinearMap δ ℂ_[p] c.A' ∘ₗ mulLeftLinearMap δ' ℂ_[p] c.A :) (congrFun₃ H.2 t (a * x) a')
    rw [cob_apply, cob_apply] at this ⊢
    rw [map_cob] at this
    exact this.trans (LinearMap.map_zero _)

theorem scal {d s f H} {x : FiniteAdelicGeneralLinear₂ K N} (e : ∀ η, IsClass (Level.IsCo ⟨U, hU, σ'⟩) H η → d • ZetaEigenvalues.tr x (cap f k η) - s • η ∈ bd ⟨U, hU, σ'⟩) :
    Scal ⟨U, hU, σ⟩ f (c.ker d x k) (fun w => (H w).comp (.C ((Ideal.absNorm w.asIdeal : ℂ_[p]) ^ b) * .X)) s := fun η m => by
  have fwd {η} := isCo_tw (hU := hU) (η := η) c.e c.character_rationalPoint_eq_one (c.left h)
  obtain ⟨θ, hθ, e⟩ := e (tw c.e c.A η) ⟨fwd m.mem, fun s n => by ext; simp [tw_apply, m.deg s n], by rw [cob_tw, m.closed, map_zero], by
    filter_upwards [m.eig, c.hecke] with w eig hk ϖ u j hj
    obtain ⟨n, θ, hθ, e⟩ := eig ϖ u j hj
    have q0 : (Ideal.absNorm w.asIdeal : ℂ_[p]) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using w.ne_bot
    have sp (η) : sphericalHeckeLinearMap w (RamanujanSelberg.blockScalarDiagonal j ϖ) (tw c.e c.A η) = (Ideal.absNorm w.asIdeal : ℂ_[p])⁻¹ ^ (b * j) • tw c.e c.A (sphericalHeckeLinearMap w (RamanujanSelberg.blockScalarDiagonal j ϖ) η) := by
      simp only [sphericalHeckeLinearMap, LinearMap.sum_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g m => funext₂ fun s a => ?_
      simp only [← hk ϖ u j hj g ((Set.Finite.mem_toFinset _).1 m), Pi.smul_apply, ZetaEigenvalues.tr_apply, tw_apply, vecMul_smul, map_mul, mul_smul]
      exact smul_comm _ _ _
    rw [show eigen w (H w) j = (Ideal.absNorm w.asIdeal : ℂ_[p])⁻¹ ^ (b * j) * eigen w ((H w).comp (.C ((Ideal.absNorm w.asIdeal : ℂ_[p]) ^ b) * .X)) j by
      rw [eigen, eigen, Polynomial.comp_C_mul_X_coeff, inv_pow, pow_mul]; field_simp]
    generalize (Ideal.absNorm w.asIdeal : ℂ_[p])⁻¹ ^ (b * j) = q at sp
    generalize eigen w ((H w).comp _) j = l at e ⊢
    refine ⟨n, q ^ n • tw c.e c.A θ, (co _).smul_mem _ (fwd hθ), (coboundaryLinearMap.map_smul _ _).trans ((congrArg _ (cob_tw _ _ _)).trans ?_)⟩
    rw [e]; clear e
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp only [sph_eq, map_sub, map_smul, sp]; module⟩
  refine ⟨_, isCo_tw (invMonoidHom.comp c.e) (A := c.A') (by simp [character_rationalPoint_eq_one]) (fun u => by simp [c.right h, e_ne]) hθ,
    (cob_tw _ _ _).trans ((congrArg _ e).trans (funext₂ fun t a => ?_))⟩
  obtain ⟨_, _, _, _, _, -, E⟩ := exists_cap_eq f t
  simp only [tw_apply, Pi.sub_apply, Pi.smul_apply, ZetaEigenvalues.tr_apply, E, ker, sub_vecMul, smul_vecMul, sum_vecMul, vecMul_smul, vecMul_vecMul, c.inv,
    vecMul_one, Finset.smul_sum, smul_sub, ← Int.cast_smul_eq_zsmul ℂ_[p], smul_smul, MonoidHom.comp_apply, invMonoidHom_apply, map_div]
  have := c.e_ne a
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) ?_ <;> congr 1 <;> field_simp

end Conj

open Loc in
theorem summable_witt {ι : Type} {t : C.Rec.Pole p ι → ℂ_[p]} (h : Null t) (m : C.Rec.Pole p ι → Witt p) : Summable fun α => m α * t α :=
  have := (inferInstance : IsRing p ℂ_[p]).linear
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (IsLinearTopology.tendsto_smul_zero (Witt p) m t h)

variable {Γ : Type} [CommGroup Γ] [Fintype Γ] {κ : U →* Γ} {S : Set (RamanujanSelberg.Pl K)}

variable (p) in
structure IsNebentypus (S : Set (RamanujanSelberg.Pl K)) (κ : U →* Γ) : Prop where
  neat : IsNeat U
  le : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N
  prod : ∀ T : Set (RamanujanSelberg.Pl K), ∀ u ∈ U, part T u ∈ U
  full : ∀ a : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w a ∈ RamanujanSelberg.KO w N) → ∃ u : U, u.1 = part (tame p K \ S) a ∧ κ u = 1
  smooth : IsLocallyConstant κ

theorem IsNebentypus.std (h : IsNebentypus p S κ) {R : Type} [CommRing R] (γ : Γ →* Rˣ) (σ : U →* Matrix δ δ R)
    (e : ∀ u : U, part (tame p K) u.1 = u.1 → σ u = (γ (κ u) : R) • 1) : Level.IsStd p ⟨U, h.neat, σ⟩ S (γ.comp κ) :=
  ⟨h.le, h.prod, fun a m => (h.full a m).imp fun u e => ⟨e.1, (congrArg γ e.2).trans γ.map_one⟩, h.smooth.comp γ, e⟩

open Loc in
theorem exists_ker_eq {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} [Algebra k K] {P : Type} [Fintype P] [DecidableEq P]
    {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {𝔭 : Op.Periods Q} {X : Op.Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)
    {A : Aux p K} (h : IsNebentypus p A.S κ) (V : OpenSubgroup (FiniteAdeles₈ K)ˣ) (τ a a') :
    ∃ (n : ℕ) (y : Fin n → (FiniteAdeles₈ K)ˣ) (m : Fin n → Γ → C.Rec.Pole p (Idx F N) → Witt p), ∀ f : _ → ℂ_[p], (∀ u ∈ V, ∀ x, f (x * part A.S u) = f x) →
      ∀ (γ : Γ →* ℂ_[p]ˣ) (t : _ → Matrix δ δ ℂ_[p]) (ℓ : _ →ₗ[ℂ_[p]] ℂ_[p]), Null t →
        ℓ (Z.ker A.cut A.S f (A.fn (γ.comp κ)) t τ a a') = ∑ i, ∑ c, f (y i) * γ c * ∑' α, m i c α * ℓ (t α) := by
  have reg {R : Type} [CommRing R] [Algebra (Witt p) R] (γ : Γ →* Rˣ) : IsReg A.cut A.S (A.fn (γ.comp κ)) :=
    (h.std (δ := Empty) γ 1 fun _ _ => Subsingleton.elim _ _).isReg
  obtain ⟨n, y, m, e⟩ := Z.exists_coef_eq (reg (MonoidAlgebra.of (Witt p) Γ).toHomUnits) V a a'
  refine ⟨n, y, fun i c α => (m i τ α).coeff c, fun f hf γ t ℓ ht => ?_⟩
  let j := MonoidAlgebra.lift (Witt p) ℂ_[p] Γ ((Units.coeHom _).comp γ)
  have e := e _ j f hf τ
  rw [show j ∘ A.fn ((MonoidAlgebra.of (Witt p) Γ).toHomUnits.comp κ) = A.fn (γ.comp κ) from
    (Aux.map_fn j.toRingHom _).trans (congrArg _ (by ext; simp [j]))] at e
  have c := ℓ.continuous_of_finiteDimensional
  refine ((Z.hasSum_ker (reg γ) (mem_of_superset V.mem_nhds_one hf) ht τ a a').map ℓ c).unique <| .congr_fun (hasSum_sum fun i _ => hasSum_sum fun d _ =>
    (summable_witt (t := fun α => ℓ (t α)) ((c.tendsto' 0 0 ℓ.map_zero).comp ht) _).hasSum.mul_left _) fun α => ?_
  have hj (m) : j m = ∑ c, (m.coeff c : ℂ_[p]) * γ c := (MonoidAlgebra.lift_apply _ _).trans (Finsupp.sum_fintype _ _ (by simp))
  simp only [Function.comp_apply, map_smul, e, hj, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end ArtinSoluble.L.Op.OperatorSummands
