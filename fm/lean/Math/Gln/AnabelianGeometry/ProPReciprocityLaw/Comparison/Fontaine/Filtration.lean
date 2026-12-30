import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine.Parts
open Matrix Family ProP.Count

section scalars
variable {k B B' m n o : Type} [Field k] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {r : ℕ}

variable (B) in
def const : Matrix m n k →ₗ[k] Matrix m n B := (Algebra.linearMap k B).mapMatrix

theorem const_eq (X : Matrix m n k) : const B X = X.map (algebraMap k B) := rfl

theorem const_mul [Fintype n] (X : Matrix m n k) (Y : Matrix n o k) :
    const B (X * Y) = const B X * const B Y := Matrix.map_mul (f := algebraMap k B)

theorem const_one [DecidableEq n] : const B (1 : Matrix n n k) = 1 := by simp [const_eq]

theorem const_self (X : Matrix m n k) : const k X = X := rfl

theorem const_mulVec [Fintype n] (X : Matrix m n k) (v : n → k) :
    const B X *ᵥ algebraMap k B ∘ v = algebraMap k B ∘ (X *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec (algebraMap k B) X v i).symm

theorem const_injective [Nontrivial B] : Function.Injective (const B : Matrix m n k → _) :=
  Matrix.map_injective (algebraMap k B).injective

variable (φ : B →ₐ[k] B')

theorem map_const (X : Matrix m n k) : (const B X).map φ = const B' X :=
  Matrix.ext fun _ _ => φ.commutes _

theorem map_product [Fintype n] (X : Matrix m n B) (Y : Matrix n o B) :
    (X * Y).map φ = X.map φ * Y.map φ := Matrix.map_mul (f := φ.toRingHom)

theorem map_const_smul (c : k) (X : Matrix m n B) : (c • X).map φ = c • X.map φ :=
  Matrix.ext fun _ _ => _root_.map_smul φ c _

theorem map_multiple (b : B) (X : Matrix m n B) : (b • X).map φ = φ b • X.map φ :=
  Matrix.ext fun _ _ => _root_.map_mul φ b _

variable (B) in
def extend (f : Mat r k →ₗ[k] Mat r k) : Mat r B →ₗ[B] Mat r B where
  toFun Y := ∑ a, ∑ b, Y a b • const B (f (single a b 1))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

theorem extend_apply (f : Mat r k →ₗ[k] Mat r k) (Y : Mat r B) :
    extend B f Y = ∑ a, ∑ b, Y a b • const B (f (single a b 1)) := rfl

theorem extend_const (f : Mat r k →ₗ[k] Mat r k) (X : Mat r k) :
    extend B f (const B X) = const B (f X) := by
  have : X = ∑ a, ∑ b, X a b • single a b (1 : k) := by simpa using matrix_eq_sum_single X
  conv_rhs => rw [this]
  simp only [extend_apply, map_sum, _root_.map_smul, const_eq X, map_apply, algebraMap_smul]

theorem map_extend (f : Mat r k →ₗ[k] Mat r k) (Y : Mat r B) :
    (extend B f Y).map φ = extend B' f (Y.map φ) := by
  ext i j
  simp [extend_apply, Matrix.sum_apply, const_eq]

variable (k) in
theorem const_induction {Q : Mat r B → Prop} (add : ∀ X Y, Q X → Q Y → Q (X + Y))
    (smul : ∀ (b : B) (X : Mat r k), Q (b • const B X)) (Y : Mat r B) : Q Y :=
  Matrix.induction_on' Y (by simpa using smul 0 0) add fun a b x => by
    simpa [const_eq] using smul x (single a b 1)

theorem extend_injective (f : Mat r k ≃ₗ[k] Mat r k) : Function.Injective (extend B f.toLinearMap) :=
  Function.LeftInverse.injective (g := extend B f.symm.toLinearMap) <|
    const_induction k (fun _ _ hX hY => by simp only [_root_.map_add, hX, hY]) fun _ _ => by
      simp [extend_const]

theorem mulVec_mem_pow [Fintype n] {X : Matrix m n B} (hX : X.map φ = 0) {j : ℕ} {v : n → B}
    (hv : ∀ i, v i ∈ RingHom.ker φ ^ j) (i : m) : (X *ᵥ v) i ∈ RingHom.ker φ ^ (j + 1) := by
  rw [pow_succ']
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (congrFun₂ hX i a) (hv a)

end scalars

variable {p g r : ℕ} [Fact p.Prime] {H : Subgroup (ℂ ≃+* ℂ)} {τ σ : ℂ ≃+* ℂ} {B : Type} [CommRing B]
  [Algebra ℂ_[p] B]

structure ArePeriods (P : PeriodAlgebra p H τ B) (ρ : (ℂ ≃+* ℂ) → Mat r ℂ_[p])
    (ω : ℕ → Matrix (Fin g) (Fin r) ℂ_[p]) (I : Set ℕ) (A A' : Mat r B) : Prop where
  legendre : A' * A = P.t • 1
  isUnit : ∀ σ ∈ H, IsUnit (ρ σ).det
  gal : ∀ σ ∈ H, A.map (P.gal σ) = A * const B (ρ σ)
  hodge : ∀ k ∈ I, ω k * (A.map (P.gal (τ ^ k))).map P.θ = 0
  hodge_adjoint : ∀ k ∈ I, ∀ v, ω k *ᵥ v = 0 → (A'.map (P.gal (τ ^ k))).map P.θ *ᵥ v = 0

namespace ArePeriods
variable {P : PeriodAlgebra p H τ B} {ρ ρ₂ : (ℂ ≃+* ℂ) → Mat r ℂ_[p]}
  {ω ω₂ : ℕ → Matrix (Fin g) (Fin r) ℂ_[p]} {I I₂ : Set ℕ} {A A' A₂ A₂' : Mat r B}
  (h : ArePeriods P ρ ω I A A')
include h

theorem isRegular : IsRegular A' ∧ IsRegular A := by
  have : IsRegular (A'.det * A.det) := by
    rw [← det_mul, h.legendre, det_smul, det_one, mul_one]
    exact P.isRegular_t.pow _
  exact (isRegular_mul_iff.1 this).imp (isRegular_of_isLeftRegular_det ·.left)
    (isRegular_of_isLeftRegular_det ·.left)

theorem map_legendre (hσ : σ ∈ P.G) :
    A'.map (P.gal σ) * A.map (P.gal σ) = (P.χ σ : ℂ_[p]) • P.t • 1 := by
  rw [← map_product, h.legendre, map_multiple, P.gal_t σ hσ, smul_assoc]
  simp

theorem gal_adjoint (hσ : σ ∈ H) :
    A'.map (P.gal σ) = (P.χ σ : ℂ_[p]) • (const B (ρ σ)⁻¹ * A') := by
  have := congrArg (· * const B (ρ σ)⁻¹) (h.map_legendre (P.mem_of_mem σ hσ))
  simp only [h.gal σ hσ, mul_assoc, ← const_mul, mul_nonsing_inv _ (h.isUnit σ hσ), const_one,
    mul_one] at this
  refine h.isRegular.2.right (this.trans ?_)
  simp [mul_assoc, h.legendre]

theorem conjugate (i : ℕ) : ∃ A A', ArePeriods P (Count.shift τ i ρ) (fun k => ω (i + k))
    {k | i + k ∈ I} A A' := by
  have hτ := P.G.pow_mem P.mem
  have comp (X : Mat r B) {σ σ'} (hσ : σ ∈ P.G) (hσ' : σ' ∈ P.G) :
      (X.map (P.gal σ')).map (P.gal σ) = X.map (P.gal (σ * σ')) :=
    Matrix.ext fun _ _ => (P.gal_mul σ hσ σ' hσ' _).symm
  refine ⟨A.map (P.gal (τ ^ i)), (P.χ (τ ^ i) : ℂ_[p])⁻¹ • A'.map (P.gal (τ ^ i)), ?_,
    fun σ hσ => h.isUnit _ (P.conj_mem σ hσ i), fun σ hσ => ?_, fun k hk => ?_, fun k hk v hv => ?_⟩
  · rw [smul_mul_assoc, h.map_legendre (hτ i), inv_smul_smul₀ (Units.ne_zero _)]
  · have hc := P.conj_mem σ hσ i
    rw [comp A (P.mem_of_mem σ hσ) (hτ i), show σ * τ ^ i = τ ^ i * ((τ ^ i)⁻¹ * σ * τ ^ i) by group,
      ← comp A (hτ i) (P.mem_of_mem _ hc), h.gal _ hc, map_product, map_const, Count.shift]
  · rw [comp A (hτ k) (hτ i), ← pow_add, add_comm k, h.hodge _ hk]
  · rw [map_const_smul, map_const_smul, comp A' (hτ k) (hτ i), ← pow_add, add_comm k, smul_mulVec,
      h.hodge_adjoint _ hk v hv, smul_zero]

variable (h₂ : ArePeriods P ρ₂ ω₂ I₂ A₂ A₂') {f : Mat r ℂ_[p] ≃ₗ[ℂ_[p]] Mat r ℂ_[p]}
  (hf : ∀ σ ∈ H, ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ₂ σ * f X * (ρ₂ σ)⁻¹)
include h₂ hf

theorem exists_const (X : Mat r ℂ_[p]) : ∃ Y : Mat r ℂ_[p],
    P.t ^ 2 • const B Y = A₂ * extend B f.toLinearMap (A' * const B X * A) * A₂' := by
  have key (σ) (hσ : σ ∈ H) : (A₂ * extend B f.toLinearMap (A' * const B X * A) * A₂').map (P.gal σ) =
      (P.χ σ : ℂ_[p]) ^ 2 • (A₂ * extend B f.toLinearMap (A' * const B X * A) * A₂') := by
    have conj : ∀ Y, const B (ρ₂ σ) * extend B f.toLinearMap (const B (ρ σ)⁻¹ * Y * const B (ρ σ)) *
        const B (ρ₂ σ)⁻¹ = extend B f.toLinearMap Y := by
      refine const_induction ℂ_[p]
        (fun _ _ hX hY => by simp only [mul_add, add_mul, _root_.map_add, hX, hY]) fun b Y => ?_
      simp only [mul_smul_comm, smul_mul_assoc, _root_.map_smul, ← const_mul, extend_const,
        LinearEquiv.coe_coe, ← hf σ hσ]
      simp [mul_assoc, mul_nonsing_inv _ (h.isUnit σ hσ),
        mul_nonsing_inv_cancel_left _ _ (h.isUnit σ hσ)]
    conv_rhs => rw [← conj]
    simp only [map_product, map_extend, map_const, h.gal σ hσ, h₂.gal σ hσ, h.gal_adjoint hσ,
      h₂.gal_adjoint hσ, mul_smul_comm, smul_mul_assoc, LinearMap.map_smul_of_tower, mul_assoc, sq,
      mul_smul]
  choose Y hY using fun a b => P.eq_smul_sq ((A₂ * extend B f.toLinearMap (A' * const B X * A) * A₂') a b)
    fun σ hσ => congrFun₂ (key σ hσ) a b
  refine ⟨of Y, Matrix.ext fun a b => ?_⟩
  rw [hY, Algebra.smul_def (Y a b), mul_comm]
  rfl

theorem exists_linearEquiv : ∃ u : Mat r ℂ_[p] ≃ₗ[ℂ_[p]] Mat r ℂ_[p], ∀ X,
    P.t ^ 2 • const B (u X) = A₂ * extend B f.toLinearMap (A' * const B X * A) * A₂' := by
  have : Nontrivial B := P.θ.toRingHom.domain_nontrivial
  choose u hu using h.exists_const h₂ hf
  have inj {X Y : Mat r ℂ_[p]} (e : P.t ^ 2 • const B X = P.t ^ 2 • const B Y) : X = Y :=
    const_injective (B := B) (Matrix.ext fun a b => (P.isRegular_t.pow 2).left (congrFun₂ e a b))
  refine ⟨.ofInjectiveEndo ⟨⟨u, fun X Y => inj ?_⟩, fun c X => inj ?_⟩ fun X Y (e : u X = u Y) => ?_, hu⟩
  · simp only [_root_.map_add, smul_add, hu, mul_add, add_mul]
  · simp only [_root_.map_smul, RingHom.id_apply, smul_comm (P.t ^ 2) c, hu, mul_smul_comm,
      smul_mul_assoc, LinearMap.map_smul_of_tower]
  · exact const_injective <| h.isRegular.1.left <| h.isRegular.2.right <| extend_injective f <|
      h₂.isRegular.2.left <| h₂.isRegular.1.right <| (hu X).symm.trans (e ▸ hu Y)

theorem exists_keeps : ∃ u : Mat r ℂ_[p] ≃ₗ[ℂ_[p]] Mat r ℂ_[p], ∀ k ∈ I, k ∈ I₂ → ∀ X,
    (∀ v, ω k *ᵥ v = 0 → (ω k * X) *ᵥ v = 0) → ∀ v, ω₂ k *ᵥ v = 0 → (ω₂ k * u X) *ᵥ v = 0 := by
  obtain ⟨u, hu⟩ := h.exists_linearEquiv h₂ hf
  refine ⟨u, fun k hk hk₂ X hX v hv => funext fun a => ?_⟩
  have left : (const B (ω₂ k) * A₂.map (P.gal (τ ^ k))).map P.θ = 0 := by
    rw [map_product, map_const, const_self, h₂.hodge k hk₂]
  have middle : ((extend B f.toLinearMap (A' * const B X * A)).map (P.gal (τ ^ k))).map P.θ = 0 := by
    simp only [map_extend, map_product, map_const, const_self]
    refine Eq.trans (congrArg _ (ext_iff_mulVec.2 fun w => ?_)) (_root_.map_zero _)
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    refine h.hodge_adjoint k hk _ ((mulVec_mulVec ..).trans (hX _ ?_))
    rw [mulVec_mulVec, h.hodge k hk, zero_mulVec]
  have right (b) : (A₂'.map (P.gal (τ ^ k)) *ᵥ algebraMap ℂ_[p] B ∘ v) b ∈ RingHom.ker P.θ ^ 1 := by
    simpa [mulVec, dotProduct] using congrFun (h₂.hodge_adjoint k hk₂ v hv) b
  have mem := mulVec_mem_pow P.θ left (mulVec_mem_pow P.θ middle right) a
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (const B (ω₂ k)),
    Matrix.mul_assoc (const B (ω₂ k)), ← map_product, ← map_product, ← hu, map_multiple, map_const,
    Matrix.mul_smul, ← const_mul, smul_mulVec, const_mulVec, map_pow, P.gal_t _ (P.G.pow_mem P.mem k),
    Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_pow] at mem
  by_contra ne
  exact P.sq_notMem <| (Ideal.unit_mul_mem_iff_mem _ (((Units.isUnit _).map _).pow 2)).1 <|
    (Ideal.mul_unit_mem_iff_mem _ ((Ne.isUnit ne).map (algebraMap ℂ_[p] B))).1 mem

end ArePeriods

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine.Parts
