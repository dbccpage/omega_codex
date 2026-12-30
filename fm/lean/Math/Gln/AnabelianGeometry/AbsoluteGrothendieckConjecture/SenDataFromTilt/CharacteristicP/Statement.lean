import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev cyclotomicCharPadicInt₂ (σ : baseGaloisGroup p) : ℤ_[p] := ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])

def tateSenConstTwo (m : ℕ) : ℝ := (p : ℝ) ^ ((p : ℝ) ^ (1 - (m : ℝ)) / ((p : ℝ) - 1))

def cyclotomicLevelSubgroup (H : Subgroup (baseGaloisGroup p)) (m : ℕ) : Subgroup (baseGaloisGroup p) where
  carrier := {σ | σ ∈ H ∧ ‖cyclotomicCharPadicInt₂ p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    have e : cyclotomicCharPadicInt₂ p (a * b) - 1 = (cyclotomicCharPadicInt₂ p a - 1) * cyclotomicCharPadicInt₂ p b + (cyclotomicCharPadicInt₂ p b - 1) := by
      simp only [cyclotomicCharPadicInt₂, map_mul, Units.val_mul]; ring
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ hb')
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha'
  one_mem' := ⟨H.one_mem, by simp [cyclotomicCharPadicInt₂]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, ?_⟩
    have e : cyclotomicCharPadicInt₂ p a⁻¹ - 1 = -(cyclotomicCharPadicInt₂ p a - 1) * cyclotomicCharPadicInt₂ p a⁻¹ := by
      have h1 : cyclotomicCharPadicInt₂ p a * cyclotomicCharPadicInt₂ p a⁻¹ = 1 := by
        simp only [cyclotomicCharPadicInt₂, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      linear_combination h1
    rw [e, norm_mul, norm_neg]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha'

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def tiltTeichmullerField : Set Cb := {c | c = 0 ∨ c ∈ primeToPRootsOfUnity p}

def normFieldUniformizer (TD : CyclotomicTiltData p Cb) (m : ℕ) : Cb := TD.eps m - 1

def uniformizerLaurentSet (TD : CyclotomicTiltData p Cb) (m : ℕ) : Set Cb :=
  {y | ∃ (i0 : ℤ) (N : ℕ) (c : ℕ → Cb), (∀ i, c i ∈ tiltTeichmullerField p) ∧
    y = normFieldUniformizer p TD m ^ i0 * ∑ i ∈ Finset.range N, c i * normFieldUniformizer p TD m ^ i}

def normFieldLevel (TD : CyclotomicTiltData p Cb) (m : ℕ) : Set Cb := closure (uniformizerLaurentSet p TD m)

def tiltKerChiFixed : Set Cb := {x | isFixedBySubgroup p (cyclotomicCharKer p) x}

def tiltTeichmullerFieldProps (_TD : CyclotomicTiltData p Cb) : Prop :=
  (0 : Cb) ∈ tiltTeichmullerField p ∧ (1 : Cb) ∈ tiltTeichmullerField p ∧
  (∀ x ∈ (tiltTeichmullerField p : Set Cb), ∀ y ∈ (tiltTeichmullerField p : Set Cb), x + y ∈ tiltTeichmullerField p ∧ x * y ∈ tiltTeichmullerField p ∧
    -x ∈ tiltTeichmullerField p ∧ x⁻¹ ∈ tiltTeichmullerField p) ∧
  (∀ x ∈ (tiltTeichmullerField p : Set Cb), x ≠ (0 : Cb) → ‖x‖ = 1) ∧
  ∀ (σ : baseGaloisGroup p), ∀ x ∈ (tiltTeichmullerField p : Set Cb), σ • x = (x : Cb)

def normFieldLevelProps (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (0 : Cb) ∈ normFieldLevel p TD m ∧ (1 : Cb) ∈ normFieldLevel p TD m ∧
    (∀ x ∈ normFieldLevel p TD m, ∀ y ∈ normFieldLevel p TD m,
      x + y ∈ normFieldLevel p TD m ∧ x * y ∈ normFieldLevel p TD m ∧ -x ∈ normFieldLevel p TD m ∧
        x⁻¹ ∈ normFieldLevel p TD m) ∧
    normFieldLevel p TD m ⊆ tiltKerChiFixed p ∧ normFieldLevel p TD m ⊆ normFieldLevel p TD (m + 1) ∧
    (∀ n ≤ m, TD.eps n ∈ normFieldLevel p TD m) ∧ tiltTeichmullerField p ⊆ normFieldLevel p TD m ∧
    ∀ x ∈ normFieldLevel p TD m, x ≠ 0 → ∃ i : ℤ, ‖x‖ = ‖normFieldUniformizer p TD m‖ ^ i

def laurentUnionDense (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ m : ℕ, ∀ x ∈ (tiltKerChiFixed p : Set Cb), ∀ ε : ℝ, 0 < ε →
    ∃ m' : ℕ, m ≤ m' ∧ ∃ y ∈ uniformizerLaurentSet p TD m', ‖x - y‖ < ε

def gammaActionOnNormField (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (m u : ℕ) (γ : baseGaloisGroup p), 1 ≤ m → cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]) →
    (∀ n, γ • TD.eps n = TD.eps n ^ (1 + p ^ m * u)) ∧
    (∀ x ∈ normFieldLevel p TD m, γ • x ∈ normFieldLevel p TD m) ∧
    ∀ x ∈ normFieldLevel p TD m, ‖γ • x - x‖ ≤ (p : ℝ)⁻¹ * ‖x‖

def charPIterateSubOne : Prop :=
  ∀ (M : Type) [NormedAddCommGroup M] (A : AddSubgroup M) (T : M →+ M) (ρ : ℝ),
    (∀ x : M, p • x = 0) → (∀ x ∈ A, T x ∈ A) → 0 ≤ ρ → (∀ x ∈ A, ‖T x - x‖ ≤ ρ * ‖x‖) →
    ∀ k : ℕ, ∀ x ∈ A, ‖(⇑T)^[p ^ k] x - x‖ ≤ ρ ^ (p ^ k) * ‖x‖

def normFieldDecomposition (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ x ∈ (tiltKerChiFixed p : Set Cb), ∃ a : AbsoluteGrothendieck.tateIndex p → Cb, (∀ t, a t ∈ normFieldLevel p TD m) ∧
      HasSum (fun t => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) x ∧
      ∀ t, ‖a t‖ ≤ tateSenConstTwo p m * ‖x‖) ∧
    ∀ a : AbsoluteGrothendieck.tateIndex p → Cb, (∀ t, a t ∈ normFieldLevel p TD m) →
      HasSum (fun t => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * a t) 0 → ∀ t, a t = 0

def TiltTateSenConditions (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (m u : ℕ) (γ : baseGaloisGroup p), 2 ≤ m → ¬ p ∣ u →
    cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]) →
    ∃ R : Cb →+ Cb, (∀ x ∈ (tiltKerChiFixed p : Set Cb), R x ∈ normFieldLevel p TD m) ∧
      (∀ x ∈ (tiltKerChiFixed p : Set Cb), ‖R x‖ ≤ tateSenConstTwo p m * ‖x‖) ∧
      ∀ x ∈ (tiltKerChiFixed p : Set Cb), ∃ V ∈ (tiltKerChiFixed p : Set Cb), x - R x = V - γ • V ∧
        ‖V‖ ≤ tateSenConstTwo p m * (tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) * ‖x‖

def existsGammaOfLevel : Prop :=
  ∀ H : Subgroup (baseGaloisGroup p), IsOpen (H : Set (baseGaloisGroup p)) → ∀ m0 : ℕ,
    ∃ (m u : ℕ) (γ : baseGaloisGroup p), γ ∈ H ∧ m0 ≤ m ∧ ¬ p ∣ u ∧
      cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p])

def existsOpenNormalCocycleClose : Prop :=
  ∀ {K : Type} [NormedField K] [MulSemiringAction (baseGaloisGroup p) K] (I : Type)
    (H : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → K),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H U → ∀ δ : ℝ, 0 < δ →
    ∃ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) ∧ H1 ≤ H ∧ H1.Normal ∧
      ∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ δ

def tiltAlmostEtaleDescent (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H1 : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → Cb) (β : ℝ),
    IsOpen (H1 : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H1 U → 0 ≤ β → (p : ℝ) * β < 1 →
    (∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ β) →
    ∃ B B' : I → I → Cb, isNullColMatrix B ∧ isNullColMatrix B' ∧ tsumMatrixMul B B' = infiniteIdentityMatrix ∧
      tsumMatrixMul B' B = infiniteIdentityMatrix ∧ matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) * β ∧
      ∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B i j) = B

def tiltAlmostOrthonormalBasis (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ H : Subgroup (baseGaloisGroup p), IsOpen (H : Set (baseGaloisGroup p)) →
    (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H) → ∀ ep : ℝ, 0 < ep →
    ∃ (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e : Fin (d + 1) → Cb),
      (∀ q ∈ Q, q ∈ cyclotomicCharKer p) ∧ (∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧
      Q.card = d + 1 ∧ e 0 = 1 ∧ (∀ i, ‖e i‖ ≤ 1 ∧ isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (e i)) ∧
      (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e i * e j)).det‖ ∧
      ∀ x : Cb, isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) x →
        ∃ a : Fin (d + 1) → Cb, (∀ i, a i ∈ tiltKerChiFixed p) ∧ x = ∑ i, a i * e i ∧
          ∀ i, ‖a i‖ ≤ (p : ℝ) ^ ep * ‖x‖

def tiltDecompletionProductBasis (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H1 : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → Cb)
    (B B' : I → I → Cb) (d : ℕ) (e : Fin (d + 1) → Cb) (ep : ℝ) (m u : ℕ) (γ : baseGaloisGroup p),
    IsOpen (H1 : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H1 U →
    (∀ σ ∈ H1, matrixSupNorm (U σ - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(4 : ℤ))) →
    isNullColMatrix B → isNullColMatrix B' → tsumMatrixMul B B' = infiniteIdentityMatrix → tsumMatrixMul B' B = infiniteIdentityMatrix →
    matrixSupNorm (B - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-(3 : ℤ)) →
    (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B i j) = B) →
    e 0 = 1 → (∀ i, ‖e i‖ ≤ 1 ∧ isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e i)) → 0 ≤ ep → ep < 1 / 8 →
    (∀ x : Cb, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x →
      ∃ a : Fin (d + 1) → Cb, (∀ i, a i ∈ tiltKerChiFixed p) ∧ x = ∑ i, a i * e i ∧
        ∀ i, ‖a i‖ ≤ (p : ℝ) ^ ep * ‖x‖) →
    γ ∈ H1 → 2 ≤ m → ¬ p ∣ u → cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p]) →
    (∀ i, ‖γ • e i - e i‖ ≤ (p : ℝ) ^ (-(3 : ℤ))) →
    ∃ (B2 B2' : I → I → Cb) (e' : Fin (d + 1) → Cb),
      isNullColMatrix B2 ∧ isNullColMatrix B2' ∧ tsumMatrixMul B2 B2' = infiniteIdentityMatrix ∧ tsumMatrixMul B2' B2 = infiniteIdentityMatrix ∧
      matrixSupNorm (B2 - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (B2' - infiniteIdentityMatrix) < 1 ∧
      (∀ τ ∈ H1 ⊓ cyclotomicCharKer p, tsumMatrixMul (U τ) (fun i j => τ • B2 i j) = B2) ∧
      (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B2' (tsumMatrixMul (U (γ ^ (p ^ k)))
        (fun i j => γ ^ (p ^ k) • B2 i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) ∧
      (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) (e' i)) ∧
      (∀ Q : Finset (baseGaloisGroup p), (∀ q ∈ Q, q ∈ cyclotomicCharKer p) →
        ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ =
          ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e i * e j)).det‖) ∧
      ∀ (k : ℕ) (i : Fin (d + 1)), ‖γ ^ (p ^ k) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
