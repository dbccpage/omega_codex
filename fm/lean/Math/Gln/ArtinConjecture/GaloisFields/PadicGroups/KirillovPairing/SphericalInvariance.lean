import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CasselmanShalikaKirillovPairing
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF}

theorem d1_det {K : Type} [Field K] {m : ℕ} (h : Matrix (Fin m) (Fin m) K) : (QL.d1 h).det = h.det := by
  rw [Matrix.det_succ_row (QL.d1 h) (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have : (QL.d1 h).submatrix (Fin.last m).succAbove (Fin.last m).succAbove = h := by
      ext i j
      simp [QL.d1, Fin.succAbove_last]
    rw [this]
    simp [QL.d1]
  · intro j _ hj
    simp [QL.d1, Ne.symm hj]
  · simp

theorem d1_mul {K : Type} [Field K] {m : ℕ} (A B : Matrix (Fin m) (Fin m) K) :
    QL.d1 (A * B) = QL.d1 A * QL.d1 B := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [QL.d1, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.ext_iff] <;>
    exact Finset.sum_eq_zero fun x _ => if_neg (by have := x.isLt; omega)

theorem d1_diag {K : Type} [Field K] {m : ℕ} (d : Fin m → K) :
    QL.d1 (diagonal d) = diagonal (Fin.snoc d 1) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [QL.d1, diagonal, Fin.ext_iff] <;>
    intro h <;> exact absurd h (by have := i.isLt; omega)


theorem mul_scalarMatrix_comm₂ {m : ℕ} (ϖ : x.Kˣ) (g : x.G (m + 1)) : g * RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ = RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ * g := by
  apply Units.ext
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, Fin.is_le]

theorem orbit_diagonalElement_eq_singleton {m : ℕ} (ϖ : x.Kˣ) :
    MulAction.orbit (RamanujanSelberg.KO x.v (m + 1)) ((RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ : x.G (m + 1)) : x.G (m + 1) ⧸ RamanujanSelberg.KO x.v (m + 1)) =
      {((RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ : x.G (m + 1)) : x.G (m + 1) ⧸ RamanujanSelberg.KO x.v (m + 1))} := by
  ext y
  simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    change (((k : x.G (m + 1)) * RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ : x.G (m + 1)) : x.G (m + 1) ⧸ RamanujanSelberg.KO x.v (m + 1)) = _
    rw [QuotientGroup.eq, _root_.mul_inv_rev]
    have h := mul_scalarMatrix_comm₂ ϖ (k : x.G (m + 1))⁻¹
    have : (RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ)⁻¹ * (k : x.G (m + 1))⁻¹ * RamanujanSelberg.blockScalarDiagonal (m + 1) ϖ = (k : x.G (m + 1))⁻¹ := by
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [this]
    exact inv_mem k.2
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

theorem prod_norm_one {m : ℕ} (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {v₀ : σ.V} {α : Multiset ℂ}
    (hu : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.Unit σ) (hv : v₀ ≠ 0) (hs : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v₀ α) : ‖α.prod‖ = 1 := by
  obtain ⟨hc, hK, hH⟩ := hs
  have h := hH D.ϖ D.unif (m + 1) le_rfl
  rw [orbit_diagonalElement_eq_singleton, finsum_mem_singleton] at h
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO x.v (m + 1)) (RamanujanSelberg.blockScalarDiagonal (m + 1) D.ϖ)
  rw [hk, map_mul, Module.End.mul_apply, hK k k.2, Nat.sub_self, Nat.mul_zero, pow_zero,
    Multiset.esymm] at h
  have hp : Multiset.powersetCard (m + 1) α = {α} := by rw [← hc]; exact Multiset.powersetCard_self α
  rw [hp, Multiset.map_singleton, Multiset.sum_singleton] at h
  simp only [Complex.ofReal_one, one_mul] at h
  obtain ⟨B, hB1, hB2, hB3⟩ := hu
  have e := hB3 (RamanujanSelberg.blockScalarDiagonal (m + 1) D.ϖ) v₀ v₀
  simp only [h, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul] at e
  have hne : B v₀ v₀ ≠ 0 := fun h0 => by have := hB2 v₀ hv; rw [h0] at this; simp at this
  have h1 : (starRingEnd ℂ) α.prod * α.prod = 1 := by
    have : ((starRingEnd ℂ) α.prod * α.prod - 1) * B v₀ v₀ = 0 := by linear_combination e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_conj, norm_one] at h2
  have h3 := norm_nonneg α.prod
  nlinarith

theorem mem_O (a : x.K) : a ∈ x.v.adicCompletionIntegers x.F ↔ ‖a‖ ≤ 1 := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]

theorem mem_glIntegers_of_norm_le_one {n : ℕ} (g : x.G n) (h : ∀ a b, ‖g.val a b‖ ≤ 1) (h' : ∀ a b, ‖(g⁻¹).val a b‖ ≤ 1) :
    g ∈ RamanujanSelberg.KO x.v n := by
  refine ⟨⟨Matrix.of fun a b => ⟨_, (mem_O _).2 (h a b)⟩, Matrix.of fun a b => ⟨_, (mem_O _).2 (h' a b)⟩, ?_, ?_⟩,
    Units.ext (Matrix.ext fun a b => rfl)⟩
  all_goals
    refine Matrix.map_injective (f := ⇑(x.v.adicCompletionIntegers x.F).subtype) Subtype.val_injective
      ((Matrix.map_mul ..).trans (Eq.trans ?_ (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  · exact g.mul_inv
  · exact g.inv_mul

def D1 {m : ℕ} (h : x.G m) : x.G (m + 1) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (QL.d1 h.val)
    (by rw [d1_det]; exact (h.val.isUnit_iff_isUnit_det.1 h.isUnit).ne_zero)

theorem D1_val {m : ℕ} (h : x.G m) : (D1 h).val = QL.d1 h.val := rfl

theorem D1_mul {m : ℕ} (a b : x.G m) : D1 (a * b) = D1 a * D1 b := by
  apply Units.ext
  rw [Units.val_mul, D1_val, D1_val, D1_val, Units.val_mul, d1_mul]

theorem ev_val {n : ℕ} (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  unfold LocalCorrespondence.ev
  rw [dif_pos ((g.val.isUnit_iff_isUnit_det.1 g.isUnit).ne_zero)]
  congr 1
  exact Units.ext rfl

theorem D1_inv {m : ℕ} (a : x.G m) : (D1 a)⁻¹ = D1 a⁻¹ := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← D1_mul, inv_mul_cancel]
  apply Units.ext
  rw [D1_val, Units.val_one, Units.val_one]
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [QL.d1, Matrix.one_apply, Fin.ext_iff]
  rw [if_neg (by have := i.isLt; omega)]
  simp

theorem d1_entry_le {m : ℕ} (A : Matrix (Fin m) (Fin m) x.K) (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : Fin (m + 1)) :
    ‖QL.d1 A i j‖ ≤ 1 := by
  unfold QL.d1
  simp only [Matrix.of_apply]
  split_ifs <;> simp [hA]

theorem blockEmbed_mem_glIntegers {m : ℕ} (u : x.G m) (h : ∀ i j, ‖u.val i j‖ ≤ 1) (h' : ∀ i j, ‖(u⁻¹ : x.G m).val i j‖ ≤ 1) :
    D1 u ∈ RamanujanSelberg.KO x.v (m + 1) := by
  refine mem_glIntegers_of_norm_le_one _ (fun a b => ?_) (fun a b => ?_)
  · rw [D1_val]; exact d1_entry_le _ h a b
  · rw [D1_inv, D1_val]; exact d1_entry_le _ h' a b

theorem glIntegers_invariant_whittaker_mul_conj {m : ℕ} (W : x.G (m + 1) → ℂ) (hW : ∀ g, ∀ k ∈ RamanujanSelberg.KO x.v (m + 1), W (g * k) = W g) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant (fun h : x.G m => LocalCorrespondence.ev W (QL.d1 h.val) * conj (LocalCorrespondence.ev W (QL.d1 h.val))) := by
  intro a u h h'
  simp only [← D1_val, ev_val, D1_mul, hW _ _ (blockEmbed_mem_glIntegers u h h')]

end ArtinGaloisProofs.CasselmanShalikaKirillovPairing
