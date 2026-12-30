import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.UnitDecomposition
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormSum
variable {x : LocalCorrespondence.LF} {m : ℕ}

def ExtendByZeroExponent (a : Fin m → ℤ) : Fin (m + 1) → ℤ := fun i => if h : i.val < m then a ⟨i.val, h⟩ else 0
@[simp] theorem Aext_castSucc (a : Fin m → ℤ) (i : Fin m) : ExtendByZeroExponent a i.castSucc = a i := by simp [ExtendByZeroExponent]
@[simp] theorem Aext_last_eq_zero (a : Fin m → ℤ) : ExtendByZeroExponent a (Fin.last m) = 0 := by simp [ExtendByZeroExponent]
@[simp] theorem extendZero_castSucc (b : Fin m → ℕ) (i : Fin m) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b i.castSucc = b i := by
  simp [ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero]
@[simp] theorem extendZero_last (b : Fin m → ℕ) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b (Fin.last m) = 0 := by
  simp [ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero]

theorem extendZero_antitone {b : Fin m → ℕ} (hb : Antitone b) : Antitone (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b) := by
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => exact le_rfl
    | cast i => simp
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd hij (Fin.castSucc_lt_last j).not_ge
    | cast i => simpa using hb (Fin.castSucc_le_castSucc_iff.1 hij)

theorem d1_diag (ϖ : x.Kˣ) (a : Fin m → ℤ) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 (diagonal fun i => ((ϖ ^ a i : x.Kˣ) : x.K)) = (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ (ExtendByZeroExponent a)).val := by
  show _ = diagonal fun i => ((ϖ ^ ExtendByZeroExponent a i : x.Kˣ) : x.K)
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [diagonal_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']

theorem shift {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {N : ℕ} (t : x.G N) (ht : t.val.IsDiag) :
    ∃ e : Fin N → ℤ, ∀ W : x.G N → ℂ, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant W → ∀ l : Fin N → ℤ,
      W (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ l) = W (t * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ (l - e)) := by
  have hd : ∀ i, t.val i i ≠ 0 := by
    intro i
    have h0 : t.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero
    rw [← ht.diagonal_diag, det_diagonal] at h0
    exact Finset.prod_ne_zero_iff.1 h0 i (Finset.mem_univ _)
  choose e u hu1 hu2 hu3 using fun i => decomp hu (Units.mk0 (t.val i i) (hd i))
  refine ⟨e, fun W hW l => ?_⟩
  let U : x.G N := ⟨diagonal fun i => (u i : x.K), diagonal fun i => (((u i)⁻¹ : x.Kˣ) : x.K),
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact (u i).mul_inv,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact (u i).inv_mul⟩
  have hU : t * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ (l - e) = ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ l * U := by
    apply Units.ext
    have e1 : (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ l).val = diagonal fun i => ((ϖ ^ l i : x.Kˣ) : x.K) := rfl
    have e2 : (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.uniformizerPowerDiagonal x ϖ (l - e)).val = diagonal fun i => ((ϖ ^ (l - e) i : x.Kˣ) : x.K) := rfl
    have e3 : U.val = diagonal fun i => (u i : x.K) := rfl
    rw [Units.val_mul, Units.val_mul, e1, e2, e3, ← ht.diagonal_diag, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1; funext i
    have h := congrArg Units.val (hu1 i)
    simp only [Units.val_mk0] at h
    simp only [Matrix.diag, h, Pi.sub_apply]
    rw [← Units.val_mul, ← Units.val_mul]; congr 1
    rw [mul_comm (ϖ ^ e i) (u i), mul_assoc, ← _root_.zpow_add, show e i + (l i - e i) = l i by ring, mul_comm]
  rw [hU, hW]
  · intro i j
    have e3 : U.val = diagonal fun i => (u i : x.K) := rfl
    rw [e3, diagonal_apply]; split_ifs with h
    · subst h; exact hu2 i
    · simp
  · intro i j
    have e4 : (U⁻¹).val = diagonal fun i => (((u i)⁻¹ : x.Kˣ) : x.K) := rfl
    rw [e4, diagonal_apply]; split_ifs with h
    · subst h; exact hu3 i
    · simp

theorem schurIntWeight_add (l : Fin (m + 1) → ℤ) (d : ℤ) (y : Fin (m + 1) → ℂ) (hy : ∏ i, y i ≠ 0) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (fun j => l j + d) y = (∏ i, y i) ^ d * ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight l y := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight
  rw [zpow_add₀ hy, mul_comm ((∏ i, y i) ^ l (Fin.last m)) ((∏ i, y i) ^ d), mul_assoc]
  congr 3
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  ring

def torusIndexOfPartition {m : ℕ} (e : Fin (m + 1) → ℤ) (b : {b : Fin m → ℕ // Antitone b}) : Fin m → ℤ :=
  fun i => (b.1 i : ℤ) + e i.castSucc - e (Fin.last m)

theorem torusIndexOfPartition_injective (e : Fin (m + 1) → ℤ) : Function.Injective (torusIndexOfPartition e) := by
  intro b b' h
  apply Subtype.ext; funext i
  have := congrFun h i
  simp only [torusIndexOfPartition] at this
  exact_mod_cast (by linarith : (b.1 i : ℤ) = b'.1 i)

theorem lam_g (e : Fin (m + 1) → ℤ) (b : {b : Fin m → ℕ // Antitone b}) :
    ExtendByZeroExponent (torusIndexOfPartition e b) - e = fun j => ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1 j + -e (Fin.last m) := by
  funext j
  induction j using Fin.lastCases <;> simp [torusIndexOfPartition] <;> ring

theorem in_range (e : Fin (m + 1) → ℤ) (a : Fin m → ℤ) (h : Antitone (ExtendByZeroExponent a - e)) :
    a ∈ Set.range (torusIndexOfPartition e) := by
  have hnn : ∀ i : Fin m, 0 ≤ a i - e i.castSucc + e (Fin.last m) := fun i => by
    have := h (Fin.le_last i.castSucc)
    simp only [Pi.sub_apply, Aext_castSucc, Aext_last_eq_zero] at this
    linarith
  refine ⟨⟨fun i => (a i - e i.castSucc + e (Fin.last m)).toNat, fun i j hij => ?_⟩, ?_⟩
  · have := h (Fin.castSucc_le_castSucc_iff.2 hij)
    simp only [Pi.sub_apply, Aext_castSucc] at this
    exact Int.toNat_le_toNat (by linarith)
  · funext i
    simp only [torusIndexOfPartition]
    rw [Int.toNat_of_nonneg (hnn i)]
    ring

theorem prod_zpow_eq {R ι : Type} [Field R] (q : R) (hq : q ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]

def kap {m : ℕ} (e : Fin (m + 1) → ℤ) : ℤ := ∑ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * e i.castSucc

theorem expo (e : Fin (m + 1) → ℤ) (b : Fin m → ℕ) :
    (∑ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * ((b i : ℤ) + e i.castSucc - e (Fin.last m))) +
      -(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b i + -e (Fin.last m))) =
      kap e + -(∑ i, (b i : ℤ)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [extendZero_castSucc, extendZero_last, Fin.val_castSucc, Fin.val_last, kap]
  have h1 : ∀ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * ((b i : ℤ) + e i.castSucc - e (Fin.last m)) =
      ((m : ℤ) - 2 * (i.val : ℤ)) * ((b i : ℤ) + -e (Fin.last m)) +
        ((((m : ℤ) - 1 - 2 * i.val) * e i.castSucc - b i) + e (Fin.last m)) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end ArtinGaloisProofs.KirillovFormSum
