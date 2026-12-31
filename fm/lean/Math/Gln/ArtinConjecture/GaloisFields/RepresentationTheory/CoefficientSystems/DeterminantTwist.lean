import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.EigenclassDecomposition
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix MeasureTheory NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z4setup
open ArtinGalois.Z ArtinSoluble

lemma indepC {ι σ : Type} [Fintype ι] (P : ι → MvPolynomial σ ℤ) (hP : LinearIndependent ℤ P)
    (c : ι → ℂ) (h : ∑ i, MvPolynomial.C (c i) * MvPolynomial.map (Int.castRingHom ℂ) (P i) = 0) : c = 0 := by
  funext i
  by_contra hi
  obtain ⟨f, hf⟩ : ∃ f : ℂ →ₗ[ℚ] ℚ, f (c i) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hi ((Module.forall_dual_apply_eq_zero_iff ℚ (c i)).mp hc)
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ (fun j => f (c j))
  choose z hz using fun j => hint j (Finset.mem_univ j)
  have hz0 : ∑ j, z j • P j = 0 := by
    ext m
    have h1 := congrArg (MvPolynomial.coeff m) h
    simp [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_map] at h1
    have h2 := congrArg f h1
    have h3 : ∀ j, f (c j * ((MvPolynomial.coeff m (P j) : ℤ) : ℂ)) = ((MvPolynomial.coeff m (P j) : ℤ) : ℚ) * f (c j) := fun j => by
      rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    simp [map_sum, h3] at h2
    have : ((∑ j, z j * MvPolynomial.coeff m (P j) : ℤ) : ℚ) = 0 := by
      push_cast
      have e : ∀ j, (z j : ℚ) = (b : ℚ) * f (c j) := fun j => by simpa [zsmul_eq_mul] using hz j
      simp only [e, mul_assoc, ← Finset.mul_sum]
      rw [← mul_zero (b : ℚ)]
      congr 1
      rw [← h2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero, ← Int.cast_eq_zero.mp this]
    exact Finset.sum_congr rfl fun j _ => CompatibilityTheory.MvPolynomial.coeff_smul m (z j) (P j)
  have := Fintype.linearIndependent_iff.mp hP z hz0 i
  have e := hz i
  rw [this] at e
  simp [zsmul_eq_mul] at e
  rcases e with e | e
  · exact (nonZeroDivisors.ne_zero hb) e
  · exact hf e

lemma zeroGL {N : ℕ} (p : MvPolynomial (Fin N × Fin N) ℂ)
    (h : ∀ g : GL (Fin N) ℂ, MvPolynomial.eval (fun x => g.val x.1 x.2) p = 0) : p = 0 := by
  have key : p * (mvPolynomialX (Fin N) (Fin N) ℂ).det = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, map_mul, RingHom.map_det]
    by_cases hd : (Matrix.of fun i j => x (i, j)).det = 0
    · rw [show (MvPolynomial.eval x).mapMatrix (mvPolynomialX (Fin N) (Fin N) ℂ) = Matrix.of fun i j => x (i, j) from by
        ext i j; simp [mvPolynomialX], hd, mul_zero]
    · have := h (GeneralLinearGroup.mkOfDetNeZero _ hd)
      simp only [GeneralLinearGroup.mkOfDetNeZero] at this
      rw [show MvPolynomial.eval x p = 0 from by simpa using this, zero_mul]
  exact (mul_eq_zero.mp key).resolve_right (det_mvPolynomialX_ne_zero (Fin N) ℂ)

variable {N : ℕ} (𝒱 : ArtinSoluble.L.Loc.Weight N)

def tw (n : ℤ) : GL (Fin N) ℂ →* Matrix 𝒱.d 𝒱.d ℂ where
  toFun g := ((g.det ^ n : ℂˣ) : ℂ) • 𝒱.ρ (g : Matrix (Fin N) (Fin N) ℂ)
  map_one' := by simp
  map_mul' g h := by rw [smul_mul_smul_comm, map_mul, mul_zpow, Units.val_mul, Units.val_mul, map_mul]

abbrev nd : ℕ := Fintype.card 𝒱.d
def num : Fin (nd 𝒱) ≃ 𝒱.d := (Fintype.equivFin 𝒱.d).symm

def twF (n : ℤ) : GL (Fin N) ℂ →* Matrix (Fin (nd 𝒱)) (Fin (nd 𝒱)) ℂ where
  toFun g := (tw 𝒱 n g).submatrix (num 𝒱) (num 𝒱)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, submatrix_mul_equiv]

lemma detTwist_apply (n : ℤ) (g : GL (Fin N) ℂ) (i j : Fin (nd 𝒱)) :
    twF 𝒱 n g i j = g.val.det ^ n * 𝒱.ρ g.val (num 𝒱 i) (num 𝒱 j) := by
  simp [twF, tw, Units.val_zpow_eq_zpow_val]

lemma rho_eval (g : Matrix (Fin N) (Fin N) ℂ) (u v : 𝒱.d) :
    𝒱.ρ g u v = MvPolynomial.eval (fun x => g x.1 x.2) (MvPolynomial.map (Int.castRingHom ℂ) (𝒱.poly u v)) := by
  rw [MvPolynomial.eval_map]; rfl

lemma detTwist_irreducible (n : ℤ) (W : Submodule ℂ (Fin (nd 𝒱) → ℂ))
    (hW : ∀ g, ∀ v ∈ W, twF 𝒱 n g *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hb, ht⟩ := hcon
  obtain ⟨w, hw, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨f, hf0, hfW⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ht)
  let a : Fin (nd 𝒱) → ℂ := fun i => f (Pi.single i 1)
  have hfv : ∀ v, f v = ∑ i, v i * a i := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, a]
  let c : Fin (nd 𝒱) × Fin (nd 𝒱) → ℂ := fun x => a x.1 * w x.2
  let P : Fin (nd 𝒱) × Fin (nd 𝒱) → MvPolynomial (Fin N × Fin N) ℤ := fun x => 𝒱.poly (num 𝒱 x.1) (num 𝒱 x.2)
  have hind : LinearIndependent ℤ P := 𝒱.indep.comp ((num 𝒱).prodCongr (num 𝒱)) (Equiv.injective _)
  have hc : c = 0 := indepC P hind c (zeroGL _ fun g => by
    have h1 : f (twF 𝒱 n g *ᵥ w) = 0 := LinearMap.mem_ker.mp (hfW (hW g w hw))
    rw [hfv] at h1
    have hd : g.val.det ^ n ≠ 0 := zpow_ne_zero _ ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    apply (mul_eq_zero.mp ?_).resolve_left hd
    rw [← h1]
    simp only [map_sum, Finset.mul_sum, Fintype.sum_prod_type, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [detTwist_apply, rho_eval, map_mul, MvPolynomial.eval_C]
    ring)
  have ha : a = 0 := funext fun i => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    exact (mul_eq_zero.mp (congrFun hc (i, j))).resolve_right hj
  exact hf0 (LinearMap.ext fun v => by simp [hfv, ha])

lemma isHW_determinant_twist (n : ℤ) : IsHighestWeightRep₂ (fun i => (𝒱.hw i : ℤ) + n) (twF 𝒱 n) := by
  refine ⟨⟨(-n).toNat, fun i j => (mvPolynomialX (Fin N) (Fin N) ℂ).det ^ n.toNat *
      MvPolynomial.map (Int.castRingHom ℂ) (𝒱.poly (num 𝒱 i) (num 𝒱 j)), fun g i j => ?_⟩, detTwist_irreducible 𝒱 n, ?_⟩
  · have hd : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    rw [detTwist_apply, rho_eval, map_mul, map_pow, RingHom.map_det,
      show (MvPolynomial.eval fun x => g.val x.1 x.2).mapMatrix (mvPolynomialX (Fin N) (Fin N) ℂ) = g.val from by
        ext i j; simp [mvPolynomialX], mul_right_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hd]
    congr 2
    omega
  · refine ⟨fun i => (𝒱.vec (num 𝒱 i) : ℂ), ?_, fun b hb => ?_⟩
    · obtain ⟨u, hu⟩ := Function.ne_iff.mp 𝒱.vec_ne
      exact Function.ne_iff.mpr ⟨(num 𝒱).symm u, by simpa using hu⟩
    · have hd : b.val.det = ∏ i, b.val i i := det_of_isUpperTriangular hb
      have hne : ∀ i, b.val i i ≠ 0 := fun i h => ((isUnit_iff_isUnit_det _).mp b.isUnit).ne_zero
        (hd.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
      funext i
      have h1 := congrFun (𝒱.poly_vec ℂ b.val hb) (num 𝒱 i)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← Equiv.sum_comp (num 𝒱)] at h1
      simp only [detTwist_apply, mul_assoc, ← Finset.mul_sum]
      erw [h1]
      simp only [zpow_add₀ (hne _), zpow_natCast, Finset.prod_mul_distrib, Finset.prod_zpow, hd]
      ring

def dual {G : Type} [Group G] {d : ℕ} (f : G →* Matrix (Fin d) (Fin d) ℂ) : G →* Matrix (Fin d) (Fin d) ℂ where
  toFun g := (f g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by rw [_root_.mul_inv_rev, map_mul, transpose_mul]

end ArtinGaloisProofs.z4setup
