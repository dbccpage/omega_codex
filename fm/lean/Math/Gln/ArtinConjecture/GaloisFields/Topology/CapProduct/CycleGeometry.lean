import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.CapProductCycle
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hermitianOfCoords_add (x y : Fin N → Fin N → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b
  simp only [Matrix.add_apply, StabilizerFiniteness.hermitianMatrix_apply, Pi.add_apply]
  push_cast
  ring

theorem hermitianOfCoords_smul (r : ℝ) (x : Fin N → Fin N → ℝ) : hm (r • x) = (r : ℂ) • hm x := by
  ext a b
  simp only [Matrix.smul_apply, StabilizerFiniteness.hermitianMatrix_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

def hermitianActionLinear (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ a b
    simp only [Setup.act, Pi.add_apply, hermitianOfCoords_add, mul_add, add_mul, un, Matrix.add_apply, Complex.add_re, Complex.add_im]
    ring
  map_smul' r x := by
    funext σ a b
    simp only [Setup.act, Pi.smul_apply, hermitianOfCoords_smul, Matrix.mul_smul, Matrix.smul_mul, un, Matrix.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, RingHom.id_apply]
    ring

theorem hermitianActionLinear_apply (g : GL (Fin N) K) (x : X.H) : hermitianActionLinear X g x = X.act g x := rfl

theorem cone_convex : Convex ℝ X.cone := by
  intro x hx y hy a b ha hb hab σ
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianOfCoords_add, hermitianOfCoords_smul, hermitianOfCoords_smul]
  rcases ha.eq_or_lt with h | h
  · obtain rfl : b = 1 := by linarith
    subst h
    simpa using hy σ
  · exact ((hx σ).smul (by exact_mod_cast h : (0 : ℂ) < (a : ℂ))).add_posSemidef
      ((hy σ).posSemidef.smul (by exact_mod_cast hb : (0 : ℂ) ≤ (b : ℂ)))

theorem pt_act {n : ℕ} (g : GL (Fin N) K) (y : Fin (n + 1) → X.H) (t : Fin n → ℝ) :
    X.pt (fun i => X.act g (y i)) t = X.act g (X.pt y t) := by
  simp only [Setup.pt, ← hermitianActionLinear_apply, map_add, map_sum, map_smul, map_sub]

theorem pt_mem {n : ℕ} (y : Fin (n + 1) → X.H) {t : Fin n → ℝ} (ht : t ∈ Setup.simp n) {S : Set X.H}
    (hS : Convex ℝ S) (hy : ∀ i, y i ∈ S) : X.pt y t ∈ S := by
  have e : X.pt y t = ∑ i, (Fin.cases (1 - ∑ j, t j) t i : ℝ) • y i := by
    rw [Fin.sum_univ_succ]
    simp only [Setup.pt, Fin.cases_zero, Fin.cases_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
      Finset.sum_smul]
    abel
  rw [e]
  refine hS.sum_mem (fun i _ => ?_) ?_ fun i _ => hy i
  · induction i using Fin.cases with
    | zero => simpa using ht.2
    | succ j => simpa using ht.1 j
  · rw [Fin.sum_univ_succ]
    simp

theorem simp_closed (n : ℕ) : IsClosed (Setup.simp n) := by
  have e : Setup.simp n = (⋂ i, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
    ext t; simp [Setup.simp]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem xi_key (k : GL (Fin N) K) (σ : K →+* ℂ) (a b : Fin (X.d σ)) :
    (if hd : (k.val.map σ).det ≠ 0 then X.ξ σ (GeneralLinearGroup.mkOfDetNeZero _ hd) a b else 0) =
      X.ξ σ (GeneralLinearGroup.map σ k) a b := by
  have hd : (k.val.map σ).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (k.isUnit.map (σ.mapMatrix (m := Fin N)))).ne_zero
  rw [dif_pos hd]
  rw [show GeneralLinearGroup.mkOfDetNeZero _ hd = GeneralLinearGroup.map σ k from Units.ext rfl]

theorem tensorRep_mul (g h : GL (Fin N) K) :
    X.tensorRepMatrix (fun σ => (g * h).val.map σ) = X.tensorRepMatrix (fun σ => g.val.map σ) * X.tensorRepMatrix (fun σ => h.val.map σ) := by
  ext a b
  simp only [Setup.tensorRepMatrix, Matrix.of_apply, Matrix.mul_apply, xi_key, map_mul, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun σ c => X.ξ σ (GeneralLinearGroup.map σ g) (a σ) c * X.ξ σ (GeneralLinearGroup.map σ h) c (b σ)

theorem tensorRep_one : X.tensorRepMatrix (fun σ => (1 : GL (Fin N) K).val.map σ) = 1 := by
  ext a b
  simp only [Setup.tensorRepMatrix, Matrix.of_apply, xi_key, map_one, Matrix.one_apply]
  by_cases hab : a = b
  · simp [hab]
  · obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hab
    rw [if_neg hab]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (if_neg hσ)

theorem tensorRep_inv_mul (g : GL (Fin N) K) :
    X.tensorRepMatrix (fun σ => g⁻¹.val.map σ) * X.tensorRepMatrix (fun σ => g.val.map σ) = 1 := by
  rw [← tensorRep_mul, inv_mul_cancel, tensorRep_one]

theorem dot_rho (g : GL (Fin N) K) (T v : X.δ → ℂ) :
    (X.ρ (!false) g *ᵥ T) ⬝ᵥ (X.ρ false g *ᵥ v) = T ⬝ᵥ v := by
  simp only [Setup.ρ, Bool.not_false, if_true, Bool.false_eq_true, if_false]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, tensorRep_inv_mul, Matrix.one_mulVec]

theorem dRv_eqv {n : ℕ} (η : X.ValuedDifferentialForm n)
    (heqv : ∀ g, ∀ x ∈ X.cone, ∀ a v, η (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ false g *ᵥ η x a v)
    (hlev : ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, η x (a * u) = η x a)
    (g : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) (y : Fin (n + 1) → X.H) (hy : ∀ i, y i ∈ X.cone) :
    X.straightSimplexDeRhamMap η (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ X.straightSimplexDeRhamMap η a y := by
  have hm1 : X.ρ false g = X.tensorRepMatrix fun σ => g.val.map σ := by simp [Setup.ρ]
  have h1 := tensorRep_inv_mul X g
  have h2 : X.tensorRepMatrix (fun σ => g.val.map σ) * X.tensorRepMatrix (fun σ => g⁻¹.val.map σ) = 1 := by
    rw [← tensorRep_mul, mul_inv_cancel, tensorRep_one]
  let L : (X.δ → ℂ) ≃L[ℂ] (X.δ → ℂ) := (Matrix.toLin'OfInv h1 h2).toContinuousLinearEquiv
  have hL : ∀ v, L v = X.ρ false g *ᵥ v := fun v => by rw [hm1]; rfl
  unfold Setup.straightSimplexDeRhamMap
  rw [← hL, ← L.integral_comp_comm]
  refine setIntegral_congr_fun (simp_closed n).measurableSet fun t ht => ?_
  have hp : X.pt y t ∈ X.cone := pt_mem X y ht (cone_convex X) hy
  simp only [hL, pt_act, hlev u hu _ (StabilizerFiniteness.act_cone X g hp)]
  rw [← heqv g _ hp]
  congr 1
  funext i
  simp only [← hermitianActionLinear_apply, map_sub]

theorem norm_le_iff (w : RamanujanSelberg.Pl K) (x : w.adicCompletion K) : ‖x‖ ≤ 1 ↔ x ∈ w.adicCompletionIntegers K :=
  Valued.toNormedField.norm_le_one_iff

theorem inLat_mul (hS : X.Std) {a u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) {v : Fin N → K} (h : Setup.InLat a v) :
    Setup.InLat (a * u) v := fun w i => by
  have hk : (cpt w u)⁻¹ ∈ RamanujanSelberg.KO w N := inv_mem (hS u hu w)
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec, norm_le_iff]
  refine sum_mem fun j _ => mul_mem ((RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff w).1 hk i j).1 ?_
  exact (norm_le_iff w _).1 (h w j)

theorem short_of {c : ℝ} (hS : X.Std) {a : FiniteAdelicGeneralLinear₂ K N} {v : Fin N → K} (hv : v ≠ 0) (hlat : Setup.InLat a v) {y : X.H}
    (h : X.scaleFreeLength (y, QuotientGroup.mk a) v < c) : X.Short c (y, QuotientGroup.mk a) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
  refine ⟨v, hv, ?_, h⟩
  show Setup.InLat (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out v
  rw [hu]
  exact inLat_mul X hS u.2 hlat

theorem dRv_zero {n : ℕ} (η : X.ValuedDifferentialForm n) {c : ℝ} (hS : X.Std)
    (hη : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0) {a : FiniteAdelicGeneralLinear₂ K N} {s : Finset X.Z}
    (hb : X.Bdc c s) (ha : ∀ z ∈ s, z.2 = QuotientGroup.mk a) (hne : s.Nonempty) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, ∃ z ∈ s, z.1 = y i) (hc : ∀ i, y i ∈ X.cone) : X.straightSimplexDeRhamMap η a y = 0 := by
  obtain ⟨a', ha', v, hv, hlat, hh⟩ := hb
  obtain ⟨z, hz⟩ := hne
  have e : (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = QuotientGroup.mk a' := (ha z hz).symm.trans (ha' z hz)
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have hH : X.pt y t ∈ convexHull ℝ (s.image Prod.fst : Set X.H) := pt_mem X y ht (convex_convexHull ℝ _) fun i => by
    obtain ⟨z, hz, hzy⟩ := hy i
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, hz, hzy⟩))
  rw [hη _ (pt_mem X y ht (cone_convex X) hc) a (e ▸ short_of X hS hv hlat (hh _ hH))]
  rfl

end ArtinGaloisProofs.CapProductCycle
