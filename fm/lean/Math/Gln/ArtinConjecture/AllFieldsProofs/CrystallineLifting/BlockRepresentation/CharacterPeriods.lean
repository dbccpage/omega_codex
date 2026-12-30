import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.BlockRepresentation.ResidueDegree

open PadicHodge
open scoped TensorProduct Matrix

noncomputable section

namespace ArtinAllFieldsProofs.BlockFrobeniusNormalForm
variable {p : ℕ} [Fact p.Prime]

def Per (H : Subgroup (Γ p)) (f : ℕ) (χ : Γ p → (Qp p)ˣ) (w : (EichlerShimuraIwahori.BQ p)ˣ) (c : Qp p) : Prop :=
  (∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (χ g) * algClosureTensorMap (σB g) w.val = w.val) ∧
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] w.val = w.val * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c

variable {H : Subgroup (Γ p)} {f : ℕ} {χ χ' : Γ p → (Qp p)ˣ} {w w' : (EichlerShimuraIwahori.BQ p)ˣ} {c c' : Qp p}

theorem matrix_fin_one_mul_apply₆ {R : Type*} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) (i j : Fin 1) :
    (A * B) i j = A 0 0 * B 0 0 := by
  fin_cases i; fin_cases j; simp [Matrix.mul_apply]

theorem exists_period_of_frobeniusMatrix (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => χ) f (Matrix.scalar (Fin 1) c)) : ∃ w, Per H f χ w c := by
  obtain ⟨W, hW, hφ⟩ := h
  have hu : IsUnit (W.val 0 0) := by
    have := (Matrix.isUnit_iff_isUnit_det W.val).1 ⟨W, rfl⟩
    rwa [Matrix.det_fin_one] at this
  refine ⟨hu.unit, fun g hg => ?_, ?_⟩
  · have := congrFun (congrFun (hW g hg) 0) 0
    rw [IsUnit.unit_spec]
    simpa [act, dgL, matrix_fin_one_mul_apply₆] using this
  · have := congrFun (congrFun hφ 0) 0
    rw [IsUnit.unit_spec]
    simpa [matrix_fin_one_mul_apply₆] using this

theorem frobeniusMatrix_of_period (h : Per H f χ w c) : EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => χ) f (Matrix.scalar (Fin 1) c) := by
  refine ⟨Units.map (Matrix.scalar (Fin 1) : EichlerShimuraIwahori.BQ p →+* Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p)).toMonoidHom w,
    fun g hg => ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simpa [act, dgL, matrix_fin_one_mul_apply₆] using h.1 g hg
  · ext i j
    fin_cases i; fin_cases j
    simpa [matrix_fin_one_mul_apply₆] using h.2

theorem Per.congr (h : Per H f χ w c) (e : ∀ g ∈ H, χ' g = χ g) : Per H f χ' w c :=
  ⟨fun g hg => by rw [e g hg]; exact h.1 g hg, h.2⟩

theorem Per.mul (h : Per H f χ w c) (h' : Per H f χ' w' c') : Per H f (fun g => χ g * χ' g) (w * w') (c * c') := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, map_mul, map_mul, mul_mul_mul_comm, h.1 g hg, h'.1 g hg]
  · rw [Units.val_mul, iterate_map_mul, h.2, h'.2, map_mul, mul_mul_mul_comm]

theorem Per.one : Per H f (fun _ => 1) 1 1 := by
  refine ⟨fun g _ => by rw [Units.val_one, Units.val_one, map_one, map_one, one_mul], ?_⟩
  rw [Units.val_one, iterate_map_one, map_one, one_mul]

theorem Per.c_ne (h : Per H f χ w c) : c ≠ 0 := by
  intro e
  have hu : IsUnit ((coeffTensorMap (Qp p) (φB (p := p)))^[f] w.val) := by
    clear h
    induction f with
    | zero => exact w.isUnit
    | succ f ih => rw [Function.iterate_succ_apply']; exact ih.map _
  rw [h.2, e, map_zero, mul_zero] at hu
  have := EichlerShimuraIwahori.PeriodMatrixDeterminant.nt (p := p)
  exact not_isUnit_zero hu

theorem Per.inv (h : Per H f χ w c) : Per H f (fun g => (χ g)⁻¹) w⁻¹ c⁻¹ := by
  refine ⟨fun g hg => ?_, ?_⟩
  · have a : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((χ g : Qp p)) * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (((χ g)⁻¹ : (Qp p)ˣ) : Qp p) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have b : algClosureTensorMap (σB g) w.val * algClosureTensorMap (σB g) (w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have e := h.1 g hg
    set A := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((χ g : Qp p))
    set B := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (((χ g)⁻¹ : (Qp p)ˣ) : Qp p)
    set S := algClosureTensorMap (σB g) w.val
    set T := algClosureTensorMap (σB g) (w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val
    have k : (A * S) * (B * T) = 1 := by rw [mul_mul_mul_comm, a, b, one_mul]
    rw [e] at k
    exact (Units.inv_eq_of_mul_eq_one_right k).symm
  · have a : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h.c_ne, map_one]
    have b : (coeffTensorMap (Qp p) (φB (p := p)))^[f] w.val * (coeffTensorMap (Qp p) (φB (p := p)))^[f] (w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val = 1 := by
      rw [← iterate_map_mul, Units.mul_inv, iterate_map_one]
    rw [h.2] at b
    set A := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c
    set B := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c⁻¹
    set T := (coeffTensorMap (Qp p) (φB (p := p)))^[f] (w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val
    calc T = T * ((w.val * A) * ((w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val * B)) := by
          rw [mul_mul_mul_comm, Units.mul_inv, a, one_mul, mul_one]
      _ = (w.val * A * T) * ((w⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ).val * B) := by ring
      _ = _ := by rw [b, one_mul]

theorem Per.pow (h : Per H f χ w c) (n : ℕ) : Per H f (fun g => χ g ^ n) (w ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using Per.one
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem Per.zpow (h : Per H f χ w c) (n : ℤ) : Per H f (fun g => χ g ^ n) (w ^ n) (c ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using h.pow m
  · simpa using (h.pow m).inv

theorem tmap_galois_mul₂ (g h : Γ p) (x : EichlerShimuraIwahori.BQ p) : algClosureTensorMap (σB (g * h)) x = algClosureTensorMap (σB g) (algClosureTensorMap (σB h) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicHodge.algClosureTensorMap, Algebra.TensorProduct.map_tmul, PadicHodge.W.galois_bcris_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tmap_galois_frobenius (g : Γ p) (x : EichlerShimuraIwahori.BQ p) :
    coeffTensorMap (Qp p) (φB (p := p)) (algClosureTensorMap (σB g) x) = algClosureTensorMap (σB g) (coeffTensorMap (Qp p) (φB (p := p)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [PadicHodge.algClosureTensorMap, PadicHodge.coeffTensorMap, Algebra.TensorProduct.map_tmul, PadicHodge.W.galois_frobenius_comm_bcris]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem Per.conj (h : Per H f χ w c) (s : Γ p) (hs : ∀ g ∈ H, s⁻¹ * g * s ∈ H) :
    Per H f (fun g => χ (s⁻¹ * g * s)) (Units.map (algClosureTensorMap (σB s) : EichlerShimuraIwahori.BQ p →ₐ[Qp p] EichlerShimuraIwahori.BQ p).toMonoidHom w) c := by
  refine ⟨fun g hg => ?_, ?_⟩
  · show algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) _ * algClosureTensorMap (σB g) (algClosureTensorMap (σB s) w.val) = algClosureTensorMap (σB s) w.val
    conv_rhs => rw [← h.1 _ (hs g hg)]
    rw [map_mul, AlgHom.commutes, ← tmap_galois_mul₂, ← tmap_galois_mul₂, show s * (s⁻¹ * g * s) = g * s by group]
  · show (coeffTensorMap (Qp p) (φB (p := p)))^[f] (algClosureTensorMap (σB s) w.val) = algClosureTensorMap (σB s) w.val * _
    have hc : Function.Commute (coeffTensorMap (Qp p) (φB (p := p))) (algClosureTensorMap (σB s)) := fun x => tmap_galois_frobenius _ x
    rw [(hc.iterate_left f).eq, h.2, map_mul, AlgHom.commutes]

theorem per_eps : ∃ w, Per H f (epsL (p := p)) w ((p : Qp p) ^ f)⁻¹ := exists_period_of_frobeniusMatrix (PeriodModule.cycFAll p H f)

end ArtinAllFieldsProofs.BlockFrobeniusNormalForm
