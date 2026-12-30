import Gln.GaussianModel.AllRanks.Column.Fourier
import Gln.GaussianModel.AllRanks.Chart.Admissible

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Tube
open 𝔸 Matrix Test Column
open GaussianFoundations.Ideles (Adele)
open RamanujanBound.Cusp (GA)

variable {n : ℕ} [HasField n] {κ μ : Type} [Fintype κ] [Fintype μ] {g : GL (Fin n) 𝔸} {A : Matrix κ μ (Adele (Fld n))} {C C' : ℝ}

omit [Fintype μ] in
theorem _root_.Grand.Column.map_rmul {R : Type} [CommRing R] [Algebra ℚ R] (f : 𝔸 →+* R) (X : Matrix (Fin n) κ 𝔸) (A : Matrix κ μ (Adele (Fld n))) :
    (X *ᶠ A).map f = ∑ b, multIn n R (fieldBasis n b) * X.map f * A.map fun z => f (adeleCoordEquiv n z b) := by
  have (z : Adele (Fld n)) (i l) : f (adeleMulMatrix n z i l) = ∑ b, f (adeleCoordEquiv n z b) * multIn n R (fieldBasis n b) i l := by
    conv_lhs => rw [← sum_adeleCoordEquiv n z]
    simp [Matrix.sum_apply, ← map_multIn n f]
  ext i c
  simp only [Matrix.map_apply, rmul_apply, map_sum, map_mul, this, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  congr! 3; ring

omit [Fintype μ] in
theorem RegularAt.of_rmul {ℓ : ℕ} {X : Matrix (Fin n) κ 𝔸} (h : RegularAt ℓ (X *ᶠ A)) : RegularAt ℓ X := fun y t z => h y t fun a => by
  rw [show (X *ᶠ A).map Prod.snd = _ from map_rmul (.snd ℝ 𝔸f) X A, Matrix.mul_sum, vecMul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← vecMul_vecMul, RingHom.coe_snd, z, zero_vecMul]

omit [Fintype κ] in
theorem vecMul_linear {R : Type} [CommRing R] [Algebra ℚ R] (f : 𝔸 →+* R) (m : g ∈ linearGL n) (X : Matrix (Fin n) κ 𝔸) (y a) :
    y ᵥ* (GeneralLinearGroup.map f g)⁻¹.1 ᵥ* (multIn n R a * (g.1 * X).map f) = y ᵥ* (multIn n R a * X.map f) := by
  rw [Matrix.map_mul, show g.1.map f = (GeneralLinearGroup.map f g).1 from rfl, ← Matrix.mul_assoc, ← mem_linearIn.1 (map_mem_linearIn f m), vecMul_vecMul,
    ← Matrix.mul_assoc, Units.inv_mul_cancel_left]

omit [Fintype κ] in
theorem RegularAt.of_mul {ℓ : ℕ} {X : Matrix (Fin n) κ 𝔸} (m : g ∈ linearGL n) (h : RegularAt ℓ (g.1 * X)) : RegularAt ℓ X := fun y t z => by
  have e : y ᵥ* (finiteGL g)⁻¹.1 ᵥ* (finiteGL g).1 = y := by rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
  rw [← e, h (y ᵥ* (finiteGL g)⁻¹.1) ?_ fun a => (vecMul_linear (.snd ℝ 𝔸f) m X y a).trans (z a), zero_vecMul]
  simpa only [Function.comp_def, id, smul_vecMul, zero_vecMul] using ((continuous_id.matrix_vecMul (continuous_const (y := (finiteGL g)⁻¹.1))).tendsto 0).comp t

theorem SpansBy.mono {X : Matrix (Fin n) κ ℝ} (h : SpansBy C X) (l : C ≤ C') : SpansBy C' X := fun e => (h e).imp fun _ k => k.trans (by grw [l])

theorem spansBy_iff {X : Matrix (Fin n) κ ℝ} (o : 0 ≤ C) : SpansBy C X ↔ ∀ e, ‖e‖ ≤ C * ‖fun i => e ᵥ* (multIn n ℝ (fieldBasis n i) * X)‖ := by
  refine forall_congr' fun e => ⟨fun ⟨i, h⟩ => h.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => e ᵥ* (multIn n ℝ (fieldBasis n i) * X)) i) o), fun h => ?_⟩
  exact (Finite.exists_max fun i => ‖e ᵥ* (multIn n ℝ (fieldBasis n i) * X)‖).imp fun i m =>
    h.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 m) o)

theorem exists_spansBy (m : g ∈ linearGL n) (A : Matrix κ μ (Adele (Fld n))) (C : ℝ) :
    ∃ C', ∀ X : Matrix (Fin n) κ 𝔸, SpansBy C (((g.1 * X) *ᶠ A).map Prod.fst) → SpansBy C' (X.map Prod.fst) := by
  let L : (Fin (fdeg n) → κ → ℝ) →ₗ[ℝ] Fin (fdeg n) → μ → ℝ :=
    .pi fun i => ∑ b, (A.map fun z => (adeleCoordEquiv n z b).1).vecMulLinear ∘ₗ ∑ c, (fieldBasis n).repr (fieldBasis n i * fieldBasis n b) c • LinearMap.proj c
  have key (X : Matrix (Fin n) κ 𝔸) (e : Fin n → ℝ) :
      (fun i => e ᵥ* (multIn n ℝ (fieldBasis n i) * (X *ᶠ A).map Prod.fst)) = L fun i => e ᵥ* (multIn n ℝ (fieldBasis n i) * X.map Prod.fst) := funext fun i => by
    rw [show (X *ᶠ A).map Prod.fst = _ from map_rmul (.fst ℝ 𝔸f) X A, Matrix.mul_sum, vecMul_sum, LinearMap.pi_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, ← vecMul_vecMul]
    refine congrArg (· ᵥ* _) ?_
    conv_lhs => rw [← (fieldBasis n).sum_repr (fieldBasis n i * fieldBasis n b)]
    simp only [map_sum, map_smul, Matrix.sum_mul, vecMul_sum, Matrix.smul_mul, vecMul_smul, LinearMap.sum_apply]; rfl
  obtain ⟨P, p, a⟩ := (LinearMap.toContinuousLinearMap (realGL g).1.vecMulLinear).bound
  obtain ⟨Q, q, b⟩ := L.toContinuousLinearMap.bound
  refine ⟨P * (|C| * Q), fun X h => (spansBy_iff (by positivity)).2 fun v => ?_⟩
  have e : v ᵥ* (realGL g)⁻¹.1 ᵥ* (realGL g).1 = v := by rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
  replace h := (spansBy_iff (abs_nonneg C)).1 (h.mono (le_abs_self C)) (v ᵥ* (realGL g)⁻¹.1)
  rw [key, show (fun i => v ᵥ* (realGL g)⁻¹.1 ᵥ* (multIn n ℝ (fieldBasis n i) * (g.1 * X).map Prod.fst)) = _ from funext fun _ => vecMul_linear (.fst ℝ 𝔸f) m ..] at h
  rw [mul_assoc, mul_assoc]
  exact (congrArg norm e).ge.trans ((a _).trans (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (b _) (abs_nonneg C))) p.le))

theorem Avoids.of_mul {Ψ : Test (Fin n × μ) ℂ} {Ψ' : Test (Fin n × κ) ℂ} (h : Avoids Ψ) (m : g ∈ linearGL n)
    (s : ∀ X, Ψ'.mat X ≠ 0 → Ψ.mat ((g.1 * X) *ᶠ A) ≠ 0) : Avoids Ψ' :=
  have ⟨C, h⟩ := h
  (exists_spansBy m A C).imp fun _ k X z => k X (h _ (s X z))

namespace Admissible

variable {ℓ : Fin 2 → ℕ} {Ψ Ψ' : Test (Fin n × κ) ℂ}

theorem of_mul {Ψ : Test (Fin n × μ) ℂ} (h : Admissible ℓ Ψ) {g g' : GL (Fin n) 𝔸} (m : g ∈ linearGL n) (m' : g' ∈ linearGL n) (A A' : Matrix κ μ (Adele (Fld n)))
    (s : ∀ X, Ψ'.mat X ≠ 0 → Ψ.mat ((g.1 * X) *ᶠ A) ≠ 0) (t : ∀ X, (fieldFourierTransform Ψ').mat X ≠ 0 → (fieldFourierTransform Ψ).mat ((g'.1 * X) *ᶠ A') ≠ 0) : Admissible ℓ Ψ' :=
  ⟨h.prime, h.ne, h.flat.of_mul m' t, fun i X n => (h.regular i _ (s X n)).of_rmul.of_mul m, fun i X n => (h.dual i _ (t X n)).of_rmul.of_mul m'⟩

theorem add (h : Admissible ℓ Ψ) (h' : Admissible ℓ Ψ') : Admissible ℓ (Ψ + Ψ') := by
  have k {Ψ Ψ' : Test (Fin n × κ) ℂ} {X} (z : (Ψ + Ψ').mat X ≠ 0) : Ψ.mat X ≠ 0 ∨ Ψ'.mat X ≠ 0 :=
    not_and_or.1 fun h => z ((congrArg₂ (· + ·) h.1 h.2).trans (add_zero 0))
  obtain ⟨A, a⟩ := h.flat
  obtain ⟨B, b⟩ := h'.flat
  refine ⟨h.prime, h.ne, ?_, fun i X z => (k z).elim (h.regular i X) (h'.regular i X), ?_⟩ <;> rw [_root_.map_add]
  · exact ⟨max A B, fun X z => (k z).elim (fun z => (a X z).mono (le_max_left ..)) fun z => (b X z).mono (le_max_right ..)⟩
  · exact fun i X z => (k z).elim (h.dual i X) (h'.dual i X)

theorem smul (h : Admissible ℓ Ψ) (c : ℂ) : Admissible ℓ (c • Ψ) := by
  classical
  apply h.of_mul (one_mem _) (one_mem _) 1 1 <;> simp [mat]

theorem slide [DecidableEq κ] (h : Admissible ℓ Ψ) (m : g ∈ linearGL n) (γ : GL κ 𝔸) : Admissible ℓ (slide g γ Ψ) :=
  h.of_mul m (inverseTransposeOverField_mem m) (γ.1.map (adeleInclusion n)) ((dualGL γ).1.map (adeleInclusion n)) (fun _ z => by rwa [rmul_adeleInclusion]) fun X z => by
    rw [fieldFourierTransform_slide] at z; rw [rmul_adeleInclusion]; exact right_ne_zero_of_smul (M := ℝ) z

theorem turn {j : ℕ} {Ψ : Test (Fin n × Fin j) ℂ} (h : Admissible ℓ Ψ) (γ : GA j (Fld n)) : Admissible ℓ (turn γ Ψ) :=
  h.of_mul (one_mem _) (one_mem _) γ.1 (Cusp.dual γ).1 (by simp) fun X z => by
    rw [fieldFourierTransform_turn] at z; rw [Units.val_one, Matrix.one_mul]; exact right_ne_zero_of_smul (M := ℝ) z

theorem snoc {k : ℕ} {Ψ : Test (Fin n × Fin k) ℂ} (h : Admissible ℓ Ψ) (φ : Test (Fin n) ℂ) {Ψ' : Test (Fin n × Fin (k + 1)) ℂ}
    (e : ∀ X, Ψ'.mat X = Ψ.mat (X.submatrix id Fin.castSucc) * φ (X.col (.last k))) : Admissible ℓ Ψ' := by
  let E : (Fin n × Fin k) ⊕ Fin n ≃ Fin n × Fin (k + 1) := ⟨Sum.elim (fun p => (p.1, p.2.castSucc)) (·, .last k),
    fun p => p.2.lastCases (.inr p.1) fun c => .inl (p.1, c), by rintro (p | i) <;> simp, fun ⟨i, c⟩ => by cases c using Fin.lastCases <;> simp⟩
  have m (X : Matrix (Fin n) (Fin (k + 1)) 𝔸) :
      ((1 : GL (Fin n) 𝔸).1 * X) *ᶠ (1 : Matrix (Fin (k + 1)) _ (Adele (Fld n))).submatrix id Fin.castSucc = X.submatrix id Fin.castSucc := by
    rw [← Matrix.map_one (adeleInclusion n) (map_zero _) (map_one _), submatrix_map, rmul_adeleInclusion]
    exact Matrix.ext fun i j => by simp [Matrix.mul_apply, Matrix.one_apply]
  obtain rfl : Ψ' = Test.reindex E (Ψ.tensor φ) := Test.ext fun x => e (.of fun i c => x (i, c))
  refine h.of_mul (one_mem _) (one_mem _) (submatrix 1 id Fin.castSucc) (submatrix 1 id Fin.castSucc) (fun X z => ?_) fun X z => ?_ <;> rw [m]
  · exact left_ne_zero_of_mul z
  · rw [mat_fieldFourierTransform] at z ⊢
    rw [transform_reindex, transform_tensor] at z; exact left_ne_zero_of_mul z

end Admissible
end Grand.Tube
