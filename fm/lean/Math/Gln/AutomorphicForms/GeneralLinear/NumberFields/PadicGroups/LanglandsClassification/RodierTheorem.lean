import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.RodierLatticeSections
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical TensorProduct Kronecker

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace RodierInducedWhittaker
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v}
theorem tensor {τ : Irr v m} {τ' : Irr v m'} {Λ₁ Λ₂} (h₁ : τ.OneWhittaker L Λ₁) (h₂ : τ'.OneWhittaker L Λ₂) (l : Module.Dual ℂ (τ.V ⊗[ℂ] τ'.V))
    (h : ∀ a b y y', Uni a → Uni b → l (τ.ρ a y ⊗ₜ τ'.ρ b y') = L.ψ (sup 0 b + sup 0 a) * l (y ⊗ₜ y')) : ∃ c : ℂ, ∀ y y', l (y ⊗ₜ y') = c * (Λ₂ y' * Λ₁ y) := by
  choose α hα using fun y' => (h₁ (l ∘ₗ (TensorProduct.mk ℂ _ _).flip y')).1 fun a y b => by simpa [Pairs.sup_one] using h a 1 y y' b Pairs.uni_one
  choose β hβ using fun y => (h₂ (l ∘ₗ TensorProduct.mk ℂ _ _ y)).1 fun b y' a => by simpa [Pairs.sup_one] using h 1 b y y' Pairs.uni_one a
  have a (y y') : l (y ⊗ₜ y') = α y' * Λ₁ y := congr($(hα y') y)
  have b (y y') : l (y ⊗ₜ y') = β y * Λ₂ y' := congr($(hβ y) y')
  by_cases! c : ∀ y, Λ₁ y = 0
  · exact ⟨0, by simp [a, c]⟩
  obtain ⟨x, c⟩ := c
  exact ⟨β x / Λ₁ x, fun y y' => by rw [← mul_assoc, div_mul_eq_mul_div, ← b, a x, mul_div_cancel_right₀ _ c, a]⟩

def ball {t : kv v} (ht : t ≠ 0) : OpenAddSubgroup (Fin m' × Fin m → kv v) := IsUltrametricDist.closedBall_openAddSubgroup _ (norm_pos_iff.2 ht)
theorem mem_ball {t : kv v} {ht : t ≠ 0} {z : Fin m' × Fin m → kv v} : z ∈ ball ht ↔ ‖z‖ ≤ ‖t‖ := mem_closedBall_zero_iff
def lattice (a : GLv v m) (b : GLv v m') (A : OpenAddSubgroup (Fin m' × Fin m → kv v)) : OpenAddSubgroup (Fin m' × Fin m → kv v) :=
  A.comap (b⁻¹.val ⊗ₖ a.valᵀ).mulVecLin.toAddMonoidHom (continuous_const.matrix_mulVec continuous_id)
theorem coe_lattice (a : GLv v m) (b : GLv v m') (A) : (lattice a b A : Set (Fin m' × Fin m → kv v)) = ((b.val ⊗ₖ a⁻¹.valᵀ) *ᵥ ·) '' A :=
  (congrFun (Set.image_eq_preimage_of_inverse (g := ((b⁻¹.val ⊗ₖ a.valᵀ) *ᵥ ·)) (fun z => by simp [← mul_kronecker_mul, ← transpose_mul]) fun z => by simp [← mul_kronecker_mul, ← transpose_mul]) _).symm
theorem compact_lattice (a : GLv v m) (b : GLv v m') {A : OpenAddSubgroup (Fin m' × Fin m → kv v)} (h : IsCompact (A : Set (Fin m' × Fin m → kv v))) :
    IsCompact (lattice a b A : Set (Fin m' × Fin m → kv v)) := coe_lattice a b A ▸ h.image (continuous_const.matrix_mulVec continuous_id)
theorem Sec.lattice {h : m + m' = n} {I : Adm v n} {τ : Irr v m} {τ' : Irr v m'} {ℓ y x A} (H : ParabolicInductionRules L I h τ τ' ℓ) (s : Sec h ℓ (fun z => (if z ∈ A then (1 : ℂ) else 0) • y) x) (a b) :
    Sec h ℓ (fun z => (if z ∈ lattice a b A then (1 : ℂ) else 0) • LocalBijection.levi τ τ' a b y) (I.ρ (bd ((add_comm m' m).trans h) (b, a)) x) := by
  convert s.levi H a b using 2
  exact (map_smul ..).symm
variable (L) in
theorem volume_lattice [AdeleTopologyProperties K] (a : GLv v m) (b : GLv v m') (A : OpenAddSubgroup (Fin m' × Fin m → kv v)) :
    (Measure.pi fun _ => L.μ).real (lattice a b A : Set (Fin m' × Fin m → kv v)) = ‖b.val.det‖ ^ m / ‖a.val.det‖ ^ m' * (Measure.pi fun _ => L.μ).real (A : Set (Fin m' × Fin m → kv v)) := by
  have := L.self.haar
  have d : ‖(b⁻¹.val ⊗ₖ a.valᵀ).det‖⁻¹ = ‖b.val.det‖ ^ m / ‖a.val.det‖ ^ m' := by simp [det_kronecker, div_eq_inv_mul]
  have p : 0 < ‖b.val.det‖ ^ m / ‖a.val.det‖ ^ m' := div_pos (pow_pos (norm_det_pos b) _) (pow_pos (norm_det_pos a) _)
  have e := WeightedShifting.MatrixNormsChangeOfVariables.vec_map L.μ (WeightedShifting.MatrixNormsChangeOfVariables.scale L.self) (b⁻¹.val ⊗ₖ a.valᵀ) (by simpa [← d] using p)
  rw [← ENNReal.toReal_ofReal p.le, ← measureReal_ennreal_smul_apply, ← d, ← e, map_measureReal_apply (WeightedShifting.MatrixNormsChangeOfVariables.cont_mulVec _).measurable A.isOpen.measurableSet]
  rfl

variable {h : m + 1 + (m' + 1) = n}
theorem superdiagonalSum_unipotent_eq_corner (z : Fin (m' + 1) × Fin (m + 1) → kv v) : sup 0 (ux h z) = z (Fin.last m', 0) := by
  simp [ux, superdiagonalSum_blockTriangular, Pairs.sup_one, ite_and, show ∀ i : Fin (m' + 1), i.val = m' ↔ i = Fin.last m' from fun i => (Fin.ext_iff (b := Fin.last m')).symm]
theorem one_iff (a : GLv v (m + 1)) (b : GLv v (m' + 1)) : (∀ z ∈ lattice a b (ball L.δ.ne_zero), L.ψ (sup 0 (ux h z)) = 1) ↔
    ∀ i i₀ : Fin (m + 1), i₀.val = 0 → ‖lastRow₄ b‖ * ‖a⁻¹.val i i₀‖ ≤ 1 := by
  have dp := norm_pos_iff.2 L.δ.ne_zero
  have e (i) : ‖lastRow₄ b‖ * ‖a⁻¹.val i 0‖ ≤ 1 ↔ ∀ j, ‖b.val (Fin.last m') j * a⁻¹.val i 0‖ ≤ 1 := by
    rw [mul_comm, ← norm_smul, pi_norm_le_iff_of_nonneg zero_le_one, Pairs.lastRow_succ]; simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [← SetLike.mem_coe (x := (_ : _ → kv v)) (p := lattice a b _), coe_lattice, Set.forall_mem_image, superdiagonalSum_unipotent_eq_corner, Fin.val_eq_zero_iff, forall_eq, e]
  refine ⟨fun H i j => (mul_le_iff_le_one_left dp).1 (norm_mul _ L.δ.val ▸ (L.self.ker _).1 fun x hx => ?_), fun H z hz => L.self.eq_one ?_⟩
  · rw [← H (x := Pi.single (j, i) (x * L.δ)) (mem_ball.2 (by rw [Pi.norm_single, norm_mul]; exact mul_le_of_le_one_left dp.le hx)), mul_left_comm]
    simp
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg dp.le fun p _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (H p.2 p.1)).trans ((norm_le_pi_norm z p).trans (mem_ball.1 hz))
theorem one_ball : ∀ z ∈ ball L.δ.ne_zero, L.ψ (sup 0 (ux h z)) = 1 := fun z a => L.self.eq_one (superdiagonalSum_unipotent_eq_corner z ▸ (norm_le_pi_norm z _).trans (mem_ball.1 a))

variable [AdeleTopologyProperties K] {I : Adm v n} {τ : Irr v (m + 1)} {τ' : Irr v (m' + 1)} {ℓ} (H : ParabolicInductionRules L I h τ τ' ℓ) {s : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] I.V}
  (hs : ∀ y, Sec h ℓ (fun z => (if z ∈ ball L.δ.ne_zero then (1 : ℂ) else 0) • y) (s y)) {Λ : Module.Dual ℂ I.V} (hΛ : I.Whittaker L Λ)
include H hs hΛ
theorem formula (a b y) : Λ (I.ρ (bd ((add_comm _ _).trans h) (b, a)) (s y)) =
    if ∀ i i₀ : Fin (m + 1), i₀.val = 0 → ‖lastRow₄ b‖ * ‖a⁻¹.val i i₀‖ ≤ 1 then sqrtDelta b a * Λ (s (TensorProduct.map (τ.ρ a) (τ'.ρ b) y)) else 0 := by
  have := L.self.haar
  have c : IsCompact (ball (m := m + 1) (m' := m' + 1) L.δ.ne_zero : Set (Fin (m' + 1) × Fin (m + 1) → kv v)) := isCompact_closedBall ..
  rw [volume H hΛ (Measure.pi fun _ => L.μ) ((hs y).lattice H a b) (compact_lattice a b c) (hs _) c one_ball, volume_lattice,
    mul_div_cancel_right₀ _ ((measureReal_ne_zero_iff c.measure_lt_top.ne).2 ((ball _).isOpen.measure_ne_zero _ ⟨0, zero_mem _⟩))]
  refine if_congr (one_iff a b) ?_ rfl
  rw [levi_eq, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, ← mul_assoc, sqrtDelta_swap b a, ← Real.mul_self_sqrt (x := _ / _) (by positivity), ofReal_mul]
  exact congrArg (· * _) (mul_inv_cancel_right₀ (sqrtDelta_ne_zero b a) _)
theorem exists_const {Λ₁ Λ₂} (h₁ : τ.OneWhittaker L Λ₁) (h₂ : τ'.OneWhittaker L Λ₂) : ∃ c : ℂ, ∀ y y', Λ (s (y ⊗ₜ y')) = c * (Λ₂ y' * Λ₁ y) :=
  tensor h₁ h₂ (Λ ∘ₗ s) fun a b y y' i j => by
    have := formula H hs hΛ a b (y ⊗ₜ y')
    rw [hΛ _ _ ((blocks_bd _ b a).uni_iff.2 ⟨j, i⟩), sup_bd, sqrtDelta_unit (by simp [Pairs.uni_det j]) (by simp [Pairs.uni_det i]), one_mul, ite_eq_left] at this
    · exact this.symm
    refine fun k k' c => (mul_le_of_le_one_left (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun r => ?_)).trans ?_
    · rw [Pairs.lastRow_succ, j _ _ r.le_last]; split_ifs <;> simp
    · rw [Pairs.uni_inv i _ _ (by omega)]; split_ifs <;> simp
theorem eq_zero (h0 : ∀ y y', Λ (s (y ⊗ₜ y')) = 0) : Λ = 0 := by
  have := L.self.haar
  have z : Λ ∘ₗ s = 0 := TensorProduct.ext' h0
  have := H.generate ⟨LinearMap.ker (I.matrixCoefficientLinearMap Λ), fun g x a => (I.coef_move Λ g x).trans (funext fun _ => congrFun a _)⟩ fun e y x c a b => funext <| WhittakerEigenvectorOnLevi.zero hΛ b fun g d => by
    obtain ⟨b, a', rfl⟩ := exists_bd ((add_comm _ _).trans h) d
    have a : Sec h ℓ (fun z => (if z ∈ ball e.2.1 then (1 : ℂ) else 0) • y) x := sec_iff.1 (by simpa only [mem_ball, norm_flat h (norm_nonneg _)] using a)
    rw [volume H hΛ (Measure.pi fun _ => L.μ) (a.lattice H a' b) (compact_lattice a' b (isCompact_closedBall ..)) (hs _) (isCompact_closedBall ..) one_ball, show Λ (s _) = 0 from congr($z _)]
    simp
  ext x
  simpa [Adm.coef] using congrFun (show I.coef Λ x = 0 from sub_eq_top.1 this x) 1
end RodierInducedWhittaker

open RodierInducedWhittaker in
theorem rodier_induced_whittaker {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : RodierJacquetPiatetskiShapiroShalika L := by
  intro n m m' h I τ τ' ℓ Λ₁ Λ₂ Λ hI h₁ h₂ hΛ h0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 τ.pos
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.2 τ'.pos
  have H := (s_induced L n _ _ h τ τ').2 I ℓ hI
  obtain ⟨s, hs⟩ := exists_linear H (A := ball L.δ.ne_zero) (isCompact_closedBall ..)
  obtain ⟨c, hc⟩ := exists_const H hs hΛ h₁ h₂
  have c0 : c ≠ 0 := fun a => h0 (eq_zero H hs hΛ (by simp [hc, a]))
  refine ⟨fun Λ' => ⟨fun a => ?_, ?_⟩, fun y y' => ⟨s (c⁻¹ • y ⊗ₜ y'), 1, le_rfl, fun g i b a j => ?_⟩⟩
  · obtain ⟨c', hc'⟩ := exists_const H hs a h₁ h₂
    exact ⟨c' / c, sub_eq_zero.1 (eq_zero H hs (fun u x b => by simp [a u x b, hΛ u x b]; ring) fun y y' => by simp [hc, hc']; field)⟩
  · rintro ⟨a, rfl⟩ u x b
    simp [hΛ u x b, mul_left_comm]
  · rw [j.eq_bd i]
    refine (formula H hs hΛ a b _).trans (if_congr Iff.rfl ?_ rfl)
    rw [map_smul, map_smul, map_smul, TensorProduct.map_tmul, hc, smul_eq_mul, inv_mul_cancel_left₀ c0, mul_assoc]; rfl

end GeneralLinearForms.LocalBijection
