import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.HeredityRodierTheorem

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical TensorProduct Kronecker

noncomputable section
namespace GeneralLinearForms.LocalBijection.InducedSectionsHeredity
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place)
open RodierInducedWhittaker WhittakerIrreducibility

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v}
theorem generic_of {π : Adm v n} (l : Module.Dual ℂ π.V) {x} (l0 : l x ≠ 0) (h : ∀ u, Uni u → l (π.ρ u x) = L.ψ (sup 0 u) * l x) : π.Generic L := by
  let r (p : {u : GLv v n // Uni u} × π.V) := π.ρ p.1 p.2 - L.ψ (sup 0 p.1.1) • p.2
  let R := Submodule.span ℂ (Set.range r)
  obtain ⟨k, hk⟩ := Module.Projective.exists_dual_eq_one ℂ (x := R.mkQ x) fun hx => l0 <| by
    obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Submodule.Quotient.mk_eq_zero R).1 hx)
    obtain ⟨C, a, b, d⟩ := exists_compact (c.support.image (·.1.1))
    rw [← (charOn L b).apply_mean_const π.smooth a l fun κ i => h κ (b κ i), ← e, Finsupp.sum, map_sum, Finset.sum_eq_zero, map_zero]
    exact fun p hp => by rw [map_smul, map_sub, (charOn L b).mean_move π.smooth a (d _ (Finset.mem_image_of_mem _ hp) p.1.2), map_smul, sub_self, smul_zero]
  refine ⟨k ∘ₗ R.mkQ, DFunLike.ne_iff.2 ⟨x, hk.trans_ne one_ne_zero⟩, fun u x hu => ?_⟩
  rw [← smul_eq_mul, ← map_smul]
  exact congrArg k ((Submodule.Quotient.eq R).2 (Submodule.subset_span ⟨(⟨u, hu⟩, x), rfl⟩))
theorem split (h : m + m' = n) {u : GLv v n} (hu : Uni u) : ∃ a b c, Uni a ∧ Uni b ∧ u = bd ((add_comm m' m).trans h) (b, a) * ux h c := by
  obtain ⟨b, a, H⟩ := exists_blocks ((add_comm m' m).trans h) (parab_of_upperTri _ (upperTri_of_uni hu))
  obtain ⟨x, e⟩ := blocks_iff_exists_blockTriangular.1 H
  refine ⟨a, b, fun p => (b⁻¹.val * x) p.1 p.2, (H.uni_iff.1 hu).2, (H.uni_iff.1 hu).1, e.trans (Eq.trans ?_ (blockTriangular_mul ..).symm)⟩
  rw [show (of fun i j => (b⁻¹.val * x) i j) = b⁻¹.val * x from rfl]
  simp
theorem char_ball (h : m + m' = n) : ∀ z ∈ ball L.δ.ne_zero, L.ψ (-sup 0 (ux h z)) = 1 := fun z a => L.self.eq_one <| by
  rw [norm_neg, ux, superdiagonalSum_blockTriangular, Pairs.sup_one, Pairs.sup_one, add_zero, zero_add]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun j _ => ?_
  split_ifs
  exacts [(norm_le_pi_norm z _).trans (mem_ball.1 a), by simp]

variable [AdeleTopologyProperties K] {h : m + m' = n} {I : Adm v n} {τ : Adm v m} {τ' : Adm v m'} {ℓ : I.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V}
theorem Ind.generic (H : Ind I h τ τ' ℓ) (g₁ : τ.Generic L) (g₂ : τ'.Generic L) : I.Generic L := by
  have := L.self.haar
  obtain ⟨Λ₁, n₁, h₁⟩ := g₁
  obtain ⟨Λ₂, n₂, h₂⟩ := g₂
  obtain ⟨y₁, n₁⟩ := DFunLike.ne_iff.1 n₁
  obtain ⟨y₂, n₂⟩ := DFunLike.ne_iff.1 n₂
  let ν : Measure (Fin m' × Fin m → kv v) := Measure.pi fun _ => L.μ
  let Λ := TensorProduct.dualDistrib ℂ _ _ (Λ₁ ⊗ₜ Λ₂)
  let F : I.V →ₗ[ℂ] (Fin m' × Fin m → kv v) → ℂ := LinearMap.pi fun z => L.ψ (-sup 0 (ux h z)) • Λ ∘ₗ ℓ ∘ₗ I.ρ (swapUnit v h * ux h z)
  have hF x z : F x z = L.ψ (-sup 0 (ux h z)) * Λ (ℓ (I.ρ (swapUnit v h * ux h z) x)) := rfl
  let S : Submodule ℂ I.V := Submodule.comap F ⟨⟨⟨{f | Integrable f ν}, Integrable.add⟩, integrable_zero ..⟩, fun c _ => .smul c⟩
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (p := S) ⟨⟨fun x => ∫ z, F x z ∂ν, fun a b => by simpa using integral_add a.2 b.2⟩, fun c a => by simpa using integral_const_mul c _⟩
  replace hl x (a : Integrable (F x) ν) : l x = ∫ z, F x z ∂ν := congr($hl ⟨x, a⟩)
  have c : IsCompact (ball (m := m) (m' := m') L.δ.ne_zero : Set (Fin m' × Fin m → kv v)) := isCompact_closedBall ..
  obtain ⟨x, s⟩ := exists_sec H c (y₁ ⊗ₜ y₂)
  have e : F x = (ball (m := m) (m' := m') L.δ.ne_zero : Set (Fin m' × Fin m → kv v)).indicator fun _ => Λ₁ y₁ * Λ₂ y₂ := funext fun z => by
    rw [hF, s.2, Set.indicator_apply, SetLike.mem_coe]
    split_ifs with d
    · simp [char_ball h z d, Λ, d]
    · simp [d]
  have i : Integrable (F x) ν := e ▸ (integrableOn_const c.measure_lt_top.ne).integrable_indicator c.measurableSet
  refine generic_of l (x := x) ?_ fun u hu => ?_
  · rw [hl x i, e, integral_indicator_const _ c.measurableSet]
    exact smul_ne_zero ((measureReal_ne_zero_iff c.measure_lt_top.ne).2 ((ball _).isOpen.measure_ne_zero _ ⟨0, zero_mem _⟩)) (mul_ne_zero n₁ n₂)
  obtain ⟨a, b, d, ha, hb, rfl⟩ := split h hu
  have t y : Λ (Adm.levi τ τ' a b y) = L.ψ (sup 0 b + sup 0 a) * Λ y := by
    induction y with
    | tmul y y' =>
      rw [levi_tmul, sqrtDelta_unit (by simp [Pairs.uni_det ha]) (by simp [Pairs.uni_det hb])]
      simp only [Λ, one_smul, TensorProduct.dualDistrib_apply, h₁ _ _ ha, h₂ _ _ hb, AddChar.map_add_eq_mul]; ring
    | add y y' i j => simp only [map_add, mul_add, i, j]
  have U z := uni_of_upper (ux_mem_upper (v := v) h z)
  have B := (blocks_bd ((add_comm m' m).trans h) b a).uni_iff.2 ⟨hb, ha⟩
  have k : F (I.ρ (bd ((add_comm m' m).trans h) (b, a) * ux h d) x) = fun z => L.ψ (sup 0 (bd ((add_comm m' m).trans h) (b, a) * ux h d)) * F x ((b⁻¹.val ⊗ₖ a.valᵀ) *ᵥ z + d) := funext fun z => by
    have w := congrArg (sup 0) (ux_mul_blockDiagonal h a b z)
    rw [Pairs.sup_mul (U _) B, Pairs.sup_mul B (U _), add_comm, add_right_inj] at w
    rw [hF, hF, rep_mul (bd _ _), ((s.shift d).levi H a b).2, s.2, t, ← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ux_add_eq_mul, Pairs.sup_mul B (U _), Pairs.sup_mul (U _) (U _), sup_bd, w]
    congr 2; ring
  have dt : (b⁻¹.val ⊗ₖ a.valᵀ).det = 1 := by rw [det_kronecker, det_transpose, Pairs.uni_det ha, Pairs.uni_det (Pairs.uni_inv hb)]; simp
  have p : MeasurePreserving (fun z => (b⁻¹.val ⊗ₖ a.valᵀ) *ᵥ z + d) ν ν := (measurePreserving_add_right ν d).comp
    ⟨(WeightedShifting.MatrixNormsChangeOfVariables.cont_mulVec _).measurable, by simpa only [dt, norm_one, inv_one, ENNReal.ofReal_one, one_smul] using WeightedShifting.MatrixNormsChangeOfVariables.vec_map L.μ (WeightedShifting.MatrixNormsChangeOfVariables.scale L.self) (b⁻¹.val ⊗ₖ a.valᵀ) (dt.trans_ne one_ne_zero)⟩
  rw [hl _ (k ▸ (p.integrable_comp_of_integrable i).const_mul _), hl x i, k, integral_const_mul, ← integral_map p.measurable.aemeasurable (p.map_eq.symm ▸ i.1), p.map_eq]

omit [AdeleTopologyProperties K]
theorem twist {π π' : Irr v n} {s Λ} (a : π.Twist π' (absPow s)) (z : Λ ≠ 0) (b : π.OneWhittaker L Λ) : ∃ Λ ≠ 0, π'.OneWhittaker L Λ := by
  obtain ⟨e, a⟩ := a
  replace a u x (c : Uni u) : π'.ρ u (e x) = e (π.ρ u x) := by simp [a, absPow, Pairs.uni_det c]
  refine ⟨Λ ∘ₗ e.symm.toLinearMap, fun c => z (LinearMap.ext fun x => by simpa using congr($c (e x))), fun l => Iff.trans ?_ ((b (l ∘ₗ e.toLinearMap)).trans (exists_congr fun c => ?_))⟩
  · exact forall_congr' fun u => e.surjective.forall.trans (forall₂_congr fun x c => by simp [a u x c])
  · rw [← LinearMap.smul_comp, LinearEquiv.eq_comp_toLinearMap_symm]
theorem Ind.central (H : Ind I h τ τ' ℓ) {z : (kv v)ˣ} {c c' : ℂ} (a : ∀ x, τ.ρ (blockScalarDiagonal m z) x = c • x) (b : ∀ x, τ'.ρ (blockScalarDiagonal m' z) x = c' • x) (x) :
    I.ρ (blockScalarDiagonal n z) x = (sqrtDelta (blockScalarDiagonal m z : GLv v m) (blockScalarDiagonal m' z : GLv v m') * (c * c')) • x := H.ext fun g => by
  subst h
  rw [← rep_mul, ← dia_mul_comm_of_mem_diagBlocks fun _ b _ d => (b.2.not_ge d).elim, rep_mul, H.jacquet _ _ _ _ (dia_eq_blockDiagonal_right rfl m' z ▸ blocks_bd rfl _ _), map_smul, map_smul]
  induction ℓ (I.ρ g x) with
  | tmul y y' => rw [levi_tmul, a, b, TensorProduct.smul_tmul_smul, smul_smul]
  | add y y' i j => simp only [map_add, smul_add, i, j]

end GeneralLinearForms.LocalBijection.InducedSectionsHeredity
