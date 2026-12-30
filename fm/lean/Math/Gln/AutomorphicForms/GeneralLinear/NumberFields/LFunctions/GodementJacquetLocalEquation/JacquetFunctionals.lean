import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.ReductionToBalls

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal ENNReal TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.StepLc
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place extendByZero_val)
open WeightedShifting (mx)

open WeightedShifting.TestFunctionsFourierInversion (ballTruncatedMatrixCharacter)
open DoubleCoset (doubleCoset mem_doubleCoset)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {L : Place v} (h : m + m' = n)

theorem norm_mul_of_mem_maximalCompact {k : GLv v n} (hk : k ∈ KO v n) (y : Mx n (kv v)) : ‖WeightedShifting.mul y (mx k)‖ = ‖y‖ := by
  have le {k : GLv v n} (hk : k ∈ KO v n) (y) : ‖WeightedShifting.mul y (mx k)‖ ≤ ‖y‖ :=
    (WeightedShifting.MatrixNormsChangeOfVariables.norm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ((WeightedShifting.norm_le_iff zero_le_one).2 (Pairs.mem_integralGL_iff_norm_det_eq_one.1 hk).1))
  refine (le hk y).antisymm (le_of_eq_of_le ?_ (le (inv_mem hk) _))
  rw [WeightedShifting.mul_assoc, ← WeightedShifting.toMatrix_mul_eq_mul, mul_inv_cancel, WeightedShifting.toMatrix_one_eq_one, WeightedShifting.mul_one]
theorem wave_both_eq_wave_mul {k : GLv v n} (hk : k ∈ KO v n) (r w x) : ballTruncatedMatrixCharacter L.ψ r w 0 (both 1 k x) = ballTruncatedMatrixCharacter L.ψ r (WeightedShifting.mul w (mx k⁻¹)) 0 x := by
  rw [ballTruncatedMatrixCharacter, ballTruncatedMatrixCharacter, ← norm_mul_of_mem_maximalCompact hk (x - _), WeightedShifting.sub_mul, WeightedShifting.mul_assoc, ← WeightedShifting.toMatrix_mul_eq_mul, inv_mul_cancel]
  simp [both, WeightedShifting.toMatrix_one_eq_one]
theorem coord_injective : Function.Injective fun p : (GLv v m × Matrix _ _ _) × GLv v m' × (Fin m' → Fin m → kv v) => bt h p.1.1 p.1.2 p.2.1 * lw h (of p.2.2) := by
  rintro ⟨⟨a, x⟩, b, z⟩ ⟨⟨a', x'⟩, b', z'⟩ e
  replace e := congrArg Units.val e
  simp only [right_val, blockMatrix_inj] at e
  obtain ⟨e₁, rfl, e₂, e₃⟩ := e
  obtain rfl := Units.ext e₃
  obtain rfl : z = z' := by simpa using congrArg (b⁻¹.val * ·) e₂
  rw [Units.ext (add_right_cancel e₁)]
theorem mem_cell {e : Level v} {k : GLv v n} (hk : k ∈ KO v n) (a x b z) : bt h a x b * lw h (of z) * k ∈ doubleCoset k (parab (v := v) (n := n) m) (e.sub n) ↔ ‖z‖ ≤ ‖e.1‖ := by
  rw [mem_doubleCoset]
  refine ⟨fun ⟨p, hp, κ, hκ, E⟩ => ?_, fun H => ⟨_, (blocks_blockTriangular h a x b).parab, _, (Level.conj_iff (inv_mem hk)).1 (lw_mem_grp_of_norm_le h H), by group⟩⟩
  obtain ⟨a', b', B⟩ := exists_blocks h (mul_mem (inv_mem hp) (blocks_blockTriangular h a x b).parab)
  obtain ⟨x', B⟩ := blocks_iff_exists_blockTriangular.1 B
  refine cell_mem h (a := a') (x := x') (b := b') ?_
  convert (Level.conj_iff hk).1 hκ using 1
  rw [← B, mul_assoc, eq_mul_inv_of_mul_eq E]; group

variable [AdeleTopologyProperties K] {τ : Irr v m} {τ' : Irr v m'} {β₁ β₁' P₁ β₂ β₂' P₂} (E : τ.Equation L.μ L.ψ β₁ β₁' P₁) (E' : τ'.Equation L.μ L.ψ β₂ β₂' P₂)
  {l : Module.Dual ℂ τ.V} {l' : Module.Dual ℂ τ'.V} (hl : SmoothVector τ.ρ.dual l) (hl' : SmoothVector τ'.ρ.dual l')
include E E' hl hl'
theorem good_tensor {r : (kv v)ˣ} {w : Mx n (kv v)} (e : Level v) (fix : ∀ κ ∈ e.grp n, ∀ x, ballTruncatedMatrixCharacter L.ψ r w 0 (both 1 κ x) = ballTruncatedMatrixCharacter L.ψ r w 0 x) (y : τ.V ⊗[ℂ] τ'.V) :
    ∀ c : GLv v n → ℂ, (∀ a x b z, c (bt h a x b * lw h (of z)) = if ‖z‖ ≤ ‖e.1‖ then TensorProduct.dualDistrib ℂ _ _ (l ⊗ₜ l') (levi τ τ' a b y) else 0) →
      Good L (β₁ + β₂) (β₁' + β₂') (ballTruncatedMatrixCharacter L.ψ r w 0) c (P₁ * P₂) := by
  have := (s_GodementJacquet_St_lcF K v).1
  induction y with
  | tmul y y' =>
    exact fun c hc => good_cell h e fix (fun A => E _ (WeightedShifting.TestFunctionsFourierInversion.isTest_wave₂ L.self r A 0) _ ⟨y, l, hl, rfl⟩) (fun A => E' _ (WeightedShifting.TestFunctionsFourierInversion.isTest_wave₂ L.self r A 0) _ ⟨y', l', hl', rfl⟩)
      fun a x b z => by rw [hc, levi, LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, TensorProduct.dualDistrib_apply, smul_eq_mul]
  | add y y' a b =>
    intro c hc
    have f := (coord_injective (v := v) h).extend_apply (fun p => if ‖p.2.2‖ ≤ ‖e.1‖ then TensorProduct.dualDistrib ℂ _ _ (l ⊗ₜ l') (levi τ τ' p.1.1 p.2.1 y) else 0) 0
    generalize Function.extend _ _ _ = d at f
    rw [← add_sub_cancel d c]
    refine (localEquationCoefficients L _ _ _ _).add_mem (a _ fun a x b z => f ((a, x), b, z)) (b _ fun a x b z => ?_)
    rw [Pi.sub_apply, hc, f ((a, x), b, z)]
    split_ifs <;> simp
theorem localEquation_wave_of_isJacquet (π : Irr v n) {ℓ} (J : π.IsJacquet h τ τ' ℓ) (r w x) :
    Good L (β₁ + β₂) (β₁' + β₂') (ballTruncatedMatrixCharacter L.ψ r w 0) (π.coef (TensorProduct.dualDistrib ℂ _ _ (l ⊗ₜ l') ∘ₗ ℓ) x) (P₁ * P₂) := by
  have := (s_GodementJacquet_St_lcF K v).1
  obtain ⟨d, hx⟩ := π.exists_level x
  obtain ⟨e, le, fix⟩ := exists_level (WeightedShifting.TestFunctionsFourierInversion.isTest_wave₂ L.self r w 0) d
  replace hx := hx.mono (Level.mono le)
  obtain ⟨S, hS, cov⟩ := e.cover (Pairs.isCompact_integralGL₇ (v := v) (n := n))
  let U (k : GLv v n) := doubleCoset k (parab (v := v) (n := n) m) (e.sub n)
  have := WeightedShifting.TestFunctionsFourierInversion.union_mem (π.coef (TensorProduct.dualDistrib ℂ _ _ (l ⊗ₜ l') ∘ₗ ℓ) x) (localEquationCoefficients L (β₁ + β₂) (β₁' + β₂') (ballTruncatedMatrixCharacter L.ψ r w 0) (P₁ * P₂)) (insert ∅ (U '' KO v n)) ?_ ?_ U S
    (fun k hk => .inr ⟨k, hS hk, rfl⟩) _ (.inr rfl)
  · rwa [Set.univ_inter, Set.eq_univ_of_forall (s := ⋃ k ∈ S, U k) fun g => ?_, Set.indicator_univ] at this
    obtain ⟨p, hp, κ, hκ, rfl⟩ := iwasawa_parab m g
    obtain ⟨k, hk, a, -⟩ := cov κ hκ
    exact Set.mem_biUnion hk (mem_doubleCoset.2 ⟨p, hp, _, a, by group⟩)
  · rintro _ (rfl | ⟨k, hk, rfl⟩) _ (rfl | ⟨k', hk', rfl⟩)
    iterate 3 simp
    by_cases a : Disjoint (U k) (U k')
    · exact .inl a.inter_eq
    · exact .inr ⟨k', hk', by rw [show U k = U k' from DoubleCoset.eq_of_not_disjoint a, Set.inter_self]⟩
  · rintro _ (rfl | ⟨k, hk, rfl⟩)
    · rw [Set.indicator_empty']; exact zero_mem _
    refine Good.back (g := 1) (h := k) ?_
    rw [funext (wave_both_eq_wave_mul hk r w)]
    refine good_tensor h E E' hl hl' e (fun κ a y => ?_) (ℓ (π.ρ k x)) _ fun a y b z => ?_
    · rw [← wave_both_eq_wave_mul hk, ← wave_both_eq_wave_mul hk, ← (fix _ ((Level.conj_iff (inv_mem hk)).1 a)).2 (both 1 k y)]
      simp [both, WeightedShifting.toMatrix_one_eq_one, WeightedShifting.mul_assoc, ← WeightedShifting.toMatrix_mul_eq_mul, mul_assoc]
    · rw [one_mul, Set.indicator_apply]
      refine if_ctx_congr (mem_cell h hk a y b z) (fun hz => ?_) fun _ => rfl
      rw [Adm.coef, rep_mul, rep_mul, Adm.move_mem_fixed hk hx _ (lw_mem_grp_of_norm_le h hz), LinearMap.comp_apply, J _ _ _ _ (blocks_blockTriangular h a y b)]

end GeneralLinearForms.LocalBijection.StepLc
