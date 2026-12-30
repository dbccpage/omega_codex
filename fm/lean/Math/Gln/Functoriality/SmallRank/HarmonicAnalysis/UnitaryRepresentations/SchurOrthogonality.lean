import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurLemma
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.RealGroups.Symplectic.WhittakerFunctions
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (σ : URep H)
theorem co_inv (x w : σ.E) (g : H) : σ.co w x g = starRingEnd ℂ (σ.co x w g⁻¹) := by
  rw [URep.co, URep.co, inner_conj_symm, rho_adj, inv_inv]
theorem co_cont (x w : σ.E) : Continuous (σ.co x w) := continuous_const.inner (σ.cont x)
theorem orth (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (h : ∃ u, u ≠ 0 ∧ MemLp (σ.co u u) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ ∀ u u' x y, MemLp (σ.co u u') 2 μ ∧
    ∫ g, σ.co x y g * starRingEnd ℂ (σ.co u u' g) ∂μ = (d : ℂ)⁻¹ * inner ℂ u x * inner ℂ y u' := by
  have := haar_inv_of_right μ
  obtain ⟨u0, h0, h1⟩ := h
  obtain ⟨T0, hT0⟩ := exists_T σ μ u0 ⟨u0, h0, h1⟩
  have hT : ∀ w, ∃ T : σ.E →L[ℂ] Lp ℂ 2 μ, ∀ x, T x =ᵐ[μ] σ.co x w := fun w => exists_T σ μ w ⟨u0, h0, by
    rw [funext (co_inv σ w u0)]
    exact (((memLp_congr_ae (hT0 w)).1 (Lp.memLp _)).comp_measurePreserving (measurePreserving_inv μ)).star⟩
  choose T hT using hT
  have eq : ∀ w g x, T w (σ.ρ g x) = RightRegularL2 μ g (T w x) := fun w g x =>
    Lp.ext ((hT w _).trans (rightRegularL2_matrixCoeff σ μ g x w (hT w x)).symm)
  let I := fun x y u u' => ∫ g, σ.co x y g * starRingEnd ℂ (σ.co u u' g) ∂μ
  have i1 : ∀ x y u u', I x y u u' = inner ℂ (T u' u) (T y x) := fun x y u u' => by
    rw [L2.inner_def]
    refine integral_congr_ae ((hT u' u).mp ((hT y x).mono fun g a b => ?_))
    simp only [a, b, RCLike.inner_apply]
  have i2 : ∀ y u', ∃ β : ℂ, ∀ x u, I x y u u' = β * inner ℂ u x := fun y u' => by
    obtain ⟨β, hβ⟩ := schur_op σ ((ContinuousLinearMap.adjoint (T u')).comp (T y)) fun g x =>
      ext_inner_left ℂ fun z => by
        simp only [ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_right, ← inv_inv g, ← rho_adj,
          ContinuousLinearMap.adjoint_inner_right, eq, eq, ← inner_rightRegularL2_left]
    refine ⟨β, fun x u => ?_⟩
    rw [i1, ← ContinuousLinearMap.adjoint_inner_right, ← inner_smul_right, ← hβ]; rfl
  choose β hβ using i2
  have i3 : ∀ x y u u', I x y u u' = I u' u y x := fun x y u u' => by
    simp only [I]
    rw [← integral_inv_eq_self]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [co_inv σ u u' g, co_inv σ x y g, Complex.conj_conj, mul_comm]
  have n0 : (0 : ℝ) < ‖u0‖ := norm_pos_iff.2 h0
  have t0 : 0 < ‖T u0 u0‖ := norm_pos_iff.2 fun z => by
    have := (hT u0 u0).symm.trans (z ▸ Lp.coeFn_zero ℂ 2 μ)
    have := congrFun ((Continuous.ae_eq_iff_eq μ (co_cont σ u0 u0) continuous_zero).1 this) 1
    exact h0 (by simpa [URep.co] using this)
  refine ⟨‖u0‖ ^ 4 / ‖T u0 u0‖ ^ 2, by positivity, fun u u' x y =>
    ⟨(memLp_congr_ae (hT u' u)).1 (Lp.memLp _), ?_⟩⟩
  have a1 := (hβ u0 u0 u0 u0).symm.trans (i1 _ _ _ _)
  have a2 := (hβ y u' u0 u0).symm.trans ((i3 _ _ _ _).trans (hβ u0 u0 u' y))
  rw [inner_self_eq_norm_sq_to_K] at a1 a2
  rw [inner_self_eq_norm_sq_to_K] at a1
  have n1 : ((‖u0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  refine (hβ y u' x u).trans ?_
  have : β y u' = ((‖T u0 u0‖ : ℝ) : ℂ) ^ 2 / ((‖u0‖ : ℝ) : ℂ) ^ 4 * inner ℂ y u' := by
    change _ * ((‖u0‖ : ℝ) : ℂ) ^ 2 = ((‖T u0 u0‖ : ℝ) : ℂ) ^ 2 at a1
    change _ * ((‖u0‖ : ℝ) : ℂ) ^ 2 = _ at a2
    rw [← a1]; field_simp; linear_combination a2
  rw [this]; push_cast; rw [inv_div]; ring
theorem dense_kFinite_vectors (K : Subgroup H) (hK : IsCompact (K : Set H)) : Dense {u | σ.IsKFiniteVector K u} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let S : Submodule ℂ σ.E :=
    { carrier := {u | σ.IsKFiniteVector K u}
      zero_mem' := kFinite_zero
      add_mem' := fun a b => by simpa using kFinite_smul_add 1 a b
      smul_mem' := fun c _ a => by simpa using kFinite_smul_add c a kFinite_zero }
  change Dense (S : Set σ.E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  let κ := normalizedHaar K univ
  have cy : Continuous fun k : K => σ.ρ k y := (σ.cont y).comp continuous_subtype_val
  have it : ∀ {X : Type} [NormedAddCommGroup X] {f : K → X}, Continuous f → Integrable f κ := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have is : ∀ {a : K → ℂ}, Continuous a → Integrable (fun k => a k • σ.ρ k y) κ := fun h => it (h.smul cy)
  let f : K → ℂ := fun k => inner ℂ y (σ.ρ k y)
  have cf : Continuous f := continuous_const.inner cy
  have key : ∀ e > (0 : ℝ), ∫ k, ‖f k‖ ^ 2 ∂κ ≤ e * ‖y‖ ^ 2 := fun e he => by
    obtain ⟨α, a1, a2, a3⟩ := peterWeylDensity_holds K (fun k => starRingEnd ℂ (f k)) (Complex.continuous_conj.comp cf) e he
    let W := Submodule.span ℂ (range fun p : K × K => fun k => α (p.1 * k * p.2))
    have cW : ∀ w ∈ W, Continuous w := fun w hw => Submodule.span_induction (p := fun w _ => Continuous w)
      (by rintro _ ⟨p, rfl⟩; fun_prop) continuous_zero (fun _ _ _ _ => Continuous.add)
      (fun c _ _ h => h.const_smul c) hw
    let L : W →ₗ[ℂ] σ.E :=
      { toFun := fun w => ∫ k, w.1 k • σ.ρ k y ∂κ
        map_add' := fun a b => by
          rw [← integral_add (is (cW _ a.2)) (is (cW _ b.2))]; simp [add_smul]
        map_smul' := fun c a => by simp [mul_smul, integral_smul] }
    have m : (∫ k, α k • σ.ρ k y ∂κ) ∈ S := by
      refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range L) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨⟨_, Submodule.subset_span ⟨((⟨k, hk⟩ : K)⁻¹, 1), rfl⟩⟩, ?_⟩
      change ∫ j : K, α ((⟨k, hk⟩ : K)⁻¹ * j * 1) • σ.ρ j y ∂κ = rL σ k _
      rw [← (rL σ k).integral_comp_comm (is a1), ← integral_mul_left_eq_self _ (⟨k, hk⟩ : K)]
      simp [rL]
    have z := (Submodule.mem_orthogonal' _ _).1 hy _ m
    rw [← integral_inner (is a1)] at z
    simp only [inner_smul_right] at z
    have e1 : ((∫ k, ‖f k‖ ^ 2 ∂κ : ℝ) : ℂ) = ∫ k, (starRingEnd ℂ (f k) - α k) * f k ∂κ := by
      simp only [sub_mul]
      rw [integral_sub (f := fun k => starRingEnd ℂ (f k) * f k) (g := fun k => α k * f k)
        (it ((Complex.continuous_conj.comp cf).mul cf)) (it (a1.mul cf)), z, sub_zero,
        ← integral_complex_ofReal]
      simp [Complex.conj_mul']
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e1]
    refine (norm_integral_le_of_norm_le_const (C := e * ‖y‖ ^ 2) (ae_of_all _ fun k => ?_)).trans (by simp)
    rw [norm_mul]
    exact mul_le_mul (a2 k).le ((norm_inner_le_norm _ _).trans (by simp [sq])) (norm_nonneg _) he.le
  by_contra h0
  have p : 0 < ∫ k, ‖f k‖ ^ 2 ∂κ := (cf.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (.of_compactSpace _) (fun _ => sq_nonneg _) (x := 1) (by simpa [f] using h0)
  have n0 : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have := key ((∫ k, ‖f k‖ ^ 2 ∂κ) / ‖y‖ ^ 2 / 2) (by positivity)
  rw [div_right_comm, div_mul_cancel₀ _ n0.ne'] at this
  linarith
theorem inSchurOrth : InSchurOrth := fun _ _ _ _ _ _ _ _ _ μ _ _ σ => ⟨orth σ μ, dense_kFinite_vectors σ⟩
end WhittakerFunctionals
