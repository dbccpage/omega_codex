import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace IntegralNeighborhoodOpenness

open B CurveTraceFormula EigenvalueRatioUnit GeometricTowerFields

def NbhdIntP : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E], {x : E | HR.IsIntegralOverPadicInt l x} ∈ nhds (0 : E)

def LiftNbhdP : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (l : ℕ) (S : Set (ValuationSubring K)),
  ∀ V ∈ nhds (1 : HE.GK K),
    ∃ U ∈ nhds (1 : towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)), ∀ u ∈ U, ∃ σ ∈ V, IsRestrictionToTower σ u

theorem open_of (hA : NbhdIntP) (hB : LiftNbhdP) : GeometricTowerFields.OpenKernelsModPrimePower := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hK n R hRc hRi hRl S hSf hS hS3 hSun O _ _ _ _ _
    ι hι hιr ph0 ph hph hfr ρ Φ hLift hKer hCmp hΦ c
  classical
  have hCE : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[l] E).injective
  have hl0 : ((l : E)) ^ c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hta : IsTopologicalAddGroup E := IsModuleTopology.topologicalAddGroup ℚ_[l] E
  have hcs : ContinuousSMul ℚ_[l] E := IsModuleTopology.toContinuousSMul ℚ_[l] E
  have hN : {x : E | HR.IsIntegralOverPadicInt l (x / (l : E) ^ c)} ∈ nhds (0 : E) := by
    have hf : Continuous fun x : E => ((((l : ℚ_[l])) ^ c)⁻¹) • x := continuous_const_smul _
    have he : (fun x : E => ((((l : ℚ_[l])) ^ c)⁻¹) • x) = fun x : E => x / (l : E) ^ c := by
      funext x
      rw [Algebra.smul_def, map_inv₀, map_pow, map_natCast, div_eq_mul_inv, mul_comm]
    rw [he] at hf
    have ht := hf.tendsto (0 : E)
    simp only [zero_div] at ht
    exact ht (hA l E)
  set N0 := {x : E | HR.IsIntegralOverPadicInt l (x / (l : E) ^ c)} with hN0
  have hV : ∀ᶠ σ in nhds (1 : HE.GK K), ∀ i j,
      (R σ : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j ∈ N0 := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have ht : Filter.Tendsto (fun g : HE.GK K => (R g : Matrix (Fin n) (Fin n) E) i j -
        (1 : Matrix (Fin n) (Fin n) E) i j) (nhds 1) (nhds 0) := by
      have := ((hRc i j).sub (continuous_const : Continuous fun _ : HE.GK K => (1 : Matrix (Fin n) (Fin n) E) i j)).tendsto
        (1 : HE.GK K)
      convert this using 2
      all_goals first
        | rfl
        | (show (0 : E) = (R 1 : Matrix (Fin n) (Fin n) E) i j - (1 : Matrix (Fin n) (Fin n) E) i j
           rw [map_one, Units.val_one, sub_self])
    exact ht hN
  obtain ⟨U', hU', hU'V⟩ := hB p K l S _ hV
  let P : (Fin n → O) → Prop := fun x => ∃ w, x = ((l : O) ^ c) • w
  have hPadd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [smul_add]⟩
  have hPneg : ∀ x, P x → P (-x) := by
    rintro x ⟨a, rfl⟩; exact ⟨-a, by rw [smul_neg]⟩
  have hPmap : ∀ (f : (Fin n → O) →ₗ[O] (Fin n → O)) x, P x → P (f x) := by
    rintro f x ⟨a, rfl⟩; exact ⟨f a, by rw [map_smul]⟩
  let U : Subgroup (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) :=
  { carrier := {u | ∀ v, P (ρ u v - v)}
    one_mem' := fun v => ⟨0, by simp⟩
    mul_mem' := by
      intro a b ha hb v
      have : ρ (a * b) v - v = ρ a (ρ b v - v) + (ρ a v - v) := by
        rw [map_mul, Module.End.mul_apply, map_sub]; abel
      rw [this]; exact hPadd _ _ (hPmap _ _ (hb v)) (ha v)
    inv_mem' := by
      intro a ha v
      have h1 : ρ a (ρ a⁻¹ v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have : ρ a⁻¹ v - v = -(ρ a (ρ a⁻¹ v) - ρ a⁻¹ v) := by rw [h1]; abel
      rw [this]; exact hPneg _ (ha _) }
  have hsub : ∀ u ∈ U', ∀ v, P (ρ u v - v) := by
    intro u hu v
    obtain ⟨σ, hσV, hσ⟩ := hU'V u hu
    have hC := hCmp u σ hσ v
    have hy : ∀ i j, ∃ a : O, ι a = ((R σ : Matrix (Fin n) (Fin n) E) i j -
        (1 : Matrix (Fin n) (Fin n) E) i j) / (l : E) ^ c := fun i j => hιr _ (hσV i j)
    choose a ha using hy
    refine ⟨fun i => ∑ j, a i j * v j, ?_⟩
    funext i
    apply hι
    have hCi := congrFun hC i
    simp only [Matrix.mulVec, dotProduct] at hCi
    have h1 : ∑ j, (1 : Matrix (Fin n) (Fin n) E) i j * ι (v j) = ι (v i) := by
      have := congrFun (Matrix.one_mulVec (fun j => ι (v j))) i
      simpa [Matrix.mulVec, dotProduct] using this
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum, map_pow, map_natCast,
      hCi, ← h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ha]
    field_simp
  refine ⟨U, Subgroup.isOpen_of_mem_nhds U (Filter.mem_of_superset hU' (fun u hu => hsub u hu)), ?_⟩
  intro u hu v
  obtain ⟨w, hw⟩ := hu v
  rw [hw]
  exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top

theorem nbhdInt : NbhdIntP := by
  intro l _ E _ _ _ _ _
  classical
  letI alg : Algebra ℤ_[l] E := ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom).toAlgebra
  haveI : IsScalarTower ℤ_[l] ℚ_[l] E := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have hInt : ∀ x : E, x ∈ integralClosure ℤ_[l] E → HR.IsIntegralOverPadicInt l x := by
    rintro x ⟨f, hf, hx⟩
    exact ⟨f, hf, by rw [Polynomial.eval_map]; exact hx⟩
  let b := Module.finBasis ℚ_[l] E
  have hy : ∀ i, ∃ y : ℤ_[l], y ≠ 0 ∧ IsIntegral ℤ_[l] (y • b i) := by
    intro i
    have h1 : IsAlgebraic ℚ_[l] (b i) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ℤ_[l] (b i) := (IsFractionRing.isAlgebraic_iff ℤ_[l] ℚ_[l] E).2 h1
    exact h2.exists_integral_multiple
  choose y hy0 hyI using hy
  have hyq : ∀ i, ((y i : ℚ_[l])) ≠ 0 := fun i h => hy0 i (PadicInt.ext h)
  let W : Set E := ⋂ i, (fun x => b.repr x i) ⁻¹' Metric.closedBall 0 ‖((y i : ℚ_[l]))‖
  have hW : IsOpen W := by
    refine isOpen_iInter_of_finite fun i => ?_
    have hc : Continuous fun x : E => b.repr x i :=
      IsModuleTopology.continuous_of_linearMap (b.coord i)
    exact (IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (hyq i))).preimage hc
  have h0W : (0 : E) ∈ W := by simp [W]
  refine Filter.mem_of_superset (hW.mem_nhds h0W) fun x hx => hInt x ?_
  have hx' : ∀ i, ‖b.repr x i‖ ≤ ‖((y i : ℚ_[l]))‖ := by
    intro i
    have := Set.mem_iInter.1 hx i
    simpa [W] using this
  rw [← b.sum_repr x]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  have hz : ‖b.repr x i / (y i : ℚ_[l])‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ (hx' i) (norm_nonneg _)
  let z : ℤ_[l] := ⟨b.repr x i / (y i : ℚ_[l]), hz⟩
  have key : b.repr x i • b i = z • (y i • b i) := by
    rw [← mul_smul, ← IsScalarTower.algebraMap_smul ℚ_[l] (z * y i) (b i)]
    congr 1
    show _ = ((z * y i : ℤ_[l]) : ℚ_[l])
    rw [PadicInt.coe_mul]
    exact (div_mul_cancel₀ _ (hyq i)).symm
  rw [key]
  exact Subalgebra.smul_mem _ (hyI i) z

theorem openKernelsModPrimePower_of_lift (hB : LiftNbhdP) : GeometricTowerFields.OpenKernelsModPrimePower := open_of nbhdInt hB

end IntegralNeighborhoodOpenness
end G
end PadicSections
