import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.BlockSubgroups
import Gln.GaussianModel.AllRanks.CuspForms.LinearSubstitution
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.GlobalCoefficient

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp.Bessel
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open RamanujanBound.Change.Whittaker (tail splice)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {f W : GA n E → ℂ} {k l : Fin n}

def stage (k : ℕ) (f : GA n E → ℂ) (g : GA n E) : ℂ := ∫ y, f (upper (tail k y) * g) * psi (-simple (tail k y)) ∂cell E (Above n)

theorem continuous_tail (k : ℕ) : Continuous (tail (n := n) (R := Adele E) k) := continuous_pi fun p => by unfold tail; split_ifs <;> fun_prop

theorem continuous_integrand (c : Continuous f) (k g) : Continuous fun y : Above n → Adele E => f (upper (tail k y) * g) * psi (-simple (tail k y)) :=
  (c.comp' ((continuous_upper.comp' (continuous_tail k)).mul_const g)).fun_mul (continuous_coe_psi.comp' (continuous_simple.comp' (continuous_tail k)).fun_neg)

theorem continuous_stage (c : IsCusp f) (k) : Continuous (stage k f) := by
  obtain ⟨A, a⟩ := c.bounded
  exact continuous_of_dominated (bound := fun _ => A) (fun g => (continuous_integrand c.1 k g).aestronglyMeasurable)
    (fun _ => .of_forall fun _ => by simpa using a _) (integrable_const _) (.of_forall fun _ => (c.1.comp' (continuous_const_mul _)).mul_const _)

theorem stage_zero : stage 0 f = whittaker 1 f := by
  have (y : Above n → Adele E) : tail 0 y = y := funext fun p => ite_eq_left (Nat.zero_lt_of_lt p.2)
  ext g; simp only [stage, whittaker, this, adeleClassCharacter_apply, map_one, one_mul]

theorem stage_last (f : GA (n + 1) E → ℂ) : stage n f = f := by
  have (y : Above (n + 1) → Adele E) : tail n y = 0 := funext fun p => ite_eq_right (by omega)
  ext g; simp [stage, this]

theorem stage_step (c : Continuous f) (e : l.1 + 1 = k) : stage l f = coeff (stage k f) k (Pi.single l 1) := funext fun g => by
  have i := integrable_cell (continuous_integrand c l g)
  have m : MeasurePreserving (fun p => Sum.elim p.1 p.2 ∘ splice k) ((cell E _).prod (cell E _)) (cell E _) := by
    convert (Whittaker.preserving_comp (volume.restrict (domain E)) (e := splice k) fun p q => by simp only [splice]; grind).comp
      (measurePreserving_sumPiEquivProdPi_symm _) using 1
    rfl
  rw [stage, ← m.map_eq, integral_map m.aemeasurable (m.map_eq.symm ▸ i.1)]
  refine (integral_prod _ (m.integrable_comp_of_integrable i)).trans (congrArg _ (funext fun x => ?_))
  simp only [stage, ← integral_mul_const]
  refine congrArg _ (funext fun y => ?_)
  have := Whittaker.simple_tail (c := 1) (c' := 1) e (fun _ _ => rfl) x y
  simp only [Pi.one_apply, one_mul] at this
  rw [Function.comp_apply, Whittaker.upper_tail e, this, neg_add_rev, coe_psi_add, mul_assoc, mul_assoc]
  simp [dotProduct, Pi.single_apply, apply_ite (algebraMap E (Adele E))]

def Mirabolic (k : Fin n) (W : GA n E → ℂ) : Prop :=
  ∀ γ ∈ block n E (k + 1), Pi.single k 1 ᵥ* γ.1 = Pi.single k 1 → ∀ g, W (global γ * g) = W g

theorem global_column (v) : global (column k v) = column k (rat (F := E) v) := map_column ..

theorem Mirabolic.periodic (w : Mirabolic k W) (g v x) : W (column k (rat v + x) * g) = W (column k x * g) := by
  rw [column_add, mul_assoc, ← global_column, w _ (column_mem_block v) (single_vecMul_column v)]

theorem Mirabolic.coeff_global (w : Mirabolic k W) {γ} (m : γ ∈ block n E k) (ξ g) : coeff W k ξ (global γ * g) = coeff W k (ξ ᵥ* γ.1) g := by
  unfold coeff modes
  rw [← integral_cell_mulVec γ fun v x => by simp [w.periodic, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]]
  refine congrArg _ (funext fun x => ?_)
  beta_reduce
  rw [← mul_assoc, ← block_mul_column (map_mem_block _ m), mul_assoc, w γ (block_mono k.1.le_succ m) (m k le_rfl).1, dotProduct_mulVec, vecMul_global]

theorem mirabolic_stage {f : GA (n + 1) E → ℂ} (c : IsCusp f) (k : Fin (n + 1)) : Mirabolic k (stage k f) := by
  induction k using Fin.reverseInduction with
  | last => exact fun γ _ _ g => by rw [Fin.val_last, stage_last, c.left]
  | cast k h => exact fun γ m e g => by rw [stage_step c.1 (k := k.succ) rfl, h.coeff_global m, e]

theorem Mirabolic.tsum_coeff (w : Mirabolic k W) (c : Continuous W) (g) :
    ∑' ξ, ‖coeff W k ξ g‖ₑ ^ 2 = ∫⁻ x, ‖W (column k x * g)‖ₑ ^ 2 ∂cell E (Fin n) := by
  have t : OnTorus fun x => W (column k x * g) := ⟨c.comp' (continuous_column.mul_const g), w.periodic g⟩
  have := t.parseval t
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.hasSum_ofReal] at this
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), coeff]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) this.summable, this.tsum_eq,
    ofReal_integral_eq_lintegral_ofReal (integrable_cell (t.1.norm.fun_pow 2)) (.of_forall fun _ => sq_nonneg _)]

end Grand.Cusp.Bessel
