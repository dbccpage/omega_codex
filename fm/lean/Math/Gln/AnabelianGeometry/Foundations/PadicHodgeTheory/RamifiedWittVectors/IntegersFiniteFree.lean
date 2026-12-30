import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.PadicIntegersAlgebra
noncomputable section
open Classical
namespace PadicSections.G.LocalIntegersFiniteFree
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalFieldIntegersDefinitions PadicSections.G.LocalIntegersPadicAlgebra

variable {l : ℕ} [hl : Fact l.Prime]

theorem exists_uniform_bound_coords_unitBall (k : FinitePadicSubfield l) : ∃ m : ℕ, ∀ (c : k.1), ‖c‖ ≤ 1 → ∀ i,
    ‖(l : ℚ_[l]) ^ m * (haveI := k.2; Module.finBasis ℚ_[l] k.1).coord i c‖ ≤ 1 := by
  have := k.2
  set b := Module.finBasis ℚ_[l] k.1
  let F : Fin (Module.finrank ℚ_[l] k.1) → (k.1 →L[ℚ_[l]] ℚ_[l]) :=
    fun i => LinearMap.toContinuousLinearMap (b.coord i)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i, ‖F i‖) (by exact_mod_cast hl.out.one_lt : (1 : ℝ) < l)
  refine ⟨m, fun c hc i => ?_⟩
  have h1 : ‖b.coord i c‖ ≤ ∑ j, ‖F j‖ := by
    have e : b.coord i c = F i c := rfl
    rw [e]
    calc ‖F i c‖ ≤ ‖F i‖ * ‖c‖ := (F i).le_opNorm c
      _ ≤ ‖F i‖ := mul_le_of_le_one_right (norm_nonneg _) hc
      _ ≤ ∑ j, ‖F j‖ := Finset.single_le_sum (f := fun j => ‖F j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  rw [norm_mul, Padic.norm_p_pow]
  have hp : (0 : ℝ) < (l : ℝ) ^ m := pow_pos (by exact_mod_cast hl.out.pos) m
  rw [zpow_neg, zpow_natCast]
  calc ((l : ℝ) ^ m)⁻¹ * ‖b.coord i c‖ ≤ ((l : ℝ) ^ m)⁻¹ * (l : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left (h1.trans hm.le) (inv_nonneg.2 hp.le)
    _ = 1 := inv_mul_cancel₀ hp.ne'


theorem smul_coe (k : FinitePadicSubfield l) (x : ℤ_[l]) (c : LocalFieldIntegerSubring k) :
    (((letI := integersPadicIntAlgebra k; x • c) : LocalFieldIntegerSubring k) : k.1) = (x : ℚ_[l]) • (c : k.1) := by
  let := integersPadicIntAlgebra k
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

theorem norm_le_one_of_integers {k : FinitePadicSubfield l} (c : LocalFieldIntegerSubring k) : ‖(c : k.1)‖ ≤ 1 := c.2

def bm (k : FinitePadicSubfield l) : ℕ := Classical.choose (exists_uniform_bound_coords_unitBall k)

def cf (k : FinitePadicSubfield l) (c : LocalFieldIntegerSubring k) (i : Fin (haveI := k.2; Module.finrank ℚ_[l] k.1)) : ℤ_[l] :=
  ⟨(l : ℚ_[l]) ^ bm k * (haveI := k.2; Module.finBasis ℚ_[l] k.1).coord i (c : k.1),
    Classical.choose_spec (exists_uniform_bound_coords_unitBall k) (c : k.1) (norm_le_one_of_integers c) i⟩

theorem coe_scaled_integer_coord (k : FinitePadicSubfield l) (c : LocalFieldIntegerSubring k) (i) :
    ((cf k c i : ℤ_[l]) : ℚ_[l]) = (l : ℚ_[l]) ^ bm k * (haveI := k.2; Module.finBasis ℚ_[l] k.1).coord i (c : k.1) := rfl

theorem integers_free_finite_padicInt : IntegersFreeFiniteOverPadicInt := by
  intro l _ k
  let := integersPadicIntAlgebra k
  have := k.2
  let f : LocalFieldIntegerSubring k →ₗ[ℤ_[l]] (Fin (Module.finrank ℚ_[l] k.1) → ℤ_[l]) :=
    { toFun := fun c => cf k c
      map_add' := fun c d => by
        funext i
        apply Subtype.ext
        rw [Pi.add_apply, PadicInt.coe_add, coe_scaled_integer_coord, coe_scaled_integer_coord, coe_scaled_integer_coord, Subring.coe_add, map_add, mul_add]
      map_smul' := fun x c => by
        funext i
        apply Subtype.ext
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, coe_scaled_integer_coord, coe_scaled_integer_coord, smul_coe,
          map_smul, smul_eq_mul]
        ring }
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    apply (Module.finBasis ℚ_[l] k.1).ext_elem
    intro i
    have h2 := congrArg (fun v => ((v i : ℤ_[l]) : ℚ_[l])) h
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, coe_scaled_integer_coord] at h2
    have hp : (l : ℚ_[l]) ^ bm k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
    exact mul_left_cancel₀ hp h2
  have hfin : Module.Finite ℤ_[l] (LocalFieldIntegerSubring k) := Module.Finite.of_injective f hf
  have htf : Module.IsTorsionFree ℤ_[l] (LocalFieldIntegerSubring k) :=
    Function.Injective.moduleIsTorsionFree f hf (fun r c => f.map_smul r c)
  exact ⟨Module.free_of_finite_type_torsion_free', hfin⟩

end PadicSections.G.LocalIntegersFiniteFree
