import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.FiniteFields
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.IntegralCoordinates

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one)
open JetModuleSystems.S (one deg_map mulCoeffMatrix_map quasiIso_for_most_places)
open MumfordTateTateForms.LU MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx Rc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ M : ExponentialSizeIndexSets c.b} {e a a₀ q : BoxSides c.b c.V} {v : Win c.F}

theorem ua (G : c.cov.Good e) : MatrixTupleBoxCondition e (ai c) := uniformlySmall_of_forall_small fun i ε p => ((G.1 i ε p).and (integralCoordinate_map_eq_and_height c)).mono fun j ⟨a, z⟩ x y u => le_trans (le_of_eq (by
  beta_reduce; rw [← (z _).1, map_apply, degreeOf_eq_sup, degreeOf_eq_sup, support_map_of_injective _ RingOfIntegers.coe_injective])) (a x y u)
theorem uq (G : c.cov.Good e) : MatrixTupleBoxCondition e (aq v) := fun ε p => (ua G ε p).mono fun j a => by
  rintro _ ⟨i, rfl⟩ x y u; exact (Nat.cast_le.2 (deg_map _ _ _)).trans (a _ ⟨i, rfl⟩ x y u)
theorem deg3 : ∀ᶠ j in c.UU, ∀ i x y u, (ai c j i x y).degreeOf u ≤ c.τ j ^ 3 := by
  obtain ⟨e, h⟩ := c.ex_sd c.V (m := (c.τ · ^ 3)) (i := 1) ((c.τ_pos.and (c.τ_Q 3 1)).mono fun _ a => ⟨pow_pos a.1 _, by have := a.2; simp only [pow_one] at *; omega⟩)
  exact ((ua (c.good e (h.mono fun _ a _ => (a _).ge)) 1 one_pos).and h).mono fun j ⟨a, h⟩ i x y u => by
    have := a _ ⟨i, rfl⟩ x y u; rw [one_mul, h u] at this; exact_mod_cast this
theorem fq : ∀ᶠ v in c.most, Deg v → ∃ s, FiniteFieldLiftData (NodeModuleSystem v) (aq v) (nq v) s := by
  obtain ⟨s, z⟩ := exists_fun_eventually_of_eventually_exists (((nd c).and deg3).mono fun j ⟨a, d⟩ => gridPointOffZeros_holds _ _ _ _ (3 * c.τ j ^ 3) a.2.1 fun x y u => (S.deg_map _ _ _).trans (degreeOf_traceForm_le (fun i x y => d i x y u) x y))
  obtain ⟨C, b⟩ := c.β.small
  have m : ∀ {R : Type} [CommRing R] (f : 𝓞 K →+* R) j p, f (eval (fun u => (s j u : 𝓞 K)) p) = eval (fun u => (s j u : R)) (p.map f) := fun f j p => by
    rw [MvPolynomial.map_eval]; exact congrArg (eval · _) (funext fun _ => map_natCast f _)
  refine (Filter.Eventually.filter_mono (most_le (H := (c.τ · ^ (c.h + 6))) 1 ((c.τ_D (c.h + 6) 1).mono fun _ a => by simp only at a; omega)) (quasiIso_for_most_places (F := cF K) (ι := c.β) (κ := c.β)
    (θ := fun j => (fT (ai c j)).map (eval fun u => (s j u : 𝓞 K))) (C := 3 * (|C| + card c.V * (|C| + 4) + 1)) (c.heightBound_admissible _) (.unit (z.mono fun j z => ?_)) ?_)).mono
    fun v p d => ⟨fun j u => s j u, ((nd c).and d).mono fun j ⟨a, d⟩ => ⟨a.1.map _, ?_⟩, fun _ _ => rfl, UltrafilterModuleSystem.AsymptoticMatrixCondition.nr (S := NodeModuleSystem v) p (.of_eq (.of_forall fun j => ?_))⟩
  · refine (isUnit_iff_isUnit_det _).2 (Ne.isUnit (ne_of_eq_of_ne (congrArg _ ?_) z.2)); ext1; exact m (algebraMap _ K) j _
  · filter_upwards [z, deg3, integralCoordinate_map_eq_and_height c, b, c.H₀_eq, c.τ_pos] with j z d a b h t x y σ
    refine (fHt_T (σ.comp (algebraMap _ _)) d (fun i x y m => (a i).2 m x y σ) z.1 x y).trans ((num (C := C) (h := c.h) t ?_).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))))
    exact (Real.log_le_iff_le_exp (c.β.pos j)).1 (b.trans (h ▸ mul_le_mul_of_nonneg_right (le_abs_self _) (by rw [h]; positivity)))
  · have := Nat.finite_of_card_ne_zero (d.trans_ne (v j).p.2.ne_zero)
    exact ⟨Fintype.ofFinite _, 2 * k - 1, by rw [exponent_add_one_eq_modulus, ← @Nat.card_eq_fintype_card _ (_), d]⟩
  · rw [ev, show fT (aq v j) = _ from (traceForm_map _).symm]; ext1; exact m (ρq v j) j _
theorem hq (h : IsPowerMultipleOfSide v a a₀ q) : FiniteFieldBoxCondition a a₀ q (nq v) ∧ c.cov.Good a₀ := ⟨h.mono fun j h u => ⟨(h u).1.trans (exponent_add_one_eq_modulus j).symm, by rw [(h u).2.1, (h u).1, mul_comm]⟩,
  c.good _ ((h.and (c.τ_sc 3 (i := 1) (by omega) 1)).mono fun j h i => by have := (h.1 (.inl i)).2.2.1; have := h.2; simp only at this; omega)⟩
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} {ρ : ∀ j, 𝓞 K →+* R j} {p : ℕ → ℕ} {t : Mat c.cov.S κ ι}
theorem gt_spec {θ} (r : RepresentsInCoordinates S ρ e p t θ) : gt S ρ e p t = gate S (Cx.mo ρ e θ.1) (Cx.mo ρ e θ.2) := by
  have r' := epsilon_spec (p := RepresentsInCoordinates S ρ e p t) ⟨θ, r⟩
  refine gate_smul_congr r'.2.2.1 r'.2.2.2.1 r.2.2.1 r.2.2.2.1 ((r.2.2.2.2.and r'.2.2.2.2).mono fun j ⟨⟨f, h⟩, f', h'⟩ => ?_)
  simp only [Cx.mo, ← atM_J, ← atM_mul, ← Matrix.map_mul]
  constructor <;> congr 2 <;> ext1 y x <;> refine co_eq c (p := fun z => (_ * _ : Matrix _ _ _) (y.1, z) x) (p' := fun z => (_ * _ : Matrix _ _ _) (y.1, z) x) ?_ y.2 <;>
    rw [co_mul fun a x => (h a x).1, co_mul fun a x => (h' a x).1]
  · rw [← (h y.1 x.2).1 x.1, ← (h' y.1 x.2).1 x.1]; split_ifs <;> ring
  · rw [← (h y.1 x.2).2 x.1, ← (h' y.1 x.2).2 x.1]; ring
end
theorem frobenius_eq_of_finiteFieldLiftData {s} (F : FiniteFieldLiftData (NodeModuleSystem v) (aq v) (nq v) s) (h : IsPowerMultipleOfSide v a a₀ q) (y) : frobeniusPowerSum (ι := ι) v a a₀ q y = Ph (NodeModuleSystem v) a q (aq v) (nq v) y := by
  obtain ⟨h, G⟩ := hq h
  have e₁ : Cx.mo (ρq v) a (oneKroneckerPolynomialMatrix ι (t₁ (ai c) (nq v))) = jP ι a (t₁ (aq v) (nq v)) := funext fun j => by rw [Cx.mo, oneKroneckerPolynomialMatrix, oneKronecker_map, t₁, Matrix.map_pow]; rfl
  have e₂ : Cx.mo (ρq v) a (oneKroneckerPolynomialMatrix ι (t₂ (ai c) (nq v))) = jP ι a (t₂ (aq v) (nq v)) := funext fun j => by rw [Cx.mo, oneKroneckerPolynomialMatrix, oneKronecker_map, t₂, powerMatrix_map]; rfl
  rw [frobeniusPowerSum, gt_spec (θ := (oneKroneckerPolynomialMatrix ι (t₁ (ai c) (nq v)), oneKroneckerPolynomialMatrix ι (t₂ (ai c) (nq v)))) ⟨small_oneKroneckerPolynomialMatrix (h.sm (ua G)).1 ι, small_oneKroneckerPolynomialMatrix (h.sm (ua G)).2.1 ι, e₁ ▸ F.q₁ h (uq G) ι, e₂ ▸ F.q₂ h (uq G) ι,
    (nd c).mono fun j z => ⟨c.cov.h j ^ nq v j, fun a x => ⟨fun i => ?_, fun i => ?_⟩⟩⟩, e₁, e₂]
  · by_cases o : a = i <;> simp only [kroneckerMap_apply, one_apply, o, if_true, if_false, one_mul, zero_mul]
    exacts [(z.2.2.2 _ x).1, by simp [yo]]
  · by_cases o : a = i <;> simp only [kroneckerMap_apply, one_apply, o, if_true, if_false, one_mul, zero_mul, mul_one, mul_zero]
    exacts [by rw [← exponent_add_one_eq_modulus j]; exact (z.2.2.2 _ x).2, by simp [yo]]
theorem st_iff {𝒜 y} : St (ι := ι) (NodeModuleSystem v) (ρq v) e 𝒜 y ↔ (NodeModuleSystem v).Mod e y ∧ Fa (NodeModuleSystem v) (fun j i => aq v j (some i)) (JetModuleFamily _ e) y ∧ SecondStabilityOnCover (NodeModuleSystem v) 𝒜 y :=
  and_congr_right' (and_congr_left' ⟨fun h => h.span ((integralCoordinate_map_eq_and_height c).mono fun j z => by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨i, _, (z _).1, rfl⟩), fun h => Into.span h ((integralCoordinate_map_eq_and_height c).mono fun j z => by
    rintro _ ⟨i, θ, o, rfl⟩
    obtain rfl : θ = ai c j (some i) := Matrix.map_injective (integralInclusion_injective c) (o.trans (z _).1.symm)
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)⟩)
variable {ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (v j).k}
variable {Y : PolynomialModuleFamily (fun j => (v j).k) c.V ν} (hY : ∀ j p, Y j (p.map (ρq v j)) = ψ j (yS c j p))
include hY
theorem cyclicModule_eq_comp (w : Mat _ ν μ) : cy e ψ ι w = cY ι e (fun j x => ψ j (fS j x)) Y w := by
  funext j y x; rw [coverCyclicMatrix_apply, (Y_mon hY j _).1, ← map_mul, ← ap_eq, cy, (Y_mon hY j _).2]; rfl

end TranscendenceDegreeOne.E.Lf
