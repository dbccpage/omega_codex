import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.AlgebraicIntegerSize

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms.LU UltrafilterModuleSystem MumfordTateTateForms.AW
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {w : ℕ → Ax → PS n K} {o : BoxSides c.b (Fin n)} {m s M : ℕ → ℕ} {et H : ℕ → ℝ} {v : Win c.F} {e : BoxSides c.b c.V} {Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)} {h : c.IntegralMapPair}
theorem int_sc {t : Mat (fun _ => K) κ ι} (a : ∀ᶠ j in c.UU, ∃ D : ℕ, D ≠ 0 ∧ ∀ y x, MumfordTateTateForms.IsSmallAlgebraicInteger (Real.exp (H j)) (D * (t j y x : ℂ))) :
    ∃ (θ : Mat (fun _ => 𝓞 K) κ ι) (d : ℕ → K), ∀ᶠ j in c.UU, d j ≠ 0 ∧ PeriodBoundConeSystems.up (θ j) = d j • t j ∧ HasEntriesOfHouseLe (H j) (θ j) := by
  have h := (a.mono fun j ⟨D, p, a⟩ => show ∃ f : Matrix (κ.ι j) (ι.ι j) (𝓞 K) × K, f.2 ≠ 0 ∧ PeriodBoundConeSystems.up f.1 = f.2 • t j ∧ HasEntriesOfHouseLe (H j) f.1 by
    choose u a b using fun y x => exists_ringOfIntegers_and_conjugates_le (x := (D : K) * t j y x) (by simpa using a y x)
    exact ⟨(u, D), Nat.cast_ne_zero.2 p, Matrix.ext a, fun y x σ => a y x ▸ b y x σ⟩)
  let r := fun j (f : Matrix (κ.ι j) (ι.ι j) (𝓞 K) × K) => f.2 ≠ 0 ∧ PeriodBoundConeSystems.up f.1 = f.2 • t j ∧ HasEntriesOfHouseLe (H j) f.1
  exact ⟨fun j => (epsilon (r j)).1, fun j => (epsilon (r j)).2, h.mono fun j => epsilon_spec (p := r j)⟩
theorem op_sc {t t' : Mat (fun _ => K) κ ι} {d : ℕ → K} (q : c.S.AsymptoticMatrixCondition t) (a : ∀ᶠ j in c.UU, d j ≠ 0 ∧ t' j = d j • t j) : c.S.AsymptoticMatrixCondition t' ∧ c.S.op t' = c.S.op t := by
  have p : c.S.AsymptoticMatrixCondition fun j => d j • t j := q.of_rk (a.mono fun j a => by simpa [smul_smul, a.1] using c.S.rk_smul (j := j) (d j • t j) (d j)⁻¹)
  have n : c.S.AreNearMatrices (fun j => d j • t j) t' := UltrafilterModuleSystem.AreNearMatrices.of_eq (a.mono fun _ a => a.2.symm)
  exact ⟨p.nr n, ((moduleSystemLawsStatement_holds _ _ _ c.S).op_nr _ _ p n).trans ((moduleSystemLawsStatement_holds _ _ _ c.S).op_smul _ _ p).2⟩
theorem small_mul_zero {B : ℝ} {D : ℂ} : MumfordTateTateForms.IsSmallAlgebraicInteger (Real.exp B) (D * (0 : K)) := by simpa [MumfordTateTateForms.IsSmallAlgebraicInteger] using ⟨isIntegral_zero, (Real.exp_pos B).le⟩
theorem small_coeff_mul_monomial {B B' : ℝ} {D : ℂ} {F : PS n K} {y a : Fin n →₀ ℕ} (h : MumfordTateTateForms.IsSmallAlgebraicInteger (Real.exp B) (D * MvPowerSeries.coeff (y - a) (toC F))) (l : B ≤ B') :
    MumfordTateTateForms.IsSmallAlgebraicInteger (Real.exp B') (D * (MvPowerSeries.coeff y (F * .monomial a 1) : K)) := by
  rw [MvPowerSeries.coeff_mul_monomial]
  split_ifs
  · rw [mul_one]; exact ⟨h.1, fun σ => (h.2 σ).trans (Real.exp_le_exp.2 l)⟩
  · exact small_mul_zero
theorem both_hom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (j) : (both v R h j).map f = both v R' h j := by
  ext x y
  rw [both, both, map_apply, kroneckerMap_apply, kroneckerMap_apply, map_mul, ← permutationMatrix_map f, ← map_apply (f := f) (M := tq v j _), affineActionMatrix_map]
  exact congrArg (_ * tq v j · _ _) (Aff.ext (Matrix.ext fun _ _ => map_intCast f _) (Matrix.map_zero _ f.map_zero))
theorem quasiInvertible_both_of_unimodular (u : IntegralMapPairCondition h) : c.S.AsymptoticMatrixCondition (both v K h) := UltrafilterModuleSystem.AsymptoticMatrixCondition.left (.refl _) (u.mono fun j u => by
  obtain ⟨t, e⟩ := (isUnit_affineActionMatrix (v := v) (((u false).1.map (Int.castRingHom K).mapMatrix).map Aff.lin)).exists_left_inv
  obtain ⟨t', e'⟩ := (isUnit_permutationMatrix (R := K) (c := c) (.lin ((h true j).map (↑)))).exists_left_inv
  exact ⟨t' ⊗ₖ t, by rw [both, ← mul_kronecker_mul, e', ← one_kronecker_one]; exact congrArg _ e⟩)
theorem hs_kron {ι κ ν : Type} [DecidableEq ν] {a a' : ℝ} {θ : Matrix κ ι (𝓞 K)} (h : HasEntriesOfHouseLe a θ) (l : a ≤ a') : HasEntriesOfHouseLe a' (θ ⊗ₖ (1 : Matrix ν ν (𝓞 K))) := fun x y σ => by
  rw [kroneckerMap_apply, one_apply]
  split_ifs
  · exact (mul_one (θ _ _)).symm ▸ (h _ _ σ).trans (Real.exp_le_exp.2 l)
  · simpa using (Real.exp_pos _).le
theorem littleO_of_eventually_le {f f' : ℕ → ℝ} (p : ∀ j, 0 ≤ f j) (C : ℝ) (h : ∀ᶠ j in c.UU, f j * c.τ j ≤ C * f' j ∧ 0 < f' j) : Lil c.b f f' :=
  squeeze_zero' (h.mono fun j a => div_nonneg (p j) a.2.le) ((h.and c.τ_pos).mono fun _ a => (div_le_div_iff₀ a.1.2 (Nat.cast_pos.2 a.2)).2 a.1.1)
    ((tendsto_natCast_atTop_atTop.comp c.τ_top).const_div_atTop C)
theorem θ_unit (j σ) : IsUnit (θ (c := c) j σ) := isUnit_iff_exists.2 ⟨tens ((c.X j).r (c.eG j σ)) ((c.X j).χ (c.eG j σ)⁻¹), by
  constructor <;> rw [θ, ← tens_mul, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, map_one, tens_one]⟩
theorem sheetMatrix_C_eq_kronecker_one (t : ComplexMatrixFamily κ ι) (j) : shM o (fun j _ => (t j).map MvPowerSeries.C) j = t j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) := by
  ext y x
  rw [shM, map_apply, show jm _ _ = _ from jetHom_C _ _]; simp [one_apply, Prod.ext_iff (x := y.2), ite_and]
variable (hC : 2 * c.h ≤ c.C) (I : c.WindowInRange v) (T : Thin v e s)
include I T
theorem Thin.ge : ∀ᶠ j in c.UU, c.τ j ^ c.C ≤ s j ∧ c.wt (Rc.pw v 1) j * c.τ j ≤ s j ∧ 1 ≤ c.τ j := by
  filter_upwards [T.2.1, I.wt, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0, c.τ_pos] with j a b p q
  have a : c.wt (Rc.pw v 1) j * c.τ j ^ c.C ≤ s j := by exact_mod_cast a
  exact ⟨(Nat.le_mul_of_pos_left _ (b.1 ▸ mul_pos (pow_pos (v j).p.2.pos _) p)).trans a, (Nat.mul_le_mul_left _ (Nat.le_self_pow c.C_pos.ne' _)).trans a, q⟩
include hC
theorem Thin.good : c.cov.Good e := c.good e ((T.1.and (T.ge I)).mono fun j a i =>
  ((Nat.pow_le_pow_right a.2.2.2 (by have := c.CE.2.2.1; omega)).trans a.2.1).trans_eq (a.1 (.inl i)).symm)
theorem Thin.H₀ : ∀ᶠ j in c.UU, c.b.H₀ j ^ 2 ≤ s j := ((T.ge I).and c.H₀_sq).mono fun _ a => a.2.trans_le (Nat.cast_le.2 ((Nat.pow_le_pow_right a.1.2.2 hC).trans a.1.1))
end Cx

end TranscendenceDegreeOne.E
