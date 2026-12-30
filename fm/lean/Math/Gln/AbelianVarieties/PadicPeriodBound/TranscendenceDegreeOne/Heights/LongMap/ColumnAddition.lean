import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.BoundedSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RiseAndFall
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.CentralMaps

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open JetTheory (NameSampleSpace Ren coord iv nm Loc)
open Ca
namespace Cx
omit [Fact l.Prime]
variable {v : Win c.F} {N : ℕ → ℕ} {σ : Type} [Fintype σ]
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {S : Type} [CommRing S] {j : ℕ}
def r0 (J : ℕ) [NeZero J] (x : ℕ) : LetterRow g δ × Fin J := ((fun _ => none, 0), Fin.ofNat J x)
theorem has_zero_zero_iff_eq_trivial_row {x} {r : LetterRow g δ} : Lt.Has ⟨0, 0, x⟩ r ↔ r = (fun _ => none, 0) := by
  simp [Lt.Has, Prod.ext_iff, funext_iff, and_comm]
theorem tensor_at_trivial_row {J : ℕ} [NeZero J] {C C' : Type} [DecidableEq C] (t : Mx g S) (u : S) (q : C) (x) :
    (tens (J := J) (δ := δ) (C := C') t u).a * single (r0 (g := g) (δ := δ) J x) q (1 : S) = single (r0 J x) q 1 := by
  ext r q'
  by_cases e : q = q'; swap
  · simp [Matrix.mul_apply, single_apply, e]
  subst e
  rw [mul_single_apply_same, mul_one, single_apply]
  split_ifs with h
  · rw [← h.1, tens_base (x := x) (has_zero_zero_iff_eq_trivial_row.2 rfl), Pi.single_eq_same]
  · rw [tens_a]; split_ifs with e
    · exact mul_eq_zero_of_right _ (by_contra fun n => h ⟨Prod.ext (has_zero_zero_iff_eq_trivial_row.1 ((has_iff_of_piMatrix_ne_zero ⟨0, 0, x⟩ r.1.2 n).2 (has_zero_zero_iff_eq_trivial_row.2 (Prod.ext rfl e.2)))).symm e.1.symm, rfl⟩)
    · rfl
def trA (x i j : ℕ) : c.Lp j := fun t => t.elim ⟨1, single (r0 _ x) ((), Fin.ofNat _ i) 1⟩ fun _ => ⟨0, 0⟩
theorem columnAddition_at (x i) (y : TensorCoordinates₂ g δ S) : (trA (c := c) x i j).at y = ⟨1, single (r0 _ x) ((), Fin.ofNat _ i) 1⟩ :=
  Aff.ext (by simp [Lp.at, trA]) (by ext; simp [Lp.at, trA, single_apply])
theorem cov_columnAddition (x i) : Cov (c := c) (trA x i) := ⟨0, .of_forall fun j => ⟨fun t r => by
  cases t <;> simp only [trA, Option.elim, one_apply, single_apply] <;> constructor <;> intro <;> (try split_ifs) <;> simp, fun S _ y => ⟨by rw [columnAddition_at]; exact (Aff.tr _).isUnit, fun t u => by
    rw [columnAddition_at, columnAddition_at]
    exact Aff.ext (by simp) (by simpa [show ∀ C, (tens (J := c.J j) (δ := δ) (C := C) t u).b = 0 from fun _ => rfl] using tensor_at_trivial_row t u _ x)⟩⟩⟩
theorem flatFrame_columnAddition (s : TensorCoordinates₂ g δ ℤ) (x i z o) (u : ∀ᶠ j in c.UU, IsUnit (rd v z o j)) :
    IsConstantInFlatFrames v z o (bA v ℂ fun j => (trA x i j).at s) fun j => bA v K (fun j => (trA x i j).at s) j ⊗ₖ 1 := (u.and (cov_columnAddition x i).choose_spec).mono fun j ⟨u, _, f⟩ => by
  refine ⟨(isUnit_inducedMatrix (f _ s).1).kronecker isUnit_one, u, ?_⟩
  have f' : ∀ (S : Type) [CommRing S] t r, Commute (Aff.map (Int.castRingHom S) ((trA (c := c) x i j).at s)) (tens t r) := fun S _ t r => by
    have := (f S 0).2 t r
    rw [columnAddition_at, columnAddition_at] at this
    rw [at_map, columnAddition_at]; exact this.symm
  rw [kron_map, inducedMatrix_map₃, readingMatrix_eq_sheet]
  refine (Commute.mul_left ?_ (by rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul, mul_one, mul_one])).symm
  rw [← sheetMatrix_C_eq_kronecker_one (ι := FrameProductIndex v) (κ := FrameProductIndex v) (bA v ℂ _), Commute, SemiconjBy, ← shM_mul, ← shM_mul]
  refine sheetMatrix_congr fun σ => ?_
  have := ((f' _ ((c.X j).r (c.eG j σ)⁻¹) ((c.X j).χ (c.eG j σ))).map nH).eq
  rw [show nH (tens _ _) = θ j σ from indexOperator_linear _] at this
  rw [inducedMatrix_map₃, fl, bA, ← mul_kronecker_mul, ← mul_kronecker_mul, ← affineActionMatrix_mul, ← affineActionMatrix_mul, (f' ..).eq]
  exact congrArg (kroneckerMap _ · _) (permutationMatrix_conj (θ_unit j _) this)
end
theorem fil_of (I : c.WindowInRange v) {e s m o} {y : CarrierSpace v e} (t : Thin v e s) (f : Fam e y) (a : Side o fun _ => m) (b : Le' (c := c) 1 (s ·) (m ·)) : Fil e o :=
  ⟨f.1, t.1.mono fun _ a u => a (.inr u), fun i => (div_lim (f' := m) (((th_num I t).and b).mono fun j a => ⟨a.1.2.2.2.1, by have := a.2; rw [pow_one] at this; beta_reduce at this; exact_mod_cast this⟩)).congr'
    ((t.1.and a).mono fun j a => by simp only [a.1 (.inl i), a.2 i, Sum.elim_inl])⟩
end Cx

end TranscendenceDegreeOne.E
