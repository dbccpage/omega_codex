import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.DeterminantBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

def SliceUnipotent {N r : ℕ} (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) :
    Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  of fun i j => if i = j then 1 else if h : i < j ∧ ¬ j.val < r ∧ ¬ N - r ≤ i.val then
      (if h' : r ≤ i.val ∧ j.val < N - r then (b.1 ⟨(i, j), h.1, h'.1, h'.2⟩).1 else b.2 ⟨(i, j), h.1, h.2.1, h.2.2, h'⟩) else 0

section U
variable {N r : ℕ} (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
theorem Umat_apply_diag (i : Fin N) : SliceUnipotent c b i i = 1 := by simp [SliceUnipotent]
theorem Umat_apply_of_gt (i j : Fin N) (h : j < i) : SliceUnipotent c b i j = 0 := by
  simp only [SliceUnipotent, of_apply]
  rw [if_neg (fun e => by subst e; exact lt_irrefl _ h), dif_neg (fun h' => lt_asymm h h'.1)]
theorem Umat_eq_zero_of_bottom_row (i j : Fin N) (hi : N - r ≤ i.val) (hij : i ≠ j) : SliceUnipotent c b i j = 0 := by
  simp only [SliceUnipotent, of_apply]
  rw [if_neg hij, dif_neg (fun h' => h'.2.2 hi)]
theorem Umat_eq_zero_of_left_column (i j : Fin N) (hj : j.val < r) (hij : i ≠ j) : SliceUnipotent c b i j = 0 := by
  simp only [SliceUnipotent, of_apply]
  rw [if_neg hij, dif_neg (fun h' => h'.2.1 hj)]
end U

theorem act_mem_symmetricSpace_of_involution (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x) {N : ℕ} (S x : RamanujanSelberg.G k N) (hS : S * S = 1)
    (hSb : g.bar S = S) : g.InAdelicSymmetricSpace (g.act S x) := by
  have hbb : g.bar (g.bar x) = x := Units.ext (by ext i j; simp only [bar_val, Matrix.map_apply, hinv])
  have hm : ∀ p q : RamanujanSelberg.G k N, g.bar (p * q) = g.bar p * g.bar q := fun p q => map_mul _ p q
  have hi : ∀ p : RamanujanSelberg.G k N, g.bar p⁻¹ = (g.bar p)⁻¹ := fun p => map_inv _ p
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act
  rw [hm, hm, hi, hbb, hSb]
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc S S x, hS, one_mul, inv_mul_cancel]

theorem s0_sq {N r : ℕ} (h : 2 * r ≤ N) :
    GlobalChoices.un (adelicSliceBasePoint (k := k) N r) * GlobalChoices.un (adelicSliceBasePoint N r) = 1 := by
  have hs0 : IsUnit (adelicSliceBasePoint (k := k) N r) := isUnit_of_sq (perm_sq h _ (adelicSliceBasePoint_apply h))
  apply Units.ext
  rw [Units.val_mul, unitOfMatrix_val₂ _ hs0, perm_sq h _ (adelicSliceBasePoint_apply h), Units.val_one]

theorem s0_bar (g : GlobalChoices k) {N r : ℕ} (h : 2 * r ≤ N) : g.bar (GlobalChoices.un (adelicSliceBasePoint (k := k) N r)) = GlobalChoices.un (adelicSliceBasePoint N r) := by
  have hs0 : IsUnit (adelicSliceBasePoint (k := k) N r) := isUnit_of_sq (perm_sq h _ (adelicSliceBasePoint_apply h))
  apply Units.ext
  rw [bar_val, unitOfMatrix_val₂ _ hs0]
  ext i j
  rw [Matrix.map_apply, adelicSliceBasePoint_apply h]
  split_ifs <;> simp

theorem ex_of_int {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} (h : ∫ x, f x ∂μ ≠ 0) :
    ∃ x, f x ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  apply h
  rw [show f = fun _ => 0 from funext hc]
  simp

theorem det_ne (w : RamanujanSelberg.Pl k) {r : ℕ} (x : RamanujanSelberg.G k r) : (cpt w x).val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (cpt w x).isUnit).ne_zero

theorem point (g : GlobalChoices k) (hinv : ∀ x, g.c (g.c x) = x)
    (hC2 : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖) {n r : ℕ} (hr : r ∈ Finset.Icc 1 n)
    (a : RamanujanSelberg.G k r) (t : ValuationSlice k) (hsl : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v))
    (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)) (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ)
    (Lv : ℕ) (y : ℕ → ℝ) (hsz : Size g Φf B Lv y)
    (hΦ : Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0) : (y r)⁻¹ ≤ t.Q := by
  obtain ⟨h1r, hrn⟩ := Finset.mem_Icc.mp hr
  have h2r : 2 * r < 2 * n + 1 := by omega
  have hrN : r ≤ 2 * n + 1 := by omega
  have hlow := fun w => act_low g h2r hrN a (SliceUnipotent g.c b) (Umat_apply_diag g.c b) (Umat_apply_of_gt g.c b) (Umat_eq_zero_of_bottom_row g.c b) (Umat_eq_zero_of_left_column g.c b) w
  apply quot_bound g hC2 a t hsl Lv hsz.pos (y r)
  intro T hT hL
  have key := hsz.minor _ (act_mem_symmetricSpace_of_involution g hinv _ _ (s0_sq (by omega)) (s0_bar g (by omega))) hΦ r hrN h1r h2r
    (fun w => by rw [hlow w]; exact det_ne w _) T hT hL
  rwa [Finset.prod_congr rfl (fun w _ => by rw [hlow w])] at key

theorem slMin_of (hC : ArtinGalois.AutomorphicHeckeAnalysis.ConjStd) : ArtinGalois.AutomorphicHeckeAnalysis.SlMin := by
  intro k _ _ g n j hk
  refine ⟨0, fun M₀ _ => ⟨0, fun κ _ l Φa ha M h1 h2 Φf B Lv y hB hdep hsz r hr t ht => ?_⟩⟩
  obtain ⟨hinv, hC2⟩ := hC k g.c g.hc
  obtain ⟨a, ha'⟩ := Function.ne_iff.mp ht
  simp only [Pi.zero_apply] at ha'
  unfold slice at ha'
  split_ifs at ha' with hsl
  · have hH := left_ne_zero_of_mul ha'
    unfold GlobalChoices.H at hH
    obtain ⟨b, hb⟩ := ex_of_int (right_ne_zero_of_mul hH)
    dsimp only at hb
    have hb2 := left_ne_zero_of_mul hb
    rw [Pi.mul_apply] at hb2
    exact point g hinv hC2 hr a t hsl b Φf B Lv y hsz (right_ne_zero_of_mul hb2)
  · exact absurd rfl ha'

end ArtinGaloisProofs.SliceMinorEstimates
