import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.StabiliserSection
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitZetaContinuation.IntegrandSupport
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalConvergence
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.EntryBoundsBallVolumes
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

def rot (n r : ℕ) (h : r ≤ n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun k : Fin n => if hk : k.val < n - r then (⟨k.val + r, by omega⟩ : Fin n) else ⟨k.val - (n - r), by omega⟩)
    (by
      rw [← Finite.injective_iff_bijective]
      intro a b hab
      simp only at hab
      split_ifs at hab with h1 h2 h2 <;> simp only [Fin.ext_iff] at hab <;> exact Fin.ext (by omega))

theorem rot_val (n r : ℕ) (h : r ≤ n) (k : Fin n) :
    ((rot n r h) k).val = if k.val < n - r then k.val + r else k.val - (n - r) := by
  simp only [rot, Equiv.ofBijective_apply]
  split_ifs <;> rfl

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QS G)

theorem det_splitBlockSectionMatrix {n r j : ℕ} (hr : r ≤ j) (hj : j < n) (X : Fin (j - r) × Fin r → Q.x.K)
    (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) :
    (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0)).det = 1 := by
  have h : r ≤ n := by omega
  rw [← det_submatrix_equiv_self (rot n r h)]
  rw [det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    simp [QS.splitBlockSectionMatrix]
  · intro a b hab
    have hab' : b.val < a.val := hab
    have ha := rot_val n r h a
    have hb := rot_val n r h b
    simp only [Matrix.submatrix_apply, QS.splitBlockSectionMatrix, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 h5
    all_goals first
      | rfl
      | (exfalso; have := congrArg Fin.val h1; split_ifs at ha hb <;> omega)
      | (exfalso; split_ifs at ha hb <;> omega)


theorem det_upperRightUnipotent {n r j : ℕ} (hr : r ≤ j) (z : Fin r × Fin (n - j - 1) → Q.x.K) : (Q.nZS n r j z).det = 1 := by
  rw [det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    simp [QS.nZS]
  · intro a b hab
    have hab' : b.val < a.val := hab
    simp only [QS.nZS, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd (congrArg Fin.val h1) (by omega)
    · exfalso; omega
    · rfl

theorem det_factoredUnipotentSection {n r j : ℕ} (hr : r ≤ j) (hj : j < n) (X : Fin (j - r) × Fin r → Q.x.K)
    (yd : QL.TYd n r j → Q.x.K) (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    (Q.factoredUnipotentSection n r j X yd yk z).det = 1 := by
  rw [QS.factoredUnipotentSection, det_mul, det_splitBlockSectionMatrix Q hr hj, det_upperRightUnipotent Q hr, one_mul]

theorem det_upperLeftEmbed {n l r : ℕ} (U : QL.Tri l → Q.x.K) : (upperLeftBlockEmbed n (Q.upperLeftEmbedSplit l r (Q.uT U))).det = 1 := by
  rw [det_of_upperTriangular]
  · refine Finset.prod_eq_one fun a _ => ?_
    simp [upperLeftBlockEmbed, QS.upperLeftEmbedSplit, QS.uT]
  · intro a b hab
    have hab' : b.val < a.val := hab
    simp only [upperLeftBlockEmbed, QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | (exfalso; simp only [Fin.ext_iff, Fin.lt_def] at *; omega)

theorem det_upperLeftBlockEmbed₂ {n r : ℕ} (h : r ≤ n) (a : Matrix (Fin r) (Fin r) Q.x.K) : (upperLeftBlockEmbed n a).det = a.det := by
  rw [upperLeftBlockEmbed_eq_lowerBlockMatrix h, BB, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one]

theorem det_lowerLeftUnipotent {n r : ℕ} (h : r ≤ n) (X : Fin (n - r) → Fin r → Q.y.K) : (Q.sX n r X).det = 1 := by
  rw [orbitPoint_eq_lowerBlockMatrix Q h, BB, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]; simp

theorem continuous_splitBlockSectionMatrix {n r j : ℕ} : Continuous fun q : (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (QL.TYk n r j → Q.x.K)) =>
    Q.splitBlockSectionMatrix n r j q.1 q.2.1 q.2.2 (fun _ => 0) := by
  refine continuous_matrix fun i c => ?_
  simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_upperRightUnipotent {n r j : ℕ} : Continuous fun z : Fin r × Fin (n - j - 1) → Q.x.K => Q.nZS n r j z := by
  refine continuous_matrix fun i c => ?_
  simp only [QS.nZS, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_unitriangular {l : ℕ} : Continuous fun U : QL.Tri l → Q.x.K => Q.uT U := by
  refine continuous_matrix fun i c => ?_
  simp only [QS.uT, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem cont_upperLeftEmbed {l r : ℕ} : Continuous fun M : Matrix (Fin l) (Fin l) Q.x.K => Q.upperLeftEmbedSplit l r M := by
  refine continuous_matrix fun i c => ?_
  simp only [QS.upperLeftEmbedSplit, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_upperLeftBlockEmbed {n r : ℕ} : Continuous fun a : Matrix (Fin r) (Fin r) Q.x.K => (upperLeftBlockEmbed n a : Matrix (Fin n) (Fin n) Q.x.K) := by
  refine continuous_matrix fun i c => ?_
  simp only [upperLeftBlockEmbed, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem phi_cont {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ)
    (s₀ : Matrix (Fin n) (Fin n) Q.x.K) (hs : IsUnit s₀.det) : ContinuousAt Φ s₀ := by
  obtain ⟨⟨V, hV, hf⟩, -, -⟩ := hΦ
  have ht' : s₀⁻¹ * s₀ = 1 := Matrix.nonsing_inv_mul _ hs
  have h1 : ∀ᶠ s in 𝓝 s₀, s₀⁻¹ * s ∈ V :=
    ((continuous_const.matrix_mul continuous_id).continuousAt.preimage_mem_nhds (by simpa [ht'] using hV))
  have h2 : ∀ᶠ s in 𝓝 s₀, (s₀⁻¹ * s).det ≠ 0 :=
    ((continuous_const.matrix_mul continuous_id).matrix_det).continuousAt.eventually_ne (by simp [ht'])
  refine (continuousAt_const (y := Φ s₀)).congr ?_
  filter_upwards [h1, h2] with s ha hb
  have := hf s₀ 1 (s₀⁻¹ * s) (mem_of_mem_nhds hV) ha (by simp) (isUnit_iff_ne_zero.2 hb)
  rw [inv_one, one_mul, ← mul_assoc, Matrix.mul_nonsing_inv _ hs, one_mul] at this
  exact this.symm

end ArtinGaloisProofs.SplitOrbitalConvergence
