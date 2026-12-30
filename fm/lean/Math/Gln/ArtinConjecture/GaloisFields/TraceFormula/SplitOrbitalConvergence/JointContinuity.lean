import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalConvergence.JointDeterminants
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology NNReal ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitalJointIntegrability
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

abbrev SplitSectionParameters (n r j : ℕ) : Type := (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))

def SectionLeftFactor (n r j : ℕ) (a₁ : Matrix (Fin r) (Fin r) Q.x.K) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    Matrix (Fin n) (Fin n) Q.x.K :=
  Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * a₁)
def SectionRightFactor (n r j : ℕ) (a₂ : Matrix (Fin r) (Fin r) Q.x.K) (p : SplitSectionParameters Q n r j) : Matrix (Fin n) (Fin n) Q.x.K :=
  Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n a₂
def sM (n r j : ℕ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    Matrix (Fin n) (Fin n) Q.x.K :=
  (SectionLeftFactor Q n r j a₁ U p)⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) * SectionRightFactor Q n r j a₂ p

theorem factoredOrbitalIntegrand_eq (n r j : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    Q.FactoredOrbitalIntegrand n r j Φ a₁ a₂ U p = Φ (sM Q n r j a₁ a₂ U p) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2) := rfl

theorem det_sectionLeftFactor (n r j : ℕ) (hrn : r ≤ n) (hj : r ≤ j) (a₁ : Matrix (Fin r) (Fin r) Q.x.K) (U : QL.Tri (j + r - n + 1) → Q.x.K)
    (p : SplitSectionParameters Q n r j) : (SectionLeftFactor Q n r j a₁ U p).det = (upperLeftBlockEmbed n a₁).det := by
  rw [SectionLeftFactor, det_mul, factoredUnipotentSection_det Q n r j hj, upperLeftBlockEmbed_mul₄ hrn, det_mul, det_upperLeftBlockEmbed_upperLeftEmbedSplit, one_mul, one_mul]

theorem det_orbitPoint_eq_inverse_mul (n r j : ℕ) (hrn : r ≤ n) (hj : r ≤ j) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (U : QL.Tri (j + r - n + 1) → Q.x.K) (p : SplitSectionParameters Q n r j) :
    (sM Q n r j a₁ a₂ U p).det = Ring.inverse (upperLeftBlockEmbed n a₁).det * (upperLeftBlockEmbed n a₂).det := by
  rw [sM, det_mul, det_mul, det_nonsing_inv, det_sectionLeftFactor Q n r j hrn hj, det_lowerLeftUnipotent_eq_one, SectionRightFactor, det_mul, factoredUnipotentSection_det Q n r j hj,
    mul_one, one_mul]

theorem continuous_splitBlockSectionMatrix_comp {α : Type} [TopologicalSpace α] (n r j : ℕ) {X : α → Fin (j - r) × Fin r → Q.x.K}
    {yd : α → QL.TYd n r j → Q.x.K} {yk : α → QL.TYk n r j → Q.x.K} (hX : Continuous X) (hd : Continuous yd)
    (hk : Continuous yk) : Continuous fun a => Q.splitBlockSectionMatrix n r j (X a) (yd a) (yk a) (fun _ => 0) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [QS.splitBlockSectionMatrix, of_apply]
  split_ifs <;> fun_prop

theorem continuous_upperRightUnipotent_comp {α : Type} [TopologicalSpace α] (n r j : ℕ) {z : α → Fin r × Fin (n - j - 1) → Q.x.K}
    (hz : Continuous z) : Continuous fun a => Q.nZS n r j (z a) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [QS.nZS, of_apply]
  split_ifs <;> fun_prop

theorem factoredUnipotentSection_cont {α : Type} [TopologicalSpace α] (n r j : ℕ) {X : α → Fin (j - r) × Fin r → Q.x.K}
    {yd : α → QL.TYd n r j → Q.x.K} {yk : α → QL.TYk n r j → Q.x.K} {z : α → Fin r × Fin (n - j - 1) → Q.x.K}
    (hX : Continuous X) (hd : Continuous yd) (hk : Continuous yk) (hz : Continuous z) :
    Continuous fun a => Q.factoredUnipotentSection n r j (X a) (yd a) (yk a) (z a) :=
  (continuous_splitBlockSectionMatrix_comp Q n r j hX hd hk).matrix_mul (continuous_upperRightUnipotent_comp Q n r j hz)

theorem continuous_upperLeftBlockEmbed_comp {α : Type} [TopologicalSpace α] {x : LocalCorrespondence.LF} (n r : ℕ) {M : α → Matrix (Fin r) (Fin r) x.K}
    (hM : Continuous M) : Continuous fun a => upperLeftBlockEmbed n (M a) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [upperLeftBlockEmbed, of_apply]
  split_ifs
  · exact (continuous_apply_apply _ _).comp hM
  · fun_prop
  · fun_prop

theorem emb_cont (l r : ℕ) : Continuous fun U : QL.Tri l → Q.x.K => Q.upperLeftEmbedSplit l r (Q.uT U) := by
  refine continuous_pi fun i => continuous_pi fun c => ?_
  simp only [QS.upperLeftEmbedSplit, QS.uT, of_apply]
  split_ifs <;> fun_prop

theorem superdiagChar_continuous (n : ℕ) : Continuous fun u : Matrix (Fin n) (Fin n) Q.x.K => Q.splitOrbitalSuperdiagonalCharacter u := by
  unfold QS.splitOrbitalSuperdiagonalCharacter
  refine continuous_subtype_val.comp (Q.D.cont.comp ?_)
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun c _ => ?_
  split_ifs
  · exact continuous_apply_apply _ _
  · exact continuous_const

theorem continuous_sectionLeftFactor (n r j : ℕ) (a₁ : Matrix (Fin r) (Fin r) Q.x.K) :
    Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j => SectionLeftFactor Q n r j a₁ q.1 q.2 := by
  unfold SectionLeftFactor
  refine (factoredUnipotentSection_cont Q n r j (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).matrix_mul
    (continuous_upperLeftBlockEmbed_comp n r ((emb_cont Q _ r).comp continuous_fst |>.matrix_mul continuous_const))

theorem continuous_orbitPoint (n r j : ℕ) (hrn : r ≤ n) (hj : r ≤ j) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) :
    Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j => sM Q n r j a₁ a₂ q.1 q.2 := by
  have e : ∀ q : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j, sM Q n r j a₁ a₂ q.1 q.2 =
      (Ring.inverse (upperLeftBlockEmbed n a₁).det • (SectionLeftFactor Q n r j a₁ q.1 q.2).adjugate) * Q.sX n r (Q.shiftedIndicatorMatrix n r j) * SectionRightFactor Q n r j a₂ q.2 := by
    intro q; rw [sM, Matrix.inv_def, det_sectionLeftFactor Q n r j hrn hj]
  refine Continuous.congr ?_ (fun q => (e q).symm)
  have h1 : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j => (SectionLeftFactor Q n r j a₁ q.1 q.2).adjugate :=
    (continuous_sectionLeftFactor Q n r j a₁).matrix_adjugate
  have h2 : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j =>
      Ring.inverse (upperLeftBlockEmbed n a₁).det • (SectionLeftFactor Q n r j a₁ q.1 q.2).adjugate := (continuous_const_smul (Ring.inverse (upperLeftBlockEmbed n a₁).det)).comp h1
  have h3 : Continuous fun q : (QL.Tri (j + r - n + 1) → Q.x.K) × SplitSectionParameters Q n r j => SectionRightFactor Q n r j a₂ q.2 := by
    unfold SectionRightFactor
    exact (factoredUnipotentSection_cont Q n r j continuous_const continuous_const (by fun_prop) (by fun_prop)).matrix_mul continuous_const
  exact (h2.matrix_mul continuous_const).matrix_mul h3

end ArtinGaloisProofs.SplitOrbitalJointIntegrability
