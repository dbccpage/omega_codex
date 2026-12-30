import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.RightChangeOfVariables
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem factoredUnipotentSection_super (n r j : ℕ) (hrj : r < j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) (i c : Fin n) (hic : i.val + 1 = c.val) :
    Q.factoredUnipotentSection n r j X yd yk z i c = Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c := by
  unfold QS.factoredUnipotentSection
  rw [Matrix.mul_apply, Finset.sum_eq_single c]
  · simp [QS.nZS]
  · intro b _ hb
    simp only [QS.nZS, Matrix.of_apply, if_neg hb]
    by_cases h : b.val < r ∧ j + 1 ≤ c.val
    · rw [dif_pos h]
      simp only [QS.splitBlockSectionMatrix, Matrix.of_apply]
      rw [if_neg (fun e => by rw [e] at hic; omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), zero_mul]
    · rw [dif_neg h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem psiS_factoredUnipotentSection (n r j : ℕ) (hrj : r < j) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk : QL.TYk n r j → Q.x.K) (z : Fin r × Fin (n - j - 1) → Q.x.K) :
    Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r j X yd yk z) = Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0)) := by
  unfold QS.splitOrbitalSuperdiagonalCharacter
  have e : (∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then Q.factoredUnipotentSection n r j X yd yk z i c else 0) =
      ∑ i : Fin n, ∑ c : Fin n, if i.val + 1 = c.val then Q.splitBlockSectionMatrix n r j X yd yk (fun _ => 0) i c else 0 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by
      split_ifs with hic
      · exact factoredUnipotentSection_super Q n r j hrj X yd yk z i c hic
      · rfl
  rw [e]

theorem det_upperLeftEmbedSplit_uT (l r : ℕ) (U : QL.Tri l → Q.x.K) : (Q.upperLeftEmbedSplit l r (Q.uT U)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro i c hci
    simp only [QS.upperLeftEmbedSplit, QS.uT, Matrix.of_apply]
    have hci' : c.val < i.val := hci
    split_ifs <;> first
      | rfl
      | (exfalso; simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at *; omega)

def cornerG (l r : ℕ) (U : QL.Tri l → Q.x.K) (g : Q.x.G r) : Q.x.G r :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Q.upperLeftEmbedSplit l r (Q.uT U) * g.val)
    (by rw [det_mul, det_upperLeftEmbedSplit_uT, one_mul]; exact Matrix.GeneralLinearGroup.det_ne_zero g)

def mergeZ {n r j : ℕ} (z : Fin r × Fin (n - j - 1) → Q.x.K) (ζ : Fin r → Q.x.K) :
    Fin r × Fin (n - (j - 1) - 1) → Q.x.K := fun q =>
  if h : q.2.val = 0 then ζ q.1 else z (q.1, ⟨q.2.val - 1, by have := q.2.isLt; omega⟩)

theorem cornerG_val (l r : ℕ) (U : QL.Tri l → Q.x.K) (g : Q.x.G r) :
    (cornerG Q l r U g).val = Q.upperLeftEmbedSplit l r (Q.uT U) * g.val := rfl

theorem redR_matrix (n r j : ℕ) (hrj : r < j) (hjn : j < n) (X : Fin (j - r) × Fin r → Q.x.K) (yd : QL.TYd n r j → Q.x.K)
    (yk1 yk2 : QL.TYk n r j → Q.x.K) (z1 z2 : Fin r × Fin (n - j - 1) → Q.x.K) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (S : Matrix (Fin n) (Fin n) Q.x.K) (w1 w2 : Fin r → Q.x.K) :
    (upperUnipotentColumn n r j w1)⁻¹ * ((Q.factoredUnipotentSection n r j X yd yk1 z1 * upperLeftBlockEmbed n a₁)⁻¹ * S * (Q.factoredUnipotentSection n r j 0 0 yk2 z2 * upperLeftBlockEmbed n a₂)) *
        upperUnipotentColumn n r j w2 =
      (Q.splitBlockSectionMatrix n r j X yd yk1 (fun _ => 0) * Q.nZS n r (j - 1) (mergeZ Q z1 (a₁ *ᵥ w1)) * upperLeftBlockEmbed n a₁)⁻¹ * S *
        (Q.splitBlockSectionMatrix n r j 0 0 yk2 (fun _ => 0) * Q.nZS n r (j - 1) (mergeZ Q z2 (a₂ *ᵥ w2)) * upperLeftBlockEmbed n a₂) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have m1 : Q.factoredUnipotentSection n r (j' + 1) X yd yk1 z1 * upperLeftBlockEmbed n a₁ * upperUnipotentColumn n r (j' + 1) w1 =
      Q.splitBlockSectionMatrix n r (j' + 1) X yd yk1 (fun _ => 0) * Q.nZS n r j' (mergeZ Q z1 (a₁ *ᵥ w1)) * upperLeftBlockEmbed n a₁ := by
    rw [mul_assoc, upperLeftBlockEmbed_mul_unipotentCol n r (j' + 1) (by omega) (by omega), ← mul_assoc, QS.factoredUnipotentSection, mul_assoc _ (Q.nZS _ _ _ _),
      upperRightUnipotent_mul_unipotentCol Q n r j' (by omega) (by omega)]
    rfl
  have m2 : Q.factoredUnipotentSection n r (j' + 1) 0 0 yk2 z2 * upperLeftBlockEmbed n a₂ * upperUnipotentColumn n r (j' + 1) w2 =
      Q.splitBlockSectionMatrix n r (j' + 1) 0 0 yk2 (fun _ => 0) * Q.nZS n r j' (mergeZ Q z2 (a₂ *ᵥ w2)) * upperLeftBlockEmbed n a₂ := by
    rw [mul_assoc, upperLeftBlockEmbed_mul_unipotentCol n r (j' + 1) (by omega) (by omega), ← mul_assoc, QS.factoredUnipotentSection, mul_assoc _ (Q.nZS _ _ _ _),
      upperRightUnipotent_mul_unipotentCol Q n r j' (by omega) (by omega)]
    rfl
  show _ = (Q.splitBlockSectionMatrix n r (j' + 1) X yd yk1 (fun _ => 0) * Q.nZS n r j' (mergeZ Q z1 (a₁ *ᵥ w1)) * upperLeftBlockEmbed n a₁)⁻¹ * S *
    (Q.splitBlockSectionMatrix n r (j' + 1) 0 0 yk2 (fun _ => 0) * Q.nZS n r j' (mergeZ Q z2 (a₂ *ᵥ w2)) * upperLeftBlockEmbed n a₂)
  rw [← m1, ← m2, Matrix.mul_inv_rev (Q.factoredUnipotentSection n r (j' + 1) X yd yk1 z1 * upperLeftBlockEmbed n a₁)]
  simp only [Matrix.mul_assoc]

def mergeP {n r j : ℕ} (p : (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) ×
    (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K)))))
    (ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K)) : MixedParameterSpace Q n r j :=
  (p.1, (p.2.1, ((p.2.2.1.1, mergeZ Q p.2.2.1.2 ζ.1), (p.2.2.2.1, mergeZ Q p.2.2.2.2 ζ.2))))

theorem redR_fibre (n r j : ℕ) (hrj : r < j) (hjn : j < n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (g₁ g₂ : Q.x.G r) (U : QL.Tri (j + r - n + 1) → Q.x.K)
    (p : (Fin (j - r) × Fin r → Q.x.K) × ((QL.TYd n r j → Q.x.K) × (((QL.TYk n r j → Q.x.K) ×
      (Fin r × Fin (n - j - 1) → Q.x.K)) × ((QL.TYk n r j → Q.x.K) × (Fin r × Fin (n - j - 1) → Q.x.K))))) :
    Q.FactoredOrbitalIntegrand n r j (PhiEtaP Q n r j Φ η) g₁.val g₂.val U p =
      ∫ ζ, SR Q n r j η g₁.val g₂.val U ζ.1 ζ.2 * MixedIntegrand Q n r j Φ g₁.val g₂.val U (mergeP Q p ζ) ∂muP Q.D r := by
  unfold QS.FactoredOrbitalIntegrand PhiEtaP
  rw [psiS_factoredUnipotentSection Q n r j hrj, psiS_factoredUnipotentSection Q n r j hrj]
  have e : ∀ z : (Fin r → Q.x.K) × (Fin r → Q.x.K),
      Φ ((upperUnipotentColumn n r j z.1)⁻¹ * ((Q.factoredUnipotentSection n r j p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 *
        upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
          (Q.factoredUnipotentSection n r j 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * upperUnipotentColumn n r j z.2) =
      (fun ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K) =>
        Φ ((Q.splitBlockSectionMatrix n r j p.1 p.2.1 p.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) (mergeZ Q p.2.2.1.2 ζ.1) *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
            (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) (mergeZ Q p.2.2.2.2 ζ.2) * upperLeftBlockEmbed n g₂.val)))
        ((cornerG Q (j + r - n + 1) r U g₁).val *ᵥ z.1, g₂.val *ᵥ z.2) := fun z => by
    simp only [cornerG_val]
    rw [redR_matrix Q n r j hrj hjn]
  simp only [e]
  have hz := z_subst Q.D (cornerG Q (j + r - n + 1) r U g₁) g₂ η (fun ζ : (Fin r → Q.x.K) × (Fin r → Q.x.K) =>
        Φ ((Q.splitBlockSectionMatrix n r j p.1 p.2.1 p.2.2.1.1 (fun _ => 0) * Q.nZS n r (j - 1) (mergeZ Q p.2.2.1.2 ζ.1) *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r j) *
            (Q.splitBlockSectionMatrix n r j 0 0 p.2.2.2.1 (fun _ => 0) * Q.nZS n r (j - 1) (mergeZ Q p.2.2.2.2 ζ.2) * upperLeftBlockEmbed n g₂.val)))
  simp only [mu2, muP] at hz ⊢
  rw [hz, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [cornerG_val, SR, MixedIntegrand, mergeP]
  ring

end ArtinGaloisProofs.SplitOrbitStepPositive
