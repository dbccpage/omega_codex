import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Iteration
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.TriangularChange
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitLastOrbit
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5x_xs2

section lower
variable {K : Type} [Field K] {n : ℕ}

def lowPart (r : ℕ) (f : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if r ≤ i.val ∧ j.val < r then f i j else 0

theorem lowPart_mul (r : ℕ) (f g : Fin n → Fin n → K) : lowPart r f * lowPart r g = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, lowPart, Matrix.of_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs <;> simp <;> omega

theorem lowPart_add (r : ℕ) (f g : Fin n → Fin n → K) : lowPart r f + lowPart r g = lowPart r (f + g) := by
  ext i j
  simp only [Matrix.add_apply, lowPart, Matrix.of_apply, Pi.add_apply]
  split_ifs <;> simp

theorem one_add_mul (r : ℕ) (f g : Fin n → Fin n → K) :
    (1 + lowPart r f) * (1 + lowPart r g) = 1 + lowPart r (f + g) := by
  rw [add_mul, mul_add, mul_add, lowPart_mul, ← lowPart_add]
  simp only [mul_one, one_mul, add_zero]
  abel

theorem lowPart_unit (r : ℕ) (f : Fin n → Fin n → K) : IsUnit (1 + lowPart r f).det := by
  refine Matrix.isUnit_det_of_left_inverse (B := 1 + lowPart r (-f)) ?_
  rw [one_add_mul, neg_add_cancel]
  ext i j
  simp [lowPart]

end lower

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem lowPart_mul_lowerRightUnipotent (n r : ℕ) (f : Fin n → Fin n → Q.x.K) (b : QL.Tri (n - r) → Q.x.K) :
    lowPart r f * Q.lrU n r b = lowPart r f := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases h : r ≤ i.val ∧ j.val < r
    · simp [QS.lrU]
    · simp only [lowPart, Matrix.of_apply, if_neg h, zero_mul]
  · intro l _ hl
    simp only [lowPart, QS.lrU, Matrix.of_apply, if_neg hl]
    split_ifs <;> simp <;> omega
  · simp

theorem det_unitriangular_eq_one {n : ℕ} (b : QL.Tri n → Q.x.K) : (Q.uT b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QS.uT]
  · intro i j h
    simp [QS.uT, ne_of_gt (show j < i from h), not_lt.2 (le_of_lt (show j < i from h))]

theorem lowerLeftUnipotent_eq_one_add_lowPart (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) :
    Q.sX n r X = 1 + lowPart r (fun i j => if h : r ≤ i.val ∧ j.val < r then phi Q (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [QS.sX, lowPart, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
    rw [if_neg (show ¬(r ≤ i.val ∧ i.val < r) by omega), add_zero]
  · simp only [QS.sX, lowPart, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, if_neg hij, zero_add]
    split_ifs <;> rfl

theorem emb_self {l : ℕ} (M : Matrix (Fin l) (Fin l) Q.x.K) : Q.upperLeftEmbedSplit l l M = M := by
  ext i c
  simp [QS.upperLeftEmbedSplit]

theorem outer {l r : ℕ} (h : l = r) (Φ : Matrix (Fin r) (Fin r) Q.x.K → ℂ) :
    ∫ U : QL.Tri l → Q.x.K, Φ (Q.upperLeftEmbedSplit l r (Q.uT U)) * conj (Q.splitUnipotentCharacter U) ∂Measure.pi (fun _ => Q.splitQuotientMeasure) =
      ∫ b : QL.Tri r → Q.x.K, Φ (Q.uT b) * conj (Q.splitUnipotentCharacter b) ∂Measure.pi fun _ => Q.splitQuotientMeasure := by
  subst h
  simp only [emb_self]

theorem superdiagChar_eq_of_lowerRightUnipotent (n r : ℕ) (u : Matrix (Fin n) (Fin n) Q.x.K) (b : QL.Tri (n - r) → Q.x.K)
    (hu : ∀ i j : Fin n, i.val + 1 = j.val → u i j = Q.lrU n r b i j) :
    Q.splitOrbitalSuperdiagonalCharacter u = (Q.D.ψ (∑ q : QL.Tri (n - r), if q.1.1.val + 1 = q.1.2.val then b q else 0) : ℂ) := by
  unfold QS.splitOrbitalSuperdiagonalCharacter
  congr 2
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (fun q : QL.Tri (n - r) =>
    ((⟨r + q.1.1.val, by omega⟩, ⟨r + q.1.2.val, by omega⟩) : Fin n × Fin n)) ?_ _ _ ?_ ?_).symm
  · intro p q h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rintro ⟨i, j⟩ hp
    split_ifs with h
    · rw [hu i j h]
      simp only [QS.lrU, Matrix.of_apply]
      rw [if_neg (by intro e; subst e; simp at h)]
      refine dif_neg fun h2 => hp ⟨⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega⟩, ?_⟩
      ext <;> simp <;> omega
    · rfl
  · intro q
    have hq : q.1.1.val < q.1.2.val := q.2
    by_cases h : q.1.1.val + 1 = q.1.2.val
    · have h' : r + q.1.1.val + 1 = r + q.1.2.val := by omega
      simp only [if_pos h, if_pos h']
      rw [hu _ _ h']
      simp only [QS.lrU, Matrix.of_apply]
      rw [if_neg (by simp only [Fin.mk.injEq]; omega), dif_pos ⟨by omega, by omega, by omega⟩]
      refine congrArg b (Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;> simp
    · have h' : ¬(r + q.1.1.val + 1 = r + q.1.2.val) := by omega
      simp only [if_neg h, if_neg h']

def negPhi : Q.y.K ≃ₜ Q.x.K :=
  (({ toEquiv := (eA Q).toEquiv
      continuous_toFun := (AddMonoidHomClass.isometry_of_norm (eA Q) (ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1)).continuous
      continuous_invFun := (AddMonoidHomClass.isometry_of_norm (eA Q).symm fun a => by
        conv_rhs => rw [← (eA Q).apply_symm_apply a]
        exact (ArtinGaloisProofs.a5_l5s.norm_f Q.e Q.deg1 _).symm).continuous } : Q.y.K ≃ₜ Q.x.K).trans
    (Homeomorph.mulLeft₀ _ (tw_ne Q))).trans (Homeomorph.neg Q.x.K)

theorem negPhi_apply (a : Q.y.K) : (negPhi Q).toMeasurableEquiv a = -phi Q a := rfl

theorem negPhi_mp : MeasurePreserving (negPhi Q).toMeasurableEquiv Q.Dy.dx Q.splitQuotientMeasure := by
  have : Measure.IsNegInvariant Q.splitQuotientMeasure := inferInstance
  exact (Measure.measurePreserving_neg Q.splitQuotientMeasure).comp (phi_mp Q)

def adjoin (A E : Type) [MeasurableSpace A] [MeasurableSpace E] [Subsingleton E] (e : E) : A ≃ᵐ A × E where
  toFun a := (a, e)
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  measurable_toFun := measurable_prodMk_right
  measurable_invFun := measurable_fst

theorem main (m r' : ℕ) (hm : 2 * (r' + 1) < m + 1) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (a₁ a₂ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) :
    (∫ p : (Fin (m - (r' + 1)) × Fin (r' + 1) → Q.x.K) × ((QL.TYd (m + 1) (r' + 1) m → Q.x.K) × (((QL.TYk (m + 1) (r' + 1) m → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - m - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) m → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - m - 1) → Q.x.K)))),
      Φ ((Q.splitBlockSectionMatrix (m + 1) (r' + 1) m p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 * upperLeftBlockEmbed (m + 1) a₁)⁻¹ *
          Q.sX (m + 1) (r' + 1) (Q.shiftedIndicatorMatrix (m + 1) (r' + 1) m) * (Q.splitBlockSectionMatrix (m + 1) (r' + 1) m 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed (m + 1) a₂)) *
        conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix (m + 1) (r' + 1) m p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitBlockSectionMatrix (m + 1) (r' + 1) m 0 0 p.2.2.2.1 p.2.2.2.2)
      ∂((Measure.pi fun _ => Q.splitQuotientMeasure).prod ((Measure.pi fun _ => Q.splitQuotientMeasure).prod
        (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
          ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)))))) =
    ∫ p : (Fin (m + 1 - (r' + 1) - 1) × Fin (r' + 1) → Q.y.K) × (QL.Tri (m + 1 - (r' + 1)) → Q.x.K),
      Φ ((Q.lrU (m + 1) (r' + 1) p.2 * upperLeftBlockEmbed (m + 1) a₁)⁻¹ * Q.sX (m + 1) (r' + 1) (fun i => if h : i.val < m + 1 - (r' + 1) - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else Q.eLastS (r' + 1)) *
        upperLeftBlockEmbed (m + 1) a₂) *
      conj ((Q.D.ψ (∑ q : QL.Tri (m + 1 - (r' + 1)), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) := by
  have hR : m + 1 - (r' + 1) - 1 = m - (r' + 1) := by omega
  let eX := MeasurableEquiv.arrowCongr' ((finCongr hR).prodCongr (Equiv.refl (Fin (r' + 1)))) (negPhi Q).toMeasurableEquiv
  let eI : QL.Tri (m + 1 - (r' + 1)) ≃ QL.TYd (m + 1) (r' + 1) m := Equiv.subtypeEquivRight fun p =>
    ⟨fun h => ⟨h, fun h2 => by have := p.2.isLt; rw [Fin.lt_def] at h; omega⟩, fun h => h.1⟩
  let eY := MeasurableEquiv.arrowCongr' eI (MeasurableEquiv.refl Q.x.K)
  have : IsEmpty (QL.TYk (m + 1) (r' + 1) m) := ⟨fun p => by
    have h1 := p.2.1; have h2 := p.2.2.1; have := p.1.2.isLt
    rw [Fin.lt_def] at h1; omega⟩
  have : IsEmpty (Fin (r' + 1) × Fin (m + 1 - m - 1)) := ⟨fun p => by have := p.2.isLt; omega⟩
  let e := eX.prodCongr (eY.trans (adjoin _ (((QL.TYk (m + 1) (r' + 1) m → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - m - 1) → Q.x.K)) × ((QL.TYk (m + 1) (r' + 1) m → Q.x.K) × (Fin (r' + 1) × Fin (m + 1 - m - 1) → Q.x.K))) 0))
  have he : MeasurePreserving e ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure))
      ((Measure.pi fun _ => Q.splitQuotientMeasure).prod ((Measure.pi fun _ => Q.splitQuotientMeasure).prod
        (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
          ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))))) := by
    refine MeasurePreserving.prod (measurePreserving_arrowCongr' _ _ _ _ fun _ => negPhi_mp Q) ?_
    refine MeasurePreserving.trans (measurePreserving_arrowCongr' (fun _ => Q.splitQuotientMeasure) (fun _ => Q.splitQuotientMeasure) eI (MeasurableEquiv.refl Q.x.K) fun _ => MeasurePreserving.id Q.splitQuotientMeasure)
      ⟨(adjoin _ _ _).measurable, ?_⟩
    rw [Measure.pi_of_empty (fun _ : QL.TYk (m + 1) (r' + 1) m => Q.D.dx) 0,
      Measure.pi_of_empty (fun _ : Fin (r' + 1) × Fin (m + 1 - m - 1) => Q.D.dx) 0,
      Measure.dirac_prod_dirac, Measure.dirac_prod_dirac, Measure.prod_dirac]
    rfl
  rw [← he.integral_comp']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  set u₁ := Q.splitBlockSectionMatrix (m + 1) (r' + 1) m (e p).1 (e p).2.1 (e p).2.2.1.1 (e p).2.2.1.2 with hu₁
  have h2 : Q.splitBlockSectionMatrix (m + 1) (r' + 1) m 0 0 (e p).2.2.2.1 (e p).2.2.2.2 = 1 := by
    ext i c
    simp only [QS.splitBlockSectionMatrix, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | omega
  have eY' : ∀ q, (e p).2.1 q = p.2 ⟨q.1, q.2.1⟩ := fun q => rfl
  have eX' : ∀ q, (e p).1 q = -phi Q (p.1 (⟨q.1.val, by omega⟩, q.2)) := fun q => rfl
  let f : Fin (m + 1) → Fin (m + 1) → Q.x.K := fun i j =>
    if h : r' + 1 ≤ i.val ∧ i.val < m ∧ j.val < r' + 1 then (e p).1 (⟨i.val - (r' + 1), by omega⟩, ⟨j.val, h.2.2⟩) else 0
  have h1 : u₁ = (1 + lowPart (r' + 1) f) * Q.lrU (m + 1) (r' + 1) p.2 := by
    rw [add_mul, one_mul, lowPart_mul_lowerRightUnipotent]
    ext i c
    simp only [hu₁, QS.splitBlockSectionMatrix, QS.lrU, lowPart, f, Matrix.of_apply, Matrix.add_apply]
    by_cases hic : i = c
    · subst hic
      rw [if_pos rfl, if_pos rfl, if_neg (show ¬(r' + 1 ≤ i.val ∧ i.val < r' + 1) by omega), add_zero]
    · rw [if_neg hic, if_neg hic]
      have hii := i.isLt
      have hcc := c.isLt
      by_cases hh : r' + 1 ≤ i.val ∧ r' + 1 ≤ c.val ∧ i.val < c.val
      · rw [dif_pos hh, dif_pos hh, dif_neg (by omega), if_neg (by omega), add_zero, eY']
      · rw [dif_neg hh, dif_neg hh, zero_add]
        split_ifs <;> first | rfl | omega
  have h3 : (1 + lowPart (r' + 1) f) * Q.sX (m + 1) (r' + 1) (fun i => if h : i.val < m + 1 - (r' + 1) - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else Q.eLastS (r' + 1)) =
      Q.sX (m + 1) (r' + 1) (Q.shiftedIndicatorMatrix (m + 1) (r' + 1) m) := by
    rw [lowerLeftUnipotent_eq_one_add_lowPart, lowerLeftUnipotent_eq_one_add_lowPart, one_add_mul]
    congr 1
    ext i j
    simp only [lowPart, Matrix.of_apply, Pi.add_apply, f]
    by_cases hh : r' + 1 ≤ i.val ∧ j.val < r' + 1
    · rw [if_pos hh, if_pos hh, dif_pos hh, dif_pos hh]
      have hii := i.isLt
      by_cases him : i.val < m
      · rw [dif_pos ⟨hh.1, him, hh.2⟩, dif_pos (show (⟨i.val - (r' + 1), by omega⟩ : Fin (m + 1 - (r' + 1))).val < _ by dsimp only; omega), eX']
        rw [neg_add_cancel]
        have : ¬(i.val - (r' + 1) = m + 1 - 2 * (r' + 1) + j.val ∧ m + (r' + 1) - (m + 1) ≤ j.val) := by omega
        simp only [QS.shiftedIndicatorMatrix, if_neg this, phi, map_zero, mul_zero]
      · rw [dif_neg (by omega), zero_add, dif_neg (by omega)]
        simp only [QS.shiftedIndicatorMatrix, QS.eLastS]
        congr 1
        refine congrArg (phi Q) (if_congr ?_ rfl rfl)
        omega
    · rw [if_neg hh, if_neg hh]
  show Φ ((u₁ * _)⁻¹ * _ * _) * conj (Q.splitOrbitalSuperdiagonalCharacter u₁) * _ = _
  rw [h2, one_mul, ← h3, superdiagChar_eq_of_lowerRightUnipotent Q (m + 1) (r' + 1) u₁ p.2]
  · have : Q.splitOrbitalSuperdiagonalCharacter (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) = 1 := by
      simp only [QS.splitOrbitalSuperdiagonalCharacter]
      rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_]
      · simp
      · split_ifs with h
        · exact Matrix.one_apply_ne fun e => by rw [e] at h; omega
        · rfl
    rw [this, mul_one, h1, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (lowPart_unit _ f)]
  · intro i j hij
    rw [h1, add_mul, one_mul, lowPart_mul_lowerRightUnipotent, Matrix.add_apply,
      show lowPart (r' + 1) f i j = 0 from if_neg (by omega), add_zero]

end ArtinGaloisProofs.SplitLastOrbit

namespace ArtinGalois.EllipticWhittakerLocal

theorem splitLastOrbitUnfoldingAllFields_holds : ArtinGalois.EllipticWhittakerLocal.SplitLastOrbitUnfoldingAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitLastOrbitUnfoldingAllFields SplitLastOrbitUnfolding
  intro F k _ _ _ _ _ G m r' hm Q a εf rr _ _ _
  refine ⟨1, fun ω Φ _ g₁ g₂ => ?_⟩
  simp only [Units.val_one, map_one, norm_one, mul_one, Complex.ofReal_one, Complex.one_cpow, one_mul]
  unfold QS.OjS
  simp only [ArtinGaloisProofs.SplitLastOrbit.main Q m r' hm Φ]
  rw [ArtinGaloisProofs.SplitLastOrbit.outer Q (show m + (r' + 1) - (m + 1) + 1 = r' + 1 by omega)
    (fun M => ∫ p : (Fin (m + 1 - (r' + 1) - 1) × Fin (r' + 1) → Q.y.K) × (QL.Tri (m + 1 - (r' + 1)) → Q.x.K),
      Φ ((Q.lrU (m + 1) (r' + 1) p.2 * upperLeftBlockEmbed (m + 1) (M * g₁.val))⁻¹ * Q.sX (m + 1) (r' + 1) (fun i => if h : i.val < m + 1 - (r' + 1) - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else Q.eLastS (r' + 1)) *
        upperLeftBlockEmbed (m + 1) g₂.val) *
      conj ((Q.D.ψ (∑ q : QL.Tri (m + 1 - (r' + 1)), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
      ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure))), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only [QS.SplitPartialOrbitalIntegral, Matrix.det_mul, ArtinGaloisProofs.SplitLastOrbit.det_unitriangular_eq_one, one_mul]
  push_cast
  ring

end ArtinGalois.EllipticWhittakerLocal
