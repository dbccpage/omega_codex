import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitInductiveStep.FubiniReduction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem integrable_joinLastColumn {Y : Type} [MeasurableSpace Y] (l : ℕ) (μ : Measure Y) [SigmaFinite μ]
    {f : (Tri (l + 1) → Y) → ℂ} (hf : Integrable f (Measure.pi fun _ => μ)) :
    Integrable (fun q : (Tri l → Y) × (Fin l → Y) => f (joinLastColumn l q.1 q.2))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Tri l ⊕ Fin l => μ)
  have h2 := measurePreserving_piCongrLeft (fun _ : Tri (l + 1) => μ) (triSumLastColumnEquiv l)
  have h3 := h2.comp h1
  exact (h3.integrable_comp_emb (MeasurableEquiv.measurableEmbedding
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Tri l ⊕ Fin l => Y)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => Y) (triSumLastColumnEquiv l))))).2 hf

def PtSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∀ j l : ℕ, r' + 1 < j → j < m + 1 →
    j + (r' + 1) = m + 1 + (l + 1) →
    ∃ (c : kˣ) (j' : ℤ), ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ η : (Fin (r' + 1) → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η → ∀ (g : Q.x.G (r' + 1))
      (U' : Tri (l + 1) → Q.y.K),
      Iin Q (m + 1) (r' + 1) (j - 1) (avR Q (m + 1) (r' + 1) j η Φ)
          (Q.ul (m + 1) (Q.upperLeftEmbed (l + 1) (r' + 1) (Q.unipotentQuotientRepresentative U') * g.val)) =
        ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ j' * ((‖g.val.det‖ : ℝ) : ℂ) *
        ∫ cc : Fin (l + 1) → Q.y.K, Iin Q (m + 1) (r' + 1) j (avC Q (m + 1) (r' + 1) j η Φ)
          (Q.ul (m + 1) (Q.upperLeftEmbed (l + 1 + 1) (r' + 1) (Q.unipotentQuotientRepresentative (joinLastColumn (l + 1) U' cc)) * g.val)) *
          conj (Q.Dy.ψ (cc ⟨l, by omega⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx

theorem reduce (hP : PtSt (F := F) (k := k)) (hI : InertOrbitalIntegrable (F := F) (k := k)) : InertFactoredStepPos (F := F) (k := k) := by
  intro G m r' hr Q a εf rr lam hL hLam hNx hNy j hj1 hj2 hP1
  obtain ⟨l, hl⟩ : ∃ l, j + (r' + 1) = m + 1 + (l + 1) := ⟨j + (r' + 1) - (m + 1) - 1, by omega⟩
  obtain ⟨c, j', H⟩ := hP G m r' hr Q a εf rr lam hL hLam hNx hNy j l hj1 hj2 hl
  refine ⟨c, j', fun ω Φ hΦ η h1 h2 g => ?_⟩
  have hT := test_columnAverage Q (n := m + 1) (j := j) (by omega) hΦ h1 h2
  have hint := (hI G m r' hr Q ω _ hT j (by omega) hj2 g).2
  show Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (j - 1) (avR Q (m + 1) (r' + 1) j η Φ) g.val = _ *
    Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) j (avC Q (m + 1) (r' + 1) j η Φ) g.val
  rw [orbital_eq_integral_innerIntegral, orbital_eq_integral_innerIntegral]
  generalize hA : j + (r' + 1) - (m + 1) + 1 = A at hint ⊢
  generalize hB : j - 1 + (r' + 1) - (m + 1) + 1 = B
  obtain rfl : A = l + 1 + 1 := by omega
  obtain rfl : B = l + 1 := by omega
  have hint' : Integrable (fun U : Tri (l + 1 + 1) → Q.y.K =>
      Iin Q (m + 1) (r' + 1) j (avC Q (m + 1) (r' + 1) j η Φ)
        (Q.ul (m + 1) (Q.upperLeftEmbed (l + 1 + 1) (r' + 1) (Q.unipotentQuotientRepresentative U) * g.val)) * conj (Q.inertBaseUnipotentCharacter U))
      (Measure.pi fun _ => Q.Dy.dx) := hint
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  rw [integral_joinLastColumn (l + 1) Q.Dy.dx, integral_prod _ (integrable_joinLastColumn (l + 1) Q.Dy.dx hint')]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  simp only
  rw [H ω Φ hΦ η h1 h2 g U']
  simp only [unipotentCharacter_joinLastColumn Q (Nat.succ_pos l), map_mul]
  rw [mul_assoc _ (∫ cc : Fin (l + 1) → Q.y.K, _ ∂_)]
  congr 1
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun cc => ?_)
  have hf : cc ⟨l.succ - 1, by omega⟩ = cc ⟨l, by omega⟩ := congrArg cc (Fin.ext (by simp))
  simp only [hf]
  ring

end ArtinGaloisProofs.InertOrbitStepPositive
