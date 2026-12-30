import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LowerBlockSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerUnipotentIntegral₂
open ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n r l : ℕ}

theorem whittakerUnipotentIntegral_eq_integral_lowerBlock (D : LocalCorrespondence.Ms x) (W : x.G n → ℂ) {j : ℕ} (h : j - r = l) :
    WhittakerUnipotentIntegral D n r j W = ∫ X : Fin l × Fin r → x.K, W (LowerBlockUnipotent₅ n X) ∂mu D (Fin l × Fin r) := by
  subst h
  unfold WhittakerUnipotentIntegral
  simp only [nLow_eq, ev_val]

theorem split_last (D : LocalCorrespondence.Ms x) (F : (Fin (l + 1) × Fin r → x.K) → ℂ)
    (hF : Integrable F (mu D (Fin (l + 1) × Fin r))) :
    ∫ X, F X ∂mu D (Fin (l + 1) × Fin r) = ∫ X, ∫ w, F (jn X w) ∂mu D (Fin r) ∂mu D (Fin l × Fin r) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let f : (Fin l × Fin r) ⊕ Fin r → Fin (l + 1) × Fin r :=
    Sum.elim (fun t => (t.1.castSucc, t.2)) fun c => (Fin.last l, c)
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨a, b⟩ | b) (⟨a', b'⟩ | b') h <;> simp [f, Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega
    · rintro ⟨a, b⟩
      induction a using Fin.lastCases with
      | last => exact ⟨.inr b, rfl⟩
      | cast a => exact ⟨.inl (a, b), rfl⟩
  let e := Equiv.ofBijective f hf
  let Φ := (MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin l × Fin r) ⊕ Fin r => x.K).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (l + 1) × Fin r => x.K) e)
  have hΦ : MeasurePreserving Φ ((mu D (Fin l × Fin r)).prod (mu D (Fin r))) (mu D (Fin (l + 1) × Fin r)) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (l + 1) × Fin r => D.dx) e).comp
      (measurePreserving_sumPiEquivProdPi_symm fun _ : (Fin l × Fin r) ⊕ Fin r => D.dx)
  have hj : ∀ X w, Φ (X, w) = jn X w := fun X w => by
    funext t
    obtain ⟨s, rfl⟩ := e.surjective t
    show MeasurableEquiv.piCongrLeft (fun _ : Fin (l + 1) × Fin r => x.K) e _ (e s) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases s with ⟨a, b⟩ | b
    · show X (a, b) = jn X w (a.castSucc, b)
      simp [jn]
    · show w b = jn X w (Fin.last l, b)
      simp [jn]
  rw [← hΦ.integral_comp', integral_prod]
  · simp only [hj]
  · exact (hΦ.integrable_comp_emb Φ.measurableEmbedding).2 hF

set_option maxHeartbeats 800000 in
theorem main (D : LocalCorrespondence.Ms x) (hr : r ≤ n) (hn : r + l + 1 < n) {W : x.G n → ℂ} (hW : Good D.ψ W)
    {η : (Fin r → x.K) → ℂ} (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η) (a : x.G r) :
    WhittakerUnipotentIntegral D n r (r + l) (fun g => ∫ v, η v * LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val * lowerUnipotentRow n r (r + l + 1) v) ∂mu D (Fin r)) =
      (‖a.val.det‖ : ℂ) * WhittakerUnipotentIntegral D n r (r + l + 1) (fun g => ∫ z, (∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ)
        ∂mu D (Fin r)) * LocalCorrespondence.ev W (g.val * upperLeftBlockEmbed n a.val * upperUnipotentColumn n r (r + l + 1) z) ∂mu D (Fin r)) := by
  have : D.dx.IsAddHaarMeasure := D.haar
  let A : x.G n := UpperLeftBlockUnit hr a
  let F : (Fin (l + 1) × Fin r → x.K) → ℂ := fun X =>
    η ((fun c => X (Fin.last l, c)) ᵥ* a.val) * W (LowerBlockUnipotent₅ n X * A)
  have hF : Integrable F (mu D (Fin (l + 1) × Fin r)) := by
    have c1 : Continuous fun X : Fin (l + 1) × Fin r → x.K => η ((fun c => X (Fin.last l, c)) ᵥ* a.val) :=
      h1.continuous.comp (Continuous.matrix_vecMul
        (A := fun (X : Fin (l + 1) × Fin r → x.K) (c : Fin r) => X (Fin.last l, c)) (B := fun _ => a.val)
        (continuous_pi fun c => continuous_apply (Fin.last l, c)) continuous_const)
    refine (c1.mul (hW.cont.comp (continuous_lowerBlockUnipotent.mul continuous_const))).integrable_of_hasCompactSupport ?_
    exact (compact_supp D.ne hW (by omega) A).mul_left
  have L : ∀ X : Fin l × Fin r → x.K,
      (∫ v, η v * LocalCorrespondence.ev W ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n a.val * lowerUnipotentRow n r (r + l + 1) v) ∂mu D (Fin r)) =
        (‖a.val.det‖ : ℂ) * ∫ w, F (jn X w) ∂mu D (Fin r) := fun X => by
    have e : ∀ v, LocalCorrespondence.ev W ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n a.val * lowerUnipotentRow n r (r + l + 1) v) =
        W (LowerBlockUnipotent₅ n (jn X (v ᵥ* (a⁻¹).val)) * A) := fun v => by
      rw [nRow_eq, show upperLeftBlockEmbed n a.val = A.val from rfl, ← Units.val_mul, ← Units.val_mul, ev_val, mul_assoc,
        Au_mul_Lu_eq_Lu_vecMul_inv_mul_Au, ← mul_assoc, show LowerBlockUnipotent₅ n X = LowerBlockUnipotent₅ n (jn X (0 : Fin r → x.K)) from Units.ext (by
          rw [Lu_val_eq_one_add_Mm, Lu_val_eq_one_add_Mm, Mm_jn_zero_eq]), ← Lu_add_eq_mul]
      congr 3
      funext t
      simp only [jn, Pi.add_apply]
      split_ifs <;> simp
    simp only [e]
    rw [subst_vecMul D a η fun w => W (LowerBlockUnipotent₅ n (jn X w) * A)]
    refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_))
    show η (w ᵥ* a.val) * _ = η ((fun c => jn X w (Fin.last l, c)) ᵥ* a.val) * _
    simp [jn]
  have R : ∀ X : Fin (l + 1) × Fin r → x.K,
      (∫ z, (∫ v, η v * (D.ψ (-(∑ i, v i * z i)) : ℂ) ∂mu D (Fin r)) *
        LocalCorrespondence.ev W ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n a.val * upperUnipotentColumn n r (r + l + 1) z) ∂mu D (Fin r)) = F X := fun X => by
    have e : ∀ z, LocalCorrespondence.ev W ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n a.val * upperUnipotentColumn n r (r + l + 1) z) =
        (D.ψ (((fun c => X (Fin.last l, c)) ᵥ* a.val) ⬝ᵥ z) : ℂ) * W (LowerBlockUnipotent₅ n X * A) := fun z => by
      rw [nCol_eq (show r ≤ r + l + 1 by omega), show upperLeftBlockEmbed n a.val = A.val from rfl, ← Units.val_mul, ← Units.val_mul,
        ev_val, mul_assoc, Au_mul_Cu_eq_Cu_mulVec_mul_Au, ← mul_assoc]
      have k := key hW (Fin.last l) (X := X) (by simp only [Fin.val_last]; omega)
        (fun i hi => absurd i.isLt (by simp only [Fin.val_last] at hi; omega)) (a.val *ᵥ z) A
      rw [← dotProduct_mulVec]
      exact k
    simp only [e, ← mul_assoc]
    rw [integral_mul_const, inversion D h1 h2]
  rw [whittakerUnipotentIntegral_eq_integral_lowerBlock (l := l) D _ (by omega), whittakerUnipotentIntegral_eq_integral_lowerBlock (l := l + 1) D _ (by omega)]
  simp only [L, R]
  rw [integral_const_mul, ← split_last D F hF]

end ArtinGaloisProofs.WhittakerUnipotentIntegral₂

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.WhittakerUnipotentIntegral₂ in
theorem whittakerOrbitalStepClaim_holds : WhittakerOrbitalStepClaim := by
  intro x D n r j hrj hjn σ W hW η h1 h2 a
  obtain ⟨l, rfl⟩ : ∃ l, j = r + l + 1 := ⟨j - r - 1, by omega⟩
  exact main D (by omega) hjn (good_of_mem hW) h1 h2 a

end ArtinGalois.EllipticWhittakerLocal
