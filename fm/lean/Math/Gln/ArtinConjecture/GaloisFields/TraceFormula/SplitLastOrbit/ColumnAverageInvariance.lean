import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.StabiliserSection
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.RightInvariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.LastRowIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.TestFunctionAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitMean.TwoSidedAverage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitIteration
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.a5x_iter (VectorClosedBall AveragedInvarianceShape Pre mem_vectorClosedBall isCompact_vectorClosedBall measurableSet_vectorClosedBall set_eq inv_step shp_of_pre Cu_inv_eq_Cu_neg ind_lc ind_supp vol vol_ne int_ind int_psi)
open ArtinGaloisProofs.WhittakerUnipotentIntegral₂ (ColumnBlockUnipotent LowerBlockUnipotent₅ mu nRow_eq nCol_eq jn)

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {n r : ℕ}

def Inv2 (r c : ℕ) (δ R : ℝ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Prop :=
  ∀ h : Q.x.G n, AveragedInvarianceShape r c δ 1 R (h.val - 1) → (∀ A, Φ (A * h.val) = Φ A) ∧ ∀ B, Φ ((h⁻¹).val * B) = Φ B

theorem columnUnipotent_eq_val {c : ℕ} (hc : r ≤ c) (z : Fin r → Q.x.K) : Q.nUp n r c z = (ColumnBlockUnipotent n hc z).val := by
  rw [← nCol_eq hc]
  refine Matrix.ext fun i j => ?_
  simp only [QS.nUp, upperUnipotentColumn, Matrix.of_apply]

theorem colInt_eq (c l : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (s : Matrix (Fin n) (Fin n) Q.x.K) :
    Q.colInt n r c l Φ s = ∫ z in VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) ×ˢ VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l),
      Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) ∂(mu Q.D (Fin r)).prod (mu Q.D (Fin r)) := by
  have e : {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l} =
      VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) ×ˢ VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) := by
    ext z
    simp [mem_vectorClosedBall (show (0 : ℝ) ≤ (Q.x.q : ℝ) ^ l by positivity), forall_and]
  rw [QS.colInt, e]

theorem test_col {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {c : ℕ} (hc : r ≤ c)
    (l : ℕ) : Q.Test ω (Q.colInt n r c l Φ) := by
  have hK := (isCompact_vectorClosedBall (x := Q.x) (r := r) ((Q.x.q : ℝ) ^ l)).prod (isCompact_vectorClosedBall (x := Q.x) (r := r) ((Q.x.q : ℝ) ^ l))
  have hM := (measurableSet_vectorClosedBall (x := Q.x) (r := r) ((Q.x.q : ℝ) ^ l)).prod (measurableSet_vectorClosedBall (x := Q.x) (r := r) ((Q.x.q : ℝ) ^ l))
  have h := ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_split Q hc hΦ hK hM (fun _ => 1) ((mu Q.D (Fin r)).prod (mu Q.D (Fin r)))
  simp only [one_mul] at h
  rw [show Q.colInt n r c l Φ = _ from funext (colInt_eq Q c l Φ)]
  exact h

theorem integ {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {c : ℕ} (hc : r ≤ c)
    (R : ℝ) (s : Matrix (Fin n) (Fin n) Q.x.K) :
    IntegrableOn (fun z : (Fin r → Q.x.K) × (Fin r → Q.x.K) => Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2))
      (VectorClosedBall Q.x r R ×ˢ VectorClosedBall Q.x r R) ((mu Q.D (Fin r)).prod (mu Q.D (Fin r))) := by
  have := Q.D.haar
  by_cases hs : IsUnit s.det
  · have hcu : Continuous fun z : Fin r → Q.x.K => Q.nUp n r c z := by
      refine continuous_matrix fun i j => ?_
      simp only [QS.nUp, Matrix.of_apply]
      split_ifs <;> fun_prop
    have hci : Continuous fun z : Fin r → Q.x.K => (Q.nUp n r c z)⁻¹ := by
      have e : ∀ z : Fin r → Q.x.K, (Q.nUp n r c z)⁻¹ = Q.nUp n r c (-z) := fun z => by
        rw [columnUnipotent_eq_val Q hc, columnUnipotent_eq_val Q hc, ← Cu_inv_eq_Cu_neg hc, Matrix.coe_units_inv]
      simp only [e]
      exact hcu.comp continuous_neg
    refine (ArtinGaloisProofs.SplitWhittakerFold.cont_Test Q hΦ (((hci.comp continuous_fst).matrix_mul continuous_const).matrix_mul
      (hcu.comp continuous_snd)) fun p => ?_).continuousOn.integrableOn_compact ((isCompact_vectorClosedBall R).prod (isCompact_vectorClosedBall R))
    simp only [Function.comp_apply, columnUnipotent_eq_val Q hc, Matrix.det_mul, ← Matrix.coe_units_inv]
    exact (((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).mul hs).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _))
  · have e : ∀ z : (Fin r → Q.x.K) × (Fin r → Q.x.K), Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) = 0 := fun z => by
      by_contra h
      obtain ⟨-, ⟨C, -, -, hsup⟩, -⟩ := hΦ
      have hd := (hsup _ h).1
      rw [Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hd
      exact hs hd.1.2
    simp only [e]
    exact integrableOn_zero

theorem col_inv2 {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) {c₀ c : ℕ}
    (h₀ : r ≤ c₀) (hc : c₀ < c) (hcn : c < n) {δ R₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hR₀ : 1 ≤ R₀) {l : ℕ}
    (hl : R₀ ≤ (Q.x.q : ℝ) ^ l) (hF : Inv2 Q r c₀ δ R₀ Φ) :
    Inv2 Q r c δ ((Q.x.q : ℝ) ^ l) (Q.colInt n r c l Φ) := by
  have := Q.D.haar
  intro h hh
  have hrc : r ≤ c := h₀.trans hc.le
  set R : ℝ := (Q.x.q : ℝ) ^ l with hR
  set μ := mu Q.D (Fin r)
  have hp : ∀ g : Q.x.G n, Pre r c δ 1 R (g.val - 1) → AveragedInvarianceShape r c₀ δ 1 R₀ (g.val - 1) := fun g hg =>
    shp_of_pre h₀ hc hδ.le one_pos (zero_lt_one.trans_le hR₀) hl hg
  refine ⟨fun A => ?_, fun B => ?_⟩
  · rw [colInt_eq, colInt_eq, setIntegral_prod _ (integ Q hΦ hrc _ _), setIntegral_prod _ (integ Q hΦ hrc _ _)]
    refine setIntegral_congr_fun (measurableSet_vectorClosedBall _) fun z₁ _ => ?_
    have t := inv_step Q.D (c := ⟨c, hcn⟩) hrc hδ hδ1 le_rfl (hR₀.trans hl)
      (F := fun g => Φ ((Q.nUp n r c z₁)⁻¹ * A * g.val))
      (fun g g' hg => by
        show Φ _ = Φ _
        rw [Units.val_mul, ← Matrix.mul_assoc]
        exact (hF g' (hp g' hg)).1 _)
      (φ := fun _ => 1) (fun _ _ _ => rfl) 1 h hh
    simpa only [one_mul, Units.val_mul, columnUnipotent_eq_val Q hrc, Matrix.mul_assoc] using t
  · rw [colInt_eq, colInt_eq, ← Measure.prod_restrict, integral_prod_symm, integral_prod_symm]
    · refine setIntegral_congr_fun (measurableSet_vectorClosedBall _) fun z₂ _ => ?_
      have t := inv_step Q.D (c := ⟨c, hcn⟩) hrc hδ hδ1 le_rfl (hR₀.trans hl)
        (F := fun g => Φ ((g⁻¹).val * (B * Q.nUp n r c z₂)))
        (fun g g' hg => by
          show Φ _ = Φ _
          rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
          exact (hF g' (hp g' hg)).2 _)
        (φ := fun _ => 1) (fun _ _ _ => rfl) 1 h hh
      simpa only [one_mul, _root_.mul_inv_rev, Units.val_mul, columnUnipotent_eq_val Q hrc, Matrix.coe_units_inv, Matrix.mul_assoc] using t
    all_goals
      rw [Measure.prod_restrict]
      exact integ Q hΦ hrc _ _

theorem splitOrbital_columnAverage_step {ρ : ℝ} (hρ : 0 < ρ) (hψ1 : ∀ b, ‖b‖ ≤ ρ → Q.D.ψ b = 1)
    (hψ2 : ∃ b, ‖b‖ ≤ ρ * Q.x.q ∧ Q.D.ψ b ≠ 1) {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} {i : ℕ}
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 1 ≤ R) (hF : Inv2 Q r (r + i) δ R Φ) {l : ℕ}
    (hl : ρ / (Q.x.q : ℝ) ^ l ≤ δ / R) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (C : ℂ) (hi : r + i + 1 < n)
    (key : ∀ η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ, IsLocallyConstant η → HasCompactSupport η →
      Q.FactoredOrbitalIntegral n r (r + i + 1 - 1) (fun s => ∫ x : (Fin r → Q.x.K) × (Fin r → Q.x.K),
          η x * Φ ((lowerUnipotentRow n r (r + i + 1) x.1)⁻¹ * s * lowerUnipotentRow n r (r + i + 1) x.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) a₁ a₂ =
        C * Q.FactoredOrbitalIntegral n r (r + i + 1) (fun s => ∫ z : (Fin r → Q.x.K) × (Fin r → Q.x.K),
          (∫ x : (Fin r → Q.x.K) × (Fin r → Q.x.K), η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) *
          Φ ((upperUnipotentColumn n r (r + i + 1) z.1)⁻¹ * s * upperUnipotentColumn n r (r + i + 1) z.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))) a₁ a₂) :
    Q.FactoredOrbitalIntegral n r (r + i) Φ a₁ a₂ = C * Q.FactoredOrbitalIntegral n r (r + i + 1) (Q.colInt n r (r + i + 1) l Φ) a₁ a₂ := by
  have := Q.D.haar
  have hq : 0 < (Q.x.q : ℝ) := SymplecticTransfer.residueCard_pos₃ Q.x.v
  have hT : 0 < (Q.x.q : ℝ) ^ l := pow_pos hq l
  set s₀ : ℝ := ρ / (Q.x.q : ℝ) ^ l with hsdef
  have hs : 0 < s₀ := div_pos hρ hT
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set B := VectorClosedBall Q.x r s₀
  let ind : (Fin r → Q.x.K) → ℂ := B.indicator fun _ => 1
  let η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ := fun p => ind p.1 * ind p.2
  have hη1 : IsLocallyConstant η :=
    ((ind_lc hs.ne').comp_continuous continuous_fst).mul ((ind_lc hs.ne').comp_continuous continuous_snd)
  have hη2 : HasCompactSupport η := HasCompactSupport.intro ((isCompact_vectorClosedBall s₀).prod (isCompact_vectorClosedBall s₀)) fun p hp => by
    simp only [Set.mem_prod, not_and_or] at hp
    rcases hp with h | h <;> simp [η, ind, B, h]
  have hrow : ∀ v ∈ B, ∃ g : Q.x.G n, g.val = lowerUnipotentRow n r (r + i + 1) v ∧ AveragedInvarianceShape r (r + i) δ 1 R (g.val - 1) := by
    intro v hv
    refine ⟨LowerBlockUnipotent₅ n (jn (0 : Fin i × Fin r → Q.x.K) v), (nRow_eq v).symm, fun p t => ?_⟩
    rw [← nRow_eq]
    simp only [lowerUnipotentRow, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, div_one, mul_one]
    by_cases h1 : p = t
    · simp only [h1, if_true, sub_self, norm_zero]
      exact ⟨fun _ _ => trivial, fun _ _ => hδ, fun _ _ => by positivity, fun _ => by positivity, hδ⟩
    · simp only [if_neg h1, sub_zero]
      by_cases h2 : p.val + 1 = r + i + 1 ∧ t.val < r
      · rw [dif_pos h2]
        have hb := ((mem_vectorClosedBall hs.le).1 hv ⟨t.val, h2.2⟩).trans hl
        exact ⟨fun _ u => absurd u (by omega), fun u => absurd u (by omega), fun _ _ => hb, fun _ => hb,
          hb.trans (div_le_self hδ hR)⟩
      · rw [dif_neg h2, norm_zero]
        exact ⟨fun _ _ => rfl, fun _ _ => hδ, fun _ _ => by positivity, fun _ => by positivity, hδ⟩
  have eL : ∀ s, (∫ x : (Fin r → Q.x.K) × (Fin r → Q.x.K),
      η x * Φ ((lowerUnipotentRow n r (r + i + 1) x.1)⁻¹ * s * lowerUnipotentRow n r (r + i + 1) x.2) ∂((mu Q.D (Fin r)).prod (mu Q.D (Fin r)))) =
      vol Q.D r s₀ * vol Q.D r s₀ * Φ s := fun s => by
    have e : ∀ x, η x * Φ ((lowerUnipotentRow n r (r + i + 1) x.1)⁻¹ * s * lowerUnipotentRow n r (r + i + 1) x.2) = η x * Φ s := fun x => by
      by_cases h1 : x.1 ∈ B
      · by_cases h2 : x.2 ∈ B
        · obtain ⟨g, eg, hg⟩ := hrow _ h1
          obtain ⟨g', eg', hg'⟩ := hrow _ h2
          rw [← eg, ← eg', ← Matrix.coe_units_inv, (hF g' hg').1, (hF g hg).2]
        · simp [η, ind, h2]
      · simp [η, ind, h1]
    simp only [e]
    rw [integral_mul_const]
    simp only [η]
    rw [integral_prod_mul, int_ind, mul_one]
  have eR : ∀ s, (∫ z : (Fin r → Q.x.K) × (Fin r → Q.x.K),
      (∫ x : (Fin r → Q.x.K) × (Fin r → Q.x.K), η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) ∂((mu Q.D (Fin r)).prod (mu Q.D (Fin r)))) *
      Φ ((upperUnipotentColumn n r (r + i + 1) z.1)⁻¹ * s * upperUnipotentColumn n r (r + i + 1) z.2) ∂((mu Q.D (Fin r)).prod (mu Q.D (Fin r)))) =
      vol Q.D r s₀ * vol Q.D r s₀ * Q.colInt n r (r + i + 1) l Φ s := fun s => by
    rw [colInt_eq, ← integral_const_mul, ← integral_indicator ((measurableSet_vectorClosedBall _).prod (measurableSet_vectorClosedBall _))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have e : ∀ x : (Fin r → Q.x.K) × (Fin r → Q.x.K),
        η x * (Q.D.ψ (-(∑ i, x.1 i * z.1 i) + ∑ i, x.2 i * z.2 i) : ℂ) =
        (ind x.1 * (Q.D.ψ (-(∑ i, x.1 i * z.1 i)) : ℂ)) * (ind x.2 * (Q.D.ψ (-(∑ i, x.2 i * (-z.2) i)) : ℂ)) := fun x => by
      simp only [η, AddChar.map_add_eq_mul, Circle.coe_mul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
      ring
    show (∫ x, _ ∂_) * _ = _
    simp only [e]
    erw [integral_prod_mul (μ := mu Q.D (Fin r)) (ν := mu Q.D (Fin r))
      (fun x : Fin r → Q.x.K => ind x * (Q.D.ψ (-(∑ i, x i * z.1 i)) : ℂ))
      (fun x : Fin r → Q.x.K => ind x * (Q.D.ψ (-(∑ i, x i * (-z.2) i)) : ℂ))]
    simp only [ind, B, hsdef]
    erw [int_psi Q.D hρ hψ1 hψ2 l z.1, int_psi Q.D hρ hψ1 hψ2 l (-z.2)]
    have hneg : -z.2 ∈ VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) ↔ z.2 ∈ VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) := by
      rw [mem_vectorClosedBall hT.le, mem_vectorClosedBall hT.le]
      simp
    by_cases h1 : z.1 ∈ VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) <;> by_cases h2 : z.2 ∈ VectorClosedBall Q.x r ((Q.x.q : ℝ) ^ l) <;>
      simp [Set.indicator_apply, h1, h2, hneg, QS.nUp, upperUnipotentColumn]
  have t := key η hη1 hη2
  erw [show (fun s : Matrix (Fin n) (Fin n) Q.x.K => _) = _ from funext eL,
    show (fun s : Matrix (Fin n) (Fin n) Q.x.K => _) = _ from funext eR] at t
  have pull : ∀ (j : ℕ) (Ψ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (v : ℂ),
      Q.FactoredOrbitalIntegral n r j (fun s => v * Ψ s) a₁ a₂ = v * Q.FactoredOrbitalIntegral n r j Ψ a₁ a₂ := fun j Ψ v => by
    simp only [QS.FactoredOrbitalIntegral, QS.FactoredOrbitalIntegrand, mul_assoc v, integral_const_mul]
  rw [pull, pull, show r + i + 1 - 1 = r + i by omega, mul_left_comm] at t
  exact mul_left_cancel₀ (mul_ne_zero (vol_ne Q.D hs) (vol_ne Q.D hs)) t

end ArtinGaloisProofs.SplitOrbitIteration
