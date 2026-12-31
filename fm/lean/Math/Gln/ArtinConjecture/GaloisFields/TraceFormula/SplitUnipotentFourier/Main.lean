import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnipotentFourier.CompactSupport
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_xs2
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def spl (R r : ℕ) (hR : 0 < R) : (Fin (R - 1) × Fin r) ⊕ Fin r ≃ Fin R × Fin r :=
  Equiv.ofBijective (Sum.elim (fun p => (⟨p.1.val, by omega⟩, p.2)) (fun c => (⟨R - 1, by omega⟩, c))) <| by
    constructor
    · rintro (⟨a, b⟩ | b) (⟨c, d⟩ | d) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq] at e
      · rw [Fin.ext e.1, e.2]
      · have := a.isLt; omega
      · have := c.isLt; omega
      · rw [e.2]
    · rintro ⟨i, c⟩
      by_cases l : i.val < R - 1
      · exact ⟨.inl (⟨i.val, l⟩, c), rfl⟩
      · exact ⟨.inr c, Prod.ext (Fin.ext (by simp only [Sum.elim_inr]; omega)) rfl⟩

def rows {K : Type} (R r : ℕ) (q : (Fin (R - 1) × Fin r → K) × (Fin r → K)) (i : Fin R) : Fin r → K :=
  if h : i.val < R - 1 then fun c => q.1 (⟨i.val, h⟩, c) else q.2

theorem rows_mp (R r : ℕ) (hR : 0 < R) : MeasurePreserving
    (fun q : (Fin (R - 1) × Fin r → Q.y.K) × (Fin r → Q.y.K) => fun p : Fin R × Fin r => rows R r q p.1 p.2)
    ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx)) (Measure.pi fun _ => Q.Dy.dx) := by
  have h3 := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : (Fin (R - 1) × Fin r) ⊕ Fin r => Q.y.K)
    (fun _ => Q.Dy.dx)
  have h4 := measurePreserving_piCongrLeft (α := fun _ : Fin R × Fin r => Q.y.K) (fun _ => Q.Dy.dx) (spl R r hR)
  convert h4.comp h3 using 1
  funext q t
  obtain ⟨t, rfl⟩ := (spl R r hR).surjective t
  simp only [Function.comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases t with ⟨i, c⟩ | c
  · show rows R r q ⟨i.val, _⟩ c = q.1 (i, c)
    rw [rows, dif_pos i.isLt]
  · show rows R r q ⟨R - 1, _⟩ c = q.2 c
    rw [rows, dif_neg (lt_irrefl _)]

variable {n r : ℕ} (h : r ≤ n)

def cor (a : QL.Tri r → Q.x.K)
    (q : ((Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K)) × (Fin r → Q.y.K)) :
    (Fin (n - r) × Fin r → Q.x.K) × (QL.Tri (n - r) → Q.x.K) :=
  (low Q a fun p => rows (n - r) r (q.1.1, q.2) p.1 p.2, q.1.2)

theorem cor_mp (hR : 0 < n - r) (a : QL.Tri r → Q.x.K) : MeasurePreserving (cor Q a (n := n))
    (((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure)).prod (Measure.pi fun _ => Q.Dy.dx))
    ((Measure.pi fun _ => Q.splitQuotientMeasure).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) := by
  let μ := Measure.pi fun _ : Fin (n - r - 1) × Fin r => Q.Dy.dx
  let ν := Measure.pi fun _ : QL.Tri (n - r) => Q.splitQuotientMeasure
  let ρ := Measure.pi fun _ : Fin r => Q.Dy.dx
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 := (MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))
  have h3 := (measurePreserving_prodAssoc μ ρ ν).symm MeasurableEquiv.prodAssoc
  have h4 := ((low_mp Q a).comp (rows_mp Q (n - r) r hR)).prod (MeasurePreserving.id ν)
  have h5 := h4.comp (h3.comp (h2.comp h1))
  simp only [μ, ν, ρ] at h5
  convert h5 using 1
  funext q
  rfl

include h in
theorem unfold_int (hr : 0 < r) (hR : 0 < n - r) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hT : Q.Test ω Φ) (g₁ g₂ : Q.x.G r) :
    ∫ b : QL.Tri n → Q.x.K,
        Φ ((blockShiftPermMatrix n r * upperLeftBlockEmbed n g₁.val)⁻¹ * (Q.uT b)⁻¹ * (blockShiftPermMatrix n r * upperLeftBlockEmbed n g₂.val)) * conj (Q.splitUnipotentCharacter b)
        ∂Measure.pi (fun _ => Q.splitQuotientMeasure) =
      ∫ a : QL.Tri r → Q.x.K, (∫ xr : Fin r → Q.y.K,
        (∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K),
          Φ ((Q.lrU n r p.2 * upperLeftBlockEmbed n (Q.uT a * g₁.val))⁻¹ *
            Q.sX n r (fun i => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else xr) * upperLeftBlockEmbed n g₂.val) *
          conj (Q.D.ψ (adj Q p.2) : ℂ) ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure))) *
        (Q.Dy.ψ (xr ⟨0, hr⟩) : ℂ) ∂Measure.pi fun _ => Q.Dy.dx) * conj (Q.splitUnipotentCharacter a) ∂Measure.pi fun _ => Q.splitQuotientMeasure := by
  have hd : ∀ g : Q.x.G r, (blockShiftPermMatrix n r * upperLeftBlockEmbed n g.val).det ≠ 0 := fun g => by
    rw [det_mul, det_upperLeftBlockEmbed₃ h]
    exact mul_ne_zero (det_blockShiftPermMatrix_ne_zero h) (Matrix.isUnit_iff_isUnit_det _ |>.1 g.isUnit).ne_zero
  set f := fun b : QL.Tri n → Q.x.K =>
    Φ ((blockShiftPermMatrix n r * upperLeftBlockEmbed n g₁.val)⁻¹ * (Q.uT b)⁻¹ * (blockShiftPermMatrix n r * upperLeftBlockEmbed n g₂.val)) * conj (Q.splitUnipotentCharacter b)
  have hf : Integrable f (Measure.pi fun _ => Q.splitQuotientMeasure) :=
    test_int Q (by omega) hT _ _ (hd g₁) (hd g₂)
  have hA := asm_mp Q h
  have hg := (hA.integrable_comp hf.aestronglyMeasurable).2 hf
  rw [← hA.map_eq, integral_map hA.measurable.aemeasurable (hA.map_eq.symm ▸ hf.aestronglyMeasurable)]
  simp only [f, Function.comp_def] at hg
  rw [integral_prod _ hg]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_right_ae] with a ha
  have hC := cor_mp Q hR a
  have hi := (hC.integrable_comp ha.aestronglyMeasurable).2 ha
  simp only [Function.comp_def] at hi
  try simp only at ha ⊢
  rw [← hC.map_eq, integral_map hC.measurable.aemeasurable (hC.map_eq.symm ▸ ha.aestronglyMeasurable),
    integral_prod_symm _ hi, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun xr => ?_)
  simp only
  rw [mul_assoc, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [cor]
  rw [arg_eq Q h]
  have e : conj (Q.splitUnipotentCharacter (asm h a (low Q a fun q => rows (n - r) r (p.1, xr) q.1 q.2) p.2)) =
      conj (Q.D.ψ (adj Q p.2) : ℂ) * ((Q.Dy.ψ (xr ⟨0, hr⟩) : ℂ) * conj (Q.splitUnipotentCharacter a)) := by
    show conj (Q.D.ψ (adj Q _) : ℂ) = _
    rw [adj_asm Q h hr hR, low_col Q hr]
    simp only [rows, lt_irrefl, dite_false]
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, psi_phi, Circle.coe_mul,
      Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul, map_mul, Complex.conj_conj]
    show _ = _ * (_ * conj (Q.D.ψ (adj Q a) : ℂ))
    ring
  rw [e, ← mul_assoc]
  rfl

end ArtinGaloisProofs.a5x_xs2

set_option maxHeartbeats 800000 in
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5x_xs2 in
theorem ArtinGalois.EllipticWhittakerLocal.splitWhittakerPointwiseAllFields_holds : ArtinGalois.EllipticWhittakerLocal.SplitWhittakerPointwiseAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitWhittakerPointwiseAllFields
  intro F k _ _ _ _ _ G m r' _ hm Q a εf rr _ _ _
  refine ⟨fun _ => 1, fun ω ω₁ ω₂ Φ hT g₁ g₂ s => ?_⟩
  have h : r' + 1 ≤ m + 1 := by omega
  have hd : ∀ g : Q.x.G (r' + 1), (blockShiftPermMatrix (m + 1) (r' + 1) * upperLeftBlockEmbed (m + 1) g.val).det ≠ 0 := fun g => by
    rw [Matrix.det_mul, det_upperLeftBlockEmbed₃ h]
    exact mul_ne_zero (det_blockShiftPermMatrix_ne_zero h) (Matrix.isUnit_iff_isUnit_det _ |>.1 g.isUnit).ne_zero
  have hdot : Q.splitProportionalityFactor (fun _ => 1) ω₁ ω₂ s = 1 := by simp [QS.splitProportionalityFactor]
  rw [LocalCorrespondence.ev, dif_pos (hd g₁), LocalCorrespondence.ev, dif_pos (hd g₂), hdot, one_mul]
  have hw : ∀ (M₁ M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) (e₁ : M₁.det ≠ 0) (e₂ : M₂.det ≠ 0),
      Q.SplitWhittakerOfTestFunction Φ (GeneralLinearGroup.mkOfDetNeZero M₁ e₁) (GeneralLinearGroup.mkOfDetNeZero M₂ e₂) =
        ∫ b : QL.Tri (m + 1) → Q.x.K, Φ (M₁⁻¹ * (Q.uT b)⁻¹ * M₂) * (starRingEnd ℂ) (Q.splitUnipotentCharacter b)
          ∂MeasureTheory.Measure.pi (fun _ => Q.splitQuotientMeasure) := fun M₁ M₂ e₁ e₂ => rfl
  rw [hw, unfold_int Q h (Nat.succ_pos r') (by omega) hT g₁ g₂, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only [LocalCorrespondence.hat]
  rw [← mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun xr => ?_)
  simp only [QS.SplitPartialOrbitalIntegral, Matrix.det_mul, det_unitriangular_eq_one₂, one_mul]
  rw [← mul_assoc]
  congr 1
  · push_cast
    rfl
  · congr 3
    rw [dotProduct, Finset.sum_eq_single (⟨0, Nat.succ_pos r'⟩ : Fin (r' + 1)) (fun i _ hi => ?_) (by simp)]
    · simp [firstBasisVector]
    · rw [firstBasisVector, if_neg (fun c => hi (Fin.ext c)), mul_zero]
