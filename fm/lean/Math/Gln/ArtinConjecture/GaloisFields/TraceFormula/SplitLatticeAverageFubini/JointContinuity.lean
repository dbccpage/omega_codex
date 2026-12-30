import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeAverageFubini.Continuity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter Topology
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace ArtinGaloisProofs.SplitLatticeFubini
set_option linter.unusedSectionVars false
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

def ptG {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (μ : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) : x.G m :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => (D.ϖ ^ μ i).val)
    (by rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => (D.ϖ ^ μ i).ne_zero) * k.1

theorem val_iwasawaPointUnit {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (μ : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) : (ptG D μ k).val = pt D μ k := rfl

theorem continuous_iwasawaPointUnit {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (μ : Fin m → ℤ) : Continuous fun k : RamanujanSelberg.KO x.v m => ptG D μ k :=
  continuous_const.mul continuous_subtype_val

theorem ev_pt {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (f : x.G m → ℂ) (μ : Fin m → ℤ) (k : RamanujanSelberg.KO x.v m) :
    LocalCorrespondence.ev f (pt D μ k) = f (ptG D μ k) := by
  unfold LocalCorrespondence.ev
  have hd : (pt D μ k).det ≠ 0 := by rw [← val_iwasawaPointUnit]; exact (ptG D μ k).det_ne_zero
  rw [dif_pos hd]
  congr 1
  exact Units.ext rfl

theorem continuous_of_mem_whittaker {x : LocalCorrespondence.LF} {m : ℕ} (σ : LocalCorrespondence.Irr x m) (ψ : AddChar x.K Circle) (W : x.G m → ℂ) (hW : W ∈ σ.Wh ψ) :
    Continuous W := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hS : IsOpen {h : x.G m | σ.π h a = a} := σ.smooth a
  have h1 : (1 : x.G m) ∈ {h : x.G m | σ.π h a = a} := by simp
  have hT : Tendsto (fun g' : x.G m => g⁻¹ * g') (𝓝 g) (𝓝 1) := by
    have h := (continuous_const_mul g⁻¹).tendsto g
    simpa only [inv_mul_cancel] using h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hT (hS.mem_nhds h1)] with g' hg'
  have e : g' = g * (g⁻¹ * g') := by group
  change σ.π (g⁻¹ * g') a = a at hg'
  rw [e, map_mul, Module.End.mul_apply, hg']

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QS G)

theorem det_orbitPoint (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : (Q.sX n r X).det = 1 := by
  have hT : (Q.sX n r X).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i.val < j.val := hij
    simp only [QS.sX, of_apply]
    rw [if_neg (fun h => by subst h; exact lt_irrefl _ hij')]
    rw [dif_neg (by omega)]
  rw [Matrix.det_of_lowerTriangular _ hT]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [QS.sX]

abbrev OrbitalParameterSpace (n r : ℕ) : Type := (QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)))

theorem det_inv_ne {x : LocalCorrespondence.LF} {n : ℕ} (A : Matrix (Fin n) (Fin n) x.K) (h : A.det ≠ 0) : (A⁻¹).det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero h

abbrev TT (n r' : ℕ) : Type := ((Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K)) × Q.x.G (r' + 1) × Q.x.G (r' + 1) × OrbitalParameterSpace Q n (r' + 1)

theorem continuous_orbitalIntegrand (n r' : ℕ) (hr : r' + 1 ≤ n) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (hV : ∃ V ∈ 𝓝 (1 : Matrix (Fin n) (Fin n) Q.x.K), ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det →
      Φ (g₁⁻¹ * s * g₂) = Φ s) :
    Continuous fun q : TT Q n r' =>
      translatedOrbitalIntegrand Q n r' Φ q.2.1.val q.2.2.1.val q.1 q.2.2.2 := by
  have hu₁ : Continuous fun q : TT Q n r' =>
      Q.splitUnipotentSection n (r' + 1) q.2.2.2.1 q.2.2.2.2.1.1 q.2.2.2.2.1.2 :=
    (continuous_splitUnipotentSection Q n (r' + 1)).comp (show Continuous fun q : TT Q n r' => (q.2.2.2.1, q.2.2.2.2.1.1, q.2.2.2.2.1.2) by fun_prop)
  have hu₂ : Continuous fun q : TT Q n r' =>
      Q.splitUnipotentSection n (r' + 1) 0 q.2.2.2.2.2.1 q.2.2.2.2.2.2 :=
    (continuous_splitUnipotentSection Q n (r' + 1)).comp (show Continuous fun q : TT Q n r' => ((0 : QL.TA n (r' + 1) → Q.x.K), q.2.2.2.2.2.1, q.2.2.2.2.2.2) by fun_prop)
  have hg₁ : Continuous fun q : TT Q n r' =>
      upperLeftBlockEmbed n q.2.1.val := ArtinGaloisProofs.SplitMeanExchange.continuous_upperLeftBlockEmbed_matrix.comp (Units.continuous_val.comp (show Continuous fun q : TT Q n r' => q.2.1 by fun_prop))
  have hg₂ : Continuous fun q : TT Q n r' =>
      upperLeftBlockEmbed n q.2.2.1.val := ArtinGaloisProofs.SplitMeanExchange.continuous_upperLeftBlockEmbed_matrix.comp (Units.continuous_val.comp (show Continuous fun q : TT Q n r' => q.2.2.1 by fun_prop))
  have hd₁ : ∀ q : TT Q n r',
      (Q.splitUnipotentSection n (r' + 1) q.2.2.2.1 q.2.2.2.2.1.1 q.2.2.2.2.1.2 * upperLeftBlockEmbed n q.2.1.val).det ≠ 0 := fun q => by
    rw [det_mul, det_splitUnipotentSection, ArtinGaloisProofs.a5x_xs2.det_upperLeftBlockEmbed₃ hr, one_mul]; exact q.2.1.det_ne_zero
  have hd₂ : ∀ q : TT Q n r',
      (Q.splitUnipotentSection n (r' + 1) 0 q.2.2.2.2.2.1 q.2.2.2.2.2.2 * upperLeftBlockEmbed n q.2.2.1.val).det ≠ 0 := fun q => by
    rw [det_mul, det_splitUnipotentSection, ArtinGaloisProofs.a5x_xs2.det_upperLeftBlockEmbed₃ hr, one_mul]; exact q.2.2.1.det_ne_zero
  have hn₁ : Continuous fun q : TT Q n r' =>
      (Q.nUp n (r' + 1) (r' + 1) q.1.1)⁻¹ :=
    inv_cont ((nUp_cont Q n (r' + 1)).comp (show Continuous fun q : TT Q n r' => q.1.1 by fun_prop)) fun q => by rw [nUp_det]; exact one_ne_zero
  have hn₂ : Continuous fun q : TT Q n r' =>
      Q.nUp n (r' + 1) (r' + 1) q.1.2 := (nUp_cont Q n (r' + 1)).comp (show Continuous fun q : TT Q n r' => q.1.2 by fun_prop)
  have hM : Continuous fun q : TT Q n r' =>
      (Q.nUp n (r' + 1) (r' + 1) q.1.1)⁻¹ * ((Q.splitUnipotentSection n (r' + 1) q.2.2.2.1 q.2.2.2.2.1.1 q.2.2.2.2.1.2 * upperLeftBlockEmbed n q.2.1.val)⁻¹ *
        Q.sX n (r' + 1) (Q.eRS n (r' + 1)) * (Q.splitUnipotentSection n (r' + 1) 0 q.2.2.2.2.2.1 q.2.2.2.2.2.2 * upperLeftBlockEmbed n q.2.2.1.val)) *
        Q.nUp n (r' + 1) (r' + 1) q.1.2 :=
    (hn₁.mul (((inv_cont (hu₁.mul hg₁) hd₁).mul continuous_const).mul (hu₂.mul hg₂))).mul hn₂
  have hMd : ∀ q : TT Q n r',
      ((Q.nUp n (r' + 1) (r' + 1) q.1.1)⁻¹ * ((Q.splitUnipotentSection n (r' + 1) q.2.2.2.1 q.2.2.2.2.1.1 q.2.2.2.2.1.2 * upperLeftBlockEmbed n q.2.1.val)⁻¹ *
        Q.sX n (r' + 1) (Q.eRS n (r' + 1)) * (Q.splitUnipotentSection n (r' + 1) 0 q.2.2.2.2.2.1 q.2.2.2.2.2.2 * upperLeftBlockEmbed n q.2.2.1.val)) *
        Q.nUp n (r' + 1) (r' + 1) q.1.2).det ≠ 0 := fun q => by
    simp only [det_mul]
    refine mul_ne_zero (mul_ne_zero (det_inv_ne _ (by rw [nUp_det]; exact one_ne_zero))
      (mul_ne_zero (mul_ne_zero (det_inv_ne _ (hd₁ q)) (by rw [det_orbitPoint]; exact one_ne_zero)) (by rw [← det_mul]; exact hd₂ q)))
      (by rw [nUp_det]; exact one_ne_zero)
  have hΦ : Continuous fun q : TT Q n r' =>
      Φ ((Q.nUp n (r' + 1) (r' + 1) q.1.1)⁻¹ * ((Q.splitUnipotentSection n (r' + 1) q.2.2.2.1 q.2.2.2.2.1.1 q.2.2.2.2.1.2 * upperLeftBlockEmbed n q.2.1.val)⁻¹ *
        Q.sX n (r' + 1) (Q.eRS n (r' + 1)) * (Q.splitUnipotentSection n (r' + 1) 0 q.2.2.2.2.2.1 q.2.2.2.2.2.2 * upperLeftBlockEmbed n q.2.2.1.val)) *
        Q.nUp n (r' + 1) (r' + 1) q.1.2) :=
    continuous_iff_continuousAt.2 fun q => by
      have h := hM.continuousAt (x := q)
      exact ContinuousAt.comp (g := Φ) (phi_cont Φ hV _ (hMd q)) h
  exact (hΦ.mul (Complex.continuous_conj.comp ((continuous_splitCharacter Q n).comp hu₁))).mul ((continuous_splitCharacter Q n).comp hu₂)

end ArtinGaloisProofs.SplitLatticeFubini
