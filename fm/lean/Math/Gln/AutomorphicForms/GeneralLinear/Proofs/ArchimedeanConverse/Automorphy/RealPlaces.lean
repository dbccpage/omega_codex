import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.CentreAndTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Moduli
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealComponents.FiniteElements
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalWhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing (modulus_mul₄ modulus_one₃ modulus_pow₄ cong_mono unramified_insert_insert uw_eq_tsum)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem on_mono {S T : Finset (Pl k)} (h : S ⊆ T) {y : G k n} (hy : IsTrivialOffPlaces S y) : IsTrivialOffPlaces T y :=
  ⟨hy.1, fun v hv => hy.2 v fun h' => hv (Finset.mem_coe.2 (h (Finset.mem_coe.1 h')))⟩
theorem on_mul {S : Finset (Pl k)} {y y' : G k n} (h : IsTrivialOffPlaces S y) (h' : IsTrivialOffPlaces S y') : IsTrivialOffPlaces S (y * y') :=
  ⟨by rw [map_mul, h.1, h'.1, one_mul], fun w hw => by rw [map_mul, h.2 w hw, h'.2 w hw, one_mul]⟩
theorem on_inv {S : Finset (Pl k)} {y : G k n} (h : IsTrivialOffPlaces S y) : IsTrivialOffPlaces S y⁻¹ :=
  ⟨by rw [map_inv, h.1, inv_one], fun w hw => by rw [map_inv, h.2 w hw, inv_one]⟩
theorem on_j (c : St_cmp) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v x : G k n) :=
  ⟨((c k n).jF v x).1, fun w hw => ((c k n).jF v x).2.2 w (by simpa using hw)⟩
theorem on_one (S : Finset (Pl k)) : IsTrivialOffPlaces S (1 : G k n) := ⟨map_one _, fun _ _ => map_one _⟩

theorem sub2 (S : Finset (Pl k)) (u u' : Pl k) : ({u, u'} : Finset (Pl k)) ⊆ insert u (insert u' S) := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
  tauto
theorem subS (S : Finset (Pl k)) (u u' : Pl k) : S ⊆ insert u (insert u' S) := by
  intro v hv
  simp only [Finset.mem_insert]
  tauto

def RealPlaceWhittakerFamily (R : (k →+* ℂ) → List (ℤ × ℂ)) : Set ((k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ) :=
  {w | ∃ f₀ : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ, (∀ τ, f₀ τ ∈ NormalisedPrincipalSeries (bL (R τ))) ∧ w = fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)}

theorem product_invariant_maximalCompact [IsTotallyReal k] (hb : ConverseTheoremPreliminaries.St_base) {S : Finset (Pl k)} {a : Sys k} {sh : G k n → ℂ} (hs : IsSphericalWhittakerOff 1 S a sh) (w : (k →+* ℂ) → GL (Fin n) ℝ → ℂ) :
    ∀ u ∉ S, ∀ x ∈ KO u n, ∀ g, WhittakerProduct₂ w sh (g * finitePlaceEmbedding u x) = WhittakerProduct₂ w sh g := by
  intro u hu x hx g
  unfold ArchimedeanConverse.WhittakerProduct₂
  rw [(hs.sat u hu).1.2.1 x hx g]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [map_mul, GeneralLinearForms.GodementJacquet.RealPlaceFactorisation.gr_jFin (hb.cmp k _) τ u x, mul_one]

theorem whittakerClass_of_mem_realPlaceFamily (hwfZ : WhittakerCentreAndRightTranslates) {R : (k →+* ℂ) → List (ℤ × ℂ)} {w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ} (hw : w ∈ RealPlaceWhittakerFamily R) : ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ) := by
  obtain ⟨f₀, hf₀, rfl⟩ := hw
  exact fun τ => (hwfZ (m + 1) 1 (bL (R τ)) one_ne_zero (f₀ τ) (hf₀ τ)).1.1

theorem eqAll [IsTotallyReal k] [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hwfZ : WhittakerCentreAndRightTranslates) (hgwF : WhittakerProductGauge) (hggF : WhittakerRestrictionGauge₂) (hDc : FourierWhittakerDifferenceProperties) (hDz : HeckePolynomialAnnihilatesDifference) (heqT : VanishingTranslateCombination)
    (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (h0 : 0 < m) (S : Finset (Pl k)) a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d (R : (k →+* ℂ) → List (ℤ × ℂ)) (h2 : 2 ≤ m) (hPA : ProductsExactOff S)
    (hPk : ConverseTheoremData₂ (m := m) A S a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀) (hTwo : Two (m := m) S u u' ϖ ϖ' p f f' P d)
    (hNic : ∀ f₀ : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ, (∀ τ, f₀ τ ∈ NormalisedPrincipalSeries (bL (R τ))) → Nic A h0 S (WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) sh) a₁ b₁)
    shT ω (hSpl : Spl S u u' a sh shT ω) (m₀ : G k m →₀ ℂ) (hm₀ : ∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y)
    (hoH : ∀ F : G k m → ℂ, (∀ x ∈ KO u m, ∀ g, F (g * finitePlaceEmbedding u x) = F g) → (∀ x ∈ KO u' m, ∀ g, F (g * finitePlaceEmbedding u' x) = F g) → ∀ h, oH u u' ϖ ϖ' P F h = m₀.sum fun y c => c * F (h * y))
    x₀ (hx₀ : IsTrivialOffPlaces (insert u (insert u' S)) x₀) :
    ∀ w ∈ RealPlaceWhittakerFamily R, ∀ h, uw (aT a₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h) = ub (bT b₁ ω m₀ x₀) (WhittakerProduct₂ w shT) (uh h) := by
  intro w hw
  have hwc := whittakerClass_of_mem_realPlaceFamily hwfZ hw
  obtain ⟨f₀, hf₀, rfl⟩ := hw
  set w : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ := fun τ => Wf volume 1 (bL (R τ)) (f₀ τ) with hwdef
  obtain ⟨g1, g2, g3, g4⟩ := hggF k m S a sh w a₁ b₁ hPk.un hPk.hs hwc hPk.wa.1 hPk.wb
  have hFam := (hgwF k (m + 1) S a sh w hPk.un hPk.hs hwc).2.1
  have hK := product_invariant_maximalCompact hb hPk.hs w
  obtain ⟨t1, t2, t3, _, t5, t6⟩ := hPk.ty
  have hz := hDz k A m h0 S (WhittakerProduct₂ w sh) a₁ b₁ u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d h2 hPA hTwo g1 g2 g3 g4 hFam hK hPk.wa.1 hPk.wb t1 t2 t3 t5 t6 (hNic f₀ hf₀)
  obtain ⟨_, _, _, hfx, _⟩ := hDc k m S (WhittakerProduct₂ w sh) a₁ b₁ u₀ δ ϖ₀ h2 g1 g2 g3 g4 hFam hK hPk.wa.1 hPk.wb t1 t2 t3 t5 t6
  refine heqT k m S u u' a sh shT ω a₁ b₁ m₀ x₀ w hPk.un hTwo.off.1 hTwo.off.2.1 hSpl hPk.wa.1 hPk.wb hwc hm₀ hx₀ fun h => ?_
  rw [← hoH _ (hfx u hTwo.off.1) (hfx u' hTwo.off.2.1) h]
  exact hz h

end GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
