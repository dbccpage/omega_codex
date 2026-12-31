import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Automorphy.RealPlaces
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.DominatedSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.WhittakerSeriesGluing (modulus_mul₄ modulus_one₃ modulus_pow₄ cong_mono unramified_insert_insert uw_eq_tsum)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem localComponent_adelicBlockEmbed (u : Pl k) (h : G k m) : gv u (uh h) = up m.le_succ (gv u h) := GeneralLinearForms.Proofs₂.BandIdentityComparison.localComponent_adelicBlockEmbed_eq u h

def WW [IsTotallyReal k] (R : (k →+* ℂ) → List (ℤ × ℂ)) (shT : G k (m + 1) → ℂ) : Set (G k (m + 1) → ℂ) := {W | ∃ w ∈ RealPlaceWhittakerFamily R, W = ArchimedeanConverse.WhittakerProduct₂ w shT}

theorem gr_cl (hwfZ : WhittakerCentreAndRightTranslates) (R : (k →+* ℂ) → List (ℤ × ℂ)) : ∀ w ∈ RealPlaceWhittakerFamily (m := m) R, (∀ τ, IsWhittakerModerateUnderCentre 1 (w τ) ∧ ∀ z : ℝˣ, ∃ c : ℂ, ∀ g, w τ (blockScalarDiagonal (m + 1) z * g) = c * w τ g) ∧
    ∀ x : (k →+* ℂ) → GL (Fin (m + 1)) ℝ, (fun τ g => w τ (g * x τ)) ∈ RealPlaceWhittakerFamily (m := m) R := by
  rintro w ⟨f₀, hf₀, rfl⟩
  have H := fun τ => hwfZ (m + 1) 1 (bL (R τ)) one_ne_zero (f₀ τ) (hf₀ τ)
  refine ⟨fun τ => ⟨(H τ).1.1, fun z => ?_⟩, fun x => ⟨fun τ y => f₀ τ (y * x τ), fun τ => ((H τ).2 (x τ)).1, ?_⟩⟩
  · obtain ⟨ω, hω⟩ := (H τ).1.2
    exact ⟨ω z, hω z⟩
  · funext τ g
    exact ((H τ).2 (x τ)).2 g

theorem aT_tr (a₁ : G k m → ℂ) (ω : G k (m + 1) → ℂ) (m₀ : G k m →₀ ℂ) (x₀ : G k m) : (fun h => aT a₁ ω m₀ 1 (h * x₀)) = aT a₁ ω m₀ x₀ := by
  funext h; simp [aT]

theorem eq1_aT (hc : St_cmp) {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ} (hS : Spl S u u' a sh shT ω) {a₁ : G k m → ℂ} (m₀ : G k m →₀ ℂ)
    {u₀ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ} (h1 : u ≠ u₀) (h2 : u' ≠ u₀) (h : HasTypeOnDetOne u₀ δ ϖ₀ a₁) : HasTypeOnDetOne u₀ δ ϖ₀ (aT a₁ ω m₀ 1) := by
  intro t x g hJ hd
  have e : ∀ v, v ≠ u₀ → ∀ y, gv v (uh (g * finitePlaceEmbedding u₀ x * 1 * y)) = gv v (uh (g * 1 * y)) := by
    intro v hv y
    have e0 : gv v (uh (finitePlaceEmbedding u₀ x : G k m)) = 1 := by rw [localComponent_adelicBlockEmbed, ((hc k m).jF u₀ x).2.2 v hv, map_one]
    rw [mul_one, mul_one, map_mul, map_mul, map_mul, map_mul, e0, mul_one, ← map_mul, ← map_mul]
  have e2 : (fun (y : G k m) (c : ℂ) => c * ω (uh (g * finitePlaceEmbedding u₀ x * 1 * y))) = fun y c => c * ω (uh (g * 1 * y)) := by
    funext y c; rw [hS.dep _ _ (e u h1 y) (e u' h2 y)]
  show a₁ (g * finitePlaceEmbedding u₀ x * 1) * (m₀.sum fun y c => c * ω (uh (g * finitePlaceEmbedding u₀ x * 1 * y))) = _ * (a₁ (g * 1) * m₀.sum fun y c => c * ω (uh (g * 1 * y)))
  rw [e2, mul_one (g * finitePlaceEmbedding u₀ x), mul_one g, h t x g hJ hd, mul_assoc]

theorem glu_mono_of_norm_le {T : Finset (Pl k)} {M M' : (Ad k)ˣ} {A B : G k (m + 1) → ℂ} (h : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) (hG : GluingInvariances T M A B) : GluingInvariances T M' A B :=
  ⟨hG.fxA, hG.fxB, hG.cen, fun γ hγ hC => hG.invP γ hγ (cong_mono (Finset.Subset.refl _) (fun v _ => h v) hC),
    fun r hr => hG.invU r fun v hv a => (hr v hv a).trans (h v), hG.eq⟩

theorem exists_modulus_invariant [IsTotallyReal k] [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hwfZ : WhittakerCentreAndRightTranslates) (hgwF : WhittakerProductGauge) (hgluT : GluingHypothesesOfTranslates) (hwq : TranslatedWeightAdmissible) (htwT : St_twT) (hglue : ConverseGluingTheorem)
    (S : Finset (Pl k)) (a : Sys k) (sh : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ) (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) (u u' : Pl k) (R : (k →+* ℂ) → List (ℤ × ℂ)) (h2 : 2 ≤ m)
    (hun : IsUnramifiedCharacterOff (1 : k) (S : Set (Pl k))) (ha₁ : IsWhittakerTypeWeight S 1 a₁) (hb₁ : IsWhittakerTypeWeight S (-1) b₁)
    (hty : u₀ ∈ S ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀ ∧ ‖δ.val‖ * ‖ϖ₀.val‖ = 1 ∧ HasTypeOnDetOne u₀ δ ϖ₀ a₁ ∧ HasTypeOnDetOne u₀ δ ϖ₀ (b₁ ∘ transposeInverse₃)) (hoff : u ∉ S ∧ u' ∉ S ∧ u ≠ u')
    shT ω (hSpl : Spl S u u' a sh shT ω) (m₀ : G k m →₀ ℂ) (hm₀ : ∀ y ∈ m₀.support, IsTrivialOffPlaces {u, u'} y)
    x₀ (hx₀ : IsTrivialOffPlaces (insert u (insert u' S)) x₀) (hgv : gv u₀ x₀ = blockScalarDiagonal 1 ϖ₀)
    (heq : ∀ w ∈ RealPlaceWhittakerFamily R, ∀ h, uw (aT a₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) (uh h) = ub (bT b₁ ω m₀ x₀) (ArchimedeanConverse.WhittakerProduct₂ w shT) (uh h)) :
    ∃ M : (Ad k)ˣ, IsModulus₂ (insert u (insert u' S) : Finset (Pl k)) M ∧ Inv (insert u (insert u' S)) M (aT a₁ ω m₀ x₀) (WW R shT) := by
  obtain ⟨M, hM, hM1, hG⟩ := hgluT k m S u u' a sh shT ω a₁ b₁ m₀ x₀ (RealPlaceWhittakerFamily R) hun hoff.1 hoff.2.1 hSpl ha₁ hb₁ hm₀ hx₀ (gr_cl hwfZ R) heq
  obtain ⟨t1, t2, t3, t4, t5, _⟩ := hty
  rw [← Finset.coe_insert, ← Finset.coe_insert] at hM
  have hu0 : u ≠ u₀ := fun h => hoff.1 (h ▸ t1)
  have hu0' : u' ≠ u₀ := fun h => hoff.2.1 (h ▸ t1)
  have hq := hwq k m S u u' a sh shT ω a₁ m₀ 1 hun hoff.1 hoff.2.1 hoff.2.2 hSpl ha₁ hm₀ (on_one _)
  obtain ⟨M', hM', hle, hTw⟩ := htwT k m (insert u (insert u' S)) M (aT a₁ ω m₀ 1) u₀ δ ϖ₀ x₀ h2 hM (subS S u u' t1) t2 t3 t4 (eq1_aT hb.cmp hSpl m₀ hu0 hu0' t5) hgv hq hx₀
  rw [aT_tr] at hTw
  refine ⟨M' ^ 2, modulus_pow₄ hM' 2, ?_⟩
  rintro W ⟨w, hw, rfl⟩ γ y hγ
  obtain ⟨G1, G2, G3⟩ := hG w hw
  have hFam := (hgwF k (m + 1) (insert u (insert u' S)) a shT w (unramified_insert_insert u u' hun) hSpl.hT (whittakerClass_of_mem_realPlaceFamily hwfZ hw)).2.1
  exact hglue k m (insert u (insert u' S)) M' _ _ h2 ⟨u, Finset.mem_insert_self _ _⟩ (fun v hv => lt_of_le_of_lt (hle v) (hM1 v hv)) (glu_mono_of_norm_le hle G1) G2 (hTw _ hFam) G3 γ y hγ

end GeneralLinearForms.Proofs₂.ConverseAutomorphy₂
