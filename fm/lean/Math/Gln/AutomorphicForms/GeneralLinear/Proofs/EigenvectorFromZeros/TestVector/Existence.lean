import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ModulusProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.TestVectorExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

variable {k : Type} [Field k] [NumberField k]

theorem testVector_condition_of_basic_of_decay {m : ℕ} (Y : Dat k m) (hB : Y.Bas) (hD : Y.Dec) {g : G k (m + 1)} (hg : g ∈ Y1 Y.S) : IsAutomorphicBoundedAlongSubgroup g Y.Φ := by
  refine ⟨hB.mg.choose_spec.1, hB.inv, fun b => ?_⟩
  obtain ⟨C, r, h⟩ := hD g hg.2 0 b
  exact ⟨C * nm 1 ^ r, fun h' hh => by simpa using h 1 h' hh⟩

theorem main : AdelicBasicFactsHold → ExistsPlacePolynomialChoice → PrescribedWeightArchimedeanData → St_deep → PrescribedWeightFiniteData → PrescribedWeightVectorConstruction → UniversalHeckePolynomialExists → HeckePolynomialsAreTranslateSums → TranslateSumsKeepGrowth → St_opc → EigenvectorFromZeros.St_bas → St_wd → PairingVanishingFromProducts → ExistsLocalZetaIntegralData := by
  intro kit cho vI deep vF vK polU peR clo _ bas wd pz k _ _ _ _ J v hP hk a S l E α hJ hA hb hl hE hR hα hN
  obtain ⟨S₂, T, u₀, u₁, u₂, u₃, δ, ϖ₀, c, p, p', f₂, f₃, P₁, d₁, P₂, d₂, hSS, hTS, hu0, hu0T, hLv, hUn0, hUnc, hc1, hCho⟩ := cho k (J + 1) v S hk
  have hUncS : IsUnramifiedCharacterOff c (↑S₂ : Set (Pl k)) := ⟨hUnc.1, fun D hD u hu => hUnc.2 D hD u fun e => hu e.1⟩
  obtain ⟨Φa, hAA⟩ := hA S₂ hSS c hUncS
  obtain ⟨ε₀, hε₀, hvI⟩ := vI k (J + 1) c S₂ a Φa hUnc.1 hAA
  obtain ⟨M, Θ₁, Θβ, ai, hVi⟩ := hvI (min ε₀ (1 / 2)) (lt_min hε₀ (by norm_num)) (min_le_left _ _)
  obtain ⟨Ms, hMs, hMs'⟩ := deep k (J + 1) c S₂ u₀ δ ϖ₀ (by omega) hu0 hLv hUn0
  obtain ⟨M₀, M', Θ₂, U, hM₀, hle, hVq⟩ := vF k (J + 1) c S₂ a M Θ₁ Θβ ai _ Ms hUnc.1 ⟨u₀, hu0⟩ hMs.1 hVi
  obtain ⟨M'', Θ, aw, hVc⟩ := vK k (J + 1) c S₂ T u₀ δ ϖ₀ a M₀ M' Θ₂ Θβ ai U _ (by omega) hTS hu0 hu0T hLv hUn0 hUnc hc1 (hMs' M₀ hM₀ hle) hVq (min_le_right _ _)
  have ha : ∀ u ∉ S₂, (0 : ℂ) ∉ a u ∧ ∀ z ∈ a u, ‖z‖ ≤ q u ^ l := fun u hu => ⟨(hAA.sat u hu).2, hb u fun e => hu (hSS e)⟩
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨ϖ₁, hϖ₁⟩ := unif_ex u₁
  obtain ⟨ϖ₂, hϖ₂⟩ := unif_ex u₂
  obtain ⟨ϖ₃, hϖ₃⟩ := unif_ex u₃
  obtain ⟨hvT, h2T, h3T, hv2, hv3, h23⟩ := hCho.vT
  have hu1 := hCho.u1
  have ne1 : ∀ u ∈ T, u ≠ u₁ := fun u hu e => hu1 (e ▸ hTS hu)
  have hα0 : α ≠ 0 := by
    rintro rfl
    have : ht v 0 = 0 := by simp [ht]
    rw [this] at hα; linarith
  obtain ⟨Q, hQ0, hQ⟩ := polU k (J + 1) u₁ ϖ₁ (a u₁) hϖ₁ (ha u₁ hu1).1
  obtain ⟨μ₁, hs₁, hμ₁⟩ := (peR k (J + 1) v u₂ ϖ ϖ₂ hϖ hϖ₂ hv2).1 P₁
  obtain ⟨μ₂, hs₂, hμ₂⟩ := (peR k (J + 1) u₂ u₃ ϖ₂ ϖ₃ hϖ₂ hϖ₃ h23).2 P₂
  have hsQ : IsSupportedOnEmbeddedSubgroup {u₁} (muQ (m := J + 1) u₁ ϖ₁ Q) := supportedInBlock_singleton_polynomialMeasure kit.cmp u₁ ϖ₁ Q
  obtain ⟨r, hmg, -⟩ := hVc.mg
  have cΘ : Continuous Θ := hmg.1
  have sv : ({v} : Finset (Pl k)) ⊆ insert u₁ T := by intro x hx; rw [Finset.mem_singleton] at hx; exact Finset.mem_insert_of_mem (hx ▸ hvT)
  have s1 : ({u₁} : Finset (Pl k)) ⊆ insert u₁ T := by intro x hx; rw [Finset.mem_singleton] at hx; exact hx ▸ Finset.mem_insert_self _ _
  have s2 : ({u₂, u₃} : Finset (Pl k)) ⊆ insert u₁ T := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_insert_of_mem ‹_›
  have sT : insert u₁ T ⊆ insert u₁ S₂ := Finset.insert_subset_insert _ hTS
  have e2 : op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ = act μ₂ Θ := (hμ₂ Θ (hVc.kH u₂ h2T) (hVc.kH u₃ h3T)).2.2
  have C2 := clo k (J + 1) (insert u₁ S₂) {u₂, u₃} μ₂ c Θ (s2.trans sT) hs₂ cΘ
  have cG : Continuous (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) := e2 ▸ ClosurePreservation.act_cont μ₂ cΘ
  have kG : ∀ u ∈ T, IsSmallerCompactInvariant u (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) := fun u hu => by
    by_cases h2 : u = u₂
    · subst h2; exact (hμ₂ Θ (hVc.kH _ h2T) (hVc.kH u₃ h3T)).1
    by_cases h3 : u = u₃
    · subst h3; exact (hμ₂ Θ (hVc.kH u₂ h2T) (hVc.kH _ h3T)).2.1
    rw [e2]; exact C2.2.2.2.2.1 u (by simp [h2, h3]) (hVc.kH u hu)
  have iG : IsInvariantRationalUnipotentFromRow (J + 1 + 1) (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) := e2 ▸ C2.2.1 hVc.inv
  have sG : Sat u₁ (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) (a u₁) := e2 ▸ C2.2.2.2.1 u₁ (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨(ne1 u₂ h2T).symm, (ne1 u₃ h3T).symm⟩) _ (hVc.sat u₁ hu1).1
  have e0 : opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) = act (cv (muQ u₁ ϖ₁ Q) μ₂) Θ := by rw [polynomialOperator_eq_act_measure, e2, act_convolution_eq_act_act]
  have CQ := clo k (J + 1) (insert u₁ S₂) {u₁} (muQ u₁ ϖ₁ Q) c (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) (s1.trans sT) hsQ cG
  have k0 : ∀ u ∈ T, IsSmallerCompactInvariant u (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) := fun u hu => by
    rw [polynomialOperator_eq_act_measure]; exact CQ.2.2.2.2.1 u (by simpa using ne1 u hu) (kG u hu)
  have c0 : Continuous (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) := by rw [polynomialOperator_eq_act_measure]; exact ClosurePreservation.act_cont _ cG
  have m0 : ∀ g, (∃ h, gv u₁ g = up (J + 1).le_succ h) → mU (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) g = 0 := hQ _ cG iG sG
  have a1 : op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) = act μ₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) := (hμ₁ _ (k0 v hvT)).2
  have e1 : op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) = act (cv μ₁ (cv (muQ u₁ ϖ₁ Q) μ₂)) Θ := by rw [a1, e0]; exact (act_convolution_eq_act_act _ _ _).symm
  have C1 := clo k (J + 1) (insert u₁ S₂) {v} μ₁ c _ (sv.trans sT) hs₁ c0
  have k1 : ∀ u ∈ T, IsSmallerCompactInvariant u (op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ))) := fun u hu => by
    by_cases h : u = v
    · subst h; exact (hμ₁ _ (k0 _ hvT)).1
    rw [a1]; exact C1.2.2.2.2.1 u (by simpa using h) (k0 u hu)
  have m1 : ∀ g, (∃ h, gv u₁ g = up (J + 1).le_succ h) → mU (op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ))) g = 0 := by
    rw [a1]; exact C1.2.2.2.2.2.2.2.2 u₁ m0
  have CQ' := clo k (J + 1) (insert u₁ S₂) {u₁} (muQ u₁ ϖ₁ Q) c Θ (s1.trans sT) hsQ cΘ
  have kq : IsSmallerCompactInvariant v (opQ u₁ ϖ₁ Q Θ) := by rw [polynomialOperator_eq_act_measure]; exact CQ'.2.2.2.2.1 v (by simpa using ne1 v hvT) (hVc.kH v hvT)
  have cq : Continuous (opQ u₁ ϖ₁ Q Θ) := by rw [polynomialOperator_eq_act_measure]; exact ClosurePreservation.act_cont _ cΘ
  have mq : ∀ g, (∃ h, gv u₁ g = up (J + 1).le_succ h) → mU (opQ u₁ ϖ₁ Q Θ) g = 0 := hQ _ cΘ hVc.inv (hVc.sat u₁ hu1).1
  have a' : op1 v ϖ P₁ (opQ u₁ ϖ₁ Q Θ) = act μ₁ (opQ u₁ ϖ₁ Q Θ) := (hμ₁ _ kq).2
  have e' : op1 v ϖ P₁ (opQ u₁ ϖ₁ Q Θ) = act (cv μ₁ (muQ u₁ ϖ₁ Q)) Θ := by rw [a', polynomialOperator_eq_act_measure, act_convolution_eq_act_act]
  have C' := clo k (J + 1) (insert u₁ S₂) {v} μ₁ c _ (sv.trans sT) hs₁ cq
  have m' : ∀ g, (∃ h, gv u₁ g = up (J + 1).le_succ h) → mU (op1 v ϖ P₁ (opQ u₁ ϖ₁ Q Θ)) g = 0 := by
    rw [a']; exact C'.2.2.2.2.2.2.2.2 u₁ mq
  obtain ⟨Ma, hMa, hBa⟩ := bas k J c S₂ T u₀ δ ϖ₀ M'' a l Θ Θβ aw v u₁ ϖ α _ hJ hVc ha hu1 hvT hϖ hα0
    (supportedInBlock_convolution_of_subset hs₁ (supportedInBlock_convolution_of_subset hsQ hs₂ s1 s2) sv (Finset.Subset.refl _)) (e1 ▸ k1 v hvT) (e1 ▸ m1)
  obtain ⟨Mb, hMb, hBb⟩ := bas k J c S₂ T u₀ δ ϖ₀ M'' a l Θ Θβ aw v u₁ ϖ α _ hJ hVc ha hu1 hvT hϖ hα0
    (supportedInBlock_convolution_of_subset hsQ hs₂ s1 s2) (e0 ▸ k0 v hvT) (e0 ▸ m0)
  obtain ⟨Mc, hMc, hBc⟩ := bas k J c S₂ T u₀ δ ϖ₀ M'' a l Θ Θβ aw v u₁ ϖ α _ hJ hVc ha hu1 hvT hϖ hα0
    (supportedInBlock_convolution_of_subset hs₁ hsQ sv s1) (e' ▸ (hμ₁ _ kq).1) (e' ▸ m')
  obtain ⟨hab, lab⟩ := modulus_mul_and_norm_le hMa hMb
  obtain ⟨hM2, l2⟩ := modulus_mul_and_norm_le hab hMc
  have hX := hBa (Ma * Mb * Mc) hM2 (fun u => (l2 u).1.trans (lab u).1) ⟨v, ϖ, insert u₁ S₂, Ma * Mb * Mc, α, op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ))⟩ (by rw [e1])
  have hX0 := hBb (Ma * Mb * Mc) hM2 (fun u => (l2 u).1.trans (lab u).2) ⟨v, ϖ, insert u₁ S₂, Ma * Mb * Mc, α, opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)⟩ (by rw [e0])
  have hX' := hBc (Ma * Mb * Mc) hM2 (fun u => (l2 u).2) ⟨v, ϖ, insert u₁ S₂, Ma * Mb * Mc, α, op1 v ϖ P₁ (opQ u₁ ϖ₁ Q Θ)⟩ (by rw [e'])
  have hW := wd k (J + 1) c S₂ T u₀ δ ϖ₀ M'' a Θ Θβ aw v u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ ϖ ϖ₁ ϖ₂ ϖ₃ Q J.succ_pos hVc hCho (fun u hu => (ha u hu).1) hϖ hϖ₁ hϖ₂ hϖ₃ hQ0
  refine ⟨⟨v, ϖ, insert u₁ S₂, Ma * Mb * Mc, α, op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ))⟩, T, u₀, δ, ϖ₀, c, P₁, opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ),
    rfl, rfl, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hvT, fun u hu => Finset.mem_insert_of_mem (hTS hu), k1, ?_, hX.2.2.2.2.1, ?_, fun β hβ h0 => (hCho.z1 β).1 h0 hβ⟩
  · exact pz k J c S₂ T u₀ δ ϖ₀ M'' a l E α Θ Θβ aw v u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ ϖ ϖ₁ ϖ₂ ϖ₃ Q _ (Ma * Mb * Mc) hP hVc hCho ha hϖ hϖ₁ hϖ₂ hϖ₃ hl hE hR hα hN rfl hX.1 hX.2.1 hX.2.2.1
      fun g hg => ⟨testVector_condition_of_basic_of_decay _ hX0.1 hX0.2.1 hg, testVector_condition_of_basic_of_decay _ hX'.1 hX'.2.1 hg⟩
  · exact ⟨⟨hUnc.1, fun D hD u hu => hUnc.2 D hD u fun e => e.2 (by
        have : u = v := by simpa using hu
        exact_mod_cast this ▸ hvT)⟩, hX0.1, hX0.2.2.1, rfl, hX0.2.2.2.2.2, hW.1, hW.2⟩

end GeneralLinearForms.Proofs₂.TestVectorExistence
