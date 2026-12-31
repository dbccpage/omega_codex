import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.LevelOfSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates GeneralLinearForms.Proofs₂.WhittakerSeriesGluing

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

def TranslateCombination₂ (ω : G k (m + 1) → ℂ) (m₀ : G k m →₀ ℂ) (h₀ : G k m) (g : G k (m + 1)) : ℂ := m₀.sum fun y c => c * ω (g * uh (h₀ * y))

def Sp (u u' : Pl k) (b : Fin m → Ad k) : Prop := ∀ i, pinf (b i) = 0 ∧ ∀ v, v ≠ u → v ≠ u' → pv v (b i) = 0

theorem supported_mulVec {u u' : Pl k} {b : Fin m → Ad k} (hb : Sp u u' b) (h : G k m) : Sp u u' (h.val *ᵥ b) := fun i =>
  ⟨by simp [Matrix.mulVec, dotProduct, map_sum, map_mul, (hb _).1], fun v h1 h2 => by simp [Matrix.mulVec, dotProduct, map_sum, map_mul, (hb _).2 v h1 h2]⟩

theorem col_on (hM : MatApi (Ad k) (m + 1)) {u u' : Pl k} {b : Fin m → Ad k} (hb : Sp u u' b) : IsTrivialOffPlaces {u, u'} (RankinSelbergDefinitions.col m b : G k (m + 1)) := by
  refine ⟨?_, fun v hv => ?_⟩
  · show GeneralLinearGroup.map pinf _ = _
    rw [(hM.map _ pinf).1, show (pinf ∘ b) = 0 from funext fun i => (hb i).1, col_zero₂]
  · obtain ⟨h1, h2⟩ := nm2 hv
    show GeneralLinearGroup.map (pv v) _ = _
    rw [(hM.map _ (pv v)).1, show (pv v ∘ b) = 0 from funext fun i => (hb i).2 v h1 h2, col_zero₂]

section
variable {S : Finset (Pl k)} {u u' : Pl k} {a : Sys k} {sh shT ω : G k (m + 1) → ℂ}

theorem translateCombination_whittakerType (hM : MatApi (Ad k) (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (hS : Spl S u u' a sh shT ω) (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') (m₀ : G k m →₀ ℂ) (h₀ : G k m) :
    IsPartialWhittakerType (1 : k) {u, u'} 0 (TranslateCombination₂ ω m₀ h₀) := by
  intro y g hz hy
  unfold TranslateCombination₂
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun t _ => ?_
  rw [mul_assoc y, apply_uni_mul_eq_psi_mul C hS hu hu' hne y _ ((hM.z0 y).2.1.2 hz) hy, map_one, one_mul]; ring

theorem exists_level_translateCombination (C : AdelicGLComponentProperties k (m + 1)) (hS : Spl S u u' a sh shT ω) (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') (m₀ : G k m →₀ ℂ) (h₀ : G k m) :
    ∃ M₀ : (Ad k)ˣ, IsModulus₂ (↑({u, u'} : Finset (Pl k))) M₀ ∧ Lev (↑({u, u'} : Finset (Pl k))) M₀ (TranslateCombination₂ ω m₀ h₀) := by
  refine lev_sum _ m₀.support (fun y g => m₀ y * ω (g * uh (h₀ * y))) fun y _ => ?_
  obtain ⟨M', hM', hN⟩ := GeneralLinearForms.Proofs₂.DualWhittakerFunction.lev_tr C (T := {u, u'}) (M := 1) (fun z => (uh (h₀ * y))⁻¹ * z * uh (h₀ * y))
    ((continuous_const.mul continuous_id).mul continuous_const).continuousAt (by simp)
    (fun y h1 h2 => ⟨by simp [h1], fun v hv => by simp [h2 v hv]⟩)
  refine ⟨M', hM', fun κ g hκ => ?_⟩
  have := hN κ hκ
  show m₀ y * ω (g * κ * uh (h₀ * y)) = m₀ y * ω (g * uh (h₀ * y))
  rw [show g * κ * uh (h₀ * y) = g * uh (h₀ * y) * ((uh (h₀ * y))⁻¹ * κ * uh (h₀ * y)) by group,
    weight_mul_maximalCompact C hS hu hu' hne _ _ ⟨archComponent_eq_one_of_near₃ this, this.2.1⟩ (this.2.2 u).1 (this.2.2 u').1]

theorem awt_aT_eq_mul_La (hM : MatApi (Ad k) (m + 1)) (C : AdelicGLComponentProperties k (m + 1)) (hS : Spl S u u' a sh shT ω) (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') (hm : 0 < m)
    {a₁ : G k m → ℂ} (ha : IsWhittakerTypeWeight S 1 a₁) (m₀ : G k m →₀ ℂ) {h₀ n₁ : G k m} (hh : IsTrivialOffPlaces {u, u'} h₀) (hn : IsTrivialOffPlaces {u, u'} n₁) {b : Fin m → Ad k} (hb : Sp u u' b) (h : G k m) :
    mirabolicTwistedWeight (aT a₁ ω m₀ h₀) n₁ b h = a₁ h * TranslateCombination₂ ω m₀ h₀ (uh h * (RankinSelbergDefinitions.col m b * uh n₁)) := by
  have e1 : a₁ (h * n₁ * h₀) = a₁ h := ha.dep _ _ fun v hv => by
    have hv' : v ∉ ((({u, u'} : Finset (Pl k)) : Finset (Pl k)) : Set (Pl k)) := by
      intro e
      have e' : v ∈ ({u, u'} : Finset (Pl k)) := by exact_mod_cast e
      simp only [Finset.mem_insert, Finset.mem_singleton] at e'
      rcases e' with rfl | rfl
      · exact hu hv
      · exact hu' hv
    rw [map_mul, map_mul, hn.2 v hv', hh.2 v hv', mul_one, mul_one]
  unfold mirabolicTwistedWeight aT TranslateCombination₂
  rw [e1, mul_left_comm, Finsupp.mul_sum]
  congr 1
  refine Finsupp.sum_congr fun t _ => ?_
  have e2 : uh h * (RankinSelbergDefinitions.col m b * uh n₁) * uh (h₀ * t) = RankinSelbergDefinitions.col m (h.val *ᵥ b) * uh (h * n₁ * h₀ * t) := by
    rw [← mul_assoc (uh h), (hM.cj m m.le_succ h b).1]
    simp only [map_mul, mul_assoc]
  rw [e2, apply_uni_mul_eq_psi_mul C hS hu hu' hne _ _ ((hM.z0 _).2.1.2 (by
    have := (hM.col m (h.val *ᵥ b) 0).1
    exact ⟨this.1, fun a b hb => absurd hb (Nat.not_lt_zero _)⟩)) (col_on hM (supported_mulVec hb h)), (hM.col m (h.val *ᵥ b) 0).2.2 0, if_pos ⟨hm, m.lt_succ_self⟩]
  ring
end

end GeneralLinearForms.Proofs₂.CutoffFinitePlaces
