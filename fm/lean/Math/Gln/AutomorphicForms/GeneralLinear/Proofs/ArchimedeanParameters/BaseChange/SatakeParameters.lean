import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.IsobaricConcatenation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterBaseChange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem exL (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : St_cs) {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ)
    (hμ : IsSelfDualMeasure μ) (g : Form F) (hg : Eigen g) : ∃ L, IsArchimedeanParameterList μ A g L := by
  have hfin : {v | ¬ ∃ a, Sat v g.φ a}.Finite := hg
  have : ∀ v ∉ hfin.toFinset, ∃ a, Sat v g.φ a := fun v hv => by
    by_contra hn
    exact hv (hfin.mem_toFinset.2 hn)
  choose! a ha using this
  obtain ⟨M, 𝒰, -, hC, hne, -⟩ := hcs F g hfin.toFinset a ha
  obtain ⟨L, hL, -⟩ := hmod F ℝ μ (F →+* ℂ) A 1 g M 𝒰 hμ (Or.inl rfl) hC hne
  exact ⟨L, hL⟩

theorem map_rA_shift_eq_add_half (Φ : Multiset CharacterEntry) (l : ℕ) : (Φ.map (fun y => y + (((l : ℤ), 0) : CharacterEntry))).map (rA ℂ) = (Φ.map (rA ℂ)).map (· + (l : ℂ) / 2) := by
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun y _ => ?_
  simp only [Function.comp, rA, dd, Complex.finrank_real_complex, Prod.snd_add, Prod.fst_add]
  push_cast
  ring

theorem map_rB_shift_eq_sub_half (Φ : Multiset CharacterEntry) (l : ℕ) : (Φ.map (fun y => y + (((l : ℤ), 0) : CharacterEntry))).map (rB ℂ) = (Φ.map (rB ℂ)).map (· - (l : ℂ) / 2) := by
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun y _ => ?_
  simp only [Function.comp, rB, dd, Complex.finrank_real_complex, Prod.snd_add, Prod.fst_add]
  push_cast
  ring

theorem good (hsU : SatakeUniqueness.SatakeParametersUnique₂) {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (f : Form F) (D : RealIsobaricSum K) (hE : Eigen f)
    (hD : ∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) (hU : D.Unitary) :
    ∀ᶠ v : Pl F in cofinite, ∃ (a : Multiset ℂ) (b : Fin D.r → Sys K), Sat v f.φ a ∧ ∀ w : Pl K, w.under (𝓞 F) = v →
      (∀ i, Sat w (D.f i).φ (b i w)) ∧ ∑ i, b i w = a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
  have hE' : ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a := hE
  filter_upwards [hE', ev_down (k := F) hD] with v ⟨a, ha⟩ hw
  have : ∀ w : Pl K, w.under (𝓞 F) = v → ∃ b : Fin D.r → Multiset ℂ, (∀ i, Sat w (D.f i).φ (b i)) ∧
      ∑ i, b i = a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
    intro w hwv
    obtain ⟨a', ha', b, hb, hab⟩ := hw w hwv
    rw [hwv] at ha'
    obtain rfl := hsU F f v a a' ha ha'
    refine ⟨b, hb, ?_⟩
    rw [hab]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hU i]
  choose! b hb using this
  exact ⟨a, fun i w => b w i, ha, hb⟩

end GeneralLinearForms.Proofs₂.ParameterBaseChange
