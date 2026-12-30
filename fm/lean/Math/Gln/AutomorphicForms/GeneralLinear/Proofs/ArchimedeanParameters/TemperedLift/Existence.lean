import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TemperedLift.UnitaryShift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ev_of)
open GeneralLinearForms.Proofs₂.SmoothVectorNonvanishing (noC)

theorem core (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : ArchimedeanParameters.St_cs) (hnz : WhittakerAtOneNonvanishing) (hapi : RankinSelbergIntegrals.SatakeTheoryBasicProperties) (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F]
    (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ)
    (hj : ∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e)
    (S : Finset (Pl F)) (c : Sys F) (hc : ∀ v ∉ S, ∀ z ∈ c v, ‖z‖ = 1) (r : ℕ) (f : Fin r → Form F) (x : Fin r → ℝ)
    (hY : ∀ v ∉ S, (⟨r, f, x⟩ : RealIsobaricSum F).HasIsobaricSatakeParameters v (c v)) (l : (F →+* ℂ) → ℕ) (hl : ∀ τ, 0 < l τ)
    (hIC : ∀ L : Fin r → (F →+* ℂ) → List CharacterEntry, (∀ j, IsArchimedeanParameterList μ A (f j) (L j)) →
      ∀ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (x j : ℂ)) = {(l τ : ℂ) / 2, -(l τ : ℂ) / 2}) :
    ∃ θ : Form F, θ.IsTemperedAtAlmostAllPlaces ∧ ∀ τ, HasInfinitesimalCharacter τ θ.φ {(l τ : ℂ) / 2, -(l τ : ℂ) / 2} := by
  have hY' : ∀ v ∉ S, ∃ b : Fin r → Multiset ℂ, (∀ i, Sat v (f i).φ (b i)) ∧
      c v = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-x i) : ℝ) := hY
  choose! b hb1 hb2 using hY'
  have hq1 := GeneralLinearForms.Proofs₂.PlaceNormsFirst.main F
  haveI : Infinite (Pl F) := hq1.2.1
  have hn : ∀ v ∉ S, ∀ i, ∀ z ∈ b v i, ‖z‖ * q v ^ (-x i) = 1 := by
    intro v hv i z hz
    have h1 : z * (q v ^ (-x i) : ℝ) ∈ c v := by
      rw [hb2 v hv]
      exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_map.2 ⟨z, hz, rfl⟩⟩
    have h2 := hc v hv _ h1
    have q0 : 0 ≤ q v := by linarith [hq1.1 v]
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg q0 _)] at h2
  obtain ⟨v0, hv0⟩ := Infinite.exists_notMem_finset S
  have hx : ∀ i, x i = 0 := fun i =>
    x0 (q v0) (x i) (f i).n (by linarith [hq1.1 v0]) (f i).pos (b v0 i) (hb1 v0 hv0 i).1 (hn v0 hv0 i)
      (((hapi F).nrm S (fun v => b v i) ⟨f i, fun v hv => hb1 v hv i⟩ v0 hv0).1)
  have hn1 : ∀ v ∉ S, ∀ i, ∀ z ∈ b v i, ‖z‖ = 1 := fun v hv i z hz => by
    have := hn v hv i z hz
    simpa [hx i] using this
  choose L w hL hw0 hwc hwS hwI using fun j => exists_cuspForm_satake_infinitesimal hmod hcs hnz F A μ hμ (f j) S (fun v => b v j) (fun v hv => hb1 v hv j)
  have hs : ∀ τ, ∑ j, (L j τ : Multiset CharacterEntry).map Prod.snd = {(l τ : ℂ) / 2, -(l τ : ℂ) / 2} := fun τ => by
    rw [← hIC L hL τ]
    exact Finset.sum_congr rfl fun j _ => Multiset.map_congr rfl fun y _ => by simp [hx j]
  obtain ⟨τ0⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hrk : ∑ i, (f i).n = 2 := by
    have h := congrArg Multiset.card (hs τ0)
    rw [Multiset.card_sum] at h
    rw [Finset.sum_congr rfl fun i _ => ((hL i).1 τ0).symm]
    simpa using h
  have hr : r ≤ 2 := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (f i).n) 1 (fun i _ => (f i).pos)
    simp at this
    omega
  rcases r with _ | _ | _ | r
  · simp at hrk
  · refine ⟨⟨(f 0).n, (f 0).pos, w 0, hwc 0⟩, ev_of S fun u hu => ⟨b u 0, hwS 0 u hu, hn1 u hu 0⟩, fun τ => ?_⟩
    have h1 := hwI 0 τ
    have h2 := hs τ
    rw [Fin.sum_univ_one] at h2
    rw [h2] at h1
    refine ⟨fun e => by rw [← hj (f 0).n τ e]; exact h1, fun e _ _ => ?_⟩
    exact (noC (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal (InfinitePlace.mk τ))) e).elim
  · exfalso
    rw [Fin.sum_univ_two] at hrk
    have p0 := (f 0).pos
    have p1 := (f 1).pos
    have h0n : (f 0).n = 1 := by omega
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 (((hL 0).1 τ0).trans h0n)
    have h1 := hwI 0 τ0
    rw [hy] at h1
    have h1' : InfAt (jA A τ0) (w 0) {y.2} := by simpa using h1
    have hg : ∃ g, w 0 g ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hw0 0 (by ext g; simpa using hne g)
    obtain ⟨g₀, hg₀⟩ := hg
    have hre := re0 h0n (jA A τ0) (w 0) ‖w 0‖ (fun g => (w 0).norm_coe_le_norm g) y.2 h1' g₀ hg₀
    have hm : y.2 ∈ ({(l τ0 : ℂ) / 2, -(l τ0 : ℂ) / 2} : Multiset ℂ) := by
      rw [← hs τ0, Fin.sum_univ_two, hy]
      simp
    have hl0 : (0 : ℝ) < l τ0 := by exact_mod_cast hl τ0
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with h | h <;> rw [h] at hre <;> simp at hre <;> linarith [hl τ0]
  · omega

end GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
