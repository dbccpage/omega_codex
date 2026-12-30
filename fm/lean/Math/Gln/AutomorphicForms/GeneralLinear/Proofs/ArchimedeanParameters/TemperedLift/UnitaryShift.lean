import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TemperedLift.BoundedRankOne
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Nonvanishing.SmoothVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.IsobaricConcatenation
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂
open GeneralLinearForms.Proofs₂.ParameterBaseChange (ev_of)
open GeneralLinearForms.Proofs₂.SmoothVectorNonvanishing (noC)

theorem mem_ind {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (b : Sys K) (v : Pl k) (z : ℂ) (hz : z ∈ ind K b v) :
    ∃ w : Pl K, w.under (𝓞 k) = v ∧ ∃ e ∈ b w, z ∈ Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)) e := by
  have := finsum_mem_induction (s := {w : Pl K | w.under (𝓞 k) = v}) (f := fun w => (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))))
    (fun m : Multiset ℂ => ∀ z ∈ m, ∃ w : Pl K, w.under (𝓞 k) = v ∧ ∃ e ∈ b w, z ∈ Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k)) e)
    (by simp) (fun x y hx hy z hz => (Multiset.mem_add.1 hz).elim (hx z) (hy z))
    (fun w hw z hz => ⟨w, hw, Multiset.mem_bind.1 hz⟩)
  exact this z hz

theorem nrm_ind {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (b : Sys K) (v : Pl k)
    (hb : ∀ w : Pl K, w.under (𝓞 k) = v → ∀ e ∈ b w, ‖e‖ = 1) (z : ℂ) (hz : z ∈ ind K b v) : ‖z‖ = 1 := by
  obtain ⟨w, hw, e, he, h⟩ := mem_ind b v z hz
  rcases Nat.eq_zero_or_pos (w.asIdeal.inertiaDeg (𝓞 k)) with h0 | h0
  · rw [h0, Polynomial.nthRoots_zero] at h; simp at h
  · have h1 := (Polynomial.mem_nthRoots h0).1 h
    have h2 : ‖z‖ ^ (w.asIdeal.inertiaDeg (𝓞 k)) = 1 := by rw [← norm_pow, h1, hb w hw e he]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) h0.ne').1 h2

theorem exists_cuspForm_satake_infinitesimal (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hcs : ArchimedeanParameters.St_cs) (hnz : WhittakerAtOneNonvanishing) (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ)
    (hμ : IsSelfDualMeasure μ) (f : Form F) (S : Finset (Pl F)) (a : Sys F) (hp : Par f S a) :
    ∃ (L : (F →+* ℂ) → List CharacterEntry) (v : AdelicBoundedContinuous F f.n), IsArchimedeanParameterList μ A f L ∧ v ≠ 0 ∧ IsCuspForm (v : G F f.n → ℂ) ∧ (∀ u ∉ S, Sat u v (a u)) ∧
      ∀ τ, InfAt (jA A τ) v ((L τ : Multiset CharacterEntry).map Prod.snd) := by
  obtain ⟨M, 𝒰, _, hCS, hne, hSat⟩ := hcs F f S a hp
  obtain ⟨L, hL, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod F ℝ μ _ A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : ℝ)) ≠ 0 := by simp
  choose Fi hF hF1 using fun j => hnz ℝ μ hμ f.n (((1 : ℤ) : ℝ)) (L j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm Fi hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : F)) 0 (⇑(0 : AdelicBoundedContinuous F f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  have hCl := (hCS.2 v hv𝒰).1.resolve_left hv0
  obtain ⟨hcu, _, _⟩ := id hCl
  refine ⟨L, v, hL, hv0, hcu, fun u hu => hSat v hv𝒰 u hu, fun τ => ?_⟩
  have h1 := ((hL.2 v hCl τ).2 hSmA).1
  have e2 : (L τ : Multiset CharacterEntry).map (rA ℝ) = (L τ : Multiset CharacterEntry).map Prod.snd := by
    refine Multiset.map_congr rfl fun x _ => ?_
    unfold rA
    rw [show dd ℝ = 1 from Module.finrank_self ℝ]; simp
  rwa [e2] at h1

theorem x0 (q x : ℝ) (n : ℕ) (hq : 1 < q) (hn : 0 < n) (m : Multiset ℂ) (hc : m.card = n) (hm : ∀ z ∈ m, ‖z‖ * q ^ (-x) = 1) (hp : ‖m.prod‖ = 1) : x = 0 := by
  have q0 : 0 < q := by linarith
  have h1 : m.map (fun z => ‖z‖) = Multiset.replicate n (q ^ x) := by
    refine Multiset.eq_replicate.2 ⟨by simp [hc], fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    have := hm z hz
    rw [Real.rpow_neg q0.le] at this
    field_simp at this
    exact this
  have h2 : ‖m.prod‖ = (m.map (fun z => ‖z‖)).prod := map_multiset_prod (normHom : ℂ →*₀ ℝ) m
  rw [h2, h1, Multiset.prod_replicate] at hp
  have h3 := (pow_eq_one_iff_of_nonneg (Real.rpow_nonneg q0.le x) hn.ne').1 hp
  by_contra hx
  rcases lt_or_gt_of_ne hx with h | h
  · exact absurd h3 (Real.rpow_lt_one_of_one_lt_of_neg hq h).ne
  · exact absurd h3 (Real.one_lt_rpow hq h).ne'

end GeneralLinearForms.Proofs₂.TemperedLiftComplexParameter
