import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanGlobal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OrthogonalFixedForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SphericalVectors

lemma ddR : dd ℝ = 1 := by simp [dd]
lemma rAR (x : CharacterEntry) : rA ℝ x = x.2 := by simp [rA, ddR]
lemma rBR (x : CharacterEntry) : rB ℝ x = x.2 := by simp [rB, ddR]

theorem main : AdelicAnalysis.AdelesLocallyCompact → ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanParameters.St_sd → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ComplexPlaces.EigenformInfinitesimalCharsOfLists → FixedFormOfSomeLevel → RealSphericalFormModel → ExponentConjugationSymmetry → SphericalVectors.St_sph := by
  intro hadl harR hsd hcs hmod hinfK hlvR hspL hilK
  unfold SphericalVectors.St_sph LastSph
  intro F _ _ _ τ f l hE hrot hinf
  have : AdeleTopologyProperties F := hadl F
  obtain ⟨A, hA⟩ := harR F
  obtain ⟨μ, hμ⟩ := hsd.1
  have hreal : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
  let e : (InfinitePlace.mk τ).Completion ≃+* ℝ := InfinitePlace.Completion.ringEquivRealOfIsReal hreal
  have hj : (jA A τ : GL (Fin f.n) ℝ →* G F f.n) = infinitePlaceEmbedding _ e := (hA f.n τ).2 e
  have hfx : FxK (jA A τ) f.φ := by
    intro o ho hd g
    rw [hj]
    refine hrot e o ?_ (hd ddR) g
    have := ho
    unfold IsUnitaryGL at this
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hia : InfAt (jA A τ) f.φ l := by rw [hj]; exact hinf.1 e
  have hfin : {v : Pl F | ¬ ∃ a, Sat v f.φ a}.Finite := hE
  let S : Finset (Pl F) := hfin.toFinset
  let a : Pl F → Multiset ℂ := fun v => if h : ∃ a, Sat v f.φ a then h.choose else 0
  have hpar : Par f S a := by
    intro v hv
    have h : ∃ a, Sat v f.φ a := by
      by_contra h
      exact hv (hfin.mem_toFinset.2 h)
    simp only [a, dif_pos h]
    exact h.choose_spec
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs F f S a hpar
  obtain ⟨L, hIsL, hMdl⟩ := hmod F ℝ μ (F →+* ℂ) A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hl : l = (L τ : Multiset CharacterEntry).map (rA ℝ) := (hinfK F ℝ (F →+* ℂ) A μ f L τ l hμ hE hIsL).1 hia
  obtain ⟨v₀, hv₀, hfx₀⟩ := hlvR F ℝ (F →+* ℂ) A f τ hE hfx
  have hlow := hspL F μ (F →+* ℂ) A f M 𝒰 L τ v₀ hμ hCS hMdl (hIsL.1 τ) hv₀ hfx₀
  have hmir : l.map (fun z => -conj z) = l := by
    have h := hilK F ℝ (F →+* ℂ) A μ f L hμ hE hIsL τ
    rw [← hl] at h
    rw [h, hl]
    exact Multiset.map_congr rfl fun x _ => by rw [rAR, rBR]
  have hlo : ∀ z ∈ l, -1 / 2 < z.re := by
    intro z hz
    rw [hl] at hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
    rw [rAR]
    exact hlow x (by simpa using hx)
  refine ⟨fun z hz => ?_, hmir⟩
  have h1 := hlo z hz
  have h2 : -conj z ∈ l := by
    rw [← hmir]; exact Multiset.mem_map_of_mem (fun z => -conj z) hz
  have h3 := hlo _ h2
  simp only [neg_re, conj_re] at h3
  rw [abs_lt]
  constructor <;> linarith

end GeneralLinearForms.Proofs₂.OrthogonalFixedForms
