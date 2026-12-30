import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdditiveExponentsEigenParameter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents

theorem rA_real_eq_snd : (rA ℝ : CharacterEntry → ℂ) = Prod.snd := by
  funext x; simp [rA, dd]

theorem par_of_eigen {k : Type} [Field k] [NumberField k] {f : Form k} (h : Eigen f) : ∃ S a, Par f S a := by
  have hfin : {v | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hfin.toFinset, fun v => if hv : ∃ a, Sat v f.φ a then hv.choose else 0, fun v hv => ?_⟩
  have hv' : ∃ a, Sat v f.φ a := by
    by_contra hc; exact hv (hfin.mem_toFinset.2 hc)
  simp only [dif_pos hv']; exact hv'.choose_spec

theorem exL (hcs : ArchimedeanParameters.St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hsd : ProductsFromTransfers.LebesgueMeasureSelfDual) {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]
    (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (h : Eigen f) : ∃ L, IsArchimedeanParameterList volume A f L := by
  obtain ⟨S, a, hP⟩ := par_of_eigen h
  obtain ⟨M₁, 𝒰, -, hCS, hne, -⟩ := hcs k f S a hP
  obtain ⟨L, hL, -⟩ := hmod k ℝ volume (k →+* ℂ) A 1 f M₁ 𝒰 hsd (Or.inl rfl) hCS hne
  exact ⟨L, hL⟩

theorem neg_conj {s : Multiset ℂ} (h : s.map conj = s.map fun z => -z) : s.map (fun z => -conj z) = s := by
  have := congrArg (Multiset.map fun z : ℂ => -z) h
  rw [Multiset.map_map, Multiset.map_map] at this
  simpa [Function.comp_def] using this

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → RankinSelbergIntegrals.St_ok0 → SatakeUniqueness.SatakeParametersUnique₂ → TwistsAndConjugates.ConjugateFormExists → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → ProductsFromTransfers.LebesgueMeasureSelfDual → ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ArchimedeanParameters.RealInfinitesimalCharacterUnique → ArchimedeanParameters.ArchimedeanExponentsOfDual → ArchimedeanParameters.RankOneArchimedeanLists → AdditiveExponents.ExponentsOfRelatedForms → AdditiveExponents.St_add → AdditiveExponents.WeakProductExponentsAdd := by
  intro _ hb ok hsatU hcj hchf hsd harR hcs hmod hinfU hilD hil1 hilU hadd F _ _ _
  have : AdeleTopologyProperties F := hb.adl F
  obtain ⟨A, hA⟩ := harR F
  have E := fun f h => exL hcs hmod hsd A f h
  let p : Form F → (F →+* ℂ) → Multiset ℂ := fun f τ => if h : Eigen f then ex ((E f h).choose τ) else 0
  have hp : ∀ f L, Eigen f → IsArchimedeanParameterList volume A f L → p f = fun τ => ex (L τ) := by
    intro f L h hL
    funext τ
    simp only [p, dif_pos h]
    exact ((hilU F A f f _ _ τ hL (E f h).choose_spec).1 (h.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩))
  have hdual : ∀ (f g : Form F) τ, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (·⁻¹))) → p g τ = (p f τ).map fun z => -z := by
    intro f g τ h
    have ef : Eigen f := h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
    have eg : Eigen g := h.mono fun v ⟨a, _, ha⟩ => ⟨_, ha⟩
    obtain ⟨L, hL⟩ := E f ef
    obtain ⟨L', hL'⟩ := E g eg
    rw [hp f L ef hL, hp g L' eg hL']
    have := (hilD F ℝ (F →+* ℂ) A volume f g L L' hsd hL hL' h τ).1
    rw [rA_real_eq_snd] at this
    exact this
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, hdual⟩
  · intro f g h
    have ef : Eigen f := h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
    have eg : Eigen g := h.mono fun v ⟨a, _, ha⟩ => ⟨_, ha⟩
    obtain ⟨L, hL⟩ := E f ef
    obtain ⟨L', hL'⟩ := E g eg
    rw [hp f L ef hL, hp g L' eg hL']
    funext τ
    exact ((hilU F A f g L L' τ hL hL').1 h).symm
  · intro S ε f a l _ hP _ hl
    have ef : Eigen f := by
      refine (S.finite_toSet.subset fun v hv => ?_ : {v | ¬ ∃ a, Sat v f.φ a}.Finite)
      by_contra hc; exact hv ⟨_, hP v hc⟩
    obtain ⟨L, hL⟩ := E f ef
    rw [hp f L ef hL]
    funext τ
    exact (hinfU F A volume f L τ (l τ) hsd (fun n τ e => (hA n τ).2 e) ef hL (hl τ)).symm
  · intro c d W h τ
    have ec : Eigen c := h.mono fun v ⟨a, _, ha, _⟩ => ⟨a, ha⟩
    have ed : Eigen d := h.mono fun v ⟨_, b, _, hb, _⟩ => ⟨b, hb⟩
    have eW : ∀ i, Eigen (W.f i) := fun i => h.mono fun v ⟨_, _, _, _, b, hb, _⟩ => ⟨b i, hb i⟩
    obtain ⟨Lc, hLc⟩ := E c ec
    obtain ⟨Ld, hLd⟩ := E d ed
    choose L hL using fun i => E (W.f i) (eW i)
    have := congrFun (hadd F A c d W Lc Ld L (fun n τ => (hA n τ).1) h hLc hLd hL) τ
    rw [hp c Lc ec hLc, hp d Ld ed hLd]
    simp only [fun i => hp (W.f i) (L i) (eW i) (hL i)]
    exact this
  · intro f τ ef
    obtain ⟨L, hL⟩ := E f ef
    obtain ⟨g, hg⟩ := hcj F f
    obtain ⟨S, a, hP⟩ := par_of_eigen ef
    have hS : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
    have h1 : ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map conj) := hS.mono fun v hv => ⟨a v, hP v hv, hg v _ (hP v hv)⟩
    have h2 : ∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (·⁻¹)) := hS.mono fun v hv => ⟨a v, hP v hv, by
      rw [((ok.api F).uni S a ⟨f, hP⟩ v hv).1]; exact hg v _ (hP v hv)⟩
    have eg : Eigen g := h1.mono fun v ⟨a, _, ha⟩ => ⟨_, ha⟩
    obtain ⟨L', hL'⟩ := E g eg
    have e1 := (hilU F A f g L L' τ hL hL').2 h1
    have e2 := hdual f g τ h2
    rw [hp f L ef hL, hp g L' eg hL'] at e2
    rw [hp f L ef hL]
    refine ⟨by simp [ex, hL.1 τ], neg_conj (e1.symm.trans e2)⟩
  · intro f τ h
    obtain ⟨hc, hs⟩ := hchf F 1 ⟨continuous_const, fun _ => by simp, fun _ => rfl⟩
    let o : Form F := ⟨1, one_pos, _, hc⟩
    have ho : IsArchimedeanParameterList volume A o fun _ => [((0 : ℤ), (0 : ℂ))] := hil1 F ℝ (F →+* ℂ) A volume o (fun _ => (0, 0)) hsd rfl (fun i t g => by simp [o, ArchimedeanWhittaker.ch])
    have hso : ∀ v, Sat v o.φ {1} := fun v => hs v 1 fun t j _ => by simp
    have eo : Eigen o := Eventually.of_forall fun v => ⟨_, hso v⟩
    have ef : Eigen f := h.mono fun v hv => ⟨_, hv⟩
    obtain ⟨L, hL⟩ := E f ef
    rw [hp f L ef hL]
    have := (hilU F A o f _ L τ ho hL).1 (h.mono fun v hv => ⟨_, hso v, hv⟩)
    simpa [ex] using this

end GeneralLinearForms.Proofs₂.AdditiveExponentsEigenParameter
