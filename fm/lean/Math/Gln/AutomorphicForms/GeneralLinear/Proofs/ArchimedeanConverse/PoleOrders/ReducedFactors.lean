import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ReducedGammaFactors
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReducedFactorPoleOrders
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k]

def Good (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f : Form k) (l : ℂ → ℂ) : Prop := ∃ L q l', IsArchimedeanParameterList volume A f L ∧ Red ℝ (L τ) q l l'

theorem par_ex (f : Form k) (h : Eigen f) : ∃ (S : Finset (Pl k)) (t : Sys k), Par f S t := by
  have hf : {v | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hf.toFinset, fun v => if hv : ∃ a, Sat v f.φ a then hv.choose else 0, fun v hv => ?_⟩
  have hv' : ∃ a, Sat v f.φ a := by
    by_contra hc; exact hv (hf.mem_toFinset.2 hc)
  simp only [dif_pos hv']
  exact hv'.choose_spec

theorem good_ex (hcs : ArchimedeanParameters.St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hred : ArchimedeanWhittakerIntegrals.St_red) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f : Form k) (h : Eigen f) : ∃ l, Good A τ f l := by
  obtain ⟨S, t, ht⟩ := par_ex f h
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S t ht
  obtain ⟨L, hL, _⟩ := hmod k ℝ volume (k →+* ℂ) A 1 f M 𝒰 GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR (Or.inl rfl) hCS hne
  obtain ⟨q, l, l', h1, h2, h3, h4, h5⟩ := hred ℝ (L τ : Multiset CharacterEntry)
  exact ⟨l, L, q, l', hL, h1, h2, h3, h4, h5⟩

def PreservedFormRelation (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f g : Form k) : Prop := (Eigen f ↔ Eigen g) ∧ (Eigen f → ∀ l l', Good A τ f l → Good A τ g l' → ∀ s, analyticOrderAt l s = analyticOrderAt l' s)

theorem tt_same (hoc : ReducedFactorOrdersDependOnClass) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {f g : Form k} (h : Same f g) : PreservedFormRelation A τ f g := by
  have ef : Eigen f := h.mono fun v ⟨a, h1, _⟩ => ⟨a, h1⟩
  have eg : Eigen g := h.mono fun v ⟨a, _, h1⟩ => ⟨a, h1⟩
  refine ⟨⟨fun _ => eg, fun _ => ef⟩, fun _ l l' ⟨L, q, m, hL, hR⟩ ⟨L', q', m', hL', hR'⟩ s => ?_⟩
  exact hoc k A f g τ L L' q l m q' l' m' ef h hL hL' hR hR' s

theorem tt_gen (hcs : ArchimedeanParameters.St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hred : ArchimedeanWhittakerIntegrals.St_red) (hoc : ReducedFactorOrdersDependOnClass) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {f g : Form k} (h : Relation.EqvGen Same f g) : PreservedFormRelation A τ f g := by
  induction h with
  | rel f g h => exact tt_same hoc A τ h
  | refl f =>
    refine ⟨Iff.rfl, fun ef l l' h1 h2 s => ?_⟩
    exact (tt_same hoc A τ (ef.mono fun v ⟨a, h⟩ => ⟨a, h, h⟩ : Same f f)).2 ef l l' h1 h2 s
  | symm f g _ ih => exact ⟨ih.1.symm, fun eg l l' h1 h2 s => (ih.2 (ih.1.2 eg) l' l h2 h1 s).symm⟩
  | trans f g j _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun ef l l' h1 h2 s => ?_⟩
    obtain ⟨m, hm⟩ := good_ex hcs hmod hred A τ g (ih1.1.1 ef)
    rw [ih1.2 ef l m h1 hm s, ih2.2 (ih1.1.1 ef) m l' hm h2 s]

def ChosenFunctionOrOne (Q : (ℂ → ℂ) → Prop) : ℂ → ℂ := if h : ∃ l, Q l then h.choose else 1
def Qq (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f : Form k) (l : ℂ → ℂ) : Prop := ∃ g, Relation.EqvGen Same f g ∧ Eigen g ∧ Good A τ g l

theorem reducedFactor_congr (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) {f g : Form k} (h : Same f g) : Qq A τ f = Qq A τ g := by
  funext l
  refine propext ⟨fun ⟨j, h1, h2⟩ => ⟨j, (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)).trans _ _ _ h1, h2⟩, fun ⟨j, h1, h2⟩ => ⟨j, (Relation.EqvGen.rel _ _ h).trans _ _ _ h1, h2⟩⟩

theorem chosenFunctionOrOne_spec (hcs : ArchimedeanParameters.St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hred : ArchimedeanWhittakerIntegrals.St_red) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f : Form k) (h : Eigen f) : Qq A τ f (ChosenFunctionOrOne (Qq A τ f)) := by
  obtain ⟨l, hl⟩ := good_ex hcs hmod hred A τ f h
  have hex : ∃ l, Qq A τ f l := ⟨l, f, Relation.EqvGen.refl _, h, hl⟩
  unfold ChosenFunctionOrOne; rw [dif_pos hex]; exact hex.choose_spec

theorem differentiable_chosenFunctionOrOne (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f : Form k) : Differentiable ℂ (ChosenFunctionOrOne (Qq A τ f)) := by
  unfold ChosenFunctionOrOne
  split_ifs with h
  · obtain ⟨g, _, _, L, q, l', _, hR⟩ := h.choose_spec
    exact hR.2.1.1
  · exact differentiable_const _

theorem analyticOrderAt_chosenFunctionOrOne_eq (hcs : ArchimedeanParameters.St_cs) (hmod : ArchimedeanModels.PrincipalSeriesModelExists) (hred : ArchimedeanWhittakerIntegrals.St_red) (hoc : ReducedFactorOrdersDependOnClass) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) (f : Form k) (h : Eigen f) (l : ℂ → ℂ) (hl : Good A τ f l) (s : ℂ) :
    analyticOrderAt (ChosenFunctionOrOne (Qq A τ f)) s = analyticOrderAt l s := by
  obtain ⟨g, hg, _, hG⟩ := chosenFunctionOrOne_spec hcs hmod hred A τ f h
  exact ((tt_gen hcs hmod hred hoc A τ hg).2 h l _ hl hG s).symm

theorem exists_pL_ne_zero (L : Multiset CharacterEntry) : ∃ s : ℂ, pL ℝ L s ≠ 0 := by
  refine ⟨((L.map fun x => |x.2.re|).sum + 1 : ℝ), ?_⟩
  unfold pL
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
  have hd : dd ℝ = 1 := by simp [dd]
  simp only [iL, hd, if_true] at hx0
  have hle : |x.2.re| ≤ (L.map fun x => |x.2.re|).sum :=
    Multiset.single_le_sum (fun y hy => by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hy; exact abs_nonneg _) _ (Multiset.mem_map.2 ⟨x, hx, rfl⟩)
  refine Complex.Gammaℝ_ne_zero_of_re_pos ?_ (inv_eq_zero.1 hx0)
  simp only [add_re, ofReal_re, natCast_re]
  have := neg_abs_le x.2.re
  have h2 : (0 : ℝ) ≤ (wt ℝ x.1 : ℝ) := Nat.cast_nonneg _
  linarith

theorem ne_top {A : UniformInfinitePlaces k ℝ (k →+* ℂ)} {τ : k →+* ℂ} {f : Form k} {l : ℂ → ℂ} (h : Good A τ f l) (s : ℂ) : analyticOrderAt l s ≠ ⊤ := by
  obtain ⟨L, q, l', _, hR⟩ := h
  intro htop
  have han : AnalyticOnNhd ℂ l Set.univ := fun z _ => hR.2.1.1.analyticAt z
  have h0 : ∀ᶠ z in 𝓝 s, l z = 0 := analyticOrderAt_eq_top.1 htop
  have hz : Set.EqOn l 0 Set.univ := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ s) h0
  obtain ⟨x, hx⟩ := exists_pL_ne_zero (L τ : Multiset CharacterEntry)
  exact hx (by rw [(hR.2.2.2.1 x).1, hz (Set.mem_univ x)]; simp)

theorem conj_eq (τ : k →+* ℂ) : ComplexEmbedding.conjugate τ = τ :=
  ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _))

end GeneralLinearForms.Proofs₂.ReducedFactorPoleOrders
