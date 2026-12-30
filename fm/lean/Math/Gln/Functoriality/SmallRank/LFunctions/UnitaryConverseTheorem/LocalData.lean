import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.LocalRepresentations
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open RankinSelbergTheory (em iT ad χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac)
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev G (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
structure Dat (k : Fld) [NumberField k] (n : ℕ) where
  S : Finset (AutomorphicTensorProduct.Pl k)
  t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n
  φ : CD S (n + 1)
  ω : Hecke k
  𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ)
  x₀ : ℝ
  hn : 2 ≤ n
  ne : S.Nonempty
  uh : UH ω
  loc : ∀ v ∉ S, IrrM (ψv v) (φ.D v) ∧ ∀ z, ‖(ccM ((φ.D v).bind supp) z : ℂ)‖ = 1
  fam : TotallyRealFunctoriality.WhittakerFamily ω 𝒲
  nice : TotallyRealFunctoriality.IsNiceForAllTwists t φ 𝒲 x₀
variable {k : Fld} [NumberField k] {n : ℕ}
def Dat.f (D : Dat k n) : AutomorphicTensorProduct.Pl k → ℤ := D.nice.choose_spec.choose
abbrev Dat.L (D : Dat k n) := ∀ u : AutomorphicTensorProduct.Pl k, RamifiedLocalData (D.t u) (lch D.ω u) (D.f u)
def GlobalWhittakerProduct {D : Dat k n} (L : D.L) (b : Bool) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  W g.1 * ξ g.2 * ∏ u ∈ D.S, (L u).w b (cp u g.2)
def InLocalSubgroups {D : Dat k n} (L : D.L) (g : G k (n + 1)) : Prop := ∀ u ∈ D.S, cp u g.2 ∈ (L u).K'
def ForAllConverseLocalData (P : ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), D.L → Prop) : Prop :=
  In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n) (L : D.L), P k n D L
def ConverseDatumLocalFamily : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), LocFam (LocalWhittakerSpaces D.φ) ∧ ∀ v (hv : v ∉ D.S),
  (rho D.φ v).Good ∧ Generic (rho D.φ v) (ψv v) ∧ supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := ptV k v) (rho D.φ v)) = (D.φ.D v).bind supp ∧
    IsLocalCentralCharacter (rho D.φ v) (ccM ((D.φ.D v).bind supp)) ∧ (LocalWhittakerSpaces D.φ ⟨v, hv⟩ : Set _) = Wh (rho D.φ v) (ψv v)
def ClassE : Prop := In → ∀ (k : Fld) [NumberField k] (n : ℕ) (D : Dat k n), Concl (LocalWhittakerSpaces D.φ) →
  ∃ A : Isob k, rank A = n + 1 ∧ ∀ v ∉ D.S, isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
def WhittakerGaugeBound : Prop := ForAllConverseLocalData fun _ _ _ D L => ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ b, IsGaugeBounded true (GlobalWhittakerProduct L b W ξ) ∧ IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerProduct L b W ξ))
def Eul : Prop := ForAllConverseLocalData fun k _ n D L => ∃ C : ℂ, ∀ (μ : Measure (G k n)) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN →
  ∀ π : Cusp k (Fin n), π.Unitary → ∃ w : RankinSelbergTheory.ArchimedeanGL₃ k n → ℂ, w ≠ 0 ∧ Fac false π w ∧ ∀ W ∈ D.𝒲, ∀ ξ, Pure (LocalWhittakerSpaces D.φ) ξ →
    ∀ W', Adm false π W' → ∃ (I : ℂ → ℂ) (x₁ : ℝ), Differentiable ℂ I ∧ RankinSelbergTheory.Poly I ∧ ∀ s : ℂ, x₁ < s.re →
      I s = ∫ h in DN, GlobalWhittakerProduct L true W (productOutside ξ) (em n.le_succ h) * pW w W' h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ ∧
      I (1 - s) = C * ∫ h in DN, dualWhittaker₃ (GlobalWhittakerProduct L false W (productOutside ξ)) (em n.le_succ h) * dualWhittaker₃ (pW w W') h * (ad h : ℂ) ^ (s - 1 / 2) ∂μ
def UV : Prop := ForAllConverseLocalData fun _ _ _ D L => ∃ C : ℂ, ∀ W ∈ D.𝒲, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InLocalSubgroups L g →
  ser (GlobalWhittakerProduct L true W ξ) g = C * ser (dualWhittaker₃ (GlobalWhittakerProduct L false W ξ)) (iT g)
def Aut : Prop := ForAllConverseLocalData fun _ _ _ D _ => ∃ Ψ, AutFam (LocalWhittakerSpaces D.φ) Ψ
def WhittakerGaugeReduction₃ : Prop := ConverseDatumLocalFamily → WhittakerGaugeBound
def EulerProductReduction₂ : Prop := SimpleTraceFormula.SimpleSupercuspidalProperties → ConverseDatumLocalFamily → WhittakerGaugeBound → Unfolding₂ → Eul
def SeriesEqualityReduction : Prop := ConverseDatumLocalFamily → WhittakerGaugeBound → UnitaryConverseTheorem.Cp.Conv → Unfolding₂ → MellinInversion → Spec → Eul → UV
def AutomorphyReduction : Prop := ConverseDatumLocalFamily → WhittakerGaugeBound → UnitaryConverseTheorem.Cp.Conv → UV → Aut
end SolubleTowers.UnitaryConverse
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct ClassEmbedsInProduct Dat)
theorem converseDatumLocalFamily_holds : ConverseDatumLocalFamily := fun _ k _ n D => by
  have WS : ∀ v : SymplecticTransfer.Pf k D.S, ∃ Λ, LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData (rho D.φ v.1).π (ψv v.1) Λ := fun v =>
    LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 (C2.rho_spec D.φ v.2).1 (C2.rho_spec D.φ v.2).2.1
  refine ⟨⟨fun v => C2.localWhittakerSpaces_rightInvariant D.φ v, fun v W hW => ?_, fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, rfl⟩ := C2.wf_of_mem Sw hW
    exact SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 Sw.s y).mono fun j e => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply, e])
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, hy⟩ := Sw.one
    exact ⟨_, Submodule.subset_span (Sw.wh.2 ⟨y, rfl⟩), by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, hy]⟩
  · obtain ⟨b, hb⟩ := D.φ.unr
    have hu : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.Unram v.1 (ψv v.1) ∧
        ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) :=
      Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb)
    filter_upwards [hu] with v ⟨un, hv⟩
    obtain ⟨g, w, sp⟩ := C2.rho_spec D.φ v.2
    have e : (D.φ.D v.1).bind supp = D.φ.D v.1 := BaseChangeAndInduction.LocalWhittakerBounds₃.bind_self _ fun a ha => by
      obtain ⟨z, -, rfl⟩ := hv a ha
      exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp
    have s : (rho D.φ v.1).Sph := AutomorphicTensorProduct.sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1) (D.φ.gen v.1 v.2).1 (D.loc v.1 v.2).1
      (fun a ha => let ⟨z, _, h⟩ := hv a ha; ⟨z, h⟩) g (by rw [sp, e])
    exact C2.exists_spherical_whittaker_one_eq_one g w s (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 un
  · obtain ⟨g, w, sp⟩ := C2.rho_spec D.φ hv
    refine ⟨g, w, sp, ?_, ?_⟩
    · have c := BaseChangeAndInduction.cc_spec (x := ptV k v) g
      have d : 0 < dm (cl (x := ptV k v) (rho D.φ v)) := by
        rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV k v) g]; simp
      rwa [← BaseChangeAndInduction.multisetCentralChar_support d, sp] at c
    · obtain ⟨Λ, Sw⟩ := WS ⟨v, hv⟩
      exact C2.span_whittakerModel_eq Sw
open AutomorphicTensorProduct.Xc in
theorem classE : ClassE := by
  intro _ k _ n D hC
  obtain ⟨l, ρ, z, -, hT⟩ := hC
  have pos : ∀ i, 0 < l.m i := fun i => by
    have := Fintype.card_congr (l.e i).toEquiv
    rw [Fintype.card_fin] at this
    rw [← this]; exact Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B l.β i)
  let A : Isob k := (Finset.univ.val : Multiset (Fin l.β.r)).map fun i => cf ((ρ i).twAbs (z i)) (pos i)
  refine ⟨A, ?_, fun v hv => ?_⟩
  · have : AutomorphicTensorProduct.rank A = ∑ i, l.m i := by
      simp only [AutomorphicTensorProduct.rank, A, Multiset.map_map]; rfl
    exact this.trans ((Finset.sum_congr rfl fun i _ => by
      have := Fintype.card_congr (l.e i).toEquiv
      rw [Fintype.card_fin] at this; exact this.symm).trans (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card l.β))
  obtain ⟨T, hT⟩ := hT ⟨v, hv⟩
  have sp := C2.rho_spec D.φ hv
  have emb : AutomorphicRepresentationsGL.Lc.Emb (l.I ρ z v) (rho D.φ v) := emb_nz sp.1 hT
  let π' : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (l.β.B i) v) := fun i => reidx (l.e i).toEquiv ((ρ i).loc v)
  have dat : LocalHarmonicAnalysis.LinkedSegments.Dat (x := ptV k v) l.β (fun i => (π' i).tw (z i)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_reidx _ (LocalCoefficients.locF_holds k _ (ρ i) v).1.1) _,
      congrArg List.ofFn (funext fun i => cl_blk (ρ i) v (z i) _)⟩
  have e0 : AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0 = l.I ρ z v := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := ptV k v) π' z
  have emb' : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0) (rho D.φ v) := by rw [e0]; exact emb
  have el : ClassEmbedsInProduct (x := ptV k v) (cl (x := ptV k v) (rho D.φ v)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨n + 1, rho D.φ v, l.β, _, sp.1, rfl, dat, emb'⟩
  have hs := (LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq el).supp
  have hI : isobaricSupport A v = (D.φ.D v).bind supp := by
    rw [← sp.2.2, hs, List.map_ofFn, List.sum_ofFn]
    simp only [isobaricSupport, A, Multiset.bind, Multiset.map_map]; rfl
  refine ⟨hI, fun u π hπ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
  have e1 : (D.φ.D v).bind supp = D.φ.D v := by
    have : ∀ a ∈ D.φ.D v, supp a = {a} := fun a ha => by
      obtain ⟨w, rfl⟩ := u a ha
      exact LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont w))
    rw [Multiset.bind_congr this, Multiset.bind_singleton, Multiset.map_id']
  obtain ⟨y, y0, hy⟩ := AutomorphicTensorProduct.sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (D.φ.gen v hv).1 (D.loc v hv).1 u sp.1 (le_of_eq (sp.2.2.trans e1))
  obtain ⟨U, iU, mU, eU⟩ := emb
  have s := UnitaryConverseTheorem.ind_unr (mU y) (fun h => y0 (iU (h.trans (map_zero U).symm))) (fun κ hκ => (eU κ y).symm.trans (congrArg U (hy κ hκ))) i
  exact AutomorphicTensorProduct.Sl.sph_abs (z i) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s)
end SolubleTowers.UnitaryConverse
end
end
