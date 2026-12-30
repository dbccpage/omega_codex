import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.WhittakerCoefficient
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.SameComponents
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.GlobalUnfolding
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Arch
open ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding RankinSelbergTheory.WhittakerModels.XArch
open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k] [IsCMField k] {N n : ℕ} {Tw : Tower2 k} {i i' : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i}

def SphAt (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k N → ℂ) : Prop := ∀ u ∈ RamanujanSelberg.KO w N, ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding w u) = φ x

def ArchimedeanWhittakerSpherical : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ _ _ g n _ => ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∃ V : Set (InfinitePlace k → Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ → ℂ), ∀ i (τ : ArtinGalois.PW.Mem Tw i),
    {Wi | ∃ φ Wf, (Iso τ φ ∧ ∀ w ∉ Tw.S, SphAt w φ) ∧ φ ≠ 0 ∧ IsArchimedeanKFinite φ ∧ WhittakerFactorsOverPlaces g φ Wi Wf} = V

theorem kFin_iff (φ : RankinSelbergTheory.G k N → ℂ) : IsArchimedeanKFinite (fun x => φ (e x)) ↔ AutomorphicRepresentationsGL.IsRightTranslationFinite ((·, 1) '' (LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL k N : Set (RankinSelbergTheory.ArchimedeanGL₃ k N))) φ := by
  have key (w : AutomorphicRepresentationsGL.CP k) : FiniteDimensional ℂ (Submodule.span ℂ {f : RamanujanSelberg.G k N → ℂ | ∃ u : GL (Fin N) ℂ,
      u.val ∈ Matrix.unitaryGroup (Fin N) ℂ ∧ f = fun x => φ (e (x * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w.1 u))}) ↔ AutomorphicRepresentationsGL.IsRightTranslationFinite (AutomorphicRepresentationsGL.jC w '' AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) φ := by
    refine Module.Finite.iff_fg.trans (.trans ?_ Module.Finite.iff_fg.symm)
    rw [← Submodule.fg_map_iff _ (LinearMap.funLeft_injective_of_surjective ℂ ℂ _ (e (K := k) (n := N)).surjective), Submodule.map_span, Set.image_image, Set.image_image]
    refine iff_of_eq (congrArg _ (congrArg _ (Set.ext fun f => exists_congr fun u => and_congr (Matrix.mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm) ?_)))
    simp only [map_mul, ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, (RamanujanSelberg.isoB k N e isAdelicModelComparison_productModelEquiv).2.2.2.1 w]; exact eq_comm
  refine ⟨fun h => rightFinite_mono (rightFinite_pi (H := RankinSelbergTheory.G k N) ((MonoidHom.inl _ _).comp (.inr _ _)) (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) fun w => ?_) ?_,
    fun h w => (key ⟨w, IsTotallyComplex.isComplex w⟩).2 (rightFinite_mono h ?_)⟩
  · exact (key w).1 (h w.1)
  · rintro _ ⟨u, m, rfl⟩
    exact ⟨u.2, fun w => m.2 w trivial, Prod.ext (Prod.ext (funext fun w =>
      absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))) rfl) rfl⟩
  · rintro _ ⟨u, m, rfl⟩; exact ⟨_, (RankinSelbergTheory.WhittakerModels.plC _).k1 u m, rfl⟩

theorem exists_rep {f : RamanujanSelberg.G k (2 * n + 1) → ℂ} (h : IsFormOfMember τ f) : ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin (2 * n + 1)), π.Unitary ∧
    (∀ σ, π.inf σ = (Tw.l σ).map fun m : ℤ => (m : ℂ)) ∧ ∀ w ∉ Tw.S, (π.loc w).Sph ∧ RamanujanSelberg.Sat w f (RamanujanSelberg.satR π w) := by
  obtain ⟨c, -, wt, sat, -⟩ := h
  obtain ⟨π, hu, l⟩ := RamanujanSelberg.down k ⟨2 * n + 1, Nat.succ_pos _, f, c⟩
  exact ⟨π, hu, fun σ => l.2 _ _ (wt σ), fun w m => ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ f π w l).1 _ (sat ⟨w, m⟩)).imp_right fun h => by rw [h]; exact sat ⟨w, m⟩⟩

theorem exists_same (sg : ArtinGalois.AutomorphicAnalyticInputs.SatakeG) (hN : Tw.N = 2 * n + 1) {g : GlobalChoices k} {φ : RamanujanSelberg.G k (2 * n + 1) → ℂ} {Wi Wf} (h : Iso τ φ)
    (ae : ∀ᶠ w in cofinite, SphAt w φ) (fin : IsArchimedeanKFinite φ) (fac : WhittakerFactorsOverPlaces g φ Wi Wf) (τ' : ArtinGalois.PW.Mem Tw i') :
    ∃ φ' Wf', (Iso τ' φ' ∧ ∀ w ∉ Tw.S, SphAt w φ') ∧ φ' ≠ 0 ∧ IsArchimedeanKFinite φ' ∧ WhittakerFactorsOverPlaces g φ' Wi Wf' := by
  have n0 : 0 < 2 * n + 1 := Nat.succ_pos _
  obtain ⟨φ, rfl⟩ : ∃ ψ : RankinSelbergTheory.G k (2 * n + 1) → ℂ, φ = fun x => ψ (e x) := ⟨φ ∘ e.symm, by simp⟩
  obtain ⟨c, f, hf, eig⟩ := h
  obtain ⟨f', hf'⟩ : ∃ f : RamanujanSelberg.G k (2 * n + 1) → ℂ, IsFormOfMember τ' f := by
    obtain ⟨t, -, h⟩ := i'.2.2
    obtain ⟨⟨m, _, f, c⟩, h⟩ := (h.subset τ'.2.1).1
    obtain rfl : m = 2 * n + 1 := h.1.1.trans hN
    exact ⟨f, c, h⟩
  obtain ⟨π, hu, inf, sat⟩ := exists_rep hf
  obtain ⟨π', hu', inf', sat'⟩ := exists_rep hf'
  have cb := Norm.cb_of_isCuspForm_comp c
  have mem : φ ∈ π.1 := RamanujanSelberg.CuspFormDictionary.mem_of_sat isAdelicModelComparison_productModelEquiv n0 c <| by
    filter_upwards [ae, Tw.S.eventually_cofinite_notMem] with w s m
    obtain ⟨-, card, -, h⟩ := sat w m
    refine ⟨card, s, fun ϖ u j le x => ?_⟩
    obtain ⟨t, e1, e2⟩ := eig w m (RamanujanSelberg.blockScalarDiagonal j ϖ)
    obtain ⟨y, y0⟩ := Function.ne_iff.1 hf.1.ne
    rw [e2, mul_right_cancel₀ y0 ((h ϖ u j le y).symm.trans (congrFun e1 y))]; rfl
  obtain ⟨a, -, sh⟩ := exists_shift (g.Z (2 * n + 1))
  generalize AutomorphicRepresentationsGL.rationalToAdelicGL₄ k _ (CMBaseChange.diagonalPowerMatrix₂ a (2 * n + 1)) = d at sh
  obtain ⟨F, hF⟩ : ∃ F : RankinSelbergTheory.ArchimedeanGL₃ k (2 * n + 1) → ℂ, ∀ x, F (d * e x).1 = ∏ w, Wi w (cI w x) :=
    ⟨fun y => ∏ w, Wi w ((d.1⁻¹ * y).2 ⟨w, IsTotallyComplex.isComplex w⟩).val, fun x => by beta_reduce; rw [Prod.fst_mul, inv_mul_cancel_left]; rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : RankinSelbergTheory.GF k (2 * n + 1) → ℂ, ∀ y, RankinSelbergTheory.PartialWhittakerCoefficient (RankinSelbergTheory.χb k true) 1 φ y = F y.1 * C y.2 := ⟨fun y => ∏ᶠ w, Wf w (cp w (d.2⁻¹ * y)), fun y => by
    obtain ⟨x, rfl⟩ : ∃ x, d * e x = y := (mul_left_surjective d).comp e.surjective y
    beta_reduce; rw [← sh φ cb, fac, hF, Prod.snd_mul, inv_mul_cancel_left]; rfl⟩
  obtain ⟨V, adm, ⟨z, z0⟩, sph⟩ := exists_adm n0 hu'
  obtain ⟨φ', m', wk⟩ := transfer RamanujanSelberg.bdd n0 hu hu' (RankinSelbergTheory.Main.h2 k _ π π' hu hu' fun σ => (inf σ).trans (inf' σ).symm) ⟨φ, mem⟩ cb.bdd cb.ne
    ((kFin_iff φ).1 fin) hC adm
  have cb' := RamanujanSelberg.bdd k _ π' n0 hu' φ' m' fun h => cb.ne <| RankinSelbergTheory.WhittakerModels.eq_zero_of_WK_eq_zero n0 (RankinSelbergTheory.WhittakerModels.additiveCharacter_property true) mem fun y =>
    (hC y).trans (mul_eq_zero_of_left ((mul_eq_zero_iff_right z0).1 ((wk (y.1, z)).symm.trans (by simp [h, RankinSelbergTheory.PartialWhittakerCoefficient]))) _)
  have c' := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom k _ e φ' isAdelicModelComparison_productModelEquiv cb'
  have key (w) (m : w ∉ Tw.S) : ∃ α : Fin (2 * n + 1) → ℂ, RamanujanSelberg.Sat w f' (AutomorphicRepresentationsGL.ms α) ∧ RamanujanSelberg.Sat w (fun x => φ' (e x)) (AutomorphicRepresentationsGL.ms α) := by
    obtain ⟨-, -, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k _ π' w
    obtain ⟨α, p⟩ := s.1 (sat' w m).1
    have fix (u h) := sph_of n0 hu' ⟨φ', m'.1⟩ wk (sph w (sat' w m).1 u h)
    refine ⟨α, t α p ▸ (sat' w m).2, by simp [AutomorphicRepresentationsGL.ms], ?_⟩
    simp only [RamanujanSelberg.hecke, map_mul, (RamanujanSelberg.isoB k _ e isAdelicModelComparison_productModelEquiv).2.1]
    exact ⟨fun u h x => congrFun (fix u ((RamanujanSelberg.hkL k _ w).1.le h)) (e x), fun ϖ u j le x => RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k _ π' w α p φ' m' fix ϖ u j le (e x)⟩
  refine ⟨_, fun w y => V w (cp w d.2 * y), ⟨⟨c', f', hf', fun w m x => ?_⟩, fun w m => (key w m).elim fun _ h => h.2.2.1⟩, c'.ne,
    (kFin_iff φ').2 (rightFinite_mono m'.2 (Set.forall_mem_image.2 fun _ h => LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨h, one_mem _⟩)), fun x => ?_⟩
  · obtain ⟨α, s, s'⟩ := key w m
    have ne (j) : α j ≠ 0 := fun h => ArtinGaloisProofs.WeakTransferDataEquality.sat_zero c'.ne s' (Multiset.mem_map.2 ⟨j, Finset.mem_univ j, h⟩)
    exact ⟨_, funext fun y => (sg k w _).1 _ α x y s ne, funext fun y => (sg k w _).1 _ α x y s' ne⟩
  · rw [sh φ' cb', wk, hF]; simp only [Prod.snd_mul, map_mul]; rfl

theorem archimedeanWhittakerSpherical_holds : ArchimedeanWhittakerSpherical := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sg, -⟩ k _ _ _ _ _ _ _ _ _ _ _ g n _ _ Tw hN
  refine ⟨⋃ (i) (τ : ArtinGalois.PW.Mem Tw i), {Wi | ∃ φ Wf, (Iso τ φ ∧ ∀ w ∉ Tw.S, SphAt w φ) ∧ φ ≠ 0 ∧ IsArchimedeanKFinite φ ∧ WhittakerFactorsOverPlaces g φ Wi Wf},
    fun i τ => Set.ext fun Wi => ⟨fun h => Set.mem_iUnion₂.2 ⟨i, τ, h⟩, fun h => ?_⟩⟩
  obtain ⟨_, _, φ, Wf, h, -, fin, fac⟩ := Set.mem_iUnion₂.1 h
  exact exists_same sg hN h.1 (Tw.S.eventually_cofinite_notMem.mono h.2) fin fac τ

end ArtinSoluble.X.A12.Arch
