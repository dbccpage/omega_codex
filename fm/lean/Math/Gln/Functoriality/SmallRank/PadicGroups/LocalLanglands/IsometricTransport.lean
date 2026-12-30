import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricExtensions
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaces
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.tr
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

structure Cmp (x y : Pt) (c : y.K ≃+* x.K) : Prop where
  tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c
  ic : IsCh x.k x.P = IsCh y.k y.P
  irreducibleCharacters_eq : IrC x = IrC y
  chq : ∀ μ : Chr x, chQ y (cU c μ) = chQ x μ
  gd : ∀ ψ : AddChar x.K Circle, GoodPsi x ψ → gD y (AutomorphicRepresentationsGL.Ld.pψ c ψ) = gD x ψ

variable {x y : Pt} {c : y.K ≃+* x.K}

theorem cU_cU_symm (ν : Chr y) : cU c (cU c.symm ν) = ν := by
  ext a; simp only [cU, MonoidHom.comp_apply]; congr 2; ext; simp

theorem cU_symm_cU (μ : Chr x) : cU c.symm (cU c μ) = μ := by
  ext a; simp only [cU, MonoidHom.comp_apply]; congr 2; ext; simp

theorem Cmp.symm (C : Cmp x y c) : Cmp y x c.symm where
  tp := C.tp.symm
  ic := C.ic.symm
  irreducibleCharacters_eq := C.irreducibleCharacters_eq.symm
  chq ν := by have := C.chq (cU c.symm ν); rw [cU_cU_symm] at this; exact this.symm
  gd ψ' G1 := by
    have G2 : GoodPsi x (AutomorphicRepresentationsGL.Ld.pψ c.symm ψ') := goodPsi_pull C.tp.symm G1
    have := C.gd _ G2
    have e : AutomorphicRepresentationsGL.Ld.pψ c (AutomorphicRepresentationsGL.Ld.pψ c.symm ψ') = ψ' := by
      have := pψ_symm (c := c.symm) ψ'; rwa [RingEquiv.symm_symm] at this
    rw [e] at this; exact this.symm

def pP (c : y.K ≃+* x.K) (p : SupportCharacterPair x) : SupportCharacterPair y := (p.1.map (pull c.toRingHom), p.2)

theorem rank_map_pullback (C : Cmp x y c) (S : Multiset (Cl x)) : rk (S.map (pull c.toRingHom)) = rk S := by
  simp only [rk, Multiset.map_map, Function.comp_def, rank_pull_class C.tp]

theorem ok_pP_of_cmp (C : Cmp x y c) {p : SupportCharacterPair x} (hp : Ok p) : Ok (pP c p) := by
  refine ⟨fun a m => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
    exact cuspidal_pull_class C.tp (hp.1 b hb)
  · show IsCh y.k y.P _ _
    rw [← C.ic]; simp only [pP, rank_map_pullback C]; exact hp.2

theorem pP_map_zero : pP c (0 : SupportCharacterPair x) = 0 := by simp [pP]
theorem pP_map_add (p q : SupportCharacterPair x) : pP c (p + q) = pP c p + pP c q := by
  simp only [pP, Prod.fst_add, Prod.snd_add, Multiset.map_add]; rfl
theorem pP_twP (C : Cmp x y c) (μ : Chr x) (p : SupportCharacterPair x) : pP c (twP μ p) = twP (cU c μ) (pP c p) := by
  simp only [pP, twP, Multiset.map_map, Function.comp_def, tw_pull, C.chq]
theorem pP_duP (p : SupportCharacterPair x) : pP c (duP p) = duP (pP c p) := by
  simp only [pP, duP, Multiset.map_map, Function.comp_def, pull_classDual]

theorem span_pullbackFamily (C : Cmp x y c) {𝓑 : Set (SupportCharacterPair x)} {p : SupportCharacterPair x} (hp : Sp 𝓑 p) : Sp (pullbackFamily₂ c.toRingHom 𝓑) (pP c p) := by
  induction hp with
  | base p hp => exact Sp.base _ ⟨p, hp, rfl⟩
  | zero => rw [pP_map_zero]; exact Sp.zero
  | add p q _ _ ih1 ih2 => rw [pP_map_add]; exact Sp.add _ _ ih1 ih2
  | tw p μ hμ _ ih => rw [pP_twP C]; exact Sp.tw _ _ (BaseChangeAndInduction.QuadraticBaseChangeDatum.continuous_transportChar C.tp hμ) ih
  | canc p q _ _ hok ih1 ih2 => exact Sp.canc _ _ (by rw [← pP_map_add]; exact ih1) ih2 (ok_pP_of_cmp C hok)

theorem trans (C : Cmp x y c) {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} (P : Pre ψ 𝓑) (S : Span 𝓑) (T : Tot 𝓑) :
    Pre (AutomorphicRepresentationsGL.Ld.pψ c ψ) (pullbackFamily₂ c.toRingHom 𝓑) ∧ Span (pullbackFamily₂ c.toRingHom 𝓑) ∧ Tot (pullbackFamily₂ c.toRingHom 𝓑) := by
  have okc : ∀ {S : Multiset (Cl x)}, AllCuspidal S → ∀ μ : Chr x, Continuous μ → ∀ a ∈ S.map (tw μ), 0 < dm a ∧ IsGenericClass ψ a :=
    fun hS μ hμ a ha => ⟨(hS.tw hμ a ha).pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp P.good (hS.tw hμ a ha)⟩
  refine ⟨⟨goodPsi_pull C.tp P.good, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact ok_pP_of_cmp C (P.ok p hp)
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨duP p, P.du p hp, pP_duP p⟩
  · refine ⟨_, P.one, ?_⟩
    have e1 : cU c (1 : Chr x) = 1 := MonoidHom.one_comp _
    have e2 := C.chq 1
    rw [e1] at e2
    show pP c _ = _
    simp only [pP, Multiset.map_singleton, pull_character_class, e1, e2]
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨c0, hc0, H⟩ := P.gam p hp q hq
    refine ⟨c0, hc0, fun μ' hμ' => ?_⟩
    obtain ⟨ν, rfl⟩ : ∃ ν, μ' = cU c ν := ⟨cU c.symm μ', (cU_cU_symm μ').symm⟩
    have hν : Continuous ν := by
      have := BaseChangeAndInduction.QuadraticBaseChangeDatum.continuous_transportChar C.tp.symm hμ'; rwa [cU_symm_cU] at this
    have hp1 := (P.ok p hp).1
    have hq1 := (P.ok q hq).1
    have eS : (pP c p).1.map (tw (cU c ν)) = (p.1.map (tw ν)).map (pull c.toRingHom) := by
      simp only [pP, Multiset.map_map, Function.comp_def, tw_pull]
    have hq0 : ∀ a ∈ q.1, 0 < dm a ∧ IsGenericClass ψ a := fun a ha => ⟨(hq1 a ha).pos, LocalHarmonicAnalysis.LinkedSegments.Cu.gp P.good (hq1 a ha)⟩
    show MeromorphicEq (multisetGammaFactor ((pP c p).1.map (tw (cU c ν))) (q.1.map (pull c.toRingHom)) (AutomorphicRepresentationsGL.Ld.pψ c ψ))
      fun s => c0 * gD y (AutomorphicRepresentationsGL.Ld.pψ c ψ) (p.2 * q.2 * chQ y (cU c ν)) s
    rw [eS, multisetGammaFactor_pull C.tp P.good (okc hp1 _ hν) hq0, C.chq, C.gd ψ P.good]
    exact H ν hν
  · intro n θ hθ
    rw [← C.irreducibleCharacters_eq] at hθ
    obtain ⟨p, q, hp, hq, e⟩ := S n θ hθ
    exact ⟨pP c p, pP c q, span_pullbackFamily C hp, span_pullbackFamily C hq, e⟩
  · intro a ha
    obtain ⟨θ, hs⟩ := T _ (cuspidal_pull_class C.tp.symm ha)
    refine ⟨θ, ?_⟩
    have := span_pullbackFamily C hs
    simp only [pP, Multiset.map_singleton, pull_symm'] at this
    exact this

end LocalLanglandsCorrespondence.tr
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence
open WeilDeligneTheory BaseChangeAndInduction

theorem tr.cmp_le {x y : Pt} {e : x.K →+* y.K} (h : x.IsLocalExtension y) (hD : x.D = y.D) (he : x.IsExt y e) :
    tr.Cmp y x (tr.eqv h hD he) where
  tp := tr.tp h hD he
  ic := (tr.isCh_eq_of_le h hD).symm
  irreducibleCharacters_eq := (tr.isIrredWeilChar_eq_of_decomposition_eq h hD).symm
  chq := tr.reciprocityChar_comp_equiv h hD he
  gd ψ G0 := tr.gD_eqv_transport h hD he ψ G0

theorem trP : PairTransport := fun x y e ψ 𝓗 h hD he P S T => by
  have := tr.trans (tr.cmp_le h hD he) P S T
  rw [tr.eqv_hom] at this
  exact ⟨_, this⟩

theorem trG (_A : GaloisWeilCharacterProperties) : TrG := fun x y h hD => by
  obtain ⟨e, he, -⟩ := WeilDeligneTheory.F.ext x y h
  constructor
  · rintro ⟨ψ, 𝓑, P, S, T⟩
    exact ⟨_, _, tr.trans (tr.cmp_le h hD he).symm P S T⟩
  · rintro ⟨ψ, 𝓑, P, S, T⟩
    exact ⟨_, _, tr.trans (tr.cmp_le h hD he) P S T⟩

end LocalLanglandsCorrespondence
end
end
