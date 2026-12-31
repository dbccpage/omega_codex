import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA)
namespace E2
variable {k : Fld} [NumberField k]
theorem mem_res {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {b : ℤ × ℂ} (hb : b ∈ restrictRealParameterToComplex φ) : ∃ a ∈ φ, b.2.re = a.2 := by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 hb
  refine ⟨a, ha, ?_⟩
  rcases a with ⟨c | c, x⟩
  · rw [Multiset.mem_singleton.1 m]; simp
  · rcases Multiset.mem_cons.1 m with e | e
    · rw [e]; simp
    · rw [Multiset.mem_singleton.1 e]; simp
theorem abs_re_embeddingParameter_lt_half (π : CF k) (u : π.f.Unitary) (φ : k →+* ℂ) {a : ℤ × ℂ} (ha : a ∈ π.f.parameterAtEmbedding φ) : |a.2.re| < 1 / 2 := by
  have ms := RankinSelbergTheory.Main.ms k _ π.f π.2 u
  by_cases h : (InfinitePlace.mk φ).IsReal
  · rw [Cusp.parameterAtEmbedding, dif_pos h] at ha
    obtain ⟨b, hb, e⟩ := mem_res ha
    rw [e]
    exact ms.1 ⟨_, h⟩ _ ((LocalHarmonicAnalysis.parR_iff π.f ⟨_, h⟩ _).2 rfl) b hb
  · rw [Cusp.parameterAtEmbedding, dif_neg h] at ha
    split_ifs at ha
    · exact ms.2 _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π.f _ _).2 rfl) a ha
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
      exact ms.2 _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π.f _ _).2 rfl) c hc
theorem temperedAtInfinity_iff_halfIntegralInfinityType (π : CF k) (u : π.f.Unitary) : TensorProductLocalParameters.TpI π ↔ HalfIntegralInfinityType {π} := by
  constructor
  · intro h φ p hp
    rw [Ar.isobaricInfChar_eq_pPart] at hp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have m : a ∈ π.f.parameterAtEmbedding φ := by simpa [pE] using ha
    exact ⟨a.1, by simp [h φ a m]⟩
  · intro h φ a ha
    obtain ⟨l, hl⟩ := h φ _ (TotallyRealFunctoriality.TemperednessDescent.mem_inf_one π ha)
    have e : (a.2 + (a.1 : ℂ) / 2).re = a.2.re + (a.1 : ℝ) / 2 := by simp
    rw [e] at hl
    refine TotallyRealFunctoriality.TemperednessDescent.zero_of_int (abs_re_embeddingParameter_lt_half π u φ ha) (m := l - a.1) ?_
    push_cast
    linarith
theorem archimedeanTempered_iff_temperedAtInfinity (π : CF k) : TpA π.f ↔ TensorProductLocalParameters.TpI π := by
  constructor
  · rintro ⟨hr, hc⟩ φ a ha
    by_cases h : (InfinitePlace.mk φ).IsReal
    · rw [Cusp.parameterAtEmbedding, dif_pos h] at ha
      obtain ⟨b, hb, e⟩ := mem_res ha
      rw [e]
      exact hr ⟨_, h⟩ _ ((LocalHarmonicAnalysis.parR_iff π.f ⟨_, h⟩ _).2 rfl) b hb
    · rw [Cusp.parameterAtEmbedding, dif_neg h] at ha
      split_ifs at ha
      · exact hc _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π.f _ _).2 rfl) a ha
      · obtain ⟨c, hc', rfl⟩ := Multiset.mem_map.1 ha
        exact hc _ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π.f _ _).2 rfl) c hc'
  · intro h
    refine ⟨fun w ψ H a ha => ?_, fun w ψ H a ha => ?_⟩
    · have e := (LocalHarmonicAnalysis.parR_iff π.f w ψ).1 H
      subst e
      obtain ⟨b, hb, hr⟩ := TotallyRealFunctoriality.TemperednessDescent.exists_mem_restrictRealComplex_re_eq ha
      rw [← hr]
      exact h w.1.embedding b (by rw [TotallyRealFunctoriality.TemperednessDescent.embeddingParameter_eq_restrict_realParameter π w (InfinitePlace.mk_embedding _)]; exact hb)
    · have e := (LocalHarmonicAnalysis.parC_jC_iff_eq π.f w ψ).1 H
      subst e
      exact h w.1.embedding a (by rw [Ar.embeddingParam_embedding₂]; exact ha)
theorem ex_str {x : Pt} {c : Cl x} {t : ℝ} (h : 0 < dm c) (e : Ex c t) (i l : ℕ) :
    Ex (tw (nu x ((i : ℂ) - (l : ℂ) / 2)) c) (t + ((i : ℝ) - (l : ℝ) / 2)) := by
  have := ex_tw_nu h e ((i : ℝ) - (l : ℝ) / 2)
  push_cast at this
  exact this
theorem temperedAtFinite_iff_halfIntegralSupportExponents (π : CF k) (v : AutomorphicTensorProduct.Pl k) (u : π.f.Unitary) : TensorProductLocalParameters.TpF π v ↔ HalfIntegralSupportExponents {π} v := by
  obtain ⟨g, w, G, d, gp, du, -⟩ := BaseChangeAndInduction.Main.glob k _ π.f v π.2
  have h : 0 < dm (localComponentClass π.f v) := d.symm ▸ π.2
  have S := AutomorphicTensorProduct.genericClassSegments_holds _ _ _ G h gp
  constructor
  · rintro ⟨M, s, e⟩ c hc
    have hc' : c ∈ supp (localComponentClass π.f v) := by rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at hc
    rw [(S.2.1 M s).1] at hc'
    obtain ⟨p, hp, m⟩ := Multiset.mem_bind.1 hc'
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    refine ⟨2 * i - p.2, ?_⟩
    have x := ex_str ((S.2.1 M s).2.1 p hp).pos (e p hp) i p.2
    convert x using 1
    push_cast
    ring
  · intro H
    obtain ⟨M, s, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds k π v u
    refine ⟨M, s, fun p hp => ?_⟩
    obtain ⟨cu, t, et, bt⟩ := sm p hp
    have mem : tw (nu _ (((0 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1 ∈ isobaricSupport {π} v := by
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, (S.2.1 M s).1]
      exact Multiset.mem_bind.2 ⟨p, hp, Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩
    obtain ⟨m, hm⟩ := H _ mem
    have x := ex_str cu.pos et 0 p.2
    have pos : 0 < dm (tw (nu (ptV k v) (((0 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1) := by
      rw [rank_class_twist (nu_cont _)]
      exact cu.pos
    have e := ex_uniq pos x hm
    have z : t = 0 := by
      refine TotallyRealFunctoriality.TemperednessDescent.zero_of_int bt (m := m + p.2) ?_
      push_cast at e ⊢
      linarith
    exact z ▸ et
end E2
open E2
theorem tpInf : TemperedIffHalfIntegral := fun k _ π u => ⟨(archimedeanTempered_iff_temperedAtInfinity π).trans (temperedAtInfinity_iff_halfIntegralInfinityType π u), fun _ => temperedAtInfinity_iff_halfIntegralInfinityType π u, fun v => temperedAtFinite_iff_halfIntegralSupportExponents π v u⟩
theorem c3b (S : SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (T : TemperedIffHalfIntegral) (hc : Core) : TotallyRealAndCMFunctoriality.SolubleExtensionFieldCase := by
  intro F K L _ _ _ h1 h2 st π hr
  have u : (TotallyRealFunctoriality.ofUnitaryCusp π).f.Unitary := π.2.2
  obtain ⟨hi, hf⟩ := hc F K L h1 h2 st (TotallyRealFunctoriality.ofUnitaryCusp π) u hr
  obtain ⟨a, -, f⟩ := T K (TotallyRealFunctoriality.ofUnitaryCusp π) u
  have A := a.2 hi
  exact ⟨fun v => ((hs S).2 K (TotallyRealFunctoriality.ofUnitaryCusp π) v u).2.1.1 ((f v).2 (hf v)),
    fun w a ha => A.1 w _ ((LocalHarmonicAnalysis.parR_iff (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha,
    fun w a ha => A.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq (TotallyRealFunctoriality.ofUnitaryCusp π).f w _).2 rfl) a ha⟩
end UnitaryConverseTheorem.SolubleBaseChangeInduction
