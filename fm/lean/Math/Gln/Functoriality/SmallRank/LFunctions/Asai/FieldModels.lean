import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiExponent
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.Clauses
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Bound
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.Statement
import Gln.Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.GlobalIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodIdentity
import Gln.Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
import Gln.Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open ArtinSatoTate (sa saI)
namespace FieldModels
open RamanujanSelberg.ClauseTransportFieldIso (Rel)
theorem setup {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) :
    ∃ a : RamanujanSelberg.Pl K ≃ RamanujanSelberg.Pl k, (∀ v x, x ∈ (a v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* K) x ∈ v.asIdeal) ∧
      (∀ v, RamanujanSelberg.q (a v) = RamanujanSelberg.q v) ∧ (∀ y : UC K, ∃ x, Rel σ a x y) ∧ ∀ x : UC k, ∃ y, Rel σ a x y := by
  obtain ⟨pl, h1, h2⟩ := RamanujanSelberg.tr k K σ
  obtain ⟨pl', h1', h2'⟩ := RamanujanSelberg.tr K k σ.symm
  have inv : ∀ v, pl' (pl v) = v := fun v => by
    apply HeightOneSpectrum.ext
    ext x
    rw [h1', h1]
    have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x :=
      RingOfIntegers.ext (σ.apply_symm_apply _)
    rw [this]
  refine ⟨pl, h1, fun v => RamanujanSelberg.ClauseTransportFieldIso.q_eq σ v _ (h1 v), fun y => ?_, fun x => ?_⟩
  · obtain ⟨x, e1, e2, e3⟩ := h2 y
    exact ⟨x, e1, e2, fun v => (e3 v).1, fun v => (e3 v).2.1, fun v => (e3 v).2.2.1, fun v => (e3 v).2.2.2⟩
  · obtain ⟨y, e1, e2, e3⟩ := h2' x
    refine ⟨y, e1.symm, fun τ => ?_, fun v => ?_, fun v hs => ?_, fun v => ?_, fun v => ?_⟩
    · have := e2 (τ.comp (σ : k →+* K))
      have c : (τ.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ := by ext z; simp
      rw [c] at this
      exact this.symm
    · have := (e3 (pl v)).1
      rw [inv] at this
      exact this.symm
    · have h := (e3 (pl v))
      rw [inv] at h
      exact (h.2.1 (h.1.1 hs)).symm
    · have h := (e3 (pl v)).2.2.1
      rw [inv] at h
      exact h.symm
    · have h := (e3 (pl v)).2.2.2
      rw [inv] at h
      exact h.symm
end FieldModels
open FieldModels in
theorem FieldModels.correspondenceExists_holds : FieldModelCorrespondenceExists := fun F _ _ k _ σ => by
  obtain ⟨a, hi, hq, hd, hu⟩ := setup σ
  choose d hd using hd
  choose u hu using hu
  refine ⟨a, hq, hi, fun f => ?_, fun S => ?_⟩
  · obtain ⟨y, hn, hs, hI, -, -⟩ := RamanujanSelberg.dnF_of RamanujanSelberg.quotientMeasurePeterssonProduct_holds RamanujanSelberg.l2I F f
    refine ⟨d y, (hd y).hn.trans hn, fun v b h => ?_, fun τ l h => ((hd y).hinf τ).trans (hI τ l h)⟩
    obtain ⟨p, e⟩ := hs v b h
    exact ⟨((hd y).hsph v).2 p, ((hd y).hsat v p).trans e⟩
  · let R : RamanujanSelberg.IsobaricMultiset F := S.map fun π => (u π, (0 : ℝ))
    obtain ⟨S', h1, h2, h3, h4⟩ := RamanujanSelberg.upS' RamanujanSelberg.up F R
    have hU : RamanujanSelberg.IsUnitaryIsobaric R := fun p hp => by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hp
      rfl
    refine ⟨S', h2 hU, ?_, fun v hp => h3 v _ ⟨fun p hp' => ?_, ?_⟩, fun τ => ?_⟩
    · show ∑ i, (S'.f i).n = _
      rw [h1]
      simp only [RamanujanSelberg.rkS, R, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun r _ => ((hu r).hn).symm
    · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hp'
      exact ((hu r).hsph v).1 (hp r hr)
    · simp only [saI, R, Multiset.bind, Multiset.map_map, Function.comp_def]
      congr 1
      refine Multiset.map_congr rfl fun r hr => ?_
      have hs := ((hu r).hsph v).1 (hp r hr)
      have e : (fun x : ℂ => x * ((RamanujanSelberg.q v ^ (-(0 : ℝ)) : ℝ) : ℂ)) = id := by
        funext x
        simp
      rw [e, Multiset.map_id]
      exact (hu r).hsat v hs
    · have e : RamanujanSelberg.isobaricInfChar R τ = inI S (τ.comp (σ : k →+* F)) := by
        simp only [RamanujanSelberg.isobaricInfChar, inI, R, Multiset.bind, Multiset.map_map, Function.comp_def]
        congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        rw [(hu r).hinf τ]
        simp
      rw [← e]
      exact h4 τ
theorem FieldModels.modF0 : TotallyRealOrCMModelExists := fun F _ _ hF => by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv F _ s
  refine ⟨i.fieldRange, n2, ?_, ⟨s.symm⟩⟩
  rcases hF with c | c
  · have := c
    exact Or.inl (.ofRingEquiv s)
  · have := c
    exact Or.inr (GT.Tr.cm_of s.symm)
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open ArtinSatoTate (sa saI)
theorem FieldModels.temperedRankAtMostFive_of_hypothesis (h : TotallyRealFunctoriality.C3T) : TemperedRankAtMostFive := fun k _ tr π hn => by
  have T := (RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1 k π (h k π tr hn)
  refine ((RamanujanSelberg.rkL RamanujanSelberg.up k).1 π).2.2.mono fun v hv a ha => ?_
  have e : saI {π} v = RamanujanSelberg.sat π v := Multiset.singleton_bind _ _
  rw [e] at ha
  exact (T.1 v hv).2 a ha
end CyclicBaseChange.A
end
end
section
namespace CyclicBaseChange.A
theorem corrEx : FieldModelCorrespondenceExists := FieldModels.correspondenceExists_holds
theorem modF : TotallyRealOrCMModelExists := FieldModels.modF0
theorem modQ : CMQuadraticExtensionModelExists := FieldModels.cm_quadratic_extension_model_exists
theorem tm5 (h : TotallyRealFunctoriality.C3T) : TemperedRankAtMostFive := FieldModels.temperedRankAtMostFive_of_hypothesis h
end CyclicBaseChange.A
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.FormModelCorrespondence
open RamanujanSelberg
theorem model (F : Type) [Field F] [NumberField F] : ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* F) := by
  let i : F →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  let s : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  exact ⟨i.fieldRange, NumberField.of_ringEquiv F _ s, ⟨s.symm⟩⟩
theorem cr (B : BumpFriedbergIntegral.B1) (F : Type) [Field F] [NumberField F] (f χ : Form F) (a : Pl F → Multiset ℂ) (c : Pl F → ℂ) (hχ : χ.n = 1)
    (h : ∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) : ∀ᶠ S : Finset (Pl F) in atTop, ∃ (g L' : ℂ → ℂ) (x t : ℝ),
      1 < x ∧ Differentiable ℂ g ∧ MeromorphicOn L' Set.univ ∧
      Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S x (fun s => g s / if Even f.n then s - 1 - t * Complex.I else 1) ∧
      Euler (fun v X => inverseEulerFactor (sym2 (a v)) (c v * X)) S x L' := by
  obtain ⟨k, _, ⟨σ⟩⟩ := model F
  obtain ⟨pl, hq, -, hc, -⟩ := CyclicBaseChange.A.corrEx F k σ
  obtain ⟨π, n, hπ, -⟩ := hc f
  obtain ⟨ω, m, hω, -⟩ := hc χ
  obtain ⟨T₀, hT⟩ := core B k π ω (m.trans hχ)
  filter_upwards [eventually_ge_atTop ((Filter.eventually_cofinite.1 h).toFinset ∪ T₀.map pl.symm.toEmbedding)] with S hS
  have good : ∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v χ.φ {c v} := fun v hv => by
    by_contra d
    exact hv (hS (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 d)))
  obtain ⟨g, L', x, t, h1, dg, ml, he⟩ := hT (S.map pl.toEmbedding) fun w hw => by
    refine Finset.mem_map.2 ⟨pl.symm w, hS (Finset.mem_union_right _ (Finset.mem_map.2 ⟨w, hw, rfl⟩)), by simp⟩
  let e : {v // v ∉ S} ≃ {w // w ∉ S.map pl.toEmbedding} := pl.subtypeEquiv fun v => by simp
  have fa : ∀ v : {v // v ∉ S}, ArtinSatoTate.sa π (e v).1 = a v.1 ∧ (ArtinSatoTate.sa ω (e v).1).sum = c v.1 ∧ (SymplecticTransfer.qv (e v).1 : ℂ) = (q v.1 : ℂ) := fun v => by
    have s1 := (hπ _ _ (good v.1 v.2).1).2
    have s2 := (hω _ _ (good v.1 v.2).2).2
    refine ⟨s1, ?_, congrArg _ (hq v.1)⟩
    show (ArtinSatoTate.sa ω (pl v.1)).sum = _
    rw [s2]; simp
  refine ⟨g, L', x, t, h1, dg, ml, fun s hs => ?_, fun s hs => ?_⟩
  · have := (e.hasProd_iff.2 (he s hs).1)
    rw [n] at this
    refine this.congr_fun fun v => ?_
    simp only [Function.comp_apply]
    rw [(fa v).1, (fa v).2.1, (fa v).2.2]
  · have := (e.hasProd_iff.2 (he s hs).2)
    refine this.congr_fun fun v => ?_
    simp only [Function.comp_apply]
    rw [(fa v).1, (fa v).2.1, (fa v).2.2]
end CyclicBaseChange.FormModelCorrespondence
namespace CyclicBaseChange.BumpFriedbergIntegral
theorem extSq_of (h : B1) : CyclicBaseChange.ExtSqSharp ∧ CyclicBaseChange.ExtSq := by
  refine ⟨fun F _ _ f χ a c hχ hh => ?_, fun F _ _ f χ a c hχ hh => ?_⟩
  · filter_upwards [FormModelCorrespondence.cr h F f χ a c hχ hh] with S hS
    obtain ⟨g, L', x, t, h1, dg, -, e, -⟩ := hS
    exact ⟨g, x, t, dg, e⟩
  · filter_upwards [FormModelCorrespondence.cr h F f χ a c hχ hh] with S hS
    obtain ⟨g, L', x, t, h1, dg, ml, e, e'⟩ := hS
    refine ⟨_, L', x, t, e, e', ml, fun s => (s - t * Complex.I) * (if Even f.n then 1 else s - 1 - t * Complex.I) * g s, ?_, fun s a b => ?_⟩
    · by_cases c : Even f.n
      · simp only [c, if_true]; fun_prop
      · simp only [c, if_false]; fun_prop
    · have w : s - 1 - t * Complex.I ≠ 0 := fun d => b (by linear_combination d)
      by_cases c : Even f.n
      · simp only [c, if_true]; field_simp
      · simp only [c, if_false]; simp
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
namespace CyclicBaseChange
namespace BumpFriedbergIntegral
theorem unfolding_holds : BumpFriedbergUnfolding₂ := bumpFriedberg_unfolding_of_fourierExpansion interleavingExists_holds cmM cmG cmS (averagedFourierExpansion_of_interleaving interleavingExists_holds cmM cmG cmS) (intZ interleavingExists_holds cmM cmG)
theorem globM : Glob := glob interleavingExists_holds cmM cmG (dec interleavingExists_holds cmG) unfolding_holds splN CyclicBaseChange.A.dominatedFamilyContinuation_holds
theorem b1Main : B1 := b1 interleavingExists_holds cmM cmG globM (locU interleavingExists_holds cmM lp) (finitePlaceLocalIntegral_of interleavingExists_holds cmM) (arch interleavingExists_holds cmM cmG) eulerProductOnGroupPair_holds
end BumpFriedbergIntegral
theorem extSqSharp : ExtSqSharp := (BumpFriedbergIntegral.extSq_of BumpFriedbergIntegral.b1Main).1
theorem extSq : ExtSq := (BumpFriedbergIntegral.extSq_of BumpFriedbergIntegral.b1Main).2
end CyclicBaseChange
end
