import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.TwistedSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanInfinitePlaces.ParameterPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.InfinitesimalCharacters
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp pz antiholomorphicExponents chC rhoB coE CP Hecke)
open AutomorphicTensorProduct (Isob satI sat CF)
open BaseChangeAndInduction.UnitarityOfLifts (yy uu U unitaryNormalisation_unitary f_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem sat_ne (I : AutomorphicTensorProduct.In) {n : ℕ} {π : Cusp E (Fin n)} (hn : 0 < n) (u : π.Unitary) {v : Pl E} (s : (π.loc v).Sph) {α : ℂ}
    (m : α ∈ sat (π.loc v)) : α ≠ 0 := by
  obtain ⟨Z, h1, -, -⟩ := BaseChangeAndInduction.UnitarityOfLifts.exists_satake_exponents_lt_half I.glob I.exp π hn u v s
  rw [h1] at m
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
  have q : (0 : ℝ) < SymplecticTransfer.qv v := by have := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v; linarith
  have : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast q.ne'
  simp [Complex.cpow_eq_zero_iff, this]
theorem mod_one (I : AutomorphicTensorProduct.In) (pinf : CyclicBaseChange.TemperedOfCongruentAtInfinity) (dx : CyclicBaseChange.ExponentDictionary) (σ : CF E) (u : σ.f.Unitary) (hc : ∃ φ, CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ σ)) :
    (∀ v, (σ.f.loc v).Sph → ∀ α ∈ sat (σ.f.loc v), ‖α‖ = 1) ∧ ∀ w, ∀ a ∈ σ.f.parC w, a.2.re = 0 := by
  have t := pinf E (.inr inferInstance) ⟨σ.1, σ.2, u⟩ hc
  refine ⟨fun v s α m => ?_, t.2.2⟩
  have e0 : Real.logb (SymplecticTransfer.qv v) ‖α‖ ∈ CyclicBaseChange.lg {σ} v := Multiset.mem_map.2 ⟨α, by simpa [AutomorphicTensorProduct.satI] using m, rfl⟩
  have e1 := ((dx E σ v u).2.2 s _).2 e0
  obtain ⟨a, ha, e2⟩ := Multiset.mem_map.1 e1
  have z : a.2 = 0 := t.1 v a ha
  have e3 : Real.logb (SymplecticTransfer.qv v) ‖α‖ = 0 := by linarith
  have q := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  have a0 : α ≠ 0 := sat_ne I σ.2 u s m
  rcases Real.logb_eq_zero.1 e3 with h | h | h | h | h | h
  · linarith
  · linarith
  · linarith
  · exact absurd (norm_eq_zero.1 h) a0
  · exact h
  · have := norm_nonneg α; linarith
def UnitaryPartsOfExponent (B : Isob E) (y : ℝ) : Isob E := (B.filter fun ρ => yy ρ = y).map U
def NormalisedModulusPart (q y : ℝ) (M : Multiset ℂ) : Multiset ℂ := (M.filter fun α => ‖α‖ = q ^ (-y)).map (· * (q : ℂ) ^ (y : ℂ))
theorem Fq_map_mul_cpow_eq_ite {q : ℝ} (hq : 1 < q) (T : Multiset ℂ) (hT : ∀ t ∈ T, ‖t‖ = 1) (y y' : ℝ) :
    NormalisedModulusPart q y (T.map (· * (q : ℂ) ^ (-(y' : ℂ)))) = if y' = y then T else 0 := by
  have q0 : 0 < q := by linarith
  have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0.ne'
  have nm : ∀ t ∈ T, ‖t * (q : ℂ) ^ (-(y' : ℂ))‖ = q ^ (-y') := fun t m => by
    rw [norm_mul, hT t m, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  unfold NormalisedModulusPart
  split_ifs with h
  · subst h
    rw [Multiset.filter_eq_self.2]
    · rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun t _ => ?_).trans (Multiset.map_id' T)
      simp only [Function.comp, mul_assoc]
      rw [← Complex.cpow_add _ _ qc]; simp
    · intro a ma
      obtain ⟨t, mt, rfl⟩ := Multiset.mem_map.1 ma
      exact nm t mt
  · rw [Multiset.filter_eq_nil.2, Multiset.map_zero]
    intro a ma e
    obtain ⟨t, mt, rfl⟩ := Multiset.mem_map.1 ma
    rw [nm t mt] at e
    have := (Real.rpow_right_inj q0 (by linarith : q ≠ 1)).1 e
    exact h (by linarith)
theorem Fq_add_multiset (q y : ℝ) (M M' : Multiset ℂ) : NormalisedModulusPart q y (M + M') = NormalisedModulusPart q y M + NormalisedModulusPart q y M' := by
  simp [NormalisedModulusPart, Multiset.filter_add]
theorem Fq_map_conj {q : ℝ} (hq : 1 < q) (y : ℝ) (M : Multiset ℂ) :
    NormalisedModulusPart q y (M.map (starRingEnd ℂ)) = (NormalisedModulusPart q y M).map (starRingEnd ℂ) := by
  have q0 : 0 < q := by linarith
  simp only [NormalisedModulusPart, Multiset.filter_map, Multiset.map_map, Function.comp_def, Complex.norm_conj]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [map_mul, ← Complex.ofReal_cpow q0.le, Complex.conj_ofReal]
theorem Fq_satI_eq_satI_Pt (I : AutomorphicTensorProduct.In) (B : Isob E) (v : Pl E) (y : ℝ) (h : ∀ ρ ∈ B, ((uu ρ).loc v).Sph ∧ ∀ t ∈ sat ((uu ρ).loc v), ‖t‖ = 1) :
    NormalisedModulusPart (SymplecticTransfer.qv v) y (satI B v) = satI (UnitaryPartsOfExponent B y) v := by
  induction B using Multiset.induction_on with
  | empty => simp [NormalisedModulusPart, satI, UnitaryPartsOfExponent]
  | cons ρ B ih =>
    have ih' := ih fun r m => h r (Multiset.mem_cons_of_mem m)
    obtain ⟨s, n⟩ := h ρ (Multiset.mem_cons_self _ _)
    have e1 : satI (ρ ::ₘ B) v = sat (ρ.f.loc v) + satI B v := Multiset.cons_bind _ _ _
    rw [e1, Fq_add_multiset, ih', (BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation I.glob I.exp ρ v s).2, Fq_map_mul_cpow_eq_ite (BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v) _ n]
    by_cases c : yy ρ = y
    · simp only [c, if_true]
      have : UnitaryPartsOfExponent (ρ ::ₘ B) y = U ρ ::ₘ UnitaryPartsOfExponent B y := by simp [UnitaryPartsOfExponent, c]
      rw [this]
      have e2 : satI (U ρ ::ₘ UnitaryPartsOfExponent B y) v = sat ((U ρ).f.loc v) + satI (UnitaryPartsOfExponent B y) v := Multiset.cons_bind _ _ _
      exact e2.symm
    · have : UnitaryPartsOfExponent (ρ ::ₘ B) y = UnitaryPartsOfExponent B y := by simp [UnitaryPartsOfExponent, c]
      simp [c, this]
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp pz antiholomorphicExponents chC rhoB coE CP Hecke)
open AutomorphicTensorProduct (Isob satI sat CF)
open BaseChangeAndInduction.UnitarityOfLifts (yy uu U unitaryNormalisation_unitary f_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem inf_U (ρ : CF E) (φ : E →+* ℂ) : ρ.f.inf φ = ((U ρ).f.inf φ).map (· + (yy ρ : ℂ)) := by
  have e : ρ.f.inf φ = ((uu ρ).twAbs (yy ρ)).inf φ := by rw [← f_eq ρ]
  rw [e]
  show _ = ((uu ρ).inf φ).map _
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, CyclicBaseChange.ParameterPairCount.embeddingParam_twist_abs]
  simp only [pz, Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun a _ => by ring
theorem card_inf {n : ℕ} (π : Cusp E (Fin n)) (i : CP E) : Multiset.card (π.inf (coE i)) = n := by
  show Multiset.card (π.inf i.1.embedding) = n
  rw [RankinSelbergTheory.UnitaryExponents.inf_emb, pz, Multiset.card_map, CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalHarmonicAnalysis.locAll.2.1]
theorem mem_ent {l : Wt E N} {B : Isob E} (hI : HasInfinitesimalCharacterOfWeight B l) {ρ : CF E} (hρ : ρ ∈ B) (i : CP E) {x : ℂ}
    (hx : x ∈ ρ.f.inf (coE i)) : ∃ j, x = -((l i j : ℂ) + rhoB N j) := by
  have m : x ∈ B.bind fun π => π.f.inf (coE i) := Multiset.mem_bind.2 ⟨ρ, hρ, hx⟩
  rw [(hI i).1] at m
  obtain ⟨j, -, e⟩ := Multiset.mem_map.1 m
  exact ⟨j, e.symm⟩
theorem mem_ent' {l : Wt E N} {B : Isob E} (hI : HasInfinitesimalCharacterOfWeight B l) {ρ : CF E} (hρ : ρ ∈ B) (i : CP E) {x : ℂ}
    (hx : x ∈ ρ.f.inf (ComplexEmbedding.conjugate (coE i))) : ∃ j, x = (l i j : ℂ) + rhoB N j := by
  have m : x ∈ B.bind fun π => π.f.inf (ComplexEmbedding.conjugate (coE i)) := Multiset.mem_bind.2 ⟨ρ, hρ, hx⟩
  rw [(hI i).2] at m
  obtain ⟨j, -, e⟩ := Multiset.mem_map.1 m
  exact ⟨j, e.symm⟩
theorem cong_U {l : Wt E N} {B : Isob E} (hI : HasInfinitesimalCharacterOfWeight B l) {ρ : CF E} (hρ : ρ ∈ B) (i : CP E) :
    CyclicBaseChange.Cong 1 (CyclicBaseChange.exI (coE i) (U ρ)) := by
  intro x hx y hy
  obtain ⟨x', mx, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨y', my, rfl⟩ := Multiset.mem_map.1 hy
  have ix : x' + (yy ρ : ℂ) ∈ ρ.f.inf (coE i) := by rw [inf_U]; exact Multiset.mem_map_of_mem _ mx
  have iy : y' + (yy ρ : ℂ) ∈ ρ.f.inf (coE i) := by rw [inf_U]; exact Multiset.mem_map_of_mem _ my
  obtain ⟨j, ej⟩ := mem_ent hI hρ i ix
  obtain ⟨j', ej'⟩ := mem_ent hI hρ i iy
  refine ⟨l i j' - l i j + j - j', ?_⟩
  have e : x' - y' = ((l i j' - l i j + j - j' : ℤ) : ℂ) := by
    have : x' - y' = (x' + (yy ρ : ℂ)) - (y' + (yy ρ : ℂ)) := by ring
    rw [this, ej, ej']
    simp only [rhoB]; push_cast; ring
  have := congrArg Complex.re e
  simp only [Complex.sub_re, Complex.intCast_re] at this
  push_cast at this ⊢
  linarith
theorem eventually_unitaryPart_spherical (I : AutomorphicTensorProduct.In) (B : Isob E) : ∀ᶠ v in cofinite, ∀ ρ ∈ B, ((uu ρ).loc v).Sph := by
  have := (Filter.eventually_all_finset B.toFinset).2 fun ρ _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (U ρ)
  filter_upwards [this] with v h ρ m using h ρ (Multiset.mem_toFinset.2 m)
theorem mem_Pt {B : Isob E} {y : ℝ} {σ : CF E} (m : σ ∈ UnitaryPartsOfExponent B y) : ∃ ρ ∈ B, yy ρ = y ∧ U ρ = σ := by
  obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨ρ, Multiset.mem_of_mem_filter h, (Multiset.mem_filter.1 h).2, rfl⟩
theorem pt_conj (I : AutomorphicTensorProduct.In) (W : UnitaryTraceComparison.Half E) {l : Wt E N} {lam : Pl E → Multiset ℂ} {B : Isob E} (hiso : IsIsobaricOfWeightAndSatakeSystem W l lam B)
    (hcj : ∀ᶠ w in cofinite, w ∈ W.W → (lam w).map (starRingEnd ℂ) = (lam w).map (·⁻¹))
    (hU : ∀ ρ ∈ B, ∀ v, ((uu ρ).loc v).Sph → ∀ t ∈ sat ((uu ρ).loc v), ‖t‖ = 1) (y : ℝ) :
    ∀ᶠ w in cofinite, w ∈ W.W → satI (UnitaryPartsOfExponent B y) (cP w) = (satI (UnitaryPartsOfExponent B y) w).map (·⁻¹) := by
  have inj : Function.Injective (cP : Pl E → Pl E) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  filter_upwards [eventually_unitaryPart_spherical I B, inj.tendsto_cofinite.eventually (eventually_unitaryPart_spherical I B), hiso.2.2, hcj] with w s1 s2 h1 h2 hw
  have A := Fq_satI_eq_satI_Pt I B w y fun ρ m => ⟨s1 ρ m, hU ρ m _ (s1 ρ m)⟩
  have A' := Fq_satI_eq_satI_Pt I B (cP w) y fun ρ m => ⟨s2 ρ m, hU ρ m _ (s2 ρ m)⟩
  rw [← A', ← A, (h1 hw).1, (h1 hw).2, UnitaryLift.residueCard_conjPlace₅, ← h2 hw, Fq_map_conj (BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w)]
  rw [(h1 hw).1] at A
  refine Multiset.map_congr rfl fun t mt => ?_
  rw [A] at mt
  obtain ⟨σ, mσ, ht⟩ := Multiset.mem_bind.1 mt
  obtain ⟨ρ, mρ, -, rfl⟩ := mem_Pt mσ
  exact (Complex.inv_eq_conj (hU ρ mρ _ (s1 ρ mρ) t ht)).symm
def ConjugateDual₂ (σ : CF E) : CF E := AutomorphicTensorProduct.cf (σ.f.cj (IsCMField.complexConj E).toRingEquiv).dual σ.2
theorem satake_conjugateDual (I : AutomorphicTensorProduct.In) (σ : CF E) (u : σ.f.Unitary) (w : Pl E) (s : (σ.f.loc (cP w)).Sph) :
    sat ((ConjugateDual₂ σ).f.loc w) = (sat (σ.f.loc (cP w))).map (·⁻¹) := by
  obtain ⟨a, b⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp σ.f σ.2 u (IsCMField.complexConj E).toRingEquiv (cP w) s
  have e : AutomorphicTensorProduct.below (IsCMField.complexConj E).toRingEquiv.toRingHom (cP w) = w :=
    (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
  rw [e] at a b
  have d := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (σ.f.cj (IsCMField.complexConj E).toRingEquiv) σ.2 (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u _) _ a
  show sat ((σ.f.cj (IsCMField.complexConj E).toRingEquiv).dual.loc w) = _
  rw [d.2, b]
theorem stable (I : AutomorphicTensorProduct.In) (smos : StrongMultiplicityOneSplit) (W : UnitaryTraceComparison.Half E) {l : Wt E N} {lam : Pl E → Multiset ℂ} {B : Isob E} (hiso : IsIsobaricOfWeightAndSatakeSystem W l lam B)
    (hcj : ∀ᶠ w in cofinite, w ∈ W.W → (lam w).map (starRingEnd ℂ) = (lam w).map (·⁻¹))
    (hU : ∀ ρ ∈ B, ∀ v, ((uu ρ).loc v).Sph → ∀ t ∈ sat ((uu ρ).loc v), ‖t‖ = 1) (i₀ : CP E) (y : ℝ) :
    (UnitaryPartsOfExponent B y).map ConjugateDual₂ = UnitaryPartsOfExponent B y := by
  have inj : Function.Injective (cP : Pl E → Pl E) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  refine (smos E (UnitaryPartsOfExponent B y) ((UnitaryPartsOfExponent B y).map ConjugateDual₂) (fun π m => ?_) ?_).symm
  · obtain ⟨ρ, mρ, -, rfl⟩ := mem_Pt m
    exact ⟨unitaryNormalisation_unitary ρ, _, cong_U hiso.2.1 mρ i₀⟩
  · have p := pt_conj I W hiso hcj hU y
    filter_upwards [p, inj.tendsto_cofinite.eventually p, inj.tendsto_cofinite.eventually (eventually_unitaryPart_spherical I B)] with w p1 p2 s2 ne
    have eD : satI ((UnitaryPartsOfExponent B y).map ConjugateDual₂) w = (satI (UnitaryPartsOfExponent B y) (cP w)).map (·⁻¹) := by
      simp only [satI, Multiset.bind_map, Multiset.map_bind]
      refine Multiset.bind_congr fun σ m => ?_
      obtain ⟨ρ, mρ, -, rfl⟩ := mem_Pt m
      exact satake_conjugateDual I (U ρ) (unitaryNormalisation_unitary ρ) w (s2 ρ mρ)
    rw [eD]
    rcases (W.spec w).1 ne with hw | hw
    · rw [p1 hw, Multiset.map_map]
      exact (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun t _ => by simp)
    · have := p2 hw
      rw [UnitaryLift.conjPlace_conjPlace₆] at this
      exact this
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp pz antiholomorphicExponents chC rhoB coE CP Hecke)
open AutomorphicTensorProduct (Isob satI sat CF)
open BaseChangeAndInduction.UnitarityOfLifts (yy uu U unitaryNormalisation_unitary f_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem infinitesimalCharacter_conjugate_eq_neg {n : ℕ} (σ : Cusp E (Fin n)) (hT : ∀ w, ∀ a ∈ σ.parC w, a.2.re = 0) (i : CP E)
    (hr : ∀ x ∈ σ.inf (coE i), x.im = 0) :
    σ.inf (ComplexEmbedding.conjugate (coE i)) = (σ.inf (coE i)).map (- ·) := by
  have hr' : ∀ x ∈ pz (σ.parC i), x.im = 0 := by
    intro x m
    refine hr x ?_
    show x ∈ σ.inf i.1.embedding
    rw [RankinSelbergTheory.UnitaryExponents.inf_emb]; exact m
  show σ.inf (ComplexEmbedding.conjugate i.1.embedding) = (σ.inf i.1.embedding).map _
  rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_conj]
  simp only [pz, antiholomorphicExponents, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun a m => ?_
  have h1 := hT i a m
  have h2 := hr' _ (Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) m)
  have h3 : a.2 = 0 := by
    apply Complex.ext
    · simpa using h1
    · have e : ((a.1 : ℂ) / 2).im = 0 := by
        rw [show ((a.1 : ℂ) / 2) = (((a.1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl]; exact Complex.ofReal_im _
      simpa [Complex.add_im, e] using h2
  rw [h3]; ring
theorem infinitesimalCharacter_complexConj {n : ℕ} (σ : Cusp E (Fin n)) (φ : E →+* ℂ) :
    (σ.cj (IsCMField.complexConj E).toRingEquiv).inf φ = σ.inf (ComplexEmbedding.conjugate φ) := by
  have e : (ComplexEmbedding.conjugate φ).comp (IsCMField.complexConj E).toRingEquiv.toRingHom = φ :=
    RingHom.ext fun x => by
      show (starRingEnd ℂ) (φ (IsCMField.complexConj E x)) = φ x
      rw [IsCMField.complexEmbedding_complexConj]; simp
  have h := UnitarySimilitudeShimura.HeckePolynomialTransfer.archimedeanParameter_conj σ (IsCMField.complexConj E).toRingEquiv (ComplexEmbedding.conjugate φ)
  rw [e] at h
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, h]
theorem infinitesimalCharacter_conjugateDual (σ : CF E) (φ : E →+* ℂ) : (ConjugateDual₂ σ).f.inf φ = (σ.f.inf (ComplexEmbedding.conjugate φ)).map (- ·) := by
  show ((σ.f.cj (IsCMField.complexConj E).toRingEquiv).dual).inf φ = _
  rw [← infinitesimalCharacter_complexConj, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, UnitarySimilitudeShimura.HeckePolynomialTransfer.archimedeanParameter_dual]
  simp only [pz, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun a _ => ?_
  push_cast; ring
theorem nodup_neg_add_rho_of_antitone {l : Fin N → ℤ} (hl : Antitone l) : (AutomorphicRepresentationsGL.ms fun j => -((l j : ℂ) + rhoB N j)).Nodup := by
  have key : ∀ a b : Fin N, a < b → (l a : ℂ) + rhoB N a ≠ (l b : ℂ) + rhoB N b := by
    intro a b h e
    have e2 : ((l a - l b + (b : ℕ) - (a : ℕ) : ℤ) : ℂ) = 0 := by
      simp only [rhoB] at e
      push_cast
      linear_combination e
    have e3 : l a - l b + (b : ℕ) - (a : ℕ) = 0 := by exact_mod_cast e2
    have h1 := hl h.le
    have h2 : (a : ℕ) < b := h
    omega
  refine Multiset.Nodup.map (fun a b e => ?_) Finset.univ.nodup
  have e' : (l a : ℂ) + rhoB N a = (l b : ℂ) + rhoB N b := neg_injective e
  rcases lt_trichotomy a b with h | h | h
  · exact absurd e' (key a b h)
  · exact h
  · exact absurd e'.symm (key b a h)
theorem member (I : AutomorphicTensorProduct.In) (pinf : CyclicBaseChange.TemperedOfCongruentAtInfinity) (dx : CyclicBaseChange.ExponentDictionary) (smos : StrongMultiplicityOneSplit) (W : UnitaryTraceComparison.Half E) {l : Wt E N} {lam : Pl E → Multiset ℂ}
    {B : Isob E} (hanti : ∀ i, Antitone (l i)) (hiso : IsIsobaricOfWeightAndSatakeSystem W l lam B)
    (hcj : ∀ᶠ w in cofinite, w ∈ W.W → (lam w).map (starRingEnd ℂ) = (lam w).map (·⁻¹)) {π : CF E} (hπ : π ∈ B) (i₀ : CP E) :
    ConjugateDual₂ (U π) = U π ∧ (∀ i, (uu π).inf (ComplexEmbedding.conjugate (coE i)) = ((uu π).inf (coE i)).map (- ·)) := by
  have mo := fun ρ (m : ρ ∈ B) => mod_one I pinf dx (U ρ) (unitaryNormalisation_unitary ρ) ⟨_, cong_U hiso.2.1 m i₀⟩
  have st := stable I smos W hiso hcj (fun ρ m v s => (mo ρ m).1 v s) i₀ (yy π)
  have m0 : U π ∈ UnitaryPartsOfExponent B (yy π) := Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hπ, rfl⟩)
  have m1 : ConjugateDual₂ (U π) ∈ UnitaryPartsOfExponent B (yy π) := st ▸ Multiset.mem_map_of_mem ConjugateDual₂ m0
  obtain ⟨ρ, mρ, ey, eU⟩ := mem_Pt m1
  have hr : ∀ i, ∀ x ∈ (uu π).inf (coE i), x.im = 0 := fun i x m => by
    have : x + (yy π : ℂ) ∈ π.f.inf (coE i) := by rw [inf_U]; exact Multiset.mem_map_of_mem _ m
    obtain ⟨j, e⟩ := mem_ent hiso.2.1 hπ i this
    have e2 := congrArg Complex.im e
    simpa [rhoB, Complex.add_im] using e2
  have tc := fun i => infinitesimalCharacter_conjugate_eq_neg (uu π) (mo π hπ).2 i (hr i)
  refine ⟨?_, tc⟩
  have e1 : ρ.f.inf (coE i₀) = π.f.inf (coE i₀) := by
    rw [inf_U ρ, inf_U π, eU, ey, infinitesimalCharacter_conjugateDual]
    show (((uu π).inf (ComplexEmbedding.conjugate (coE i₀))).map _).map _ = _
    rw [tc, Multiset.map_map]
    simp
    rfl
  have eq : ρ = π := by
    by_contra ne
    obtain ⟨B1, e⟩ := Multiset.exists_cons_of_mem mρ
    have h1 : π ∈ B1 := (Multiset.mem_cons.1 (e ▸ hπ)).resolve_left (Ne.symm ne)
    obtain ⟨B2, e2⟩ := Multiset.exists_cons_of_mem h1
    have nd := nodup_neg_add_rho_of_antitone (hanti i₀)
    have nd' : ((ρ.f.inf (coE i₀)) + ((π.f.inf (coE i₀)) + B2.bind fun π => π.f.inf (coE i₀))).Nodup := by
      have b := (hiso.2.1 i₀).1
      rw [e, e2, Multiset.cons_bind, Multiset.cons_bind] at b
      rw [b]; exact nd
    have dj := (Multiset.nodup_add.1 nd').2.2
    have c0 : Multiset.card (π.f.inf (coE i₀)) ≠ 0 := by rw [card_inf]; exact π.2.ne'
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero c0)
    exact Multiset.disjoint_left.1 dj (e1 ▸ hx) (Multiset.mem_add.2 (.inl hx))
  rw [← eU, eq]
theorem two_y {l : Wt E N} {B : Isob E} (hI : HasInfinitesimalCharacterOfWeight B l) {π : CF E} (hπ : π ∈ B) (i₀ : CP E)
    (tc : (uu π).inf (ComplexEmbedding.conjugate (coE i₀)) = ((uu π).inf (coE i₀)).map (- ·)) :
    ∃ t : ℤ, (t : ℝ) = 2 * yy π := by
  have c0 : Multiset.card ((uu π).inf (coE i₀)) ≠ 0 := by rw [card_inf]; exact π.2.ne'
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero c0)
  have h1 : x + (yy π : ℂ) ∈ π.f.inf (coE i₀) := by rw [inf_U]; exact Multiset.mem_map_of_mem _ hx
  have h2 : -x + (yy π : ℂ) ∈ π.f.inf (ComplexEmbedding.conjugate (coE i₀)) := by
    rw [inf_U]
    show _ ∈ ((uu π).inf _).map _
    rw [tc]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hx)
  obtain ⟨j, e⟩ := mem_ent hI hπ i₀ h1
  obtain ⟨j', e'⟩ := mem_ent' hI hπ i₀ h2
  refine ⟨l i₀ j' - l i₀ j + (j : ℕ) - (j' : ℕ), ?_⟩
  have e3 : (((l i₀ j' - l i₀ j + (j : ℕ) - (j' : ℕ) : ℤ) : ℝ) : ℂ) = ((2 * yy π : ℝ) : ℂ) := by
    simp only [rhoB] at e e'
    push_cast
    linear_combination -e - e'
  exact_mod_cast e3
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp pz antiholomorphicExponents chC rhoB coE CP Hecke)
open AutomorphicTensorProduct (Isob satI sat CF)
open BaseChangeAndInduction.UnitarityOfLifts (yy uu U unitaryNormalisation_unitary f_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ}
theorem emb_cases' (τ : E →+* ℂ) : ∃ i : CP E, τ = coE i ∨ τ = ComplexEmbedding.conjugate (coE i) := by
  let i : CP E := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  have h : InfinitePlace.mk (coE i) = InfinitePlace.mk τ := InfinitePlace.mk_embedding _
  rcases InfinitePlace.mk_eq_iff.1 h with e | e
  · exact ⟨i, .inl e.symm⟩
  · exact ⟨i, .inr e.symm⟩
theorem cuspidal_eq_of_cf_eq {r : ℕ} {hr : 0 < r} {X Y : Cusp E (Fin r)} (e : AutomorphicTensorProduct.cf X hr = AutomorphicTensorProduct.cf Y hr) : X = Y :=
  eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2
theorem sat_Pi (I : AutomorphicTensorProduct.In) {r : ℕ} (hr : 0 < r) (σ : Cusp E (Fin r)) (χ : Hecke E) :
    ∀ᶠ w in cofinite, sat ((σ.tw χ).loc w) = (sat (σ.loc w)).map (· * (χ.loc w (SymplecticTransfer.unif w) : ℂ)) := by
  have := AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I χ {AutomorphicTensorProduct.cf σ hr}
  simpa [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.twI] using this
theorem build (I : AutomorphicTensorProduct.In) (smos : StrongMultiplicityOneSplit) {r : ℕ} (hr : 0 < r) (σ : Cusp E (Fin r)) (us : σ.Unitary)
    (hself : σ.cj (IsCMField.complexConj E).toRingEquiv = σ.dual)
    (tc : ∀ i, σ.inf (ComplexEmbedding.conjugate (coE i)) = (σ.inf (coE i)).map (- ·))
    {μ : Hecke E} (hμ : IsSplittingCharacter μ) (m : ℤ) (hint : ∀ i, ∀ x ∈ σ.inf (coE i), ∃ n : ℤ, x + (m : ℂ) / 2 = n + ((r : ℂ) - 1) / 2)
    (nd : ∀ i, (σ.inf (coE i)).Nodup) :
    ∃ a, Coh a (σ.tw (μ.pow (-m))) ∧ ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev := by
  have hco := mu_co hμ m
  have iP := fun i => inf_tw σ (μ.pow (-m)) m hco i
  have hneg : ∀ i, (σ.tw (μ.pow (-m))).inf (ComplexEmbedding.conjugate (coE i)) = ((σ.tw (μ.pow (-m))).inf (coE i)).map (- ·) := fun i => by
    rw [(iP i).2, (iP i).1, tc i, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by simp only [Function.comp]; ring
  have key1 : ∀ i, ((σ.tw (μ.pow (-m))).inf (coE i)).Nodup ∧ Multiset.card ((σ.tw (μ.pow (-m))).inf (coE i)) = r ∧
      ∀ x ∈ (σ.tw (μ.pow (-m))).inf (coE i), ∃ n : ℤ, x = n + ((r : ℂ) - 1) / 2 := fun i => by
    rw [(iP i).1]
    refine ⟨Multiset.Nodup.map (add_left_injective _) (nd i), by rw [Multiset.card_map, card_inf], fun x m' => ?_⟩
    obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m'
    exact hint i y my
  have T : ∀ τ, ((σ.tw (μ.pow (-m))).inf τ).Nodup ∧ Multiset.card ((σ.tw (μ.pow (-m))).inf τ) = r ∧
      (∀ x ∈ (σ.tw (μ.pow (-m))).inf τ, ∃ n : ℤ, x = n + ((r : ℂ) - 1) / 2) ∧
      (σ.tw (μ.pow (-m))).inf (ComplexEmbedding.conjugate τ) = ((σ.tw (μ.pow (-m))).inf τ).map (- ·) := fun τ => by
    obtain ⟨i, rfl | rfl⟩ := emb_cases' τ
    · exact ⟨(key1 i).1, (key1 i).2.1, (key1 i).2.2, hneg i⟩
    · have cc : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (coE i)) = coE i := star_star _
      rw [hneg i, cc, Multiset.map_map]
      refine ⟨Multiset.Nodup.map neg_injective (key1 i).1, by rw [Multiset.card_map]; exact (key1 i).2.1, fun x m' => ?_, ?_⟩
      · obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m'
        obtain ⟨n, rfl⟩ := (key1 i).2.2 y my
        refine ⟨-n - ((r : ℤ) - 1), ?_⟩
        push_cast; ring
      · simp
  choose a ha1 ha2 using fun τ => exists_wt ((σ.tw (μ.pow (-m))).inf τ) (T τ).2.1 (T τ).1 (T τ).2.2.1
  obtain ⟨v⟩ : Nonempty (Pl E) := inferInstance
  have uh : BaseChangeAndInduction.UH (μ.pow (-m)) := fun x => by
    show ‖(((μ.χ x) ^ (-m) : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hμ.unit, one_zpow]
  have hPu : (σ.tw (μ.pow (-m))).Unitary := ((I.glob E r σ v hr).2.2.2.2.2.2.2.1 (μ.pow (-m))).2 uh us
  refine ⟨a, ⟨hPu, ?_, fun τ => ⟨ha1 τ, ha2 τ⟩⟩, fun τ i => ?_⟩
  · have inj : Function.Injective (cP : Pl E → Pl E) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
    have e := smos E {AutomorphicTensorProduct.cf ((σ.tw (μ.pow (-m))).cj (IsCMField.complexConj E).toRingEquiv) hr} {AutomorphicTensorProduct.cf (σ.tw (μ.pow (-m))).dual hr} ?_ ?_
    · exact cuspidal_eq_of_cf_eq (Multiset.singleton_inj.1 e)
    · intro π mπ
      rw [Multiset.mem_singleton.1 mπ]
      obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
      refine ⟨AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary hPu _, φ, fun x hx y hy => ?_⟩
      have e : CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf ((σ.tw (μ.pow (-m))).cj (IsCMField.complexConj E).toRingEquiv) hr) =
          ((σ.tw (μ.pow (-m))).inf (ComplexEmbedding.conjugate φ)).map (·.re) := congrArg _ (infinitesimalCharacter_complexConj _ φ)
      rw [e] at hx hy
      obtain ⟨x', mx, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨y', my, rfl⟩ := Multiset.mem_map.1 hy
      obtain ⟨n, rfl⟩ := (T _).2.2.1 x' mx
      obtain ⟨n', rfl⟩ := (T _).2.2.1 y' my
      refine ⟨n - n', ?_⟩
      simp
    · have gs := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf σ hr)
      have gP := BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (AutomorphicTensorProduct.cf (σ.tw (μ.pow (-m))) hr)
      have sP := sat_Pi I hr σ (μ.pow (-m))
      filter_upwards [gs, gP, inj.tendsto_cofinite.eventually gP, sP, inj.tendsto_cofinite.eventually sP, mu_conj hμ] with w s1 s2 s3 a1 a2 mc ne
      obtain ⟨-, b⟩ := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp (σ.tw (μ.pow (-m))) hr hPu (IsCMField.complexConj E).toRingEquiv (cP w) s3
      have eb : AutomorphicTensorProduct.below (IsCMField.complexConj E).toRingEquiv.toRingHom (cP w) = w :=
        (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (cP w)).trans (UnitaryLift.conjPlace_conjPlace₆ w)
      rw [eb] at b
      have d := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp (σ.tw (μ.pow (-m))) hr hPu w s2).2
      show (Multiset.bind _ _) = (Multiset.bind _ _)
      rw [Multiset.singleton_bind, Multiset.singleton_bind]
      show sat (((σ.tw (μ.pow (-m))).cj (IsCMField.complexConj E).toRingEquiv).loc w) = sat ((σ.tw (μ.pow (-m))).dual.loc w)
      rw [b, d, a1, a2, (conj_sat I hr us hself w s1).2, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun t _ => ?_
      simp only [Function.comp, loc_pow, mc ne, mul_inv, inv_zpow, zpow_neg, inv_inv]
  · have anti : Antitone fun i : Fin r => -a τ i.rev := fun x y h => by
      have := ha1 τ (Fin.rev_le_rev.2 h)
      simp only
      omega
    have : a (ComplexEmbedding.conjugate τ) = fun i => -a τ i.rev := by
      refine uniq_wt (ha1 _) anti ?_
      rw [← ha2, (T τ).2.2.2, ha2 τ, Multiset.map_map]
      refine Eq.trans ?_ (map_neg_rev_add_rho_eq (a τ)).symm
      simp
    rw [this]
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp pz antiholomorphicExponents chC rhoB coE CP Hecke)
open AutomorphicTensorProduct (Isob satI sat CF)
open BaseChangeAndInduction.UnitarityOfLifts (yy uu U unitaryNormalisation_unitary f_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.TwistInfinitesimalCharacter
theorem mem_of (I : AutomorphicTensorProduct.In) (pinf : CyclicBaseChange.TemperedOfCongruentAtInfinity) (dx : CyclicBaseChange.ExponentDictionary) (smos : StrongMultiplicityOneSplit) : Mem := by
  intro E _ _ W N l lam B μ hμ hanti hiso hcj π hπ
  obtain ⟨φ₀⟩ : Nonempty (E →+* ℂ) := inferInstance
  let i₀ : CP E := ⟨InfinitePlace.mk φ₀, IsTotallyComplex.isComplex _⟩
  obtain ⟨hD, tc⟩ := member I pinf dx smos W hanti hiso hcj hπ i₀
  obtain ⟨t, ht⟩ := two_y hiso.2.1 hπ i₀ (tc i₀)
  have htc : (t : ℂ) = 2 * (yy π : ℂ) := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) ht
  have hself : (uu π).cj (IsCMField.complexConj E).toRingEquiv = (uu π).dual := by
    have h : ((uu π).cj (IsCMField.complexConj E).toRingEquiv).dual = uu π := cuspidal_eq_of_cf_eq hD
    have := congrArg Cusp.dual h
    rwa [Cusp.dual_dual] at this
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (N : ℤ) - π.rk + -t = 2 * q + ((N : ℤ) - π.rk + -t) % 2 := ⟨((N : ℤ) - π.rk + -t) / 2, by omega⟩
  have hqc : (N : ℂ) - π.rk + -(t : ℂ) = 2 * q + ((((N : ℤ) - π.rk + -t) % 2 : ℤ) : ℂ) := by exact_mod_cast congrArg (fun x : ℤ => (x : ℂ)) hq
  have nd : ∀ i, ((uu π).inf (coE i)).Nodup := fun i => by
    have h1 : (π.f.inf (coE i)).Nodup := by
      refine Multiset.nodup_of_le (Multiset.le_bind (f := fun ρ : CF E => ρ.f.inf (coE i)) B hπ) ?_
      rw [(hiso.2.1 i).1]
      exact nodup_neg_add_rho_of_antitone (hanti i)
    rw [inf_U] at h1
    exact Multiset.Nodup.of_map _ h1
  have hint : ∀ i, ∀ x ∈ (uu π).inf (coE i), ∃ n : ℤ, x + ((((N : ℤ) - π.rk + -t) % 2 : ℤ) : ℂ) / 2 = n + ((π.rk : ℂ) - 1) / 2 := fun i x m => by
    have : x + (yy π : ℂ) ∈ π.f.inf (coE i) := by rw [inf_U]; exact Multiset.mem_map_of_mem _ m
    obtain ⟨j, e⟩ := mem_ent hiso.2.1 hπ i this
    refine ⟨-l i j + (j : ℕ) + -t - π.rk - q + 1, ?_⟩
    simp only [rhoB] at e
    push_cast
    linear_combination e + (1 / 2 : ℂ) * htc - (1 / 2 : ℂ) * hqc
  obtain ⟨a, hC, hc⟩ := build I smos π.2 (uu π) (unitaryNormalisation_unitary π) hself tc hμ _ hint nd
  refine ⟨(uu π).tw (μ.pow (-(((N : ℤ) - π.rk + -t) % 2))), a, -t, hC, hc, ?_⟩
  filter_upwards [sat_Pi I π.2 (uu π) (μ.pow (-(((N : ℤ) - π.rk + -t) % 2))), BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (U π)] with w a1 s
  rw [(BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation I.glob I.exp π w s).2, a1, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  have hy : (((-t : ℤ) : ℂ)) / 2 = -(yy π : ℂ) := by push_cast; rw [htc]; ring
  simp only [Function.comp, loc_pow, hy]
  have c0 : (μ.loc w (SymplecticTransfer.unif w) : ℂ) ≠ 0 := Units.ne_zero _
  have h1 : (μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ (-(((N : ℤ) - π.rk + -t) % 2)) * (μ.loc w (SymplecticTransfer.unif w) : ℂ) ^ (((N : ℤ) - π.rk + -t) % 2) = 1 := by
    rw [← zpow_add₀ c0]; simp
  linear_combination (-(z * (SymplecticTransfer.qv w : ℂ) ^ (-(yy π : ℂ)))) * h1
end UnitaryTraceFormula.TwistInfinitesimalCharacter
end
end
