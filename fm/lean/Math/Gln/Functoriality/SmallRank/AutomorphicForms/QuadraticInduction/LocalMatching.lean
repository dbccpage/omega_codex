import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.GammaFactorInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ClassLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitConstant
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.CharacterPairLocalMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction BaseChangeAndInduction.G
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem sh_zero (P : Polynomial ℂ) : AutomorphicRepresentationsGL.Ld.sh x.v 0 P = P := by
  simp [AutomorphicRepresentationsGL.Ld.sh]
theorem chr_mul_one (φ : Chr x) : φ * 1 = φ := MonoidHom.ext fun a => mul_one (φ a)
theorem chr_inv_one : (1 : Chr x)⁻¹ = 1 := MonoidHom.ext fun a => inv_one
theorem chr_mul_inv (φ φ' : Chr x) : (φ * φ')⁻¹ = φ⁻¹ * φ'⁻¹ := MonoidHom.ext fun a => mul_inv (φ a) (φ' a)
theorem gammaData_mul_one {μ φ : Chr x} (hφ : Continuous φ) {P Pd : Polynomial ℂ} {ε : ℂ → ℂ}
    (h : G.IsClassRankinSelbergData ψ (ch μ) (ch φ) P Pd ε) : G.IsClassRankinSelbergData ψ (ch (φ * μ)) (ch 1) P Pd ε := by
  have H : φ * φ⁻¹ = nu x 0 := by rw [nu_zero]; exact mul_inv_cancel φ
  have := G.IsClassRankinSelbergData.tw (χ := φ) (χ' := φ⁻¹) (z := 0) H hφ (cont_inv hφ) h
  have e : (fun s => ε (s + 0)) = ε := funext fun s => by rw [add_zero]
  have e' : φ⁻¹ * φ = 1 := inv_mul_cancel φ
  rw [twist_charClass, twist_charClass, e', neg_zero, sh_zero, sh_zero, e] at this
  exact this
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem fd_unr (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w}) :
    UnrIn C.le v ↔ fd C.le w = 2 := by
  have e : ({w' | und C.le w' = v} : Set (AutomorphicTensorProduct.Pl k')) = ↑({w} : Finset (AutomorphicTensorProduct.Pl k')) := by
    ext w'; simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff, ← mem_placesOver₆, hw,
      Finset.mem_singleton]
  rw [UnrIn, e, finsum_mem_coe_finset, Finset.sum_singleton, AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two]
theorem unr_eta_iff (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : Unr (lch η v) ↔ UnrIn C.le v := by
  constructor
  · intro h
    exact (unramifiedIn_iff_conductor_eq_zero P C v).2 ((ClassFieldsTheory.H.cond_zero (Hecke.loc_cont η v)).2 fun u hu => unr_iff.1 h u hu)
  · intro h
    exact unr_iff.2 fun u hu => (ClassFieldsTheory.H.cond_zero (Hecke.loc_cont η v)).1 ((unramifiedIn_iff_conductor_eq_zero P C v).1 h) u hu
theorem fd_of_unr (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (h : Unr (lch η v)) : fd C.le w = 2 := (fd_unr P C hw).1 ((unr_eta_iff P C v).1 h)
theorem fd_of_ram (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (h : ¬ Unr (lch η v)) : fd C.le w = 1 := by
  have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
  rcases TwistActionPoleCount.fd_12 C v w (mem_placesOver₆.1 wm) with e | e
  · exact e
  · exact absurd ((unr_eta_iff P C v).2 ((fd_unr P C hw).2 e)) h
def characterNormHom (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k') : Chr (ptV k v) →* Chr (ptV k' w) where
  toFun := cN h w
  map_one' := characterCompNorm_one
  map_mul' := compNorm_mul₂
theorem lc_ns' (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : ov C.le v = {w})
    (hv : ¬ SplitIn C.le v) {φ : Chr (ptV k v)} (hφ : Continuous φ) (t : ℂ) :
    evq w (Lc (cN C.le w φ)) t = evq v (Lc φ) t * evq v (Lc (φ * lch η v)) t := by
  have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
  obtain ⟨hq, hker, hnu, -⟩ := quadratic_place_above_properties P C (mem_placesOver₆.1 wm)
  exact characterLPolynomial_norm_nonSplit (x := ptV k v) (y := ptV k' w) (characterNormHom C.le v w) (η := lch η v) (f := fd C.le w) hq (quadraticCharacter_loc_sq P C v)
    (fun e => hv ((splitIn_iff_loc_eq_one P C v).2 e)) (Hecke.loc_cont η v) hker hnu (fd_of_unr P C hw) (fd_of_ram P C hw) hφ t
end BaseChangeAndInduction.CharacterPairLocalMatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.CharacterPairLocalMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction BaseChangeAndInduction.G
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem localChar_mul_comp_norm (C : CycExt k k' 2 s σ η) (χ : Hecke k') (μ : Hecke k) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hw : und C.le w = v) :
    lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w = lch χ w * cN C.le w (lch μ v) := by
  rw [localCharacter_mul, localCharacter_nmH_eq_characterCompNorm hw]
def cV (h : k ≤ k') (c : AutomorphicTensorProduct.Pl k → ℂ) (v : AutomorphicTensorProduct.Pl k) : ℂ := if SplitIn h v then 1 else c v
theorem cV_eq_one_of_splitIn {h : k ≤ k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn h v) : cV h c v = 1 := if_pos hv
theorem cV_eq_of_not_splitIn {h : k ≤ k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {v : AutomorphicTensorProduct.Pl k} (hv : ¬ SplitIn h v) : cV h c v = c v := if_neg hv
theorem split_w (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (χ : Hecke k') (μ : Hecke k) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hv : SplitIn C.le v) (hw : w ∈ ov C.le v) {Q Qd : Polynomial ℂ} {ε : ℂ → ℂ} {Q' Qd' : Polynomial ℂ} {ε' : ℂ → ℂ}
    (H : G.IsClassRankinSelbergData (ψv v) (ch (lch μ v)) (dS C χ v w) Q Qd ε)
    (H' : G.IsClassRankinSelbergData (ψv w) (ch (lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w)) (ch 1) Q' Qd' ε') :
    Q' = Q ∧ Qd' = Qd ∧ ε' = ε := by
  obtain ⟨e, he, hd⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv hw
  have hu := mem_placesOver₆.1 hw
  have hf := ((quadratic_place_above_properties P C hu).2.2.2 hv).1
  have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := splE_incl he hf
  rw [hd] at H
  have h1 := gammaData_mul_one (cont_comp e he.1 (continuous_heckeChar_localChar χ w)) H
  have h2 := InductionLocalClassLemmas.classRankinSelbergData_pull ts H'
  rw [pull_ch_eq_ch_comp, pull_ch_eq_ch_comp, SplitPlaceConstant.psi_pull he] at h2
  have e1 : (lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w).comp (Units.map e.toRingHom.toMonoidHom) =
      (lch χ w).comp (Units.map e.toRingHom.toMonoidHom) * lch μ v := MonoidHom.ext fun b => by
    rw [localChar_mul_comp_norm C χ μ hu]
    show lch χ w (Units.map e.toRingHom.toMonoidHom b) * cN C.le w (lch μ v) (Units.map e.toRingHom.toMonoidHom b) =
      lch χ w (Units.map e.toRingHom.toMonoidHom b) * lch μ v b
    rw [characterCompNorm_apply, SplitPlaceTransport.localNorm_map_localIso he]
  rw [e1, MonoidHom.one_comp] at h2
  exact uniq_aux (WeilDeligneTheory.F.psi_good _) h2 (.inl h1)
theorem local_factors_mul_of_nonSplit (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (χ : Hecke k') (μ : Hecke k) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    (hv : ¬ SplitIn C.le v) (hb : ¬ Bad C χ v) (hw : ov C.le v = {w}) {c : ℂ}
    (hc : MeromorphicEq (fun s => ∏ w ∈ ov C.le v, gam (ch 1) (ch (cN C.le w (φN C χ v * lch μ v))) (ψv w) s)
      fun s => c * gam (ch 1) (ch (φN C χ v * lch μ v)) (ψv v) s *
        gam (ch 1) (ch (φN C χ v * lch μ v * lch η v)) (ψv v) s)
    {Q₁ Qd₁ Q₂ Qd₂ Q' Qd' : Polynomial ℂ} {ε₁ ε₂ ε' : ℂ → ℂ}
    (H₁ : G.IsClassRankinSelbergData (ψv v) (ch (lch μ v)) (ch (φN C χ v)) Q₁ Qd₁ ε₁)
    (H₂ : G.IsClassRankinSelbergData (ψv v) (ch (lch μ v)) (ch (φN C χ v * lch η v)) Q₂ Qd₂ ε₂)
    (H' : G.IsClassRankinSelbergData (ψv w) (ch (lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w)) (ch 1) Q' Qd' ε') (t : ℂ) :
    evq w Q' t = evq v Q₁ t * evq v Q₂ t ∧ evq w Qd' t = evq v Qd₁ t * evq v Qd₂ t ∧ ε' t = c * (ε₁ t * ε₂ t) := by
  obtain ⟨hφc, hφN⟩ := φN_spec (χ := χ) P hv hb
  have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
  have hu := mem_placesOver₆.1 wm
  have g : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
  have g' : GoodPsi (ptV k' w) (ψv w) := WeilDeligneTheory.F.psi_good _
  have hμ : Continuous (lch μ v) := continuous_heckeChar_localChar μ v
  have hη : Continuous (lch η v) := Hecke.loc_cont η v
  set φ := φN C χ v with hφdef
  have hφ' : Continuous (φ * lch μ v) := cont_mul hφc hμ
  have K₁ := gammaData_mul_one hφc H₁
  have K₂ := gammaData_mul_one (cont_mul hφc hη) H₂
  rw [show φ * lch η v * lch μ v = φ * lch μ v * lch η v from MonoidHom.ext fun a => mul_right_comm (φ a) (lch η v a) (lch μ v a)] at K₂
  rw [localChar_mul_comp_norm C χ μ hu, ← hφN w wm, ← compNorm_mul₂] at H'
  have c1 : Continuous (1 : Chr (ptV k v)) := continuous_const
  have c1' : Continuous (1 : Chr (ptV k' w)) := continuous_const
  have L₁ := gammaData_characters_eq_lPolynomial g hφ' c1 K₁
  have L₂ := gammaData_characters_eq_lPolynomial g (cont_mul hφ' hη) c1 K₂
  have L' := gammaData_characters_eq_lPolynomial g' (continuous_compNorm hu hφ') c1' H'
  simp only [chr_inv_one, chr_mul_one] at L₁ L₂ L'
  have h2 : lch η v * lch η v = 1 := (pow_two (lch η v)).symm.trans (quadraticCharacter_loc_sq P C v)
  have hinv : (lch η v)⁻¹ = lch η v := MonoidHom.ext fun a => by
    show (lch η v a)⁻¹ = lch η v a
    exact inv_eq_of_mul_eq_one_left (show lch η v a * lch η v a = 1 from DFunLike.congr_fun h2 a)
  have a : ∀ t, evq w Q' t = evq v Q₁ t * evq v Q₂ t := fun t => by
    rw [L'.1, L₁.1, L₂.1]; exact lc_ns' P C hw hv hφ' t
  have b : ∀ t, evq w Qd' t = evq v Qd₁ t * evq v Qd₂ t := fun t => by
    rw [L'.2, L₁.2, L₂.2, chr_mul_inv (φ * lch μ v) (lch η v), hinv, ← characterCompNorm_inv]; exact lc_ns' P C hw hv (cont_inv hφ') t
  refine ⟨a t, b t, ?_⟩
  have G₁ := (K₁.symm g).gam g
  have G₂ := (K₂.symm g).gam g
  have G' := (H'.symm g').gam g'
  rw [hw] at hc
  simp only [Finset.prod_singleton] at hc
  rw [G', G₁, G₂] at hc
  have o₁ := K₁.one
  have o₂ := K₂.one
  have m : IsMeromorphicNowhereLocallyZero fun s => (evq v Q₁ s * evq v Q₂ s) / (evq v Qd₁ (1 - s) * evq v Qd₂ (1 - s)) :=
    ((isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k v) o₁.1).mul (isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k v) o₂.1)).div
      (((isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k v) o₁.2).refl 1).mul ((isMeromorphicNowhereLocallyZero_evalQPow (x := ptV k v) o₂.2).refl 1))
  have e : MeromorphicEq (fun s => ε' s * ((evq v Q₁ s * evq v Q₂ s) / (evq v Qd₁ (1 - s) * evq v Qd₂ (1 - s))))
      fun s => (c * (ε₁ s * ε₂ s)) * ((evq v Q₁ s * evq v Q₂ s) / (evq v Qd₁ (1 - s) * evq v Qd₂ (1 - s))) := by
    refine (MeromorphicEq.of_eq fun s => ?_).trans (hc.trans (MeromorphicEq.of_eq fun s => ?_))
    · show _ = ε' s * evq w Q' s / evq w Qd' (1 - s)
      rw [a s, b (1 - s)]; ring
    · show c * (ε₁ s * evq v Q₁ s / evq v Qd₁ (1 - s)) * (ε₂ s * evq v Q₂ s / evq v Qd₂ (1 - s)) = _
      ring
  have f := (MeromorphicEq.cancel_right m e).eq_of_cont (mono_diff (H'.mono g')).continuous
    (continuous_const.mul ((mono_diff (K₁.mono g)).continuous.mul (mono_diff (K₂.mono g)).continuous))
  exact congrFun f t
end BaseChangeAndInduction.CharacterPairLocalMatching
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction BaseChangeAndInduction.G BaseChangeAndInduction.CharacterPairLocalMatching
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem locMatch (gl : Glob) (P : AutomorphicTensorProduct.Places) (GI : GamInd) : LocMatch := by
  intro k k' _ _ s σ η C
  obtain ⟨c, c0, c1, c2⟩ := GI k k' s σ η C
  refine ⟨cV C.le c, fun v => ?_, ?_, ?_⟩
  · by_cases hv : SplitIn C.le v
    · rw [cV_eq_one_of_splitIn hv]; exact one_ne_zero
    · rw [cV_eq_of_not_splitIn hv]; exact c0 v
  · filter_upwards [c1] with v h
    by_cases hv : SplitIn C.le v
    · exact cV_eq_one_of_splitIn hv
    · rw [cV_eq_of_not_splitIn hv]; exact h
  · intro _ χ μ v uχ uμ hb Q Qd ε HL Q' Qd' ε' HL' t
    have hgen := (dat_gen (C := C) (χ := χ) P hb).1
    have Hd : ∀ a ∈ Dat C χ v, G.IsClassRankinSelbergData (ψv v) (ch (lch μ v)) a (Q a) (Qd a) (ε a) := fun a ha => by
      have := InductionLocalClassLemmas.classRankinSelbergData_localComponentClass gl μ.cusp one_pos v (hgen a ha).1 (hgen a ha).2 (HL a ha)
      rwa [localComponentClass_hecke₂] at this
    have Hw : ∀ w ∈ ov C.le v, G.IsClassRankinSelbergData (ψv w) (ch (lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w)) (ch 1) (Q' w) (Qd' w) (ε' w) :=
      fun w hw => by
        have := InductionLocalClassLemmas.classRankinSelbergData_cuspForm_pair gl _ one_pos (Hecke.one k').cusp one_pos w (HL' w hw)
        rwa [localComponentClass_hecke₂, localComponentClass_hecke₂, CharacterGammaInduction.localCharacter_one₂] at this
    by_cases hv : SplitIn C.le v
    · rw [cV_eq_one_of_splitIn hv]
      have hD : Dat C χ v = (ov C.le v).val.map (dS C χ v) := if_pos hv
      have hm : ∀ w ∈ ov C.le v, dS C χ v w ∈ Dat C χ v := fun w hw => by
        rw [hD]; exact Multiset.mem_map_of_mem _ hw
      have E := fun w (hw : w ∈ ov C.le v) => split_w P C χ μ hv hw (Hd _ (hm w hw)) (Hw w hw)
      have hq : ∀ w ∈ ov C.le v, ∀ (R : Polynomial ℂ) (t : ℂ), evq w R t = evq v R t := fun w hw R t => by
        have h := quadratic_place_above_properties P C (mem_placesOver₆.1 hw)
        simp only [evq]; rw [h.1, (h.2.2.2 hv).1, pow_one]
      have pe : ∀ f : Cl (ptV k v) → ℂ, (((ov C.le v).val.map (dS C χ v)).map f).prod =
          ∏ w ∈ ov C.le v, f (dS C χ v w) := fun f => by rw [Multiset.map_map]; rfl
      rw [hD, pe, pe, pe, one_mul]
      exact ⟨Finset.prod_congr rfl fun w hw => by rw [(E w hw).1, hq w hw],
        Finset.prod_congr rfl fun w hw => by rw [(E w hw).2.1, hq w hw],
        Finset.prod_congr rfl fun w hw => by rw [(E w hw).2.2]⟩
    · rw [cV_eq_of_not_splitIn hv]
      obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
      have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
      have hD : Dat C χ v = {ch (φN C χ v), ch (φN C χ v * lch η v)} := if_neg hv
      have hφc := (φN_spec (χ := χ) P hv hb).1
      have H₁ := Hd (ch (φN C χ v)) (by rw [hD]; simp)
      have H₂ := Hd (ch (φN C χ v * lch η v)) (by rw [hD]; simp)
      have R := local_factors_mul_of_nonSplit P C χ μ hv hb hw (c2 v _ (cont_mul hφc (continuous_heckeChar_localChar μ v))) H₁ H₂ (Hw w wm) t
      rw [hD, hw]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Finset.prod_singleton]
      exact R
theorem locMatch' (L : GammaComparisonOverExtensions) (gl : Glob) (P : AutomorphicTensorProduct.Places) : LocMatch := locMatch gl P (CharacterGammaInduction.gamInd L gl P)
end BaseChangeAndInduction
end
end
