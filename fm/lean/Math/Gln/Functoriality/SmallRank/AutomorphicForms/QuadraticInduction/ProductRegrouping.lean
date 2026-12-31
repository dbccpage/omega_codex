import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Statement
import Gln.Functoriality.SmallRank.LFunctions.TateThesis.HeckeCharacters
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {ι β : Type*}
theorem hasProd_grp (p : ι → β) (F : β → Finset ι) (hF : ∀ i b, i ∈ F b ↔ p i = b) {x : ι → ℂ} {a : ℂ}
    (h : HasProd x a) : HasProd (fun b => ∏ i ∈ F b, x i) a := by
  unfold HasProd at *
  have ht : Tendsto (fun T : Finset β => T.biUnion F) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun s => ⟨s.image p, fun T hT i hi => ?_⟩
    exact Finset.mem_biUnion.2 ⟨p i, hT (Finset.mem_image_of_mem p hi), (hF i _).2 rfl⟩
  refine (h.comp ht).congr fun T => ?_
  simp only [Function.comp]
  rw [Finset.prod_biUnion]
  intro b _ b' _ hbb'
  refine Finset.disjoint_left.2 fun i h1 h2 => hbb' ?_
  rw [← (hF i b).1 h1, (hF i b').1 h2]
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem hasProd_off {x : AutomorphicTensorProduct.Pl k → ℂ} {a : ℂ} (S : Finset (AutomorphicTensorProduct.Pl k)) (h1 : ∀ v ∈ S, x v = 1) (h : HasProd x a) :
    HasProd (fun v : {v // v ∉ S} => x v) a := by
  refine (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S})).2 ?_
  convert h using 1
  funext v
  by_cases hv : v ∈ S
  · rw [Set.mulIndicator_of_notMem (by simpa using hv), h1 v hv]
  · rw [Set.mulIndicator_of_mem (by simpa using hv)]
theorem hasProd_placesAbove (h : k ≤ k') {x : AutomorphicTensorProduct.Pl k' → ℂ} {a : ℂ} (hx : HasProd x a) :
    HasProd (fun v : AutomorphicTensorProduct.Pl k => ∏ w ∈ ov h v, x w) a :=
  hasProd_grp (und h) (ov h) (fun _ _ => mem_placesOver₆) hx
theorem finprod_placesAbove_split_finset (h : k ≤ k') {F : AutomorphicTensorProduct.Pl k' → ℂ} (hF : (Function.mulSupport F).Finite) (S : Finset (AutomorphicTensorProduct.Pl k)) :
    ∏ᶠ w, F w = (∏ u ∈ S, ∏ w ∈ ov h u, F w) * ∏ᶠ v : {v // v ∉ S}, ∏ w ∈ ov h v, F w := by
  set T := hF.toFinset
  set V := S ∪ T.image (und h)
  have hT : ∀ w ∉ T, F w = 1 := fun w hw => by simpa [T] using hw
  have e1 : ∏ᶠ w, F w = ∏ w ∈ V.biUnion (ov h), F w := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    have : w ∈ T := by simpa [T] using hw
    exact Finset.mem_biUnion.2 ⟨und h w, Finset.mem_union_right _ (Finset.mem_image_of_mem _ this), mem_placesOver₆.2 rfl⟩
  have e2 : ∏ w ∈ V.biUnion (ov h), F w = ∏ v ∈ V, ∏ w ∈ ov h v, F w := by
    refine Finset.prod_biUnion fun v _ v' _ hvv' => Finset.disjoint_left.2 fun w h1 h2 => hvv' ?_
    rw [← mem_placesOver₆.1 h1, mem_placesOver₆.1 h2]
  have e3 : ∏ᶠ v : {v // v ∉ S}, ∏ w ∈ ov h v, F w = ∏ v ∈ V \ S, ∏ w ∈ ov h v, F w := by
    rw [finprod_subtype_eq_finprod_cond (f := fun v => ∏ w ∈ ov h v, F w) (fun v => v ∉ S)]
    refine finprod_cond_eq_prod_of_cond_iff _ fun {v} hv => ?_
    have hV : v ∈ V := by
      obtain ⟨w, hw, hw1⟩ : ∃ w ∈ ov h v, F w ≠ 1 := by
        by_contra hc; push_neg at hc; exact hv (Finset.prod_eq_one hc)
      have : w ∈ T := by by_contra hn; exact hw1 (hT w hn)
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, this, mem_placesOver₆.1 hw⟩)
    simp [hV]
  rw [e1, e2, e3, ← Finset.prod_sdiff (Finset.subset_union_left : S ⊆ V), mul_comm]
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem unr_pow {x : Pt} {φ : Chr x} (h : Unr φ) (n : ℕ) : Unr (φ ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero φ]; exact nu_zero.symm⟩
  | succ n ih => rw [pow_succ φ n]; exact unr_mul ih h
variable (C χ) in
def badPlacesFinset : Finset (AutomorphicTensorProduct.Pl k) := (bad_finite (C := C) (χ := χ)).toFinset
theorem mem_badPlacesFinset₂ {v : AutomorphicTensorProduct.Pl k} : v ∈ badPlacesFinset C χ ↔ Bad C χ v := by simp [badPlacesFinset]
theorem dat_unr_good (P : AutomorphicTensorProduct.Places) (uχ : UH χ) {v : AutomorphicTensorProduct.Pl k} (hg : Good (C := C) (χ := χ) (badPlacesFinset C χ) v) :
    ∀ a ∈ Dat C χ v, ∃ z : ℂ, z.re = 0 ∧ a = ch (nu _ z) := by
  obtain ⟨hvS, hχ, hη⟩ := hg
  have hb : ¬ Bad C χ v := fun h => hvS (mem_badPlacesFinset₂.2 h)
  have hu : ∀ a ∈ Dat C χ v, ∃ φ : Chr (ptV k v), Unr φ ∧ a = ch φ := by
    intro a ha
    unfold Dat at ha
    split_ifs at ha with hv
    · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨e, he, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv hw
      obtain ⟨hq, -, -, hsp⟩ := quadratic_place_above_properties P C (mem_placesOver₆.1 hw)
      have hq1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by rw [hq, (hsp hv).1, pow_one]
      exact ⟨_, (unr_spl he (mem_placesOver₆.1 hw) hq1).2 (unr_of_hecke (hχ w hw)), h⟩
    · obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
      obtain ⟨z, i, -, hφ⟩ := φN_form P hv hb hw
      have h1 : Unr (φN C χ v) := by rw [hφ]; exact unr_mul (unr_pow (unr_of_hecke hη) i) ⟨z, rfl⟩
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨_, h1, rfl⟩
      · exact ⟨_, unr_mul h1 (unr_of_hecke hη), rfl⟩
  intro a ha
  obtain ⟨φ, ⟨z, rfl⟩, rfl⟩ := hu a ha
  obtain ⟨φ', -, hu', e⟩ := dat_unit P uχ hb _ ha
  have : φ' = nu _ z := (charClass_injective e).symm
  refine ⟨z, re_of_norm (x := ptV k v) ?_, rfl⟩
  rw [← nu_unif, ← this]; exact hu' _
variable (C χ) in
def inducedConverseDatum (P : AutomorphicTensorProduct.Places) (uχ : UH χ) : CD (badPlacesFinset C χ) 2 where
  D := Dat C χ
  gen v hv := dat_gen P fun h => hv (mem_badPlacesFinset₂.2 h)
  unr := ⟨0, by
    filter_upwards [good_ae C χ (badPlacesFinset C χ)] with v hg a ha
    obtain ⟨z, hz, rfl⟩ := dat_unr_good P uχ hg a ha
    exact ⟨z, by simp [hz], rfl⟩⟩
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem psi_ram (P : AutomorphicTensorProduct.Places) {u : AutomorphicTensorProduct.Pl k} (hu : u ∈ badPlacesFinset C χ) (μ : Hecke k) (hμ : μ.Unr u) :
    ∃ w, ov C.le u = {w} ∧ ¬ Unr (lch χ w) ∧ ¬ Unr (lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w) := by
  obtain ⟨hns, w', hw', hr⟩ := mem_badPlacesFinset₂.1 hu
  obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C u).1 hns
  have e : w' = w := by rw [hw] at hw'; exact Finset.mem_singleton.1 hw'
  subst e
  refine ⟨w', hw, hr, fun h => hr ?_⟩
  obtain ⟨z, hz⟩ := unr_of_hecke hμ
  have hn : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ) w' = nu _ z := by
    rw [localCharacter_nmH_eq_characterCompNorm (mem_placesOver₆.1 hw'), hz]; exact (quadratic_place_above_properties P C (mem_placesOver₆.1 hw')).2.2.1 z
  have : lch χ w' = lch (χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)) w' * (nu _ z)⁻¹ := by
    rw [localCharacter_mul, hn, mul_inv_cancel_right (lch χ w') (nu _ z)]
  rw [this]; exact unr_mul h (unr_inv ⟨z, rfl⟩)
theorem isUnitaryHeckeCharacter_mul {K : Fld} [NumberField K] {a b : Hecke K} (ha : UH a) (hb : UH b) : UH (a.mul b) := fun x => by
  show ‖((a.χ x * b.χ x : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, norm_mul, ha, hb, one_mul]
theorem empty_case [IsTotallyComplex k'] : IsEmpty (RP k') :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem gammaData_hecke_pair [Fact CharCusp] {K : Fld} [NumberField K] (ψ ψ' : Hecke K) (w : AutomorphicTensorProduct.Pl K)
    {P Pd : Polynomial ℂ} {ε : ℂ → ℂ} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (ψ.cusp.loc w) (ψ'.cusp.loc w) (ψv w) P Pd ε) :
    BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv w) (ch (lch ψ w)) (ch (lch ψ' w)) P Pd ε := by
  have ig : ∀ θ : Hecke K, LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (ψv w) (θ.cusp.loc w) := fun θ => by
    refine BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class ?_ ?_
    · rw [show cl (θ.cusp.loc w) = ch (lch θ w) from localComponentClass_hecke₂ θ w, dim_charClass (continuous_heckeChar_localChar θ w)]; exact one_pos
    · rw [show cl (θ.cusp.loc w) = ch (lch θ w) from localComponentClass_hecke₂ θ w]; exact generic_chr (WeilDeligneTheory.F.psi_good _) (continuous_heckeChar_localChar θ w)
  exact ⟨1, 1, _, _, ig ψ, ig ψ', localComponentClass_hecke₂ ψ w, localComponentClass_hecke₂ ψ' w, L⟩
theorem jpssFactors_eq_characterLPolynomial [Fact CharCusp] {K : Fld} [NumberField K] {ψ : Hecke K} {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors ψ.cusp (Hecke.one K).cusp P Pd ε) (w : AutomorphicTensorProduct.Pl K) : P w = Lc (lch ψ w) ∧ Pd w = Lc (lch ψ w)⁻¹ := by
  have h1 : lch (Hecke.one K) w = 1 := MonoidHom.ext fun b => Units.ext (by
    rw [localCharacter_apply]; rfl)
  have := gammaData_characters_eq_lPolynomial (WeilDeligneTheory.F.psi_good _) (continuous_heckeChar_localChar ψ w) (continuous_heckeChar_localChar _ w) (gammaData_hecke_pair ψ (Hecke.one K) w (J w))
  rw [h1, mul_one (lch ψ w), inv_one (G := Chr (ptV K w)), mul_one ((lch ψ w)⁻¹)] at this
  exact this
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
section
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
variable {C : CycExt k k' 2 s σ η} {χ : Hecke k'}
theorem nice_inducedConverseDatum [Fact CharCusp] [IsTotallyComplex k'] (P : AutomorphicTensorProduct.Places) (T : TateG) (HL : HeckeL)
    (LM : LocMatch) (MS : RamifiedPlaceMonomialFactors₂) (uχ : UH χ) (hS : (badPlacesFinset C χ).Nonempty) {α : ℝ} (hα : 0 ≤ α)
    {γR : RP k → ℕ → ℝ → ℂ → ℂ} {γC : CP k → ℤ → ℝ → ℂ → ℂ} {ci : ℂ} (hci : ci ≠ 0)
    (hinf : ∀ (μ : Hecke k) e t l r, UH μ → AtInf μ e t l r → ∀ (l' : CP k' → ℤ) (r' : CP k' → ℝ),
      (∀ w x, ((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).co w x : ℂ) = chC (l' w) (r' w * I) x) →
      ∀ s : ℂ, (∏ w, γR w (e w) (t w) s) * (∏ w, γC w (l w) (r w) s) = ci * ∏ w, gC (l' w) (r' w * I) s) :
    Nice2 (inducedConverseDatum C χ P uχ) α 2 γR γC := by
  obtain ⟨cL, cL0, cL1, hLM⟩ := LM k k' s σ η C
  set S := badPlacesFinset C χ with hSdef
  have hms : ∀ u, ∃ (c : ℂ) (f : ℤ), u ∈ S → c ≠ 0 ∧ ∀ μ : Hecke k, μ.Unr u → ∀ w, ov C.le u = {w} →
      ∀ P' Pd' ε', AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ((χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ)).cusp.loc w) ((Hecke.one k').cusp.loc w) (ψv w) P' Pd' ε' →
      P' = 1 ∧ Pd' = 1 ∧ ∀ s : ℂ, ε' s = c * ((μ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f := by
    intro u
    by_cases hu : u ∈ S
    · obtain ⟨hns, w0, hw0, hr⟩ := mem_badPlacesFinset₂.1 hu
      obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C u).1 hns
      have e : w0 = w := by rw [hw] at hw0; exact Finset.mem_singleton.1 hw0
      subst e
      obtain ⟨c, f, c0, h⟩ := MS k k' s σ η C χ u w0 hw hr
      refine ⟨c, f, fun _ => ⟨c0, fun μ hμ w hw' => ?_⟩⟩
      have : w = w0 := by rw [hw] at hw'; exact (Finset.singleton_inj.1 hw').symm
      subst this; exact h μ hμ
    · exact ⟨1, 0, fun h => absurd h hu⟩
  choose cS fS hcS using hms
  refine ⟨(∏ u ∈ S, cS u) * (∏ᶠ v : {v // v ∉ S}, cL v) * ci⁻¹, fS, ?_⟩
  intro μ e t l r uμ hunr hAt
  set ψ := χ.mul (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le μ) with hψ
  have uψ : UH ψ := isUnitaryHeckeCharacter_mul uχ fun x => uμ _
  obtain ⟨⟨e', t', l', r', hAt'⟩, -⟩ := T k' ψ uψ
  obtain ⟨u0, hu0⟩ := hS
  have hram : ∃ w, ¬ ψ.Unr w := by
    obtain ⟨w, -, -, h⟩ := psi_ram P hu0 μ (hunr u0 hu0); exact ⟨w, fun h' => h (unr_of_hecke h')⟩
  obtain ⟨E, Ed, dE, pE, dEd, pEd, hprod, hfe⟩ := HL k' ψ e' t' l' r' uψ hAt' hram
  refine ⟨E, Ed, dE, pE, dEd, pEd, fun Pφ Pdφ εφ hLE => ?_⟩
  obtain ⟨P', Pd', ε', J⟩ := BaseChangeAndInduction.TateHarmonicGaussians.exists_rankinSelberg_data_gl_one (k := k') ψ.cusp (Hecke.one k').cusp
  have jl := fun w => jpssFactors_eq_characterLPolynomial J w
  have loc := fun (v : AutomorphicTensorProduct.Pl k) (hv : v ∉ S) (s : ℂ) => hLM χ μ v uχ uμ (fun h => hv (mem_badPlacesFinset₂.2 h)) (Pφ v) (Pdφ v)
    (εφ v) (fun a ha => hLE v hv a ha) P' Pd' ε' (fun w _ => J w) s
  have badL : ∀ u ∈ S, ∀ s : ℂ, (∏ w ∈ ov C.le u, evq w (P' w) s) = 1 ∧ (∏ w ∈ ov C.le u, evq w (Pd' w) s) = 1 ∧
      ∏ w ∈ ov C.le u, ε' w s = cS u * ((μ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ fS u := by
    intro u hu s
    obtain ⟨hns, -⟩ := mem_badPlacesFinset₂.1 hu
    obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C u).1 hns
    obtain ⟨-, h⟩ := hcS u hu
    obtain ⟨h1, h2, h3⟩ := h μ (hunr u hu) w hw (P' w) (Pd' w) (ε' w) (J w)
    rw [hw, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton, h1, h2, h3]
    simp [evq]
  refine ⟨fun s hs => ?_, fun s hs1 hs2 => ?_⟩
  · have h1 := hprod s (by linarith)
    have hE : HasProd (fun w => (evq w (P' w) s)⁻¹) (E s) := by
      rw [show (fun w => (evq w (P' w) s)⁻¹) = fun w : AutomorphicTensorProduct.Pl k' => (evq w (Lc (lch ψ w)) s)⁻¹ from
        funext fun w => by rw [(jl w).1]]; exact h1.1
    have hD : HasProd (fun w => (evq w (Pd' w) s)⁻¹) (Ed s) := by
      rw [show (fun w => (evq w (Pd' w) s)⁻¹) = fun w : AutomorphicTensorProduct.Pl k' => (evq w (Lc (lch ψ w)⁻¹) s)⁻¹ from
        funext fun w => by rw [(jl w).2]]; exact h1.2
    have g1 := hasProd_off S (fun u hu => by rw [Finset.prod_inv_distrib, (badL u hu s).1, inv_one]) (hasProd_placesAbove C.le hE)
    have g2 := hasProd_off S (fun u hu => by rw [Finset.prod_inv_distrib, (badL u hu s).2.1, inv_one]) (hasProd_placesAbove C.le hD)
    have e1 : (fun v : {v // v ∉ S} => ∏ w ∈ ov C.le v.1, (evq w (P' w) s)⁻¹) =
        fun v : {v // v ∉ S} => ((Dat C χ v).map fun a => evq v.1 (Pφ v a) s).prod⁻¹ :=
      funext fun v => by rw [Finset.prod_inv_distrib, (loc v v.2 s).1]
    have e2 : (fun v : {v // v ∉ S} => ∏ w ∈ ov C.le v.1, (evq w (Pd' w) s)⁻¹) =
        fun v : {v // v ∉ S} => ((Dat C χ v).map fun a => evq v.1 (Pdφ v a) s).prod⁻¹ :=
      funext fun v => by rw [Finset.prod_inv_distrib, (loc v v.2 s).2.1]
    exact ⟨e1 ▸ g1, e2 ▸ g2⟩
  · obtain ⟨hfin, hfe'⟩ := hfe P' Pd' ε' J
    have fe := hfe' s (by linarith) (by linarith)
    have gr1 : ∏ w, gR (e' w) (t' w * I) s = 1 := by
      have := empty_case (k' := k'); exact Fintype.prod_empty _
    have inf := hinf μ e t l r uμ hAt l' r' hAt'.2 s
    have hsupp : (Function.mulSupport fun w => ε' w s).Finite :=
      (Filter.eventually_cofinite.1 hfin).subset fun w hw h => hw (by show ε' w s = 1; rw [h]; rfl)
    have hX : ∀ v : {v // v ∉ S}, ∏ w ∈ ov C.le v.1, ε' w s = cL v * ((Dat C χ v).map fun a => εφ v a s).prod :=
      fun v => (loc v v.2 s).2.2
    have f1 : (Function.mulSupport fun v : {v // v ∉ S} => cL v).Finite :=
      (Filter.eventually_cofinite.1 cL1).preimage Subtype.val_injective.injOn
    have f2 : (Function.mulSupport fun v : {v // v ∉ S} => ((Dat C χ v).map fun a => εφ v a s).prod).Finite := by
      refine (f1.union ((hsupp.image (und C.le)).preimage Subtype.val_injective.injOn)).subset fun v hv => ?_
      by_contra hc
      have c1 : cL v = 1 := by by_contra h; exact hc (Or.inl h)
      have c2 : ∏ w ∈ ov C.le v.1, ε' w s = 1 := Finset.prod_eq_one fun w hw => by
        by_contra h; exact hc (Or.inr ⟨w, h, mem_placesOver₆.1 hw⟩)
      have := hX v
      rw [c1, c2, one_mul] at this
      exact hv this.symm
    have gc : ∏ w, gC (l' w) (r' w * I) s = ci⁻¹ * ((∏ w, γR w (e w) (t w) s) * ∏ w, γC w (l w) (r w) s) := by
      rw [inf, ← mul_assoc, inv_mul_cancel₀ hci, one_mul]
    rw [finprod_placesAbove_split_finset C.le hsupp S, Finset.prod_congr rfl fun u hu => (badL u hu s).2.2, finprod_congr hX,
      finprod_mul_distrib f1 f2, gr1, gc, Finset.prod_mul_distrib] at fe
    rw [fe]
    show _ = _ * _ * _ * _ * (∏ᶠ v : {v // v ∉ S}, ((Dat C χ v).map fun a => εφ v a s).prod) * _
    ring
end BaseChangeAndInduction.QuadraticCharacterInduction
end
end
