import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct

section
variable {k K L k' : Fld} [NumberField k] [NumberField K] [NumberField L] [NumberField k']
  {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem place_smul_eq_of_mem_gal {E : Fld} [NumberField E] {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ Gal E)
    (hQ : (g • P).IsMaximal) : (PolarisedDeformation.pt E (g • P) hQ).v = (PolarisedDeformation.pt E P hP).v :=
  HeightOneSpectrum.ext (Same.under ⟨g, hg, rfl⟩).symm

theorem exists_maximal_ideal_place_eq {E : Fld} [NumberField E] (w : AutomorphicTensorProduct.Pl E) : ∃ (P : Ideal Zb) (hP : P.IsMaximal), (PolarisedDeformation.pt E P hP).v = w :=
  ⟨(ptV E w).P, (ptV E w).max, HeightOneSpectrum.ext (ptV E w).ov⟩

theorem exists_cycExt_compositum [NumberField (K ⊔ k' : Fld)] (C : CycExt k k' d s σ η) (h : k ≤ K) (hKL : K ≤ L) (hD : LinearlyDisjointFromGalois k k' L) :
    ∃ (t : G) (τ : (K ⊔ k' : Fld) ≃+* (K ⊔ k' : Fld)), CycExt K (K ⊔ k') d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) ∧ ∀ x ∈ k', t x = s x := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  obtain ⟨χ, hχ, hη⟩ := C.eta
  obtain ⟨b, hb, hbL⟩ := hD s C.mem
  have inc := CharactersWithLocalConditions.Gal_anti h
  have hbk : b ∈ Gal k := CharactersWithLocalConditions.Gal_anti C.le hb
  have htK : b⁻¹ * s ∈ Gal K := CharactersWithLocalConditions.Gal_anti hKL hbL
  have htk : b⁻¹ * s ∈ Gal k := inc htK
  have hG₀ := galOver_of_cyc C
  have hG : GalOver K (K ⊔ k') := by
    refine ⟨le_sup_left, fun g hg x hx => ?_⟩
    rw [CharactersWithLocalConditions.Gal_sup] at hx ⊢
    have hx := Subgroup.mem_inf.1 hx
    exact Subgroup.mem_inf.2 ⟨(Gal K).mul_mem ((Gal K).mul_mem hg hx.1) ((Gal K).inv_mem hg), hG₀.2 g (inc hg) x hx.2⟩
  let τ : (K ⊔ k' : Fld) ≃+* (K ⊔ k' : Fld) :=
    { toFun := fun a => ⟨(b⁻¹ * s) a, ClassFieldsTheory.I.map_mem hG ⟨_, htK⟩ a⟩
      invFun := fun a => ⟨(b⁻¹ * s)⁻¹ a, ClassFieldsTheory.I.map_mem hG (⟨_, htK⟩ : Gal K)⁻¹ a⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  refine ⟨b⁻¹ * s, τ, ⟨le_sup_left, htK, fun a => rfl, ⟨ξ.comp (Subgroup.inclusion inc), fun g => ?_, ?_⟩,
    ⟨χ.comp (Subgroup.inclusion inc), fun g => ?_, isArt_res h (chi_cont hχ) hη⟩⟩, fun x hx => ?_⟩
  · rw [MonoidHom.comp_apply, hξ, CharactersWithLocalConditions.Gal_sup]
    exact ⟨fun e => ⟨g.2, e⟩, fun e => e.2⟩
  · show ξ ⟨b⁻¹ * s, htk⟩ = _
    rw [show (⟨b⁻¹ * s, htk⟩ : Gal k) = (⟨b, hbk⟩ : Gal k)⁻¹ * ⟨s, C.mem⟩ from rfl, map_mul, map_inv,
      (hξ ⟨b, hbk⟩).2 hb, inv_one, one_mul, hs]
  · rw [MonoidHom.comp_apply, hχ, CharactersWithLocalConditions.Gal_sup]
    exact ⟨fun e => ⟨g.2, e⟩, fun e => e.2⟩
  · have e : s x = (σ ⟨x, hx⟩ : k') := (C.res ⟨x, hx⟩).symm
    rw [AlgEquiv.mul_apply, e]
    exact CharactersWithLocalConditions.mem_Gal.1 (inv_mem hb) _ (σ ⟨x, hx⟩).2

theorem exists_place_compositum_over (F : F1) (g : GalOver k L) [NumberField (K ⊔ k' : Fld)] (h : k ≤ K) (hk : k ≤ k') (hKL : K ≤ L)
    (hD : LinearlyDisjointFromGalois k k' L) (w' : AutomorphicTensorProduct.Pl k') (w : AutomorphicTensorProduct.Pl K) (e : und h w = und hk w') :
    ∃ x : AutomorphicTensorProduct.Pl (K ⊔ k' : Fld), und (le_sup_right : k' ≤ (K ⊔ k' : Fld)) x = w' ∧
      und (le_sup_left : K ≤ (K ⊔ k' : Fld)) x = w := by
  obtain ⟨-, -, -, f4, f5, -, -⟩ := F k L g
  obtain ⟨P, hP, rfl⟩ := exists_maximal_ideal_place_eq w
  obtain ⟨Q, hQ, rfl⟩ := exists_maximal_ideal_place_eq w'
  rw [(f4 k K h P hP).1, (f4 k k' hk Q hQ).1] at e
  obtain ⟨c, hc, rfl⟩ := f5 P hP Q hQ e
  obtain ⟨a, ha, haL⟩ := hD c hc
  have hR : ((a⁻¹ * c) • P).IsMaximal := WeilDeligneTheory.smul_max hP _
  refine ⟨(PolarisedDeformation.pt (K ⊔ k' : Fld) _ hR).v, ?_, ?_⟩
  · rw [(f4 k' _ le_sup_right _ hR).1]
    have hR' : (a⁻¹ • c • P).IsMaximal := by rwa [← mul_smul]
    have := place_smul_eq_of_mem_gal (E := k') hQ (inv_mem ha) hR'
    rw [← this]
    congr 2
    exact mul_smul _ _ _
  · rw [(f4 K _ le_sup_left _ hR).1]
    exact place_smul_eq_of_mem_gal hP (CharactersWithLocalConditions.Gal_anti hKL haL) hR

theorem card_placesOver_of_splitIn {E E' : Fld} [NumberField E] [NumberField E'] {t : G} {τ : E' ≃+* E'} {ζ : Hecke E}
    (D : CycExt E E' d t τ ζ) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl E} (sp : SplitIn D.le v) : (BaseChangeAndInduction.ov D.le v).card = d := by
  unfold SplitIn at sp
  rwa [ncard_places_above_eq_card_ov, relfinrank_cyc D hd] at sp

end

theorem cyclicStepTranslation_holds (F : F1) : CyclicStepTranslation := by
  intro k K L k' _ _ _ _ _ _ _ h d s σ η C hd hKL g hD
  obtain ⟨t, τ, D, hts⟩ := exists_cycExt_compositum C h hKL hD
  have h' : k' ≤ (K ⊔ k' : Fld) := le_sup_right
  refine ⟨⟨k', K ⊔ k', d, s, σ, η, C, t, τ, D, h', hd, fun a => ?_, fun w' sp w e => ?_⟩, rfl, rfl⟩
  · apply Subtype.ext
    rw [D.res]
    exact (hts _ a.2).trans (C.res a).symm
  · have spD : SplitIn D.le w := by
      refine (splitIn_iff D hd w).2 ?_
      have e1 := (splitIn_iff C hd _).1 sp
      have e2 := localCharacter_nmH_eq_characterCompNorm (χ := η) e
      have e3 : lch η (und C.le w') = 1 := e1
      rw [e3] at e2
      exact e2.trans (characterCompNorm_one ..)
    obtain ⟨x, hx, hx'⟩ := exists_place_compositum_over F g h C.le hKL hD w' w e
    refine ⟨spD, x, ⟨hx, hx'⟩, fun y hy => ?_⟩
    have comm : ∀ z : AutomorphicTensorProduct.Pl (K ⊔ k' : Fld), und h (und D.le z) = und C.le (und h' z) := fun z => by
      exact (BaseChangeAndInduction.placeUnder_trans₂ h D.le z).symm.trans (BaseChangeAndInduction.placeUnder_trans₂ C.le h' z)
    have inj : Set.InjOn (und h') (↑(BaseChangeAndInduction.ov D.le w) : Set (AutomorphicTensorProduct.Pl (K ⊔ k' : Fld))) := by
      refine Finset.injOn_of_surjOn_of_card_le (t := BaseChangeAndInduction.ov C.le (und C.le w')) _ (fun z hz => ?_) (fun u hu => ?_) ?_
      · rw [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆] at hz ⊢
        rw [← comm, hz, e]
      · obtain ⟨z, hz, hz'⟩ := exists_place_compositum_over F g h C.le hKL hD u w (e.trans (BaseChangeAndInduction.mem_placesOver₆.1 hu).symm)
        exact ⟨z, BaseChangeAndInduction.mem_placesOver₆.2 hz', hz⟩
      · rw [card_placesOver_of_splitIn D hd spD, card_placesOver_of_splitIn C hd sp]
    exact inj (BaseChangeAndInduction.mem_placesOver₆.2 hy.2) (BaseChangeAndInduction.mem_placesOver₆.2 hx') (hy.1.trans hx.symm)

end CMBaseChange
