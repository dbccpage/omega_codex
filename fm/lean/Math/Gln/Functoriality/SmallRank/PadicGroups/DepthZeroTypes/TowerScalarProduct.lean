import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.DepthZeroTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.ConjugateClass
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
noncomputable section
namespace BaseChangeAndInduction.CharacterScalarProductTower
structure Hy : Prop where
  smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne
  wops : BaseChangeAndInduction.WeakLiftFormalProperties
  locN : BaseChangeAndInduction.WeakLiftNonSplitProperties
  bc : BaseChangeAndInduction.BCw
  locS : BaseChangeAndInduction.WeakLiftSplitExactness
variable {K K' : Fld} [NumberField K] [NumberField K']
lemma uniq (S : Hy) {h : K ≤ K'} {A : Isob K} {B B' : Isob K'} (u : AutomorphicTensorProduct.Unit B) (u' : AutomorphicTensorProduct.Unit B') (b : WBC h A B)
    (b' : WBC h A B') : B = B' := S.smo _ _ _ u u' (by filter_upwards [b, b'] with w e e'; rw [e, e'])
lemma trans (S : Hy) {K'' : Fld} [NumberField K''] {h : K ≤ K'} {h' : K' ≤ K''} {A A' A''} (b : WBC h A A')
    (b' : WBC h' A' A'') : WBC (h.trans h') A A'' := ((S.wops K K' h A A A' A').2 b).2.2.2.2.2 K'' h' A'' b'
theorem exists_weakBaseChange_tower₂ (S : Hy) (t : FieldTower₃ K K') (h : K ≤ K') : ∀ A : Isob K, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => ∀ A : Isob a, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A')
    (fun A u => ⟨A, u, da.weakBaseChange_refl _ A⟩) (fun a a' _ _ _ _ d s σ η C h st u u' _ ih A uA => ?_) t h
  obtain ⟨A', uA', b, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
  obtain ⟨A'', uA'', b'⟩ := ih A' uA'
  exact ⟨A'', uA'', trans S b b'⟩
lemma inner_map_of_injective {x y : WeilDeligneTheory.Pt} (f : Cl x → Cl y) (hf : Function.Injective f) (S T : Multiset (Cl x)) :
    BaseChangeAndInduction.ip (S.map f) (T.map f) = BaseChangeAndInduction.ip S T := by
  simp only [BaseChangeAndInduction.ip, Multiset.map_map, Function.comp]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => Multiset.count_map_eq_count' f T hf a)
lemma inner_ne_zero_iff {x : WeilDeligneTheory.Pt} {S T : Multiset (Cl x)} : BaseChangeAndInduction.ip S T ≠ 0 ↔ ∃ a ∈ S, a ∈ T := by
  simp only [BaseChangeAndInduction.ip, ne_eq, Multiset.sum_eq_zero_iff, Multiset.mem_map, not_forall]
  constructor
  · rintro ⟨_, ⟨a, m, rfl⟩, e⟩
    exact ⟨a, m, Multiset.count_pos.1 (Nat.pos_of_ne_zero e)⟩
  · rintro ⟨a, m, m'⟩
    exact ⟨_, ⟨a, m, rfl⟩, (Multiset.count_pos.2 m').ne'⟩
lemma pull_inj {x y : WeilDeligneTheory.Pt} (c : y.K ≃+* x.K) : Function.Injective (BaseChangeAndInduction.pull (x := x) (y := y) c.toRingHom) :=
  fun a b e => by rw [← BaseChangeAndInduction.pull_symm c a, ← BaseChangeAndInduction.pull_symm c b, e]
end BaseChangeAndInduction.CharacterScalarProductTower
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
noncomputable section
namespace BaseChangeAndInduction.CharacterScalarProductTower
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a']
  {d : ℕ} {s : G} {σ : a' ≃+* a'} {η : Hecke a}
lemma unramified_lch_of_unramified_step (C : CycExt a a' d s σ η) (hd : d.Prime) (nor : da.Nor a a') (P : Ideal Zb) (hP : P.IsMaximal)
    (hi : Ine P ⊓ Gal a ≤ Gal a') : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.lch η (pt a P hP).v) := by
  have ui : AutomorphicTensorProduct.UnrIn C.le (pt a P hP).v := ke.unrIn_of C.le fun Q hQ e g hg => by
    have := hP.isPrime
    have := hQ.isPrime
    obtain ⟨τ, hτ, rfl⟩ := CharactersWithLocalConditions.trans_primes a P Q ((pt a P hP).ov.trans e.symm)
    have h1 : τ⁻¹ * g * τ ∈ Gal a' := hi ⟨mem_Ine_smul.1 hg.1, (Gal a).mul_mem ((Gal a).mul_mem ((Gal a).inv_mem hτ) hg.2) hτ⟩
    simpa [mul_assoc] using nor τ hτ _ h1
  exact BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 ((ClassFieldsTheory.D.cond_zero (Hecke.loc_cont η _)).1
    (((AutomorphicTensorProduct.places a a' d s σ η C hd _).2.2.2.1).1 ui))
variable (S : Hy)
include S
lemma ps_step [IsCMField a] [IsCMField a'] (C : CycExt a a' d s σ η) (hd : d.Prime) (u : AutomorphicTensorProduct.IsUnramifiedCMField a) (u' : AutomorphicTensorProduct.IsUnramifiedCMField a')
    {v : AutomorphicTensorProduct.Pl a} {w : AutomorphicTensorProduct.Pl a'} (hw : und C.le w = v) {A : Isob a} {A' : Isob a'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (b : WBC C.le A A') {Y : Multiset (BaseChangeAndInduction.Chr (ptV a v))} (c : ∀ χ ∈ Y, Continuous χ) (e : isobaricSupport A v = Y.map BaseChangeAndInduction.ch) :
    isobaricSupport A' w = Y.map fun χ => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN C.le w χ) := by
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
  · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sp
    rw [((S.locS a a' d s σ η C hd u u' A A' uA uA').2 b).1 v _ ε hε, e, Multiset.map_map]
    refine Multiset.map_congr rfl fun χ _ => ?_
    simp only [Function.comp]
    rw [BaseChangeAndInduction.pull_character_class, da.cU_symm_eq_cN_of_split hε]
  · obtain ⟨w', hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 sp
    obtain rfl : w = w' := Finset.mem_singleton.1 (hw' ▸ BaseChangeAndInduction.mem_placesOver₆.2 hw)
    have ps : BaseChangeAndInduction.PS (isobaricSupport A v) := fun c m => by
      rw [e] at m
      obtain ⟨χ, m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.dim_charClass (c χ m')
    obtain ⟨X, -, e1, e2⟩ := ((S.locN a a' d s σ η C hd v w hw').1 A A' uA uA' b).1 ps
    obtain rfl : X = Y := Multiset.map_injective BaseChangeAndInduction.charClass_injective (e1.symm.trans e)
    exact e2
lemma inner_support_ne_zero_descend_cyclic [IsCMField a] [IsCMField a'] (C : CycExt a a' d s σ η) (hd : d.Prime) (u : AutomorphicTensorProduct.IsUnramifiedCMField a) (u' : AutomorphicTensorProduct.IsUnramifiedCMField a')
    {v : AutomorphicTensorProduct.Pl a} {w : AutomorphicTensorProduct.Pl a'} (hw : und C.le w = v) (hy : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.lch η v)) {A B : Isob a} {A' B' : Isob a'}
    (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B') (b : WBC C.le A A') (b' : WBC C.le B B')
    {z : ℂ} (h : BaseChangeAndInduction.ip (isobaricSupport A' w) ((isobaricSupport B' w).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))) ≠ 0) :
    ∃ z', BaseChangeAndInduction.ip (isobaricSupport A v) ((isobaricSupport B v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z'))) ≠ 0 := by
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
  · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sp
    have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C hd hw sp)).symm
    refine ⟨z, ?_⟩
    rw [((S.locS a a' d s σ η C hd u u' A A' uA uA').2 b).1 v _ ε hε,
      ((S.locS a a' d s σ η C hd u u' B B' uB uB').2 b').1 v _ ε hε, Multiset.map_map] at h
    have e : (isobaricSupport B v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) ∘ BaseChangeAndInduction.pull ε.symm.toRingHom) =
        ((isobaricSupport B v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))).map (BaseChangeAndInduction.pull ε.symm.toRingHom) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun c _ => ?_
      simp only [Function.comp]
      rw [BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull tp]
    rwa [e, inner_map_of_injective _ (pull_inj ε.symm)] at h
  · obtain ⟨w', hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 sp
    obtain rfl : w = w' := Finset.mem_singleton.1 (hw' ▸ BaseChangeAndInduction.mem_placesOver₆.2 hw)
    have k := (((S.locN a a' d s σ η C hd v w hw').1 A A' uA uA' b).2.2 B B' (BaseChangeAndInduction.nu _ z) uB uB' (BaseChangeAndInduction.nu_cont z) b').1
    rw [BaseChangeAndInduction.characterCompNorm_nu hw, ] at k
    rw [k] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hu : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.nu (ptV a v) z * BaseChangeAndInduction.lch η v ^ j) := by
      refine BaseChangeAndInduction.QuadraticCharacterInduction.unr_mul ⟨z, rfl⟩ (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun x m => ?_)
      simp [BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 hy x m]
    obtain ⟨z', e⟩ := hu
    exact ⟨z', by rwa [e] at hj⟩
theorem supI_eq_map_character_norm_of_tower (t : FieldTower₃ K K') (h : K ≤ K') (w : AutomorphicTensorProduct.Pl K') : ∀ v, und h w = v → ∀ (A : Isob K) (A' : Isob K'),
    AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ Y : Multiset (BaseChangeAndInduction.Chr (ptV K v)), (∀ χ ∈ Y, Continuous χ) →
    isobaricSupport A v = Y.map BaseChangeAndInduction.ch → isobaricSupport A' w = Y.map fun χ => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w χ) := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => ∀ v, und h w = v → ∀ (A : Isob a) (A' : Isob K'),
    AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ Y : Multiset (BaseChangeAndInduction.Chr (ptV a v)), (∀ χ ∈ Y, Continuous χ) →
    isobaricSupport A v = Y.map BaseChangeAndInduction.ch → isobaricSupport A' w = Y.map fun χ => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w χ))
    (fun v e A A' u u' b Y _ y => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih v e A A'' uA uA'' b Y c y => ?_) t h
  · rw [BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅] at e
    subst e
    rw [← uniq S u u' (da.weakBaseChange_refl _ _) b, y]
    exact Multiset.map_congr rfl fun χ _ => by rw [BaseChangeAndInduction.LocalBaseChange₃.characterCompNorm_refl]
  · have e' : und C.le (und h w) = v := by rw [← BaseChangeAndInduction.placeUnder_trans₂]; exact e
    obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := exists_weakBaseChange_tower₂ S t h A' uA'
    have k := ps_step S C st.2.2.1 u u' e' uA uA' b' c y
    rw [uniq S uA'' u₃ b (trans S b' b₃), ih _ rfl A' A₃ uA' u₃ b₃ _ (fun χ m => ?_)
      (k.trans (Multiset.map_map BaseChangeAndInduction.ch (BaseChangeAndInduction.cN C.le (und h w)) Y).symm), Multiset.map_map]
    · exact Multiset.map_congr rfl fun χ _ => by
        simp only [Function.comp]; rw [BaseChangeAndInduction.characterCompNorm_trans _ _ _ e']
    · obtain ⟨χ', m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.continuous_compNorm e' (c χ' m')
theorem inner_support_ne_zero_descend_tower (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) : Ine P ⊓ Gal K ≤ Gal K' →
    ∀ (A B : Isob K) (A' B' : Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit B' → WBC h A A' → WBC h B B' →
    ∀ z, BaseChangeAndInduction.ip (isobaricSupport A' (pt K' P hP).v) ((isobaricSupport B' (pt K' P hP).v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))) ≠ 0 →
    ∃ z', BaseChangeAndInduction.ip (isobaricSupport A (pt K P hP).v) ((isobaricSupport B (pt K P hP).v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z'))) ≠ 0 := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => Ine P ⊓ Gal a ≤ Gal K' →
    ∀ (A B : Isob a) (A' B' : Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.Unit B' → WBC h A A' → WBC h B B' →
    ∀ z, BaseChangeAndInduction.ip (isobaricSupport A' (pt K' P hP).v) ((isobaricSupport B' (pt K' P hP).v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))) ≠ 0 →
    ∃ z', BaseChangeAndInduction.ip (isobaricSupport A (pt a P hP).v) ((isobaricSupport B (pt a P hP).v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z'))) ≠ 0)
    (fun _ A B A' B' uA uB uA' uB' b b' z k => ?_)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih i A B A'' B'' uA uB uA'' uB'' b b₂ z k => ?_) t h
  · rw [uniq S uA uA' (da.weakBaseChange_refl _ _) b, uniq S uB uB' (da.weakBaseChange_refl _ _) b']
    exact ⟨z, k⟩
  · obtain ⟨A', uA', c, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨B', uB', c', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' B uB
    obtain ⟨A₃, u₃, d₃⟩ := exists_weakBaseChange_tower₂ S t h A' uA'
    obtain ⟨B₃, v₃, e₃⟩ := exists_weakBaseChange_tower₂ S t h B' uB'
    rw [uniq S uA'' u₃ b (trans S c d₃), uniq S uB'' v₃ b₂ (trans S c' e₃)] at k
    obtain ⟨z', k'⟩ := ih ((inf_le_inf_left _ (Gal_anti C.le)).trans i) A' B' A₃ B₃ uA' uB' u₃ v₃ d₃ e₃ z k
    exact inner_support_ne_zero_descend_cyclic S C st.2.2.1 u u' (ka.under_place_point C.le P hP)
      (unramified_lch_of_unramified_step C st.2.2.1 (da.nor_of_step st) P hP (i.trans (Gal_anti h))) uA uB uA' uB' c c' k'
end BaseChangeAndInduction.CharacterScalarProductTower
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ inner_map_of_injective pull_inj unramified_lch_of_unramified_step)
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
def cz {x : WeilDeligneTheory.Pt} (S : Multiset (Cl x)) (z : ℂ) : ℕ := BaseChangeAndInduction.ip S (S.map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu x z)))
def Inv {x : WeilDeligneTheory.Pt} (S : Multiset (Cl x)) : Prop :=
  (∀ z, cz S z ≤ 1) ∧ ∀ z z', cz S z ≠ 0 → cz S z' ≠ 0 → BaseChangeAndInduction.nu x z = BaseChangeAndInduction.nu x z'
variable {K K' a a' : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a']
  {d : ℕ} {s : G} {σ : a' ≃+* a'} {η : Hecke a}
variable (S : Hy)
include S
lemma inv_step [IsCMField a] [IsCMField a'] (C : CycExt a a' d s σ η) (hd : d.Prime) (u : AutomorphicTensorProduct.IsUnramifiedCMField a) (u' : AutomorphicTensorProduct.IsUnramifiedCMField a')
    {v : AutomorphicTensorProduct.Pl a} {w : AutomorphicTensorProduct.Pl a'} (hw : und C.le w = v) (hy : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.lch η v)) {A : Isob a} {A' : Isob a'}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (b : WBC C.le A A') (h : Inv (isobaricSupport A v)) : Inv (isobaricSupport A' w) := by
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le v
  · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sp
    have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C hd hw sp)).symm
    have e : ∀ z, cz (isobaricSupport A' w) z = cz (isobaricSupport A v) z := fun z => by
      rw [cz, cz, ((S.locS a a' _ s σ η C hd u u' A A' uA uA').2 b).1 v _ ε hε, Multiset.map_map]
      have e : (isobaricSupport A v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) ∘ BaseChangeAndInduction.pull ε.symm.toRingHom) =
          ((isobaricSupport A v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))).map (BaseChangeAndInduction.pull ε.symm.toRingHom) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun c _ => ?_
        simp only [Function.comp]
        rw [BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull tp]
      rw [e, BaseChangeAndInduction.CharacterScalarProductTower.inner_map_of_injective _ (pull_inj ε.symm)]
    refine ⟨fun z => e z ▸ h.1 z, fun z z' k k' => ?_⟩
    rw [e] at k k'
    have := h.2 z z' k k'
    rw [← BaseChangeAndInduction.characterCompNorm_nu hw, ← BaseChangeAndInduction.characterCompNorm_nu hw, this]
  · obtain ⟨w', hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 sp
    obtain rfl : w = w' := Finset.mem_singleton.1 (hw' ▸ BaseChangeAndInduction.mem_placesOver₆.2 hw)
    have ord := BaseChangeAndInduction.orderOf_localCharacter_of_not_split AutomorphicTensorProduct.places C hd sp
    have k : ∀ z, cz (isobaricSupport A' w) z = ∑ j ∈ Finset.range d, BaseChangeAndInduction.ip (isobaricSupport A v) ((isobaricSupport A v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch η v ^ j))) := fun z => by
      have k := (((S.locN a a' d s σ η C hd v w hw').1 A A' uA uA' b).2.2 A A' (BaseChangeAndInduction.nu _ z) uA uA' (BaseChangeAndInduction.nu_cont z) b).1
      rw [BaseChangeAndInduction.characterCompNorm_nu hw] at k
      exact k
    have un : ∀ z j, ∃ z', BaseChangeAndInduction.nu (ptV a v) z * BaseChangeAndInduction.lch η v ^ j = BaseChangeAndInduction.nu _ z' := fun z j => by
      have hu : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.nu (ptV a v) z * BaseChangeAndInduction.lch η v ^ j) := by
        refine BaseChangeAndInduction.QuadraticCharacterInduction.unr_mul ⟨z, rfl⟩ (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun x m => ?_)
        simp [BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 hy x m]
      exact hu
    have one : ∀ z, ∀ j ∈ Finset.range d, ∀ j' ∈ Finset.range d,
        BaseChangeAndInduction.ip (isobaricSupport A v) ((isobaricSupport A v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch η v ^ j))) ≠ 0 →
        BaseChangeAndInduction.ip (isobaricSupport A v) ((isobaricSupport A v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch η v ^ j'))) ≠ 0 → j = j' := fun z j hj j' hj' c c' => by
      obtain ⟨y, e⟩ := un z j
      obtain ⟨y', e'⟩ := un z j'
      rw [e] at c
      rw [e'] at c'
      have := h.2 y y' c c'
      rw [← e, ← e'] at this
      have p := mul_left_cancel this
      exact pow_injOn_Iio_orderOf (by simpa [ord] using hj) (by simpa [ord] using hj') p
    refine ⟨fun z => ?_, fun z z' c c' => ?_⟩
    · rw [k]
      by_cases all : ∀ j ∈ Finset.range d, BaseChangeAndInduction.ip (isobaricSupport A v) ((isobaricSupport A v).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch η v ^ j))) = 0
      · rw [Finset.sum_eq_zero all]; exact Nat.zero_le _
      · push Not at all
        obtain ⟨j, hj, c⟩ := all
        rw [Finset.sum_eq_single_of_mem j hj fun j' hj' ne => by
          by_contra c'
          exact ne (one z j' hj' j hj c' c)]
        obtain ⟨y, e⟩ := un z j
        rw [e]
        exact h.1 y
    · rw [k] at c c'
      obtain ⟨j, hj, c⟩ := Finset.exists_ne_zero_of_sum_ne_zero c
      obtain ⟨j', hj', c'⟩ := Finset.exists_ne_zero_of_sum_ne_zero c'
      obtain ⟨y, e⟩ := un z j
      obtain ⟨y', e'⟩ := un z' j'
      rw [e] at c
      rw [e'] at c'
      have := h.2 y y' c c'
      rw [← e, ← e'] at this
      have c2 := congrArg (BaseChangeAndInduction.cN C.le w) this
      have cη : BaseChangeAndInduction.cN C.le w (BaseChangeAndInduction.lch η v) = 1 :=
        (((AutomorphicTensorProduct.places a a' d s σ η C hd v).2.2.2.2.2.1 w hw).2.1 _ (AutomorphicRepresentationsGL.Hecke.loc_cont η v)).2 ⟨1, (pow_one (M := BaseChangeAndInduction.Chr (ptV a v)) _).symm⟩
      rw [BaseChangeAndInduction.compNorm_mul₂, BaseChangeAndInduction.compNorm_mul₂, BaseChangeAndInduction.characterCompNorm_pow, BaseChangeAndInduction.characterCompNorm_pow, cη, BaseChangeAndInduction.characterCompNorm_nu hw, BaseChangeAndInduction.characterCompNorm_nu hw] at c2
      exact MonoidHom.ext fun x => by
        have := DFunLike.congr_fun c2 x
        simpa using this
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step)
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K K' : Fld} [NumberField K] [NumberField K']
variable (S : Hy)
include S
theorem Inv_supI_of_tower (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) : Ine P ⊓ Gal K ≤ Gal K' →
    ∀ (A : Isob K) (A' : Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    Inv (isobaricSupport A (pt K P hP).v) → Inv (isobaricSupport A' (pt K' P hP).v) := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => Ine P ⊓ Gal a ≤ Gal K' →
    ∀ (A : Isob a) (A' : Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    Inv (isobaricSupport A (pt a P hP).v) → Inv (isobaricSupport A' (pt K' P hP).v))
    (fun _ A A' uA uA' b k => ?_)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih i A A'' uA uA'' b k => ?_) t h
  · rw [← uniq S uA uA' (da.weakBaseChange_refl _ _) b]; exact k
  · obtain ⟨A', uA', c, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, d₃⟩ := exists_weakBaseChange_tower₂ S t h A' uA'
    rw [uniq S uA'' u₃ b (trans S c d₃)]
    exact ih ((inf_le_inf_left _ (Gal_anti C.le)).trans i) A' A₃ uA' u₃ d₃
      (inv_step S C st.2.2.1 u u' (ka.under_place_point C.le P hP)
        (unramified_lch_of_unramified_step C st.2.2.1 (da.nor_of_step st) P hP (i.trans (Gal_anti h))) uA uA' c k)
omit S in
theorem cz_singleton_eq_ite {x : WeilDeligneTheory.Pt} (a : Cl x) (z : ℂ) : cz {a} z = if a = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu x z) a then 1 else 0 := by
  simp [cz, BaseChangeAndInduction.ip, Multiset.count_singleton]
omit S in
theorem unr_gen {x : WeilDeligneTheory.Pt} {n : ℕ} (hn : n.Prime) {z : ℂ} {χ : BaseChangeAndInduction.Chr x} (h1 : BaseChangeAndInduction.nu x z ^ n = 1) (h2 : BaseChangeAndInduction.nu x z ≠ 1)
    (u : BaseChangeAndInduction.QuadraticCharacterInduction.Unr χ) (h3 : χ ^ n = 1) : ∃ j : ℕ, χ = BaseChangeAndInduction.nu x z ^ j := by
  obtain ⟨y, rfl⟩ := u
  have c1 : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)) ^ n = 1 := by
    have := congrArg Units.val (DFunLike.congr_fun h1 (SymplecticTransfer.unif x.v))
    simpa [BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif] using this
  have c3 : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-y)) ^ n = 1 := by
    have := congrArg Units.val (DFunLike.congr_fun h3 (SymplecticTransfer.unif x.v))
    simpa [BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif] using this
  have c2 : ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z) ≠ 1 := fun c => h2 (BaseChangeAndInduction.QuadraticCharacterInduction.nu_eq_one.2 c)
  have := Fact.mk hn
  have pr : IsPrimitiveRoot (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)) n := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime c1 c2)
  obtain ⟨j, -, hj⟩ := pr.eq_pow_of_pow_eq_one c3
  refine ⟨j, MonoidHom.ext fun a => Units.ext ?_⟩
  show _ = ((BaseChangeAndInduction.nu x z a ^ j : ℂˣ) : ℂ)
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, Units.val_pow_eq_pow_val, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, ← hj, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ConjugateUnramifiedTwist
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem supI_eq_map_pull_of_split_tower (S : Hy) (hFl : PolarisedDeformation.K.Fl) (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) :
    loc K P ≤ Gal K' → ∃ e : (ptV K (pt K P hP).v).K ≃+* (ptV K' (pt K' P hP).v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      ∀ (A : Isob K) (A' : Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
        isobaricSupport A' (pt K' P hP).v = (isobaricSupport A (pt K P hP).v).map (BaseChangeAndInduction.pull e.symm.toRingHom) := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => loc a P ≤ Gal K' → ∃ e : (ptV a (pt a P hP).v).K ≃+* (ptV K' (pt K' P hP).v).K,
      AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧ ∀ (A : Isob a) (A' : Isob K'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
        isobaricSupport A' (pt K' P hP).v = (isobaricSupport A (pt a P hP).v).map (BaseChangeAndInduction.pull e.symm.toRingHom))
    (fun _ => ⟨RingEquiv.refl _, ⟨fun _ => rfl, rfl⟩, fun A A' u u' b => ?_⟩)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih i => ?_) t h
  · rw [← uniq S u u' (da.weakBaseChange_refl _ _) b]
    exact (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun c _ => (BaseChangeAndInduction.pull_id c).symm)
  · have hd := st.2.2.1
    have hw : und C.le (pt a' P hP).v = (pt a P hP).v := ke.under_place_point_of_le a a' P hP C.le
    have sp : AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v := by
      refine (((hFl.2.2.2.2.2.2.2 a P hP st.1).2 a' C.le).1).2 fun g hg x hx => ?_
      have y : g⁻¹ * x * g ∈ loc a P := ⟨by
        show (g⁻¹ * x * g) • P = P
        have d : x • (g • P) = g • P := hx.1
        rw [mul_smul, mul_smul, d, ← mul_smul, inv_mul_cancel, one_smul], (Gal a).mul_mem ((Gal a).mul_mem ((Gal a).inv_mem hg) hx.2) hg⟩
      have z := Gal_anti h (i y)
      simpa [mul_assoc] using da.nor_of_step st g hg _ z
    obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sp
    have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso ε := BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C hd hw sp)
    obtain ⟨e', tp', H⟩ := ih ((PolarisedDeformation.hu.loc_anti C.le P).trans i)
    refine ⟨ε.trans e', ⟨fun x => ?_, tp.q.trans tp'.q⟩, fun A A'' uA uA'' b => ?_⟩
    · show ‖e' (ε x)‖ = _
      rw [tp'.nrm, tp.nrm]
    · obtain ⟨A', uA', c, -⟩ := S.bc a a' d s σ η C hd u u' A uA
      obtain ⟨A₃, u₃, d₃⟩ := exists_weakBaseChange_tower₂ S t h A' uA'
      rw [uniq S uA'' u₃ b (trans S c d₃), H A' A₃ uA' u₃ d₃,
        ((S.locS a a' d s σ η C hd u u' A A' uA uA').2 c).1 _ _ ε hε, Multiset.map_map]
      exact Multiset.map_congr rfl fun c _ => BaseChangeAndInduction.pull_pull _ _ c
end BaseChangeAndInduction.ConjugateUnramifiedTwist
end
end
