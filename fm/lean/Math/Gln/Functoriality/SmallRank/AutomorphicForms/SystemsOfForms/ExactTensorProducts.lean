import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfAdditiveCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.TensorAtSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnitaryNormalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.BaseChangeCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace ExactTensorProducts
open LocalLanglandsCorrespondence LocalLanglandsCorrespondence.t3s
variable {k K : Fld} [NumberField k] [NumberField K]
theorem rs : RecS := recS galA
theorem rf : ReciprocityFamilyProperties := recF galA M.gb rs
theorem rt : ReciprocityTransport := recT trP (recI galA M.is M.ce M.as' rs) rf rs
theorem weilSystem_eq_localChar_of_isMaximal (A : Isob k) {P : Ideal Zb} (hP : P.IsMaximal) : wS A P = wI (PolarisedDeformation.pt k P hP) A := dif_pos hP
theorem weilSystem_eq_zero_of_not_isMaximal (A : Isob k) {P : Ideal Zb} (hP : ¬ P.IsMaximal) : wS A P = 0 := dif_neg hP
section main
variable (I : AutomorphicTensorProduct.In) (h : SupercuspidalCorrespondenceExists) (hS : FamilySpansTotallyComplex) (hR : SpanningFamilyReciprocity)
include I h hS hR
theorem gen (b : IsTowerOverCMField k) {P : Ideal Zb} (hP : P.IsMaximal) {X : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real X (RR F)) :
    wI (PolarisedDeformation.pt k P hP) X = RR F P := by
  have m : ((sP X P hP, RR F P) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := ⟨X, F, R, rfl⟩
  have r := hR (PolarisedDeformation.pt k P hP) (psi _) (Fam k P hP) (M.pg I k P hP) (hS k P hP b) _ (Sp.base _ m)
  exact (isobaricChar_eq_sum_bind_support h (PolarisedDeformation.pt k P hP) X).trans r.2.symm
theorem localChar_eq_mul_of_weakTensor (t : TPu) (b : IsTowerOverCMField k) {P : Ideal Zb} (hP : P.IsMaximal) {Z Ag C : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real Ag (RR F))
    (W : IsWeakTensorProduct₂ Ag Z C) : wI (PolarisedDeformation.pt k P hP) C = RR F P * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (hS k P hP b) (ic C)
    ((gen I h hS hR b hP R) ▸ iso.isWeilChar_mul_of_properties galA (ic Ag) (ic Z)) fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨D, uD, WD⟩ := t k (Or.inr b) Ag A' R.1 R'.1 (sat_norm I R)
  obtain ⟨F'', eF⟩ := pg.ex_mul M.mm F F'
  have RD := real_of_wTen R R' uD WD eF
  have gD' := gen I h hS hR b hP RD
  have gA := gen I h hS hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI C v) (satI A' v) = tens (satI Z v) (satI D v) := by
    filter_upwards [W, WD] with v a c
    rw [a, c, ← tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gD', eF P hP, gA] at key
  convert key using 2 <;> ring
theorem localChar_weakTensor_eq_mul (t : TPu) (b : IsTowerOverCMField k) {P : Ideal Zb} (hP : P.IsMaximal) {X Z Bf : Isob k} (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span galA (M.pg I k P hP) (hS k P hP b) (ic Bf) (iso.isWeilChar_mul_of_properties galA (ic X) (ic Z))
    fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨C, -, WC⟩ := t k (Or.inr b) A' Z R'.1 uZ (sat_norm I R')
  have gC := localChar_eq_mul_of_weakTensor I h hS hR t b hP R' WC
  have gA := gen I h hS hR b hP R'
  have e : ∀ᶠ v in cofinite, tens (satI Bf v) (satI A' v) = tens (satI X v) (satI C v) := by
    filter_upwards [W, WC] with v a c
    rw [a, c, tens_assoc]
    congr 1
    simp only [tens, ← Multiset.bind_singleton]
    rw [Multiset.bind_bind]
    simp only [mul_comm]
  have key := gam_m1 galA M.gb h rf (finitePlaceGammaComparison_of_inputs I) e P hP μ kμ
  rw [gC, gA] at key
  convert key using 2 <;> ring
open CharacterInduction
theorem testElement (b : IsTowerOverCMField k) (v : AutomorphicTensorProduct.Pl k) :
    SeparatesCharacters (ptV k v) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} := by
  have t : SeparatesCharacters (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max) {τ | ∃ (T : Isob k) (F : Multiset (UnitaryHeckeCharacterOver k)), Real T (RR F) ∧ τ = wV T v} :=
    fun n n' θ θ' i i' e => by
    refine virtualInductionSum_of_inputs.eq_of_pair galA (M.pg I k _ _) (hS k _ _ b) i i' ?_
    rintro _ ⟨T, F, R, rfl⟩
    exact e _ ⟨T, F, R, (gen I h hS hR b _ R).symm.trans (wI_pt_eq_wV T v)⟩
  exact ParameterRestrictionInduction₂.pt_eq (ptV k v) ▸ t
theorem local_automorphicInduction_of_weak (b : IsTowerOverCMField k) (b' : IsTowerOverCMField K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A') (v : AutomorphicTensorProduct.Pl k)
    {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction l A' A) : AIv l A' A v := by
  refine localInduction_of_baseChange_restriction ⟨h, I, galA, M.gb⟩ (testElement I h hS hR b v) ?_ uA' uA W
  rintro _ ⟨T, F, R, rfl⟩
  obtain ⟨T', u', b₁⟩ := bc T R.1
  obtain ⟨F', e⟩ := tg.res_F M.mr l F
  refine ⟨T, T', R.1, u', b₁, rfl, fun w m => (baseChangeAtPlace_iff h rt m (ptV K w).max (pt_v w) T T').1 ?_⟩
  rw [BaseChangeAtPlace, gen I h hS hR b' _ (realises_restrict_of_weakBaseChange l b₁ u' R e), gen I h hS hR b _ R, e]
theorem xbc (b : IsTowerOverCMField k) (b' : IsTowerOverCMField K) (l : k ≤ K) (bc : ∀ A : Isob k, AutomorphicTensorProduct.Unit A → ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC l A A')
    (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction l B C) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC l A A') : IsExactBaseChange₂ K A A' := by
  refine ⟨uA', funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  · have m : (PolarisedDeformation.pt K P hP).v ∈ ov l (PolarisedDeformation.pt k P hP).v := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k K P hP l)
    have q := (baseChangeAtPlace_iff h rt m hP rfl A A').2 (localBaseChange_of_induction ⟨h, I, galA, M.gb⟩ m (testElement I h hS hR b' _)
      (by rintro _ ⟨T, F, R, rfl⟩; exact ⟨T, R.1, rfl⟩) (fun B uB => by
        obtain ⟨C, uC, wC⟩ := ai B uB
        exact ⟨C, uC, wC, local_automorphicInduction_of_weak I h hS hR b b' l bc _ uB uC wC⟩) uA uA' W)
    rw [CharacterSystemRestriction, weilSystem_eq_localChar_of_isMaximal A hP, weilSystem_eq_localChar_of_isMaximal A' hP]
    exact q
  · rw [CharacterSystemRestriction, weilSystem_eq_zero_of_not_isMaximal A hP, weilSystem_eq_zero_of_not_isMaximal A' hP, tg.restrictChar_zero]
end main
end ExactTensorProducts
theorem weak_tensor_products_exact (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : FamilySpansTotallyComplex) (hR : SpanningFamilyReciprocity) (t : TPu) : WeakTensorProductsExact := by
  intro F _ b X Y uX uY tX
  obtain ⟨B, uB, W⟩ := t F (Or.inr b) X Y uX uY tX
  refine ⟨B, uB, funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal B hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal X hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact ExactTensorProducts.localChar_weakTensor_eq_mul I Z hS hR t b hP uY W
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal B hP, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
end SolubleTowers.N
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.LocallyTrivialCharacters
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open ClassFieldsTheory.D (th th_mem th_conj)
open SolubleTowers.SystemCompactness (exists_inertia_reciprocity_pow_ne_one exists_conj_reciprocity_pow_ne)
def IsTrivialOnWeilGroups (K : Fld) [NumberField K] (R : Finset (AutomorphicTensorProduct.Pl K)) (ψ : Gal K →* ℂˣ) : Prop :=
  ∀ P hP, (PolarisedDeformation.pt K P hP).v ∈ R → ∀ g : Gal K, (g : G) ∈ WW K P → ψ g = 1
theorem glob (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) (K : Fld) [NumberField K] (R : Finset (AutomorphicTensorProduct.Pl K)) (P hP P' hP') (a : (PolarisedDeformation.pt K P hP).Kˣ) (ha : a ≠ 1)
    (hR : (PolarisedDeformation.pt K P hP).v ∉ R) :
    ∃ (ψ : Gal K →* ℂˣ) (ξ : (PolarisedDeformation.pt K P hP).Kˣ →* ℂˣ), HasFiniteLevel₅ ψ ∧ ξ a ≠ 1 ∧
      (∀ w : (PolarisedDeformation.pt K P hP).W, th ψ w = ξ (weilReciprocityMap _ w)) ∧
      ((PolarisedDeformation.pt K P' hP').v ≠ (PolarisedDeformation.pt K P hP).v → ∀ g ∈ WW K P', th ψ g = 1) ∧ IsTrivialOnWeilGroups K R ψ := by
  obtain ⟨ξ, c, ⟨n, n0, hn⟩, h1⟩ := AutomorphicTensorProduct.InducedTypeExistence.ex_sep (x := ptV K (PolarisedDeformation.pt K P hP).v) ha
  have fo : IsOfFinOrder ξ := isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun a => by simpa using hn a⟩
  obtain ⟨η, e0, -, e⟩ := hX K (insert (PolarisedDeformation.pt K P hP).v (insert (PolarisedDeformation.pt K P' hP').v R))
    (Function.update (fun _ => 1) (PolarisedDeformation.pt K P hP).v ξ) fun w _ => by
      by_cases h : w = (PolarisedDeformation.pt K P hP).v
      · subst h; rw [Function.update_self]; exact ⟨c, fo⟩
      · rw [Function.update_of_ne h]; exact ⟨continuous_const, IsOfFinOrder.one⟩
  obtain ⟨ψ, f, ar⟩ := (hA K).2.1 η e0.1
  have k := ((hA K).2.2 ψ η f ar).2
  refine ⟨ψ, ξ, f, h1, fun w => ?_, fun h g hg => ?_, fun Q hQ m g hg => ?_⟩
  · have := e (PolarisedDeformation.pt K P hP).v (by simp)
    rw [Function.update_self] at this
    rw [th_mem ψ (ClassFieldsTheory.D.weilGroup_le_galoisGroup₂ _ w.2), k P hP _ w rfl, ← this]; rfl
  · have := e (PolarisedDeformation.pt K P' hP').v (by simp)
    rw [Function.update_of_ne h] at this
    rw [th_mem ψ (ClassFieldsTheory.D.weilGroup_le_galoisGroup₂ (PolarisedDeformation.pt K P' hP') hg), k P' hP' _ ⟨g, hg⟩ rfl]
    exact congrArg Units.val (DFunLike.congr_fun this _)
  · have ne : (PolarisedDeformation.pt K Q hQ).v ≠ (PolarisedDeformation.pt K P hP).v := fun c => hR (c ▸ m)
    have := e (PolarisedDeformation.pt K Q hQ).v (by simp [m])
    rw [Function.update_of_ne ne] at this
    exact (k Q hQ g ⟨g, hg⟩ rfl).trans (DFunLike.congr_fun this _)
theorem core (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) {F K N : Fld} [NumberField K] (h : F ≤ K) (L : SolubleTowers.N.Lvl F K N) (R : Finset (AutomorphicTensorProduct.Pl K))
    {P : Ideal Zb} (hP : P.IsMaximal) (hR : (PolarisedDeformation.pt K P hP).v ∉ R)
    {s : G} (sF : s ∈ Gal F) (sK : s ∉ Gal K) {n : ℕ} (n0 : 0 < n) :
    ∃ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ ∧ IsTrivialOnWeilGroups K R ψ ∧ ∃ u ∈ Ine P ⊓ Gal N, th ψ u ^ n ≠ th ψ (s * u * s⁻¹) ^ n := by
  let x := PolarisedDeformation.pt K P hP
  let y := ptP N L.1 P hP
  have l : x.IsLocalExtension y := ⟨L.2.2, rfl⟩
  have hP' := WeilDeligneTheory.A.max_smul hP s
  by_cases hv : (PolarisedDeformation.pt K _ hP').v = x.v
  · obtain ⟨m1, m2⟩ := weil.mv (PolarisedDeformation.pt K _ hP') x le_rfl (hv ▸ x.ov)
    generalize mv (PolarisedDeformation.pt K _ hP') x = a at m1 m2
    change a ∈ Gal K at m1
    have aF : a * s ∈ Gal F := mul_mem (Gal_anti h m1) sF
    obtain ⟨σ, hσ⟩ := LocalLanglandsCorrespondence.fx.ex_sig (K := N) (L.2.1.2 _ aF) (fun t ht => by simpa using L.2.1.2 _ (inv_mem aF) t ht)
    obtain ⟨w, w', h1, h2, h3⟩ := exists_conj_reciprocity_pow_ne l n0 (s := a * s) (fun e => sK ((mul_mem_cancel_left m1).1 e))
      (m2.trans (mul_smul a s P).symm) hσ
    obtain ⟨ψ, ξ, f, e1, e2, -, ur⟩ := glob hX hA K R P hP P hP _ (div_ne_one.2 h3) hR
    refine ⟨ψ, f, ur, w, h1, fun e => e1 ?_⟩
    rw [show s * w * s⁻¹ = a⁻¹ * w' * a by rw [h2]; group, th_conj ψ m1, e2, e2] at e
    rw [map_div, map_pow, map_pow, div_eq_one]
    exact Units.ext (by simpa using e)
  · obtain ⟨w, h1, h2⟩ := exists_inertia_reciprocity_pow_ne_one l n0
    obtain ⟨ψ, ξ, f, e1, e2, e3, ur⟩ := glob hX hA K R P hP _ hP' _ h2 hR
    refine ⟨ψ, f, ur, w, h1, fun e => e1 ?_⟩
    rw [e2, e3 hv _ ((weil.le (PolarisedDeformation.pt K _ hP')).1 ⟨mem_Ine_smul.2 (show s⁻¹ * (s * w * s⁻¹) * s ∈ Ine P by
      rw [show s⁻¹ * (s * w * s⁻¹) * s = w by group]; exact h1.1),
      Gal_anti L.2.2 (L.2.1.2 _ sF _ h1.2)⟩), one_pow] at e
    rw [map_pow]
    exact Units.ext (by simpa using e)
def LocallyTrivialFiniteLevelChars (K : Fld) [NumberField K] (R : Finset (AutomorphicTensorProduct.Pl K)) : Subgroup (Gal K →* ℂˣ) where
  carrier := {ψ | HasFiniteLevel₅ ψ ∧ IsTrivialOnWeilGroups K R ψ}
  one_mem' := ⟨⟨⊥, inferInstance, fun _ _ => rfl⟩, fun _ _ _ _ _ => rfl⟩
  mul_mem' h h' := ⟨ClassFieldsTheory.D.HasFiniteLevel₄.mul h.1 h'.1, fun P hP m g hg => by
    rw [MonoidHom.mul_apply, h.2 P hP m g hg, h'.2 P hP m g hg, one_mul]⟩
  inv_mem' h := ⟨ClassFieldsTheory.D.HasFiniteLevel₄.inv h.1, fun P hP m g hg => by
    rw [MonoidHom.inv_apply, h.2 P hP m g hg, inv_one]⟩
def NonSeparatingLocallyTrivialChars (K : Fld) [NumberField K] (R : Finset (AutomorphicTensorProduct.Pl K)) (U : Subgroup G) (t t' : G) : Subgroup (LocallyTrivialFiniteLevelChars K R) where
  carrier := {ψ | ∀ u ∈ U, ∀ a b : Gal K, (a : G) = t⁻¹ * u * t → (b : G) = t'⁻¹ * u * t' → ψ.1 a = ψ.1 b}
  one_mem' _ _ _ _ _ _ := rfl
  mul_mem' {a b} h h' u hu c d e e' := by
    simp only [Subgroup.coe_mul, MonoidHom.mul_apply, h u hu c d e e', h' u hu c d e e']
  inv_mem' {a} h u hu c d e e' := by
    simp only [Subgroup.coe_inv, MonoidHom.inv_apply, h u hu c d e e']
open SolubleTowers.N in
theorem exists_deep_char_trivial_on_weilGroups (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) {F K N : Fld} [NumberField K] (h : F ≤ K) (T : Finset (Ideal Zb)) (R : Finset (AutomorphicTensorProduct.Pl K))
    (L : Lvl F K N) (hT : ∀ P ∈ T, P.IsMaximal)
    (hv : ∀ P ∈ T, ∀ t ∈ Gal F, ∀ hQ : (t • P).IsMaximal, (PolarisedDeformation.pt K (t • P) hQ).v ∉ R) :
    ∃ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ ∧ IsTrivialOnWeilGroups K R ψ ∧ ∀ P ∈ T, Deep F N ψ P := by
  have cj : ∀ t ∈ Gal F, ∀ u ∈ Gal N, t⁻¹ * u * t ∈ Gal K := fun t ht u hu =>
    Gal_anti L.2.2 (by simpa using L.2.1.2 _ (inv_mem ht) u hu)
  let Q := Gal F ⧸ (Gal K).subgroupOf (Gal F)
  have : ((Gal K).subgroupOf (Gal F)).FiniteIndex := ⟨fun e => (relfinrank_eq h).2 ((relfinrank_eq h).1.trans e)⟩
  let _ : Fintype Q := Fintype.ofFinite _
  let S : Finset (Ideal Zb × Q × Q) := T ×ˢ (Finset.univ.filter fun q => q.1 ≠ q.2)
  let B : Ideal Zb × Q × Q → Subgroup (LocallyTrivialFiniteLevelChars K R) := fun i => NonSeparatingLocallyTrivialChars K R (Ine i.1 ⊓ Gal N) i.2.1.out i.2.2.out
  by_contra H
  have H' : ∀ ψ : LocallyTrivialFiniteLevelChars K R, ∃ P ∈ T, ¬ Deep F N ψ.1 P := fun ψ => by
    by_contra c
    push Not at c
    exact H ⟨ψ.1, ψ.2.1, ψ.2.2, c⟩
  have hc : ⋃ i ∈ S, (1 : LocallyTrivialFiniteLevelChars K R) • (B i : Set (LocallyTrivialFiniteLevelChars K R)) = Set.univ := by
    refine Set.eq_univ_of_forall fun ψ => ?_
    obtain ⟨P, hP, d⟩ := H' ψ
    unfold Deep at d
    push Not at d
    obtain ⟨t, ht, t', ht', n, d⟩ := d
    simp only [Set.mem_iUnion, one_smul]
    refine ⟨(P, ((⟨t, ht⟩ : Gal F) : Q), ((⟨t', ht'⟩ : Gal F) : Q)), Finset.mem_product.2 ⟨hP, Finset.mem_filter.2
      ⟨Finset.mem_univ _, fun e => n (QuotientGroup.eq (s := (Gal K).subgroupOf (Gal F)) (a := ⟨t, ht⟩) (b := ⟨t', ht'⟩) |>.1 e)⟩⟩, fun u hu a b ea eb => Units.ext ?_⟩
    obtain ⟨c, ec⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) ⟨t, ht⟩
    obtain ⟨c', ec'⟩ := QuotientGroup.mk_out_eq_mul ((Gal K).subgroupOf (Gal F)) ⟨t', ht'⟩
    simp only at ea eb
    rw [ec] at ea
    rw [ec'] at eb
    rw [← th_mem ψ.1 a.2, ← th_mem ψ.1 b.2, ea, eb]
    have k := d u hu
    have k1 := th_conj ψ.1 (u := c.1.1) c.2 (t⁻¹ * u * t)
    have k2 := th_conj ψ.1 (u := c'.1.1) c'.2 (t'⁻¹ * u * t')
    refine Eq.trans ?_ (k1.trans (k.trans (k2.symm.trans ?_))) <;> simp [mul_assoc]
  obtain ⟨⟨P, q, q'⟩, hi, hf⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := B) (g := fun _ => 1) hc
  obtain ⟨hP, hq⟩ := Finset.mem_product.1 hi
  have hq := (Finset.mem_filter.1 hq).2
  have hM := WeilDeligneTheory.A.max_smul (hT P hP) (q.out : G)⁻¹
  obtain ⟨ψ, f, ur, u, hu, e⟩ := core hX hA h L R hM (hv P hP _ (inv_mem q.out.2) hM)
    (s := (q'.out : G)⁻¹ * q.out) (mul_mem (inv_mem q'.out.2) q.out.2)
    (fun e => hq (q.out_eq'.symm.trans (((QuotientGroup.eq (s := (Gal K).subgroupOf (Gal F)) (a := q'.out) (b := q.out)).2
      e).symm.trans q'.out_eq'))) (Nat.pos_of_ne_zero hf.index_ne_zero)
  have hN := L.2.1.2 _ q.out.2 _ hu.2
  have m1 := cj _ q.out.2 _ hN
  have m2 := cj _ q'.out.2 _ hN
  have := Subgroup.pow_index_mem (B (P, q, q')) ⟨ψ, f, ur⟩ _ ⟨by simpa using mem_Ine_smul.1 hu.1, hN⟩ ⟨_, m1⟩ ⟨_, m2⟩ rfl rfl
  have := congrArg Units.val this
  simp only [Subgroup.coe_pow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← th_mem ψ m1, ← th_mem ψ m2] at this
  refine e ?_
  simpa [mul_assoc] using this
end SolubleTowers.LocallyTrivialCharacters
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem t3n (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hS : FamilySpansTotallyComplex) (hR : SpanningFamilyReciprocity) (t : TPu) : T3n := by
  intro F _ X Y B b uX uY W
  refine funext fun P => ?_
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal B hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal X hP, ExactTensorProducts.weilSystem_eq_localChar_of_isMaximal Y hP]
    exact ExactTensorProducts.localChar_weakTensor_eq_mul I Z hS hR t b hP uY W
  · rw [Pi.mul_apply, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal B hP, ExactTensorProducts.weilSystem_eq_zero_of_not_isMaximal X hP, zero_mul]
theorem deep_characters_unramified_at_places (hX : FiniteOrderCharactersWithComponents) (hA : ArtinReciprocityForCharacters) : DeepCharactersUnramifiedAtPlaces := fun F K _ _ h N T R L hT => by
  obtain ⟨ψ, f, ur, d⟩ := LocallyTrivialCharacters.exists_deep_char_trivial_on_weilGroups hX hA h T (R.biUnion (ov h)) L (fun P m => (hT P m).1) fun P m t ht hQ c => by
    obtain ⟨hP, n⟩ := hT P m
    obtain ⟨v, vR, e⟩ := Finset.mem_biUnion.1 c
    have e1 : und h (PolarisedDeformation.pt K (t • P) hQ).v = v := AutomorphicTensorProduct.mem_placesOver₅.1 e
    rw [PolarisedDeformation.ke.under_place_point_of_le F K _ hQ h, CMBaseChange.place_smul_eq_of_mem_gal hP ht hQ] at e1
    exact n (e1 ▸ vR)
  exact ⟨ψ, f, d, fun P hP m g hg => ur P hP (Finset.mem_biUnion.2 ⟨_, m, AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le F K P hP h)⟩) g
    ((weil.le (PolarisedDeformation.pt K P hP)).1 ⟨hg, g.2⟩)⟩
end SolubleTowers.N
end
end
