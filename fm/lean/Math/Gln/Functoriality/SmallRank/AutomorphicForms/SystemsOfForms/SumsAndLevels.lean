import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.AlmostEverywhereTempered
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
structure Hy : Prop where
  I : AutomorphicTensorProduct.In
  ws : WsA
  xw : ExactLiftsAreWeakLifts
  sy : SyA
  iu : InvariantsOfInductionProduct
  xc : WeakCyclicLiftsExact₂
  xt : WeakTensorProductsExact
  ac : SolubleTowers.CyclicInductionAndBaseChange
  adj : CyclicBaseChange.Adj
  tw : TwF
  ar : SolubleTowers.ArtinReciprocityForCharacters
variable {K F F₁ K₁ N : Fld} [NumberField K] [NumberField F] [NumberField F₁] [NumberField K₁] {P : Ideal Zb}
theorem res_add (Θ Θ' : PrimeIndexedFunctionSystem) : CharacterSystemRestriction K (Θ + Θ') = CharacterSystemRestriction K Θ + CharacterSystemRestriction K Θ' := by
  funext P g
  by_cases h : g ∈ WW K P
  · simp [CharacterSystemRestriction, res_mem _ h]
  · simp [CharacterSystemRestriction, res_not _ h]
theorem res_mul (Θ Θ' : PrimeIndexedFunctionSystem) : CharacterSystemRestriction K (Θ * Θ') = CharacterSystemRestriction K Θ * CharacterSystemRestriction K Θ' := by
  funext P g
  by_cases h : g ∈ WW K P
  · simp [CharacterSystemRestriction, res_mem _ h]
  · simp [CharacterSystemRestriction, res_not _ h]
theorem res_zero : CharacterSystemRestriction K (0 : PrimeIndexedFunctionSystem) = 0 := by
  funext P g
  by_cases h : g ∈ WW K P
  · simp [CharacterSystemRestriction, res_mem _ h]
  · simp [CharacterSystemRestriction, res_not _ h]
theorem unit_add {A B : Isob K} : AutomorphicTensorProduct.Unit (A + B) ↔ AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.Unit B :=
  ⟨fun h => ⟨fun π m => h π (Multiset.mem_add.2 (Or.inl m)), fun π m => h π (Multiset.mem_add.2 (Or.inr m))⟩,
   fun h π m => (Multiset.mem_add.1 m).elim (h.1 π) (h.2 π)⟩
theorem unit_one {a : CF K} : AutomorphicTensorProduct.Unit ({a} : Isob K) ↔ a.f.Unitary :=
  ⟨fun h => h a (Multiset.mem_singleton_self a), fun h π m => by rw [Multiset.mem_singleton.1 m]; exact h⟩
variable {Θ Θ' : PrimeIndexedFunctionSystem}
theorem lev_mono (hF : F ≤ F₁) (l : LevAt F N Θ P) : LevAt F₁ N Θ P := fun t ht => l t (Gal_anti hF ht)
theorem lev_mul (l : LevAt F N Θ P) (l' : LevAt F N Θ' P) : LevAt F N (Θ * Θ') P := fun t ht u hu g => by
  simp only [Pi.mul_apply]
  rw [l t ht u hu g, l' t ht u hu g]
theorem conj_U {r t u : G} (hr : r ∈ Gal F) (gN : GalOver F N) (hu : u ∈ Ine (t • P) ⊓ Gal N) :
    r * u * r⁻¹ ∈ Ine ((r * t) • P) ⊓ Gal N := by
  refine ⟨?_, gN.2 r hr u hu.2⟩
  have := mem_Ine_smul.1 hu.1
  refine mem_Ine_smul.2 ?_
  convert this using 1
  group
theorem lev_ind (hF : F ≤ F₁) (gN : GalOver F N) (l : LevAt F N Θ P) : LevAt F N (IndS F₁ K₁ Θ) P := fun t ht u hu g => by
  simp only [IndS]
  refine finsum_congr fun x => ?_
  have hr : ((x.out : Gal F₁) : G)⁻¹ ∈ Gal F := inv_mem (Gal_anti hF x.out.2)
  have c := conj_U hr gN hu
  have := l _ (mul_mem hr ht) _ c (((x.out : Gal F₁) : G)⁻¹ * g * ((x.out : Gal F₁) : G))
  rw [← smul_smul] at this
  rw [← this]
  congr 1
  group
variable (H : Hy)
include H
theorem isCharacterSystem_isobaric (A : Isob K) : IsCharacterSystem K (rank A) (wS A) := (H.ws K A 0).1
theorem ic (A : Isob K) (hP : P.IsMaximal) : IsCh K P (rank A) (wS A P) := (isCharacterSystem_isobaric H A).1 P hP
theorem wS_map_add (A B : Isob K) : wS (A + B) = wS A + wS B := (H.ws K A B).2.1
theorem wS_map_zero : wS (0 : Isob K) = 0 := by
  have := wS_map_add H (0 : Isob K) 0
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem weilSystem_inj_of_unitary {A B : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (h : wS A = wS B) : A = B := by
  refine H.I.smo K A B uA uB ?_
  filter_upwards [sph_ev H.I A, sph_ev H.I B] with v a b
  rw [TensorLocalData.isobaric_satake_eq_map_support H.I A v a, TensorLocalData.isobaric_satake_eq_map_support H.I B v b]
  have e : (PolarisedDeformation.pt K _ (ptV K v).max).v = v := IsDedekindDomain.HeightOneSpectrum.ext (ptV K v).ov
  have := ((H.ws K A B).2.2.2.2.2.1 _ (ptV K v).max).1 (congrFun h _)
  rw [e] at this; rw [this]
theorem wS_cons_eq_singleton_add (a : CF K) (A : Isob K) : wS (a ::ₘ A) = wS {a} + wS A := by
  rw [← Multiset.singleton_add, wS_map_add H]
theorem bind_unitary_and_weilSystem_eq_res {f : CF F → Isob F₁} (hf : ∀ z : CF F, z.f.Unitary → AutomorphicTensorProduct.Unit (f z) ∧ wS (f z) = CharacterSystemRestriction F₁ (wS {z})) (A : Isob F)
    (u : AutomorphicTensorProduct.Unit A) : AutomorphicTensorProduct.Unit (A.bind f) ∧ wS (A.bind f) = CharacterSystemRestriction F₁ (wS A) := by
  induction A using Multiset.induction_on with
  | empty => simp only [Multiset.zero_bind]; exact ⟨fun π m => by simp at m, by rw [wS_map_zero H, wS_map_zero H, res_zero]⟩
  | cons a s ih =>
    have u' : AutomorphicTensorProduct.Unit ({a} + s) := by rwa [Multiset.singleton_add]
    obtain ⟨ua, us⟩ := unit_add.1 u'
    obtain ⟨v, w⟩ := ih us
    obtain ⟨x, y⟩ := hf a (unit_one.1 ua)
    rw [Multiset.cons_bind]
    exact ⟨unit_add.2 ⟨x, v⟩, by rw [wS_map_add H, wS_cons_eq_singleton_add H, res_add, y, w]⟩
section cyc
variable {p : ℕ} {s : G} {σ : F₁ ≃+* F₁} {η : Hecke F} (C : CycExt F F₁ p s σ η) (pp : p.Prime) (tc : IsTowerOverCMField F)
include pp tc
theorem ac' : AllAutomorphicInduction C.le ∧ AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C :=
  H.ac F F₁ p s σ η C pp (((H.tw.2.2.2.2.2.1 F).2.1) (Or.inr tc))
theorem weilSystem_eq_res_of_weakBaseChange {A : Isob F} {A' : Isob F₁} (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') (w : WBC C.le A A') : wS A' = CharacterSystemRestriction F₁ (wS A) :=
  ((H.xc F F₁ p s σ η C pp tc A A' u u').1 w).2
theorem exists_exact_baseChange_family : ∃ f : CF F → Isob F₁, ∀ z : CF F, z.f.Unitary → AutomorphicTensorProduct.Unit (f z) ∧ WBC C.le {z} (f z) ∧ wS (f z) = CharacterSystemRestriction F₁ (wS {z}) := by
  have : ∀ z : CF F, ∃ A' : Isob F₁, z.f.Unitary → AutomorphicTensorProduct.Unit A' ∧ WBC C.le {z} A' ∧ wS A' = CharacterSystemRestriction F₁ (wS {z}) := fun z => by
    by_cases hz : z.f.Unitary
    · obtain ⟨A', u, w, -⟩ := (ac' H C pp tc).2.1 z hz
      exact ⟨A', fun _ => ⟨u, w, weilSystem_eq_res_of_weakBaseChange H C pp tc (unit_one.2 hz) u w⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using this
  exact ⟨f, hf⟩
end cyc
section lift
variable (h₁ : F₁ ≤ K₁) (ai : AIx F₁ K₁) (bc : BCx F₁ K₁)
include h₁
theorem isWeakInduction_unique₃ {X : Isob K₁} {Y Y' : Isob F₁} (w : IsWeakAutomorphicInduction h₁ X Y) (w' : IsWeakAutomorphicInduction h₁ X Y') : Y = Y' := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I _ Y Y' ?_
  filter_upwards [w, w', TotallyRealFunctoriality.sat_nz H.I Y, TotallyRealFunctoriality.sat_nz H.I Y'] with v a b c d
  exact BaseChangeAndInduction.eq_of_eulerPoly_eq c d (a.trans b.symm)
include ai
theorem weilSystem_eq_ind_of_isWeakInduction {X : Isob K₁} {Y : Isob F₁} (uX : AutomorphicTensorProduct.Unit X) (w : IsWeakAutomorphicInduction h₁ X Y) : wS Y = IndS F₁ K₁ (wS X) := by
  obtain ⟨A, uA, e⟩ := ai X uX
  rw [isWeakInduction_unique₃ H h₁ w ((H.xw F₁ K₁ h₁ A X).1 uX ⟨uA, e⟩)]
  exact e
omit ai
theorem ind_add (A B : Isob K₁) : IndS F₁ K₁ (wS A + wS B) = IndS F₁ K₁ (wS A) + IndS F₁ K₁ (wS B) :=
  (((H.sy F₁ K₁ h₁ _ _ _ _).1 (isCharacterSystem_isobaric H A)).2.2.1 (isCharacterSystem_isobaric H B)).2.2
theorem isCharacter_ind_weilSystem (A : Isob K₁) (hP : P.IsMaximal) :
    IsCh F₁ P (rank A * F₁.relfinrank K₁) (IndS F₁ K₁ (wS A) P) :=
  ((H.sy F₁ K₁ h₁ _ 0 (wS A) 0).1 (isCharacterSystem_isobaric H A)).1.1 P hP
theorem rel_pos : F₁.relfinrank K₁ ≠ 0 := fun h => by
  have d := IntermediateField.relfinrank_dvd_of_le_left (C := K₁) (bot_le : (⊥ : Fld) ≤ F₁)
  rw [h, zero_dvd_iff, IntermediateField.relfinrank_bot_left] at d
  exact Module.finrank_pos.ne' d
theorem ne_zero_of_wS_eq_IndS {a : CF K₁} {A : Isob F₁} (e : wS A = IndS F₁ K₁ (wS {a})) : A ≠ 0 := by
  rintro rfl
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  have i := isChar_apply_one (isCharacter_ind_weilSystem H h₁ {a} hP)
  rw [← e, wS_map_zero H] at i
  have r : rank ({a} : Isob K₁) = a.rk := by simp [rank]
  rw [r] at i
  have i' : ((a.rk * F₁.relfinrank K₁ : ℕ) : ℂ) = 0 := i.symm
  have : a.rk * F₁.relfinrank K₁ = 0 := by exact_mod_cast i'
  exact (mul_ne_zero a.2.ne' (rel_pos H h₁)) this
theorem isobaricInner_self_pos {X : Isob F₁} (h : X ≠ 0) : 0 < BaseChangeAndInduction.ipI X X := by
  obtain ⟨c, m⟩ := Multiset.exists_mem_of_ne_zero h
  have l : X.count c ≤ BaseChangeAndInduction.ipI X X := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun a => X.count a) m)
  exact (Multiset.count_pos.2 m).trans_le l
include ai bc
theorem le_baseChange_of_exactInduction : ∀ X : Isob K₁, AutomorphicTensorProduct.Unit X → ∀ A A', IsExactInduction F₁ X A → IsExactBaseChange₂ K₁ A A' → X ≤ A' := by
  intro X
  induction X using Multiset.induction_on with
  | empty => exact fun _ _ _ _ _ => Multiset.zero_le _
  | cons a s ih =>
    intro u A A' xa xb
    have u' : AutomorphicTensorProduct.Unit ({a} + s) := by rwa [Multiset.singleton_add]
    obtain ⟨ua, us⟩ := unit_add.1 u'
    obtain ⟨C₁, v₁, e₁⟩ := ai {a} ua
    obtain ⟨C₂, v₂, e₂⟩ := ai s us
    obtain ⟨D₁, x₁, f₁⟩ := bc C₁ v₁
    obtain ⟨D₂, x₂, f₂⟩ := bc C₂ v₂
    have eA : A = C₁ + C₂ := weilSystem_inj_of_unitary H xa.1 (unit_add.2 ⟨v₁, v₂⟩) (by
      rw [xa.2, wS_cons_eq_singleton_add H, ind_add H h₁, ← e₁, ← e₂, wS_map_add H])
    have eA' : A' = D₁ + D₂ := weilSystem_inj_of_unitary H xb.1 (unit_add.2 ⟨x₁, x₂⟩) (by
      rw [xb.2, eA, wS_map_add H, res_add, ← f₁, ← f₂, wS_map_add H])
    have ad := H.adj F₁ K₁ h₁ C₁ C₁ D₁ {a} v₁ v₁ x₁ ua ((H.xw F₁ K₁ h₁ C₁ D₁).2.1 v₁ ⟨x₁, f₁⟩)
      ((H.xw F₁ K₁ h₁ C₁ {a}).1 ua ⟨v₁, e₁⟩)
    have c : 0 < D₁.count a := by
      have := isobaricInner_self_pos H h₁ (ne_zero_of_wS_eq_IndS H h₁ e₁)
      rw [ad] at this
      simpa [BaseChangeAndInduction.ipI] using this
    have l₁ : ({a} : Isob K₁) ≤ D₁ := Multiset.singleton_le.2 (Multiset.count_pos.1 c)
    have l₂ := ih us C₂ D₂ ⟨v₂, e₂⟩ ⟨x₂, f₂⟩
    rw [eA', ← Multiset.singleton_add]
    exact add_le_add l₁ l₂
end lift
theorem temperedAE_of_weakBaseChange_tempered {h : F ≤ F₁} {A : Isob F} {A' : Isob F₁} (u : AutomorphicTensorProduct.Unit A) (T : CMBaseChange.IsTemperedAlmostEverywhere₃ A') (W : WBC h A A') : CMBaseChange.IsTemperedAlmostEverywhere₃ A := by
  refine UnitaryConverseTheorem.SolubleBaseChangeInduction.DL.temperedAlmostEverywhere_of_norm_satake_le_one H.I u ?_
  filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ h T, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ h W] with v a b α hα
  obtain ⟨w, rfl⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h v
  have m : w ∈ BaseChangeAndInduction.ov h (und h w) := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl
  have e := b w m
  have nb := (a w m).2 (α ^ fd h w) (by rw [e]; exact Multiset.mem_map_of_mem _ hα)
  rw [norm_pow] at nb
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos h w).ne').1 nb).le
end SolubleTowers.N.FormSystemExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
theorem cut {α β : Type} (T : Multiset α) (f : α → Multiset β) (B W : Multiset β) (sum : T.bind f = B + W)
    (dis : ∀ a, a ∈ B → a ∉ W) (cl : ∀ z ∈ T, ∀ a ∈ f z, a ∈ B → ∀ a' ∈ f z, a' ∈ B) :
    (T.filter fun z => ∃ a ∈ f z, a ∈ B).bind f = B ∧ (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B).bind f = W := by
  have e : (T.filter fun z => ∃ a ∈ f z, a ∈ B).bind f + (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B).bind f = B + W := by
    rw [← Multiset.add_bind, Multiset.filter_add_not, sum]
  have mZ : ∀ a ∈ (T.filter fun z => ∃ a ∈ f z, a ∈ B).bind f, a ∈ B := fun a m => by
    obtain ⟨z, mz, ma⟩ := Multiset.mem_bind.1 m
    obtain ⟨mT, a₀, m₀, b₀⟩ := Multiset.mem_filter.1 mz
    exact cl z mT a₀ m₀ b₀ a ma
  have mZ' : ∀ a ∈ (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B).bind f, a ∉ B := fun a m b => by
    obtain ⟨z, mz, ma⟩ := Multiset.mem_bind.1 m
    exact (Multiset.mem_filter.1 mz).2 ⟨a, ma, b⟩
  have f₁ := congrArg (Multiset.filter (· ∈ B)) e
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_self.2 mZ, Multiset.filter_eq_nil.2 mZ',
    Multiset.filter_eq_self.2 fun a m => m, Multiset.filter_eq_nil.2 fun a m h => dis a h m, add_zero, add_zero] at f₁
  refine ⟨f₁, ?_⟩
  rw [f₁] at e
  exact add_left_cancel e
variable {K F F₁ K₁ N : Fld} [NumberField K] [NumberField F] [NumberField F₁] [NumberField K₁] {P : Ideal Zb}
def InertiaTrivialOnConjugates (F N : Fld) (P : Ideal Zb) (a : CF F₁) : Prop := ∀ t ∈ Gal F, ∀ u ∈ Ine (t • P) ⊓ Gal N, wS {a} (t • P) u = a.rk
theorem cS_mem (ψ : Gal K →* ℂˣ) (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) : cS K ψ P g = ψ ⟨g, (weilGroup_le_loc hg).2⟩ := by
  simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
  rw [dif_pos (show g ∈ Gal K from (weilGroup_le_loc hg).2)]
variable (H : Hy)
include H
theorem cs_cancel (S S' : Isob K) (ψ : Gal K →* ℂˣ) : wS S * cS K ψ * (wS S' * cS K ψ⁻¹) = wS S * wS S' := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp only [Pi.mul_apply, cS_mem _ hP hg, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
      have : ((ψ ⟨g, (weilGroup_le_loc hg).2⟩ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
    · have z : wS S P g = 0 := by
        obtain ⟨ρ, -, e⟩ := ic H S hP
        rw [e, WeilDeligneTheory.ch, subgroupExtendByZero_of_not_mem _ hg]
      simp [z]
  · have z : wS S P = 0 := dif_neg hP
    simp [z]
theorem inertiaTrivialOnConjugates_conj_iff {F₁ : Fld} [NumberField F₁] {a c : CF F₁} {r : G} {σ' : F₁ ≃+* F₁} (hr : r ∈ Gal F) (gN : GalOver F N)
    (hσ : ∀ x : F₁, (σ' x : Qb) = r x) (e : ({c} : Isob F₁) = cjI σ' {a}) (rk : c.rk = a.rk) : InertiaTrivialOnConjugates F N P a ↔ InertiaTrivialOnConjugates F N P c := by
  have cj := fun Q g => (H.ws F₁ {a} 0).2.2.2.2.2.2 r σ' hσ Q g
  rw [← e] at cj
  constructor
  · intro h t ht u hu
    rw [cj, smul_smul, rk]
    exact h _ (mul_mem hr ht) _ (conj_U hr gN hu)
  · intro h t ht u hu
    have c₁ := conj_U (inv_mem hr) gN hu
    have := h _ (mul_mem (inv_mem hr) ht) _ c₁
    rw [cj, smul_smul] at this
    rw [rk] at this
    simpa [mul_assoc] using this
end SolubleTowers.N.FormSystemExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
theorem mx (s : G) {P : Ideal Zb} (h : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
variable {F F₁ K₁ N : Fld} [NumberField F] [NumberField F₁] [NumberField K₁]
variable (H : Hy) {p : ℕ} {s : G} {σ : F₁ ≃+* F₁} {η : Hecke F} (C : CycExt F F₁ p s σ η) (pp : p.Prime) (tc : IsTowerOverCMField F)
  (h₁ : F₁ ≤ K₁) (ai : AIx F₁ K₁) (bc : BCx F₁ K₁) (tk : TPx K₁)
include H pp tc h₁ ai bc tk
theorem split {Sp Sp' B : Isob K₁} {y y' : Isob F} {Y Y' : Isob F₁} (localUnipotentRadicalSp : AutomorphicTensorProduct.Unit Sp) (uSp' : AutomorphicTensorProduct.Unit Sp') (uB : AutomorphicTensorProduct.Unit B)
    (uy : AutomorphicTensorProduct.Unit y) (uy' : AutomorphicTensorProduct.Unit y') (uY' : AutomorphicTensorProduct.Unit Y') (aY : IsWeakAutomorphicInduction h₁ Sp Y) (wY' : WBC C.le y' Y') (aY' : IsWeakAutomorphicInduction h₁ Sp' Y')
    (tp : CMBaseChange.IsTemperedAlmostEverywhere₃ Sp') (eB : wS Sp * wS Sp' = wS B) :
    ∃ (T : Isob F) (B₁ W₁ : Isob F₁), AutomorphicTensorProduct.Unit T ∧ wS T = wS y' * wS y ∧ IsExactInduction F₁ B B₁ ∧ AutomorphicTensorProduct.Unit W₁ ∧
      wS Y * wS Y' = wS B₁ + wS W₁ := by
  have e₁ := weilSystem_eq_ind_of_isWeakInduction H h₁ ai localUnipotentRadicalSp aY
  have e₂ := weilSystem_eq_ind_of_isWeakInduction H h₁ ai uSp' aY'
  have tY' : CMBaseChange.IsTemperedAlmostEverywhere₃ Y' := AlmostEverywhereTempered.tempered_ae_of_isWeakInduction H.I uY' tp aY'
  have ty' : CMBaseChange.IsTemperedAlmostEverywhere₃ y' := temperedAE_of_weakBaseChange_tempered H uy' tY' wY'
  obtain ⟨T, uT, eT⟩ := H.xt F tc y' y uy' uy ty'
  obtain ⟨D, uD, eD⟩ := bc Y' uY'
  have le := le_baseChange_of_exactInduction H h₁ ai bc Sp' uSp' Y' D ⟨uY', e₂⟩ ⟨uD, eD⟩
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 le
  have uR : AutomorphicTensorProduct.Unit R := (unit_add.1 uD).2
  have tD : CMBaseChange.IsTemperedAlmostEverywhere₃ (Sp' + R) := AlmostEverywhereTempered.tempered_ae_of_weakBaseChange H.I tY' ((H.xw F₁ K₁ h₁ Y' _).2.1 uY' ⟨uD, eD⟩)
  have tR : CMBaseChange.IsTemperedAlmostEverywhere₃ R := TotallyRealModularity.PairingOfInductions.tempered_of_le_isobaric (Multiset.le_add_left _ _) tD
  obtain ⟨W, uW, eW⟩ := tk R Sp uR localUnipotentRadicalSp tR
  obtain ⟨B₁, uB₁, eB₁⟩ := ai B uB
  obtain ⟨W₁, uW₁, eW₁⟩ := ai W uW
  refine ⟨T, B₁, W₁, uT, eT, ⟨uB₁, eB₁⟩, uW₁, ?_⟩
  have pj := (((H.sy F₁ K₁ h₁ _ _ (wS Sp) (wS Y')).1 (isCharacterSystem_isobaric H Sp)).2.1 (isCharacterSystem_isobaric H Y'))
  rw [e₁, ← pj, ← eD, wS_map_add H, mul_add, eB, mul_comm (wS Sp) (wS R), ← eW, ind_add H h₁ B W, ← eB₁, ← eW₁]
omit tk h₁ ai bc
theorem cl_orb {P₀ : Ideal Zb} {z : CF F} {f : Isob F₁} {a a' : CF F₁} (gN : GalOver F N) (uz : z.f.Unitary) (uf : AutomorphicTensorProduct.Unit f)
    (w : WBC C.le {z} f) (ma : a ∈ f) (ma' : a' ∈ f) (pa : InertiaTrivialOnConjugates F N P₀ a) : a' = a ∨ InertiaTrivialOnConjugates F N P₀ a' := by
  have fm := (ac' H C pp tc).2.2.1 z f (unit_one.2 uz) uf w
  by_cases ht : twI η {z} = {z}
  · obtain ⟨b, -, e, -, -⟩ := fm.2 ht
    right
    have pw : ∀ j : ℕ, ∀ x : F₁, (((σ ^ j : F₁ ≃+* F₁) x : F₁) : Qb) = (s ^ j) x := fun j => by
      induction j with
      | zero => intro x; simp
      | succ j ih =>
        intro x
        rw [pow_succ, pow_succ]
        show (((σ ^ j : F₁ ≃+* F₁) (σ x) : F₁) : Qb) = _
        rw [ih, C.res]
        rfl
    have sm : ∀ j : ℕ, s ^ j ∈ Gal F := fun j => pow_mem C.mem j
    have key : ∀ c ∈ f, (InertiaTrivialOnConjugates F N P₀ b ↔ InertiaTrivialOnConjugates F N P₀ c) := fun c mc => by
      rw [e] at mc
      obtain ⟨j, -, mj⟩ := Multiset.mem_sum.1 mc
      have ec : c = cf (b.f.cj (σ ^ j)) b.2 := by simpa [BaseChangeAndInduction.cjI] using mj
      exact inertiaTrivialOnConjugates_conj_iff H (sm j) gN (pw j) (by rw [ec, BaseChangeAndInduction.cjI, Multiset.map_singleton]) (by rw [ec])
    exact (key a' ma').1 ((key a ma).2 pa)
  · left
    obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 (fm.1 ht)
    rw [hc] at ma ma'
    rw [Multiset.mem_singleton.1 ma, Multiset.mem_singleton.1 ma']
end SolubleTowers.N.FormSystemExactLifts
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.FormSystemExactLifts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {F F₁ K₁ N : Fld} [NumberField F] [NumberField F₁] [NumberField K₁]
variable (H : Hy) {p : ℕ} {s : G} {σ : F₁ ≃+* F₁} {η : Hecke F} (C : CycExt F F₁ p s σ η) (pp : p.Prime) (tc : IsTowerOverCMField F)
  (h₁ : F₁ ≤ K₁) (ai : AIx F₁ K₁) (bc : BCx F₁ K₁) (tk : TPx K₁)
include H pp tc h₁ ai bc tk
theorem core {S S' Sp Sp' B : Isob K₁} {y y' : Isob F} {Y Y' : Isob F₁} {ψ : Gal K₁ →* ℂˣ} {T₀ : Finset (Ideal Zb)}
    (fN : FiniteDimensional ℚ N) (gN : GalOver F N) (hK : K₁ ≤ N) (fl : HasFiniteLevel₅ ψ)
    (localUnipotentRadicalSp : AutomorphicTensorProduct.Unit Sp) (uSp' : AutomorphicTensorProduct.Unit Sp') (uB : AutomorphicTensorProduct.Unit B) (uy : AutomorphicTensorProduct.Unit y) (uy' : AutomorphicTensorProduct.Unit y') (uY : AutomorphicTensorProduct.Unit Y) (uY' : AutomorphicTensorProduct.Unit Y')
    (eSp : wS Sp = wS S * cS K₁ ψ) (eSp' : wS Sp' = wS S' * cS K₁ ψ⁻¹) (eB : wS B = wS S * wS S') (tp : CMBaseChange.IsTemperedAlmostEverywhere₃ Sp')
    (wY : WBC C.le y Y) (aY : IsWeakAutomorphicInduction h₁ Sp Y) (wY' : WBC C.le y' Y') (aY' : IsWeakAutomorphicInduction h₁ Sp' Y') (ne : T₀.Nonempty)
    (hT : ∀ P ∈ T₀, P.IsMaximal ∧ Deep F₁ N ψ P ∧ LevAt F N (wS S) P ∧ LevAt F N (wS S') P) :
    ∃ Z, AutomorphicTensorProduct.Unit Z ∧ (∃ Y₂, AutomorphicTensorProduct.Unit Y₂ ∧ WBC C.le Z Y₂ ∧ IsWeakAutomorphicInduction h₁ B Y₂) ∧ ∀ P ∈ T₀, InvPart N P (wS y P * wS y' P) (wS Z P) := by
  have hF₁N : F₁ ≤ N := h₁.trans hK
  have eBB : wS Sp * wS Sp' = wS B := by rw [eSp, eSp', eB]; exact cs_cancel H S S' ψ
  obtain ⟨T, B₁, W₁, uT, eT, ⟨uB₁, eB₁⟩, uW₁, eS⟩ := split H C pp tc h₁ ai bc tk localUnipotentRadicalSp uSp' uB uy uy' uY' aY wY' aY' tp eBB
  obtain ⟨f, hf⟩ := exists_exact_baseChange_family H C pp tc
  have hf' : ∀ z : CF F, z.f.Unitary → AutomorphicTensorProduct.Unit (f z) ∧ wS (f z) = CharacterSystemRestriction F₁ (wS {z}) := fun z hz => ⟨(hf z hz).1, (hf z hz).2.2⟩
  obtain ⟨uT₁, eT₁⟩ := bind_unitary_and_weilSystem_eq_res H hf' T uT
  have e₁ := weilSystem_eq_res_of_weakBaseChange H C pp tc uy uY wY
  have e₂ := weilSystem_eq_res_of_weakBaseChange H C pp tc uy' uY' wY'
  have sumW : wS (T.bind f) = wS B₁ + wS W₁ := by rw [eT₁, eT, res_mul, ← e₁, ← e₂, mul_comm, eS]
  have sum : T.bind f = B₁ + W₁ := weilSystem_inj_of_unitary H uT₁ (unit_add.2 ⟨uB₁, uW₁⟩) (by rw [sumW, wS_map_add H])
  have levB : ∀ P ∈ T₀, LevAt F N (wS B₁) P := fun P hP => by
    obtain ⟨-, -, l, l'⟩ := hT P hP
    rw [eB₁]
    exact lev_ind C.le gN (by rw [eB]; exact lev_mul l l')
  have levU : ∀ P ∈ T₀, ∀ u ∈ Ine P ⊓ Gal N, ∀ g, wS B₁ P (g * u) = wS B₁ P g := fun P hP u hu g => by
    have := levB P hP 1 (one_mem _) u (by simpa using hu) g
    simpa using this
  have inv : ∀ P ∈ T₀, InvPart N P (wS B₁ P + wS W₁ P) (wS B₁ P) := fun P hP => by
    obtain ⟨m, d, l, l'⟩ := hT P hP
    have := H.iu F₁ K₁ h₁ N ψ P _ _ (wS S) (wS S') ⟨fN, ⟨hF₁N, fun g hg h hh => gN.2 g (Gal_anti C.le hg) h hh⟩, hK⟩ fl m d
      (isCharacterSystem_isobaric H S) (isCharacterSystem_isobaric H S') (lev_mono C.le l) (lev_mono C.le l')
    rw [← eSp, ← eSp', ← weilSystem_eq_ind_of_isWeakInduction H h₁ ai localUnipotentRadicalSp aY, ← weilSystem_eq_ind_of_isWeakInduction H h₁ ai uSp' aY', ← eB, ← eB₁] at this
    have e : wS Y P * wS Y' P = wS B₁ P + wS W₁ P := congrFun eS P
    rw [e] at this
    exact this
  obtain ⟨P₀, hP₀⟩ := ne
  have clA : ∀ a ∈ B₁, InertiaTrivialOnConjugates F N P₀ a := fun a ma t ht u hu => by
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ma
    have m : (t • P₀).IsMaximal := mx t (hT P₀ hP₀).1
    have := m
    have := loc_a (θB := wS (a ::ₘ r) (t • P₀)) (inertia_inf_gal_le hF₁N) (U_W hF₁N) (ic H {a} m) (ic H r m)
      (fun g => by rw [wS_cons_eq_singleton_add H]; rfl) (levB P₀ hP₀ t ht) u hu
    simpa [rank] using this
  have clC : ∀ P ∈ T₀, ∀ a ∈ W₁, ¬ ∀ u ∈ Ine P ⊓ Gal N, wS {a} P u = a.rk := fun P hP a ma tr => by
    obtain ⟨m, -, -, -⟩ := hT P hP
    have := m
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ma
    obtain ⟨N', ⟨f', g', -⟩, nn, lv⟩ := ((H.sy F₁ F₁ le_rfl _ 0 (wS (T.bind f)) 0).1 (isCharacterSystem_isobaric H _)).2.2.2.1 P m N fN
    have hg' : GalOver N N' := ⟨nn, fun g hg h hh => g'.2 g (Gal_anti hF₁N hg) h hh⟩
    have eθ : wS B₁ P + (wS {a} P + wS r P) = wS (T.bind f) P := by rw [sumW, wS_cons_eq_singleton_add H]; rfl
    have lv₁ : ∀ u ∈ Ine P ⊓ Gal N', ∀ g, (wS B₁ P + (wS {a} P + wS r P)) (g * u) = (wS B₁ P + (wS {a} P + wS r P)) g := by
      rw [eθ]
      intro u hu g
      have := lv 1 (one_mem _) u (by simpa using hu) g
      simpa using this
    have inv' : InvPart N P (wS B₁ P + (wS {a} P + wS r P)) (wS B₁ P) := by
      have := inv P hP
      rw [wS_cons_eq_singleton_add H] at this
      exact this
    have z := loc_null hF₁N nn f' hg' (ic H {a} m) (ic H r m) inv' (levU P hP) lv₁ (fun u hu => by
      rw [tr u hu]; simp [rank])
    have : a.rk = 0 := by simpa [rank] using z
    exact a.2.ne' this
  have dis : ∀ a, a ∈ B₁ → a ∉ W₁ := fun a ma mw => clC P₀ hP₀ a mw fun u hu => by
    have := clA a ma 1 (one_mem _) u (by simpa using hu)
    simpa using this
  have cl : ∀ z ∈ T, ∀ a ∈ f z, a ∈ B₁ → ∀ a' ∈ f z, a' ∈ B₁ := fun z mz a ma mb a' ma' => by
    obtain ⟨uf, w, -⟩ := hf z (uT z mz)
    rcases cl_orb H C pp tc gN (uT z mz) uf w ma ma' (clA a mb) with e | pa
    · rwa [e]
    · have m : a' ∈ B₁ + W₁ := sum ▸ Multiset.mem_bind.2 ⟨z, mz, ma'⟩
      rcases Multiset.mem_add.1 m with h | h
      · exact h
      · exact absurd (fun u hu => by
          have := pa 1 (one_mem _) u (by simpa using hu)
          simpa using this) (clC P₀ hP₀ a' h)
  obtain ⟨eZ, eZ'⟩ := cut T f B₁ W₁ sum dis cl
  have uZ : AutomorphicTensorProduct.Unit (T.filter fun z => ∃ a ∈ f z, a ∈ B₁) := fun π m => uT π (Multiset.mem_of_mem_filter m)
  have uZ' : AutomorphicTensorProduct.Unit (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B₁) := fun π m => uT π (Multiset.mem_of_mem_filter m)
  have rZ := (bind_unitary_and_weilSystem_eq_res H hf' _ uZ).2
  have rZ' := (bind_unitary_and_weilSystem_eq_res H hf' _ uZ').2
  rw [eZ] at rZ
  rw [eZ'] at rZ'
  refine ⟨_, uZ, ⟨B₁, uB₁, (H.xw F F₁ C.le _ B₁).2.1 uZ ⟨uB₁, rZ⟩, (H.xw F₁ K₁ h₁ B₁ B).1 uB ⟨uB₁, eB₁⟩⟩, fun P hP => ?_⟩
  obtain ⟨m, -, -, -⟩ := hT P hP
  have := m
  have eθ : wS y * wS y' = wS (T.filter fun z => ∃ a ∈ f z, a ∈ B₁) + wS (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B₁) := by
    rw [mul_comm, ← eT, ← wS_map_add H, Multiset.filter_add_not]
  have eP : wS y P * wS y' P = wS (T.filter fun z => ∃ a ∈ f z, a ∈ B₁) P + wS (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B₁) P := congrFun eθ P
  rw [eP]
  have a₁ : restrictConjCharacter (WW F₁ P) 1 (wS (T.filter fun z => ∃ a ∈ f z, a ∈ B₁) P) = wS B₁ P := (congrFun rZ P).symm
  have a₂ : restrictConjCharacter (WW F₁ P) 1 (wS (T.filter fun z => ¬ ∃ a ∈ f z, a ∈ B₁) P) = wS W₁ P := (congrFun rZ' P).symm
  refine loc_final C.le hF₁N (ic H _ m) (ic H _ m) ?_ ?_
  · rw [a₁, a₂]
    exact inv P hP
  · rw [a₁]
    exact levU P hP
end SolubleTowers.N.FormSystemExactLifts
end
end
