import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtensionSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InvariantPart
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PlacesInExtensions
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemMackeyFormula
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.mr
open SolubleTowers.N
open SolubleTowers.WeilGroupMonotonicity (inducedSystem_eq_zero_of_not_isMaximal conjRestriction_zero nm_smul cj supp weilGroup_anti inducedSystem_apply)
variable {F K : Fld} [NumberField F] [NumberField K] {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb}

theorem mackey_res_ind_of_transitive (h : F ≤ K) {F₁ : Fld} [NumberField F₁] (hle : F ≤ F₁)
    (hp' : ∀ g ∈ Gal F, ∃ a ∈ Gal F₁, a⁻¹ * g ∈ Gal K) (hS : IsCharacterSystem K m Θ) :
    CharacterSystemRestriction F₁ (IndS F K Θ) = IndS F₁ (K ⊔ F₁) (CharacterSystemRestriction (K ⊔ F₁) Θ) := by
  have hp : ∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal F₁ := fun g hg => by
    obtain ⟨a, ha, hb⟩ := hp' g⁻¹ (inv_mem hg)
    refine ⟨g * a, ?_, ?_⟩
    · have := inv_mem hb
      simpa using this
    · have : (g * a)⁻¹ * g = a⁻¹ := by group
      rw [this]; exact inv_mem ha
  have hsup : ∀ x, x ∈ Gal (K ⊔ F₁) ↔ x ∈ Gal K ∧ x ∈ Gal F₁ := fun x => by rw [Gal_sup, Subgroup.mem_inf]
  let Y := Gal F₁ ⧸ (Gal (K ⊔ F₁)).subgroupOf (Gal F₁)
  haveI : Finite Y := fin_q (Gal F₁) (Gal (K ⊔ F₁))
  haveI : Fintype Y := Fintype.ofFinite Y
  let φ : Y → Gal F := fun y => ⟨((y.out : Gal F₁) : G), Gal_anti hle (y.out : Gal F₁).2⟩
  have inj : Function.Injective fun y => (QuotientGroup.mk (φ y) : Gal F ⧸ (Gal K).subgroupOf (Gal F)) := by
    intro y y' e
    have m := mem_q.1 e
    rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y']
    refine mem_q.2 ?_
    exact (hsup _).2 ⟨m, mul_mem (inv_mem (y.out : Gal F₁).2) (y'.out : Gal F₁).2⟩
  have surj : Function.Surjective fun y => (QuotientGroup.mk (φ y) : Gal F ⧸ (Gal K).subgroupOf (Gal F)) := by
    intro x
    set t : Gal F := Quotient.out x with ht
    obtain ⟨a, ha, haf⟩ := hp _ (inv_mem t.2)
    have hf : (t : G) * a ∈ Gal F₁ := by
      have := inv_mem haf
      simpa using this
    let f : Gal F₁ := ⟨(t : G) * a, hf⟩
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul ((Gal (K ⊔ F₁)).subgroupOf (Gal F₁)) f
    refine ⟨QuotientGroup.mk f, ?_⟩
    conv_rhs => rw [← QuotientGroup.out_eq' x]
    refine mem_q.2 ?_
    have hcK : ((c : Gal F₁) : G) ∈ Gal K := ((hsup _).1 (Subgroup.mem_subgroupOf.1 c.2)).1
    show ((Quotient.out (QuotientGroup.mk f : Y) : Gal F₁) : G)⁻¹ * (t : G) ∈ Gal K
    rw [hc]
    have e : (((f * c : Gal F₁)) : G)⁻¹ * (t : G) = (((c : Gal F₁) : G) ⁻¹ * a⁻¹) := by
      show ((t : G) * a * ((c : Gal F₁) : G))⁻¹ * (t : G) = _
      group
    rw [e]
    exact mul_mem (inv_mem hcK) (inv_mem ha)
  funext P g
  by_cases hP : P.IsMaximal
  swap
  · show restrictConjCharacter (WW F₁ P) 1 (IndS F K Θ P) g = _
    rw [inducedSystem_eq_zero_of_not_isMaximal hS hP, conjRestriction_zero]
    symm
    rw [IndS]
    refine (finsum_congr fun t => ?_).trans finsum_zero
    show restrictConjCharacter _ 1 (Θ _) _ = 0
    rw [hS.2.1 _ (nm_smul hP), conjRestriction_zero]; rfl
  have hc : ∀ r ∈ Gal F₁, (g ∈ WW F₁ P ↔ r⁻¹ * g * r ∈ WW F₁ (r⁻¹ • P)) := fun r hr => by
    have := cj (K := F₁) (WeilDeligneTheory.max_smul r⁻¹ hP) hr (r⁻¹ * g * r)
    rwa [smul_inv_smul, show r * (r⁻¹ * g * r) * r⁻¹ = g by group] at this
  haveI := fin_q (Gal F) (Gal K)
  by_cases hg : g ∈ WW F₁ P
  · show restrictConjCharacter (WW F₁ P) 1 (IndS F K Θ P) g = LocalLanglandsCorrespondence.mr.ind (Gal F₁) (Gal (K ⊔ F₁)) (CharacterSystemRestriction (K ⊔ F₁) Θ) P g
    rw [restrictConjCharacter_of_mem hg]
    simp only [inv_one, one_mul, mul_one]
    rw [inducedSystem_apply, ind_eq_sum hS.2.2 φ ⟨inj, surj⟩, LocalLanglandsCorrespondence.mr.ind, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hr : ((y.out : Gal F₁) : G) ∈ Gal F₁ := (y.out : Gal F₁).2
    generalize ((y.out : Gal F₁) : G) = r at hr
    show Θ (r⁻¹ • P) (r⁻¹ * g * r) = restrictConjCharacter (WW (K ⊔ F₁) (r⁻¹ • P)) 1 (Θ (r⁻¹ • P)) (r⁻¹ * g * r)
    have hQ := WeilDeligneTheory.max_smul r⁻¹ hP
    have hx := (hc r hr).1 hg
    by_cases hk : r⁻¹ * g * r ∈ WW K (r⁻¹ • P)
    · rw [restrictConjCharacter_of_mem ((mem_weilGroup_sup_iff hQ hx).2 hk)]; simp
    · rw [restrictConjCharacter_of_not_mem (mt (mem_weilGroup_sup_iff hQ hx).1 hk), supp hS hk]
  · show restrictConjCharacter (WW F₁ P) 1 (IndS F K Θ P) g = LocalLanglandsCorrespondence.mr.ind (Gal F₁) (Gal (K ⊔ F₁)) (CharacterSystemRestriction (K ⊔ F₁) Θ) P g
    rw [restrictConjCharacter_of_not_mem hg, LocalLanglandsCorrespondence.mr.ind]
    symm
    refine (finsum_congr fun t => ?_).trans finsum_zero
    exact restrictConjCharacter_of_not_mem fun e => hg ((hc _ (t.out : Gal F₁).2).2 (weilGroup_anti le_sup_right _ e))

theorem dim_eq_of_isCharacterSystem {m m' : ℕ} (a : IsCharacterSystem K m Θ) (b : IsCharacterSystem K m' Θ) : m = m' := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  have e₁ := ((LocalLanglandsCorrespondence.galA _ _ 0 _ 0).1 (a.1 P hP)).1
  have e₂ := ((LocalLanglandsCorrespondence.galA _ _ 0 _ 0).1 (b.1 P hP)).1
  exact_mod_cast e₁.symm.trans e₂

theorem hasFiniteLevel_comp_of_le {K' : Fld} (h : K ≤ K') {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (ψ.comp (inc h)) := by
  obtain ⟨N, fN, hN⟩ := f
  exact ⟨N, fN, fun g hg => hN _ hg⟩

theorem tw_ex (Ws : WsA) (Ar : ArtinReciprocityForCharacters) {B : Isob K} (u : AutomorphicTensorProduct.Unit B) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) :
    ∃ B' : Isob K, AutomorphicTensorProduct.Unit B' ∧ wS B' = wS B * cS K ψ := by
  obtain ⟨μ, a, uμ⟩ := SystemInvariantPart.exists_unitary_artin_heckeChar Ar f
  exact ⟨twI μ B, CuspFormLocalComponents₂.unitary_isobaricTwist uμ u, (Ws K B B).2.2.2.1 ψ μ f a⟩

theorem isCharacterSystem_isobaric_of_hyp (Ws : WsA) (A : Isob K) : IsCharacterSystem K (rank A) (wS A) := (Ws K A A).1

theorem mul_cS {K' : Fld} [NumberField K'] (h : K ≤ K') (hS : IsCharacterSystem K' m Θ) (ψ : Gal K →* ℂˣ) :
    Θ * cS K' (ψ.comp (inc h)) = Θ * cS K ψ := by
  funext P g
  show Θ P g * _ = Θ P g * _
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K' P
    · rw [SystemInvariantPart.cS_mem _ hP hg, SystemInvariantPart.cS_mem _ hP (WeilGroupMonotonicity.weilGroup_anti h P hg)]; rfl
    · rw [supp hS hg]; simp
  · rw [hS.2.1 P hP]; simp

theorem ind_tw (Sc : SyA) {K' : Fld} [NumberField K'] (h : K ≤ K') (hS : IsCharacterSystem K' m Θ) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) :
    IndS K K' Θ * cS K ψ = IndS K K' (Θ * cS K' (ψ.comp (inc h))) := by
  rw [← SystemInvariantPart.resSystem_charSystem h ψ]
  exact (((Sc K K' h m 1 Θ (cS K ψ)).1 hS).2.1 (SystemInvariantPart.isCharacterSystem_charSystem Sc f)).symm

theorem ind_twist_ind_automorphic (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) {F' K' : Fld} [NumberField F'] [NumberField K'] (h : F ≤ K) (h₁ : K ≤ K')
    (h₂ : F ≤ F') (h₃ : F' ≤ K') (a₁ : AIx F F') (a₂ : AIx F' K') {B : Isob K'} (u : AutomorphicTensorProduct.Unit B) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) :
    ∃ y : Isob F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS F K (IndS K K' (wS B) * cS K ψ) := by
  obtain ⟨B', uB', eB'⟩ := tw_ex Ws Ar u (hasFiniteLevel_comp_of_le h₁ f)
  obtain ⟨A₁, uA₁, eA₁⟩ := a₂ B' uB'
  obtain ⟨y, uy, ey⟩ := a₁ A₁ uA₁
  refine ⟨y, uy, ?_⟩
  rw [ind_tw Sc h₁ (isCharacterSystem_isobaric_of_hyp Ws B) f, ← eB', ey, eA₁, ((Sc F F' h₂ _ 0 (wS B') 0).2.2.2 K' h₃).1 (isCharacterSystem_isobaric_of_hyp Ws B'),
    ((Sc F K h _ 0 (wS B') 0).2.2.2 K' h₁).1 (isCharacterSystem_isobaric_of_hyp Ws B')]

theorem exists_baseChange_ind_twist (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) {F' K' : Fld} [NumberField F'] [NumberField K'] (h : F ≤ K) (h₂ : F ≤ F')
    (e : K' = K ⊔ F') (h₁ : K ≤ K') (hp : ∀ g ∈ Gal F, ∃ a ∈ Gal F', a⁻¹ * g ∈ Gal K) (a₁ : AIx F K) (a₂ : BCx F F')
    {A : Isob K} (u : AutomorphicTensorProduct.Unit A) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) :
    ∃ Z : Isob F', AutomorphicTensorProduct.Unit Z ∧ wS Z = IndS F' K' (CharacterSystemRestriction K' (wS A) * cS K' (ψ.comp (inc h₁))) := by
  subst e
  obtain ⟨A', uA', eA'⟩ := tw_ex Ws Ar u f
  obtain ⟨y, uy, ey⟩ := a₁ A' uA'
  obtain ⟨Z, uZ, eZ⟩ := a₂ y uy
  refine ⟨Z, uZ, ?_⟩
  rw [eZ, ey, mackey_res_ind_of_transitive h h₂ hp (isCharacterSystem_isobaric_of_hyp Ws A'), eA', SystemInvariantPart.resSystem_mul, SystemInvariantPart.resSystem_charSystem h₁ ψ]
end SolubleTowers.SystemMackeyFormula
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemMackeyFormula
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.mr
open SolubleTowers.N
variable {F F₁ F' L : Fld} [NumberField F] [NumberField F₁] [NumberField F'] [NumberField L] {d : ℕ} {s : G} {σ : F₁ ≃+* F₁} {η : Hecke F}

theorem s_not (C : CycExt F F₁ d s σ η) (hd : d.Prime) : s ∉ Gal F₁ := fun hs => by
  obtain ⟨ξ, h1, h2⟩ := C.hom
  haveI := Fact.mk hd
  have e := (h1 ⟨s, C.mem⟩).2 hs
  rw [h2] at e
  exact one_ne_zero (ofAdd_eq_one.1 e)

theorem totallyComplex_prime_cyclic_step (C : CycExt F F₁ d s σ η) (hd : d.Prime) (tc : IsTowerOverCMField F) : IsTowerOverCMField F₁ := by
  obtain ⟨k, nk, n, hk, tw⟩ := tc
  exact ⟨k, nk, n + 1, hk, PrimeCyclicTowerLe.step n k F F₁ d s σ η C tw hd⟩

theorem qp (Qa : ExactLiftsAllDegrees) {F₀ M₀ K K' : Fld} [NumberField F₀] [NumberField M₀] [NumberField K] [NumberField K'] (tc : IsTowerOverCMField F₀)
    (sol : SolStep F₀ M₀) (h₁ : F₀ ≤ K) (h₂ : K ≤ K') (h₃ : K' ≤ M₀) : AIx K K' ∧ BCx K K' :=
  let q := Qa (F₀.relfinrank M₀ + 1) F₀ M₀ K K' tc sol (Nat.lt_succ_self _) h₁ h₂ h₃
  ⟨q.1, q.2.1⟩

theorem exactInduction_over_prime_cyclic (S1 : OneVariableTwistSeparation) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (C : CycExt F F₁ d s σ η) (hd : d.Prime) (tc : IsTowerOverCMField F) (h₂ : F ≤ F')
    (hL₁ : F₁ ≤ L) (hL₂ : F' ≤ L) (a₁ : AIx F F') (a₂ : AIx F' L) : AIx F₁ L := fun B u => by
  have nle : ¬ F₁ ≤ F := fun l => s_not C hd (Gal_anti l C.mem)
  exact S1 F F₁ d s σ η C hd F F₁ le_rfl _ (IndS F₁ L (wS B)) tc (sup_eq_right.2 C.le).symm nle (SystemInvariantPart.isCharacterSystem_ind Sc hL₁ (isCharacterSystem_isobaric_of_hyp Ws B))
    fun ψ f => ind_twist_ind_automorphic Ws Sc Ar C.le hL₁ h₂ hL₂ a₁ a₂ u f

theorem exactBaseChange_compositum_prime_cyclic (S1 : OneVariableTwistSeparation) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (C : CycExt F F₁ d s σ η) (hd : d.Prime) (tc' : IsTowerOverCMField F') (h₂ : F ≤ F')
    (e : L = F₁ ⊔ F') (hn : ¬ F₁ ≤ F') (hp : ∀ g ∈ Gal F, ∃ a ∈ Gal F', a⁻¹ * g ∈ Gal F₁) (a₁ : AIx F F₁) (a₂ : BCx F F') :
    BCx F₁ L := fun A u => by
  have h₁ : F₁ ≤ L := le_of_le_of_eq le_sup_left e.symm
  have hr : IsCharacterSystem L (rank A) (CharacterSystemRestriction L (wS A)) := (Sc F₁ L h₁ (rank A) 0 (wS A) 0).2.1 (isCharacterSystem_isobaric_of_hyp Ws A)
  refine S1 F F₁ d s σ η C hd F' L h₂ _ (CharacterSystemRestriction L (wS A)) tc' (by rw [e, sup_comm]) hn hr fun ψ f => ?_
  obtain ⟨Z, uZ, eZ⟩ := exists_baseChange_ind_twist Ws Sc Ar C.le h₂ e h₁ hp a₁ a₂ u f
  exact ⟨Z, uZ, by rw [eZ, mul_cS h₁ hr ψ]⟩

theorem exactInduction_descend_cyclic (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Cd : FiniteDeepCandidates) (De : DeepEx) (c : Kf) {K' : Fld} [NumberField K']
    (h₂ : c.F ≤ F') (h₃ : F' ≤ K') (h₁ : c.K ≤ K') (eL : L = K' ⊔ c.K₁) (hp : ∀ g ∈ Gal c.K, ∃ a ∈ Gal K', a⁻¹ * g ∈ Gal c.K₁)
    (a₁ : AIx c.F F') (a₂ : AIx F' K') (b₁ : BCx K' L) (b₂ : AIx c.K₁ L) : AIx c.K K' := fun B u => by
  obtain ⟨X₀, u₀, e₀⟩ := b₁ B u
  obtain ⟨X₁, u₁, e₁⟩ := b₂ X₀ u₀
  have hS := SystemInvariantPart.isCharacterSystem_ind Sc h₁ (isCharacterSystem_isobaric_of_hyp Ws B)
  have hG : GalOver c.K c.K₁ := ⟨c.D.le, fun g hg h hh => (SystemInvariantPart.conj_K₁ c hg (SystemInvariantPart.gal_anti c.D.le hh)).2 hh⟩
  have r : CharacterSystemRestriction c.K₁ (IndS c.K K' (wS B)) = wS X₁ := by
    have := ((Sc c.K K' h₁ _ 0 (wS B) 0).1 (isCharacterSystem_isobaric_of_hyp Ws B)).2.2.2.2 c.K₁ hG hp
    rw [e₁, e₀, this, ← eL]
  have hr := (Sc c.K c.K₁ c.D.le _ 0 _ 0).2.1 hS
  rw [r] at hr
  have rk := dim_eq_of_isCharacterSystem (isCharacterSystem_isobaric_of_hyp Ws X₁) hr
  refine Cd c X₁ _ (SystemInvariantPart.inv_of I Ws c u₁ hS r) (rk ▸ hS) r fun N T hl hT => ?_
  obtain ⟨ψ, f, dp⟩ := De c.F c.K c.h N T hl hT
  exact ⟨ψ, f, dp, ind_twist_ind_automorphic Ws Sc Ar c.h h₁ h₂ h₃ a₁ a₂ u f⟩

theorem exactBaseChange_descend_cyclic (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Cd : FiniteDeepCandidates) (De : DeepEx) (c : Kf) {K K₁ : Fld} [NumberField K] [NumberField K₁]
    (h : F ≤ K) (h₂ : F ≤ c.F) (e : c.K = K ⊔ c.F) (hK₁ : K ≤ K₁) (hK₂ : K₁ ≤ c.K₁) (hp : ∀ g ∈ Gal F, ∃ a ∈ Gal c.F, a⁻¹ * g ∈ Gal K)
    (a₁ : AIx F K) (a₂ : BCx F c.F) (b₁ : BCx K K₁) (b₂ : BCx K₁ c.K₁) : BCx K c.K := fun A u => by
  have h₁ : K ≤ c.K := le_of_le_of_eq le_sup_left e.symm
  obtain ⟨X₀, u₀, e₀⟩ := b₁ A u
  obtain ⟨X₁, u₁, e₁⟩ := b₂ X₀ u₀
  have hS : IsCharacterSystem c.K (rank A) (CharacterSystemRestriction c.K (wS A)) := (Sc K c.K h₁ (rank A) 0 (wS A) 0).2.1 (isCharacterSystem_isobaric_of_hyp Ws A)
  have r : CharacterSystemRestriction c.K₁ (CharacterSystemRestriction c.K (wS A)) = wS X₁ := by
    rw [e₁, e₀, WeilGroupMonotonicity.res_res c.D.le, WeilGroupMonotonicity.res_res hK₂]
  have hr := (Sc c.K c.K₁ c.D.le _ 0 _ 0).2.1 hS
  rw [r] at hr
  have rk := dim_eq_of_isCharacterSystem (isCharacterSystem_isobaric_of_hyp Ws X₁) hr
  refine Cd c X₁ _ (SystemInvariantPart.inv_of I Ws c u₁ hS r) (rk ▸ hS) r fun N T hl hT => ?_
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨N₀, l₀, le₀, -⟩ := ((Sc F K h (rank A) 0 (wS A) 0).1 (isCharacterSystem_isobaric_of_hyp Ws A)).2.2.2.1 P₀ hP₀ N hl.1
  obtain ⟨ψ, f, dp⟩ := De F K h N₀ T l₀ hT
  refine ⟨ψ.comp (inc h₁), hasFiniteLevel_comp_of_le h₁ f, fun P hP => ?_, exists_baseChange_ind_twist Ws Sc Ar h h₂ e h₁ hp a₁ a₂ u f⟩
  intro t ht t' ht' hn
  have hnK : t⁻¹ * t' ∉ Gal K := fun hk => hn (by
    rw [e, Gal_sup]; exact Subgroup.mem_inf.2 ⟨hk, (Gal c.F).mul_mem ((Gal c.F).inv_mem ht) ht'⟩)
  obtain ⟨x, hx, ne⟩ := dp P hP t (Gal_anti h₂ ht) t' (Gal_anti h₂ ht') hnK
  have hxN : x ∈ Gal N := Gal_anti le₀ hx.2
  refine ⟨x, ⟨hx.1, hxN⟩, ?_⟩
  have key : ∀ r ∈ Gal c.F, subgroupExtendByZero₃ (fun g => ((ψ.comp (inc h₁)) g : ℂ)) (r⁻¹ * x * r) = subgroupExtendByZero₃ (fun g => (ψ g : ℂ)) (r⁻¹ * x * r) := fun r hr => by
    have m : r⁻¹ * x * r ∈ Gal c.K := Gal_anti hl.2.2 (by simpa using hl.2.1.2 r⁻¹ (inv_mem hr) x hxN)
    rw [subgroupExtendByZero_of_mem₂ _ m, subgroupExtendByZero_of_mem₂ _ (Gal_anti h₁ m)]; rfl
  rw [key t ht, key t' ht']; exact ne
end SolubleTowers.SystemMackeyFormula
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SystemMackeyFormula
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence LocalLanglandsCorrespondence.mr
open SolubleTowers.N

theorem exists_mem_gal_sup_inv_mul_mem_of_Dj {F F' M K : Fld} (dj : IsDisjointOver F F' M) (h : F ≤ K) (hM : K ≤ M) : ∀ g ∈ Gal K, ∃ a ∈ Gal (K ⊔ F'), a⁻¹ * g ∈ Gal M := fun g hg => by
  obtain ⟨a, ha, hm⟩ := dj g (Gal_anti h hg)
  refine ⟨a, ?_, hm⟩
  have e : a = g * (a⁻¹ * g)⁻¹ := by group
  rw [Gal_sup]
  exact Subgroup.mem_inf.2 ⟨by rw [e]; exact (Gal K).mul_mem hg ((Gal K).inv_mem (Gal_anti hM hm)), ha⟩

theorem lat {α : Type} [Lattice α] (a b c : α) : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ (b ⊔ c) := by
  apply le_antisymm
  · exact sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_right)) le_sup_right
  · exact sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left)) le_sup_right

theorem lattice_sup_sup_sup_eq_sup_sup_sup_left {α : Type} [Lattice α] (a b c : α) : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ c) ⊔ (a ⊔ b) := by
  apply le_antisymm
  · exact sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  · exact sup_le le_sup_left (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left))

theorem gn (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Cm : Cmp) (Tf : TwF) (S1 : OneVariableTwistSeparation) (Cd : FiniteDeepCandidates) (Qa : ExactLiftsAllDegrees) (De : DeepEx) :
    ∀ (n : ℕ) (F F' M K K' : Fld) [NumberField F] [NumberField F'] [NumberField M] [NumberField K] [NumberField K'], F.relfinrank M < n →
      IsTowerOverCMField F → IsTowerOverCMField F' → F ≤ F' → SolStep F M → IsDisjointOver F F' M → F ≤ K → K ≤ M → K' = K ⊔ F' → AIx F F' → BCx F F' → AIx K K' ∧ BCx K K' := by
  intro n
  induction n with
  | zero => intro F F' M K K' _ _ _ _ _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro F F' M K K' _ _ _ _ _ hn tc tc' hF sol dj hK hM eK a b
    by_cases hFM : F = M
    · subst hFM
      have e₁ : K = F := le_antisymm hM hK
      subst e₁
      have e₂ : K' = F' := by rw [eK]; exact sup_eq_right.2 hF
      subst e₂
      exact ⟨a, b⟩
    obtain ⟨F₁, nF₁, d, s, σ, η, hd, C, sol₁, hlt⟩ := Tf.2.2.1 F M sol hFM
    have nsup : ∀ (k X : Fld) [NumberField k] [NumberField X], NumberField (k ⊔ X : Fld) := fun k X _ _ => (Tf.2.2.2.2.2.2 k X).1
    haveI n₁ : NumberField (F₁ ⊔ F' : Fld) := nsup _ _
    haveI n₂ : NumberField (M ⊔ F' : Fld) := nsup _ _
    haveI n₃ : NumberField (K ⊔ F₁ : Fld) := nsup _ _
    haveI n₄ : NumberField (K' ⊔ (F₁ ⊔ F') : Fld) := nsup _ _
    have sM : F₁ ≤ M := sol₁.1
    have hs := s_not C hd
    have hKK' : K ≤ K' := le_of_le_of_eq le_sup_left eK.symm
    have hFK' : F' ≤ K' := le_of_le_of_eq le_sup_right eK.symm
    have hK'M : K' ≤ M ⊔ F' := by rw [eK]; exact sup_le_sup_right hM F'
    have nF' : ¬ F₁ ≤ F' := fun l => hs (by
      obtain ⟨x, hx, hm⟩ := dj s C.mem
      have := mul_mem (Gal_anti l hx) (Gal_anti sM hm)
      simpa using this)
    have solF' : SolStep F' (M ⊔ F') := ((Tf.2.2.2.1 F M F' inferInstance hF sol)).1
    obtain ⟨t₀, τ₀, ts₀, C'⟩ := (Cm F F₁ d s σ η C hd F' (F₁ ⊔ F') hF (sup_comm _ _)).resolve_left nF'
    have tc₁ := totallyComplex_prime_cyclic_step C hd tc
    have tc₁' : IsTowerOverCMField (F₁ ⊔ F' : Fld) := totallyComplex_prime_cyclic_step C' hd tc'
    have hpM : ∀ X : Fld, X ≤ M → ∀ g ∈ Gal F, ∃ x ∈ Gal F', x⁻¹ * g ∈ Gal X := fun X l g hg => by
      obtain ⟨x, hx, hm⟩ := dj g hg
      exact ⟨x, hx, Gal_anti l hm⟩
    have A₁ : AIx F₁ (F₁ ⊔ F') := exactInduction_over_prime_cyclic S1 Ws Sc Ar C hd tc hF le_sup_left le_sup_right a
      (qp Qa tc' solF' le_rfl le_sup_right (sup_le_sup_right sM F')).1
    have B₁ : BCx F₁ (F₁ ⊔ F') := exactBaseChange_compositum_prime_cyclic S1 Ws Sc Ar C hd tc' hF rfl nF' (hpM F₁ sM) (qp Qa tc sol le_rfl C.le sM).1 b
    have dj₁ : IsDisjointOver F₁ (F₁ ⊔ F') M := exists_mem_gal_sup_inv_mul_mem_of_Dj dj C.le sM
    have IH : ∀ (K₂ K₂' : Fld) [NumberField K₂] [NumberField K₂'], F₁ ≤ K₂ → K₂ ≤ M → K₂' = K₂ ⊔ (F₁ ⊔ F') → AIx K₂ K₂' ∧ BCx K₂ K₂' :=
      fun K₂ K₂' _ _ l₁ l₂ e => ih F₁ (F₁ ⊔ F') M K₂ K₂' (by omega) tc₁ tc₁' le_sup_left sol₁ dj₁ l₁ l₂ e A₁ B₁
    by_cases hFK : F₁ ≤ K
    · exact IH K K' hFK hM (by rw [eK, ← sup_assoc, sup_eq_left.2 hFK])
    have hl : K ⊔ F₁ ≤ M := sup_le hM sM
    have hLM : K' ⊔ (F₁ ⊔ F') ≤ M ⊔ F' := sup_le hK'M (sup_le_sup_right sM F')
    obtain ⟨i₁, i₂⟩ := IH (K ⊔ F₁) (K' ⊔ (F₁ ⊔ F')) le_sup_right hl (by rw [eK]; exact lat K F₁ F')
    have hdK : ∀ g ∈ Gal K, ∃ x ∈ Gal K', x⁻¹ * g ∈ Gal M := by rw [eK]; exact exists_mem_gal_sup_inv_mul_mem_of_Dj dj hK hM
    constructor
    · obtain ⟨t, τ, ts, D⟩ := (Cm F F₁ d s σ η C hd K (K ⊔ F₁) hK rfl).resolve_left hFK
      let c₀ : Cfg := { F := F, M := M, F₁ := F₁, p := d, s := s, σ := σ, η := η, C := C, pp := hd, tc := tc, sol := sol, le := sM }
      let c : Kf := { toCfg := c₀, K := K, K₁ := K ⊔ F₁, h := hK, hM := hM, e := rfl, t := t, τ := τ, ts := ts, D := D }
      exact exactInduction_descend_cyclic (L := K' ⊔ (F₁ ⊔ F')) (F' := F') I Ws Sc Ar Cd De c hF hFK' hKK' (by show _ = K' ⊔ (K ⊔ F₁); rw [eK]; exact lattice_sup_sup_sup_eq_sup_sup_sup_left K F₁ F')
        (fun g hg => by
          obtain ⟨x, hx, hm⟩ := hdK g hg
          exact ⟨x, hx, Gal_anti hl hm⟩) a (qp Qa tc' solF' le_rfl hFK' hK'M).1 (qp Qa tc' solF' hFK' le_sup_left hLM).2 i₁
    · have nK' : ¬ (F₁ ⊔ F') ≤ K' := fun l => hFK (PointCocycles.le_of_gal fun g hg => by
        obtain ⟨x, hx, hm⟩ := hdK g hg
        have := mul_mem (Gal_anti (le_sup_left.trans l) hx) (Gal_anti sM hm)
        simpa using this)
      obtain ⟨t, τ, ts, D⟩ := (Cm F' (F₁ ⊔ F') d t₀ τ₀ _ C' hd K' (K' ⊔ (F₁ ⊔ F')) hFK' rfl).resolve_left nK'
      let c₀ : Cfg := { F := F', M := M ⊔ F', F₁ := F₁ ⊔ F', p := d, s := t₀, σ := τ₀, η := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF η, C := C', pp := hd, tc := tc', sol := solF', le := sup_le_sup_right sM F' }
      let c : Kf := { toCfg := c₀, K := K', K₁ := K' ⊔ (F₁ ⊔ F'), h := hFK', hM := hK'M, e := rfl, t := t, τ := τ, ts := ts, D := D }
      exact exactBaseChange_descend_cyclic (F := F) (K := K) (K₁ := K ⊔ F₁) I Ws Sc Ar Cd De c hK hF eK le_sup_left
        (sup_le (hKK'.trans le_sup_left) (le_sup_of_le_right le_sup_left)) (hpM K hM) (qp Qa tc sol le_rfl hK hM).1 b
        (qp Qa tc sol hK le_sup_left hl).2 i₂
end SolubleTowers.SystemMackeyFormula

theorem SolubleTowers.g86 (I : AutomorphicTensorProduct.In) (Ws : SolubleTowers.N.WsA) (Sc : SolubleTowers.N.SyA) (Ar : SolubleTowers.ArtinReciprocityForCharacters) (Cm : SolubleTowers.Cmp) (Tf : SolubleTowers.TwF) (S1 : SolubleTowers.N.OneVariableTwistSeparation) (Cd : SolubleTowers.N.FiniteDeepCandidates)
    (Qa : SolubleTowers.N.ExactLiftsAllDegrees) (De : SolubleTowers.N.DeepEx) : SolubleTowers.N.TotallyRealExtensionOverTowers :=
  fun F F' M K K' _ _ _ _ _ tc tc' hF sol dj hK hM eK a b =>
    SolubleTowers.SystemMackeyFormula.gn I Ws Sc Ar Cm Tf S1 Cd Qa De (F.relfinrank M + 1) F F' M K K' (Nat.lt_succ_self _) tc tc' hF sol dj hK hM eK a b
end
end
