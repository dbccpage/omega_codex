import Gln.Functoriality.AdmissibleClasses.IteratedClass.Towers
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AdmissibleClasses.Q
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N SolubleTowers.Qb
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open SolubleTowers.DeepCharacterCliffordTheory (tm p0 mx)
def GaloisSeparation : Prop := ∀ (k k₁ F K : Fld) [NumberField k] [NumberField k₁] [NumberField F] [NumberField K] (m : ℕ) (Θ : PrimeIndexedFunctionSystem),
  k ≤ F → GalOver k k₁ → K = F ⊔ k₁ → Tr F K → IsCharacterSystem K m Θ →
  (∀ ψ : Gal k₁ →* ℂˣ, HasFiniteLevel₅ ψ → ∃ Z : Isob F, AutomorphicTensorProduct.Unit Z ∧ wS Z = IndS F K (Θ * cS k₁ ψ)) → ∃ X : Isob K, AutomorphicTensorProduct.Unit X ∧ wS X = Θ
def MixUp : Prop := ∀ (k k' M M' : Fld) [NumberField k] [NumberField k'] [NumberField M] [NumberField M'],
  k ≤ k' → GalOver k M → M' = M ⊔ k' → IsDisjointOver k k' M → Tr k k' → Tr k M → Tr k' M' → Tr M M'
theorem multiplicity_one_of_split_places₂ (SM : StrongMultiplicityOneCoprime) {k k₁ K : Fld} [NumberField k] [NumberField k₁] [NumberField K] (g : GalOver k k₁) (h₁ : k₁ ≤ K) (A B : Isob K)
    (h : ∀ᶠ w in cofinite, Dec (pP w) ⊓ Gal k ≤ Gal k₁ → satI A w = satI B w) : A = B := by
  have hkK : k ≤ K := g.1.trans h₁
  have nm : ((Gal k₁).subgroupOf (Gal k)).Normal := ⟨fun n hn t => g.2 t t.2 n hn⟩
  have i0 : ((Gal k₁).subgroupOf (Gal k)).index ≠ 0 := fun e => (relfinrank_eq g.1).2 ((relfinrank_eq g.1).1.trans e)
  refine SM K _ (Nat.pos_of_ne_zero i0) A B ?_
  filter_upwards [h, ram (K := K) K inferInstance] with x a hI cop
  refine a ?_
  haveI hQ : (pP x).IsMaximal := pm x
  have eQ : (pP x).under (𝓞 K) = x.asIdeal := (ptV K x).ov
  have uk : (pP x).under (𝓞 k) = (und hkK x).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ
  obtain ⟨φ₁, hφ₁⟩ := exists_frob k (pP x)
  obtain ⟨φ₂, hφ₂⟩ := exists_frob K (pP x)
  obtain ⟨ψ, eψ⟩ : ∃ ψ : Gal k, (ψ : G) = φ₁ := ⟨⟨φ₁, hφ₁.1⟩, rfl⟩
  subst eψ
  have qF := SolubleTowers.ImaginaryQuadraticFields.residueCard_eq_pow_inertiaDeg hkK (pP x) _ x uk eQ
  have hdeg : IsDeg k (pP x) φ₂ ((fd hkK x : ℤ) * 1) := isDeg_sub hkK qF (frob_iff.1 hφ₂)
  have m1 := ((isDeg_iff hφ₁).1 hdeg)
  have hF : (ψ : G) ^ fd hkK x ∈ Gal k₁ := by
    have m2 := hI m1.1
    have e : (ψ : G) ^ fd hkK x = φ₂ * (((ψ : G) ^ ((fd hkK x : ℤ) * 1))⁻¹ * φ₂)⁻¹ := by
      rw [mul_one, zpow_natCast]; group
    rw [e]
    exact Gal_anti h₁ (mul_mem hφ₂.1 (inv_mem m2))
  have hD : (ψ : G) ^ ((Gal k₁).subgroupOf (Gal k)).index ∈ Gal k₁ := Subgroup.pow_index_mem ((Gal k₁).subgroupOf (Gal k)) ψ
  have e : fQ x = fd (rationals_le k) (und hkK x) * fd hkK x := BaseChangeAndInduction.fd_trans (rationals_le k) hkK x
  rw [e] at cop
  exact SolubleTowers.ImaginaryQuadraticFields.cof_good g.1 ψ hφ₁ (inf_le_left.trans (hI.trans (Gal_anti h₁))) hF hD (Nat.Coprime.coprime_mul_left cop) g
theorem galoisSeparation_of_multiplicityOne (SM : StrongMultiplicityOneCoprime) : GaloisSeparation := by
  have I := SolubleTowers.M.I
  have Z := SolubleTowers.M.Z
  have WS := SolubleTowers.M.ws
  have SY := SolubleTowers.N.syA
  have hA := SolubleTowers.art
  intro k k₁ F K _ _ _ _ m Θ hF g eK ⟨ai, bc⟩ hΘ H
  have s : FourFieldConfiguration k k₁ F K := ⟨hF, g, eK ▸ le_sup_left, eK ▸ le_sup_right, fun g a b => eK ▸ mem_Gal_sup.2 ⟨a, b⟩⟩
  have sy : ∀ {n} {Ω : PrimeIndexedFunctionSystem} (ψ : FiniteLevelCharacters k₁), IsCharacterSystem K n Ω → IsCharacterSystem K (n * 1) (Ω * cS k₁ ψ.1) := fun ψ h => by
    rw [res_cS s.h1 h]; exact SystemInvariantPart.isCharacterSystem_mul SY h ((SY K K le_rfl 0 0 0 0).2.2.1 _ (hasFiniteLevel_restrict_of_le s.h1 ψ.2))
  have ex : ∀ ψ : FiniteLevelCharacters k₁, ∃ S : Isob K, AutomorphicTensorProduct.Unit S ∧ wS S = IndS F K (Θ * cS k₁ ψ.1) := fun ψ => by
    obtain ⟨Y, u, e⟩ := H ψ.1 ψ.2
    obtain ⟨S, uS, eS⟩ := bc Y u
    exact ⟨S, uS, by rw [eS, e, res_ind s.gal (sy ψ hΘ)]⟩
  choose S uS e using ex
  have sm := multiplicity_one_of_split_places₂ SM g s.h1
  obtain ⟨X, le, hX⟩ := core I Z WS hA SY SolubleTowers.algebraicTwistSeparation_holds SolubleTowers.Sh.xG s hΘ sm S e
  have uX : AutomorphicTensorProduct.Unit X := fun π m => uS 1 π (Multiset.mem_of_le le m)
  have sX := (WS K X 0).1
  refine ⟨X, uX, funext fun P => ?_⟩
  by_cases hP : P.IsMaximal
  swap; · rw [hΘ.2.1 P hP, sX.2.1 P hP]
  obtain ⟨N₁, L₁, -, l₁⟩ := ((SY F K s.hK m 0 Θ 0).1 hΘ).2.2.2.1 P hP K inferInstance
  obtain ⟨N₂, L₂, le₂, l₂⟩ := ((SY F K s.hK _ 0 _ 0).1 sX).2.2.2.1 P hP N₁ L₁.1
  have := L₂.1
  obtain ⟨N, fd, le₃, nr⟩ := exists_normal N₂
  have KN : K ≤ N := L₂.2.2.trans le₃
  obtain ⟨ψ, f, D⟩ := SolubleTowers.M.de k k₁ g.1 N {P} ⟨fd, ⟨hF.trans (s.hK.trans KN), fun g _ => nr g⟩, s.h1.trans KN⟩ (by simpa using hP)
  have f' := hasFiniteLevel_restrict_of_le s.h1 f
  have D' : Deep F N (ψ.comp (inc s.h1)) P := fun t ht t' ht' n => by
    obtain ⟨u, hu, ne⟩ := D P (by simp) t (Gal_anti hF ht) t' (Gal_anti hF ht') fun c => n (s.sup _ (mul_mem (inv_mem ht) ht') c)
    have a := inv_conj_mem_gal s.gal ht u (Gal_anti KN hu.2)
    have b := inv_conj_mem_gal s.gal ht' u (Gal_anti KN hu.2)
    rw [subgroupExtendByZero_of_mem₂ _ (Gal_anti s.h1 a), subgroupExtendByZero_of_mem₂ _ (Gal_anti s.h1 b)] at ne
    exact ⟨u, hu, by rw [subgroupExtendByZero_of_mem₂ _ a, subgroupExtendByZero_of_mem₂ _ b]; exact ne⟩
  obtain ⟨μ, art, fo⟩ := (hA K).1 _ f'
  obtain ⟨A, uA, eA⟩ := ai _ (CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo) uX)
  obtain ⟨B, uB, eB⟩ := bc A uA
  rw [eA, (WS K X 0).2.2.2.1 _ μ f' art, ← res_cS s.h1 sX, res_ind s.gal (sy ⟨ψ, f⟩ sX)] at eB
  have BS : B = S ⟨ψ, f⟩ := sm _ _ (by
    filter_upwards [SolubleTowers.Qb.eventually_good_of_split I Z s hΘ (S 1) (e 1), ev_sph I Z WS B, ev_sph I Z WS (S ⟨ψ, f⟩)] with w g u1 u2 sp
    have E : wS B (pP w) = wS (S ⟨ψ, f⟩) (pP w) := by
      rw [eB, e, ind_eq s sX (pm w) ⟨ψ, f⟩, ind_eq s hΘ (pm w)]
      refine Finset.sum_congr rfl fun i _ => congrArg (· * _) (funext fun x => ?_)
      exact congrFun (hX _ (mx (pm w) _) (good_prime_gal_smul s (g sp) (inv_mem i.out.2))) _
    exact Ur_unique (pm w) u1 (E ▸ u2))
  rw [BS, e, res_cS s.h1 sX, res_cS s.h1 hΘ] at eB
  simpa using (DeepCharacterCliffordTheory.cliffU F K s.hK N _ P _ _ Θ (wS X) ⟨fd, ⟨s.hK.trans KN, fun g _ => nr g⟩, KN⟩ f' hP D' hΘ sX
    (SystemInvariantPart.lev_mono (le₂.trans le₃) l₁) (SystemInvariantPart.lev_mono le₃ l₂) (congrFun eB P) 1 (one_mem _)).symm
theorem mixUp (S : GaloisSeparation) : MixUp := by
  have Ws := SolubleTowers.M.ws
  have Sc := SolubleTowers.N.syA
  intro k k' M M' _ _ _ _ h g e dj a b c
  have h₁ : M ≤ M' := e ▸ le_sup_left
  have h₂ : k' ≤ M' := e ▸ le_sup_right
  refine ⟨fun B u => ?_, fun A u => ?_⟩
  · exact S k M k M _ (IndS M M' (wS B)) le_rfl g (sup_eq_right.2 g.1).symm b (SystemInvariantPart.isCharacterSystem_ind Sc h₁ (SystemMackeyFormula.isCharacterSystem_isobaric_of_hyp Ws B))
      fun ψ f => SystemMackeyFormula.ind_twist_ind_automorphic Ws Sc SolubleTowers.art g.1 h₁ h h₂ a.1 c.1 u f
  · have hr : IsCharacterSystem M' (rank A) (CharacterSystemRestriction M' (wS A)) := (Sc M M' h₁ (rank A) 0 (wS A) 0).2.1 (SystemMackeyFormula.isCharacterSystem_isobaric_of_hyp Ws A)
    refine S k M k' M' _ (CharacterSystemRestriction M' (wS A)) h g (by rw [e, sup_comm]) c hr fun ψ f => ?_
    obtain ⟨Z, uZ, eZ⟩ := SystemMackeyFormula.exists_baseChange_ind_twist Ws Sc SolubleTowers.art g.1 h e h₁ dj b.1 a.2 u f
    exact ⟨Z, uZ, by rw [eZ, SystemMackeyFormula.mul_cS h₁ hr ψ]⟩
end AdmissibleClasses.Q
