import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NoSelfTwists
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneGlobalArgument
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem mx (s : G) {P : Ideal Zb} (h : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
theorem mx' (s : G) {P : Ideal Zb} (h : ¬ P.IsMaximal) : ¬ (s • P).IsMaximal := fun m => h (by
  have := mx s⁻¹ m; rwa [inv_smul_smul] at this)
theorem weilGroup_le_galoisGroup (K : Fld) (P : Ideal Zb) : WW K P ≤ Gal K := (Subgroup.closure_le _).2 fun _ h => h.1
theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := IntermediateField.fixingSubgroup_le h
section
variable {K L : Fld} [NumberField K] [NumberField L] {P : Ideal Zb}
theorem weilGroup_sub (h : K ≤ L) (hP : P.IsMaximal) : WW L P = WW K P ⊓ Gal L := (weil.sub (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt L P hP) ⟨h, rfl⟩).1
theorem conj_mem_weilGroup_iff₂ {t : G} (ht : t ∈ Gal K) (hP : P.IsMaximal) (g : G) : t * g * t⁻¹ ∈ WW K (t • P) ↔ g ∈ WW K P := by
  have := (weil.conj (PolarisedDeformation.pt K P hP) t (t * g * t⁻¹) ht).1
  have e : t⁻¹ * (t * g * t⁻¹) * t = g := by group
  rw [e] at this; exact this
theorem weilSystem_injective_on_unitary (I : AutomorphicTensorProduct.In) (Ws : WsA) {A B : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (h : wS A = wS B) : A = B := by
  refine I.smo K A B uA uB ?_
  filter_upwards [sph_ev I A, sph_ev I B] with v a b
  rw [TensorLocalData.isobaric_satake_eq_map_support I A v a, TensorLocalData.isobaric_satake_eq_map_support I B v b]
  have e : (PolarisedDeformation.pt K _ (ptV K v).max).v = v := IsDedekindDomain.HeightOneSpectrum.ext (ptV K v).ov
  have := ((Ws K A B).2.2.2.2.2.1 _ (ptV K v).max).1 (congrFun h _)
  rw [e] at this; rw [this]
theorem cS_mem (ψ : Gal K →* ℂˣ) (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) : cS K ψ P g = ψ ⟨g, weilGroup_le_galoisGroup K P hg⟩ := by
  simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, weilGroup_le_galoisGroup K P hg]
theorem cS_not (ψ : Gal K →* ℂˣ) {g : G} (hg : g ∉ WW K P) : cS K ψ P g = 0 := by
  by_cases hP : P.IsMaximal <;> simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem charSystem_of_not_isMaximal (ψ : Gal K →* ℂˣ) (hP : ¬ P.IsMaximal) : cS K ψ P = 0 := by simp [cS, hP]
theorem cS_mul (a b : Gal K →* ℂˣ) : cS K (a * b) = cS K a * cS K b := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp [cS_mem _ hP hg]
    · simp [cS_not _ hg]
  · simp [charSystem_of_not_isMaximal _ hP]
theorem heckeSystem_eq_charSystem (Ar : ArtinReciprocityForCharacters) {ψ : Gal K →* ℂˣ} {η : Hecke K} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ η) : LocalLanglandsCorrespondence.hq η = cS K ψ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · rw [cS_mem ψ hP hg]
      have := ((Ar K).2.2 ψ η f a).2 P hP ⟨g, weilGroup_le_galoisGroup K P hg⟩ ⟨g, hg⟩ rfl
      rw [this, LocalLanglandsCorrespondence.hq, dif_pos hP, chQ, subgroupExtendByZero₃, dif_pos (show g ∈ (PolarisedDeformation.pt K P hP).W from hg)]; rfl
    · rw [cS_not ψ hg, LocalLanglandsCorrespondence.mr.heckeLocalChar_eq_zero_of_not_mem η hg]
  · simp [LocalLanglandsCorrespondence.hq, hP, cS]
theorem resSystem_map_mul (a b : PrimeIndexedFunctionSystem) : CharacterSystemRestriction K (a * b) = CharacterSystemRestriction K a * CharacterSystemRestriction K b := by
  funext P g
  by_cases h : g ∈ WW K P <;> simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, h]
theorem resSystem_heckeSystem_eq_compNorm (h : K ≤ L) (η : Hecke K) : CharacterSystemRestriction L (LocalLanglandsCorrespondence.hq η) = LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) :=
  funext fun P => LocalLanglandsCorrespondence.mr.restrict_heckeLocalChar_eq_compNorm LocalLanglandsCorrespondence.galA h η P
theorem resSystem_charSystem_eq_comp (h : K ≤ L) (e : Gal K →* ℂˣ) : CharacterSystemRestriction L (cS K e) = cS L (e.comp (inc h)) := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW L P
    · have hg' : g ∈ WW K P := by rw [weilGroup_sub h hP] at hg; exact hg.1
      have : CharacterSystemRestriction L (cS K e) P g = cS K e P g := by simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
      rw [this, cS_mem _ hP hg, cS_mem _ hP hg']; rfl
    · rw [cS_not _ hg]; simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · rw [charSystem_of_not_isMaximal _ hP]; simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, charSystem_of_not_isMaximal e hP]
end
theorem hasFiniteLevel_monoidHom_mul {H : Subgroup G} {A : Type} [CommMonoid A] {a b : H →* A} (ha : HasFiniteLevel₅ a) (hb : HasFiniteLevel₅ b) : HasFiniteLevel₅ (a * b) := by
  obtain ⟨N, f, h⟩ := ha
  obtain ⟨N', f', h'⟩ := hb
  refine ⟨N ⊔ N', inferInstance, fun g hg => ?_⟩
  rw [MonoidHom.mul_apply, h g (gal_anti le_sup_left hg), h' g (gal_anti le_sup_right hg), one_mul]
theorem hasFiniteLevel_monoidHom_inv {H : Subgroup G} {A : Type} [CommGroup A] {a : H →* A} (ha : HasFiniteLevel₅ a) : HasFiniteLevel₅ a⁻¹ := by
  obtain ⟨N, f, h⟩ := ha
  exact ⟨N, f, fun g hg => by rw [MonoidHom.inv_apply, h g hg, inv_one]⟩
theorem hasFiniteLevel_monoidHom_pow {H : Subgroup G} {A : Type} [CommMonoid A] {a : H →* A} (ha : HasFiniteLevel₅ a) (j : ℕ) : HasFiniteLevel₅ (a ^ j) := by
  obtain ⟨N, f, h⟩ := ha
  exact ⟨N, f, fun g hg => by rw [MonoidHom.pow_apply, h g hg, one_pow]⟩
def HasCofinalGaloisLevels (F : Fld) (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) : Prop := ∀ N₀ : Fld, FiniteDimensional ℚ N₀ →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver F N ∧ N₀ ≤ N ∧ LevAt F N Θ P
theorem lev_mono {F N N' : Fld} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (h : N ≤ N') (l : LevAt F N Θ P) : LevAt F N' Θ P :=
  fun t ht u hu g => l t ht u ⟨hu.1, gal_anti h hu.2⟩ g
theorem exists_common_level_of_forall {F : Fld} (X : Finset (PrimeIndexedFunctionSystem × Ideal Zb)) (h : ∀ x ∈ X, HasCofinalGaloisLevels F x.1 x.2) (N₀ : Fld) (f : FiniteDimensional ℚ N₀)
    (g : GalOver F N₀) : ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver F N ∧ N₀ ≤ N ∧ ∀ x ∈ X, LevAt F N x.1 x.2 := by
  induction X using Finset.induction_on with
  | empty => exact ⟨N₀, f, g, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, f₁, g₁, l₁, e₁⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨N', f₂, g₂, l₂, e₂⟩ := h a (Finset.mem_insert_self _ _) N f₁
    refine ⟨N', f₂, g₂, l₁.trans l₂, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact e₂
    · exact lev_mono l₂ (e₁ x hx)
theorem hasLevel_of_characterSystem_isMaximal (Sc : SyA) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hΘ : IsCharacterSystem K m Θ) {P : Ideal Zb}
    (hP : P.IsMaximal) : HasCofinalGaloisLevels F Θ P := fun N₀ f => by
  obtain ⟨N, l, le, lev⟩ := ((Sc F K h m 0 Θ 0).1 hΘ).2.2.2.1 P hP N₀ f
  exact ⟨N, l.1, l.2.1, le, lev⟩
theorem gal_over {F M : Fld} (s : SolStep F M) : GalOver F M := by
  obtain ⟨a, b, n, -⟩ := s
  exact ⟨a, fun g hg h hh => n.conj_mem ⟨h, gal_anti a hh⟩ hh ⟨g, hg⟩⟩
theorem invariantPart_uq {N N' : Fld} {P : Ideal Zb} {θ a b : G → ℂ} (ha : InvPart N P θ a) (hb : InvPart N P θ b) (f : FiniteDimensional ℚ N')
    (go : GalOver N N') (lev : ∀ u ∈ Ine P ⊓ Gal N', ∀ g, θ (g * u) = θ g) : a = b := by
  have : (Gal N').FiniteIndex := gal_fi f
  have nz : (Ine P ⊓ Gal N').relIndex (Ine P ⊓ Gal N) ≠ 0 := by
    have e : Ine P ⊓ Gal N' = (Ine P ⊓ Gal N) ⊓ Gal N' := by
      rw [inf_assoc, inf_eq_right.2 (gal_anti go.1)]
    rw [e, Subgroup.inf_relIndex_left]
    exact Subgroup.FiniteIndex.index_ne_zero (H := (Gal N').subgroupOf _)
  funext g
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 nz) ((ha N' f go lev g).trans (hb N' f go lev g).symm)
theorem invariantPart_sys (Sc : SyA) {F N : Fld} [NumberField F] {m : ℕ} {θ : PrimeIndexedFunctionSystem} (hθ : IsCharacterSystem F m θ) (f : FiniteDimensional ℚ N) (hN : GalOver F N)
    {P : Ideal Zb} (hP : P.IsMaximal) {a b : G → ℂ} (ha : InvPart N P (θ P) a) (hb : InvPart N P (θ P) b) : a = b := by
  obtain ⟨N', f', g', l, e⟩ := hasLevel_of_characterSystem_isMaximal Sc le_rfl hθ hP N f
  refine invariantPart_uq ha hb f' ⟨l, fun g hg h hh => g'.2 g (gal_anti hN.1 hg) h hh⟩ fun u hu g => ?_
  have := e 1 (one_mem _) u (by simpa using hu) g
  simpa using this
theorem exists_system_eq_of_forall_finset_primes {ι : Type} (D : Set ι) (fD : D.Finite) (f : ι → PrimeIndexedFunctionSystem) (Ω : PrimeIndexedFunctionSystem)
    (h : ∀ T : Finset (Ideal Zb), T.Nonempty → (∀ P ∈ T, P.IsMaximal) → ∃ i ∈ D, ∀ P ∈ T, f i P = Ω P) :
    ∃ i ∈ D, ∀ P, P.IsMaximal → f i P = Ω P := by
  by_contra hn
  push Not at hn
  choose! Q hQ hQ' using hn
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨i, hi, e⟩ := h (insert P₀ (fD.toFinset.image Q)) ⟨P₀, by simp⟩ (fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact hP₀
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hP
      exact hQ i (fD.mem_toFinset.1 hi))
  exact hQ' i hi (e _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, fD.mem_toFinset.2 hi, rfl⟩)))
end SystemCharacterLevels
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem finiteLevel_mk {F K K₁ : Fld} [NumberField F] [NumberField K] [NumberField K₁] {S : Isob K₁} {Θ : PrimeIndexedFunctionSystem} (a : IsCharacterSystem K (rank S) Θ)
    (b : CharacterSystemRestriction K₁ Θ = wS S) (c : ∀ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ → ∃ y : Isob F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS F K (Θ * cS K ψ)) : N.IsFlatSystem F K K₁ S Θ :=
  And.intro a (And.intro b c)
theorem unitary_of_isOfFinOrder_heckeChar {K : Fld} [NumberField K] {η : Hecke K} (h : IsOfFinOrder η.χ) : UH η := fun a => by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  have : (η.χ a : ℂ) ^ n = 1 := by
    have := congrArg (fun f => ((f a : ℂˣ) : ℂ)) e
    simpa using this
  exact Complex.norm_eq_one_of_pow_eq_one this hn.ne'
theorem exists_artin_heckeChar_of_hasFiniteLevel (Ar : ArtinReciprocityForCharacters) {K : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : ∃ μ : Hecke K, AutomorphicRepresentationsGL.IsArt ψ μ ∧ UH μ := by
  obtain ⟨η, a, o⟩ := (Ar K).1 ψ f
  exact ⟨η, a, unitary_of_isOfFinOrder_heckeChar o⟩
theorem isCharacterSystem_mul_dim_mul (Sc : SyA) {K : Fld} [NumberField K] {m m' : ℕ} {Θ Θ' : PrimeIndexedFunctionSystem} (a : IsCharacterSystem K m Θ) (b : IsCharacterSystem K m' Θ') : IsCharacterSystem K (m * m') (Θ * Θ') :=
  (((Sc K K le_rfl m m' Θ Θ').1 a).2.2.1 b).2.1
theorem isCharacterSystem_one_charSystem (Sc : SyA) {K : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : IsCharacterSystem K 1 (cS K ψ) :=
  (Sc K K le_rfl 0 0 0 0).2.2.1 ψ f
theorem isCharacterSystem_ind_relfinrank (Sc : SyA) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (a : IsCharacterSystem K m Θ) :
    IsCharacterSystem F (m * F.relfinrank K) (IndS F K Θ) := ((Sc F K h m 0 Θ 0).1 a).1
theorem w_tw (Ws : WsA) {K : Fld} [NumberField K] (η : Hecke K) (A : Isob K) : wS (twI η A) = wS A * LocalLanglandsCorrespondence.hq η := ((Ws K A A).2.2.2.2.1 η).1
theorem w_one (Ws : WsA) {K : Fld} [NumberField K] (η : Hecke K) : wS (CMBaseChange.heckeCharIsobaric η) = LocalLanglandsCorrespondence.hq η := ((Ws K 0 0).2.2.2.2.1 η).2
theorem rank_w (Ws : WsA) {K : Fld} [NumberField K] (A : Isob K) {P : Ideal Zb} (hP : P.IsMaximal) : wS A P 1 = rank A :=
  ((LocalLanglandsCorrespondence.galA _ _ 0 _ 0).1 ((Ws K A A).1.1 P hP)).1
theorem tw_mk (c : Kf) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (a : AutomorphicRepresentationsGL.IsArt ψ μ) (S : Isob c.K₁) :
    c.IsArtinTwist ψ S (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S) := Exists.intro μ (And.intro a rfl)
theorem Fl_twist_of_isArt (Ar : ArtinReciprocityForCharacters) (Ws : WsA) (Sc : SyA) (c : Kf) {S : Isob c.K₁} {Θ : PrimeIndexedFunctionSystem} {χ : Gal c.K →* ℂˣ} {μ : Hecke c.K}
    (fl : c.IsFlatSystemOf S Θ) (f : HasFiniteLevel₅ χ) (a : AutomorphicRepresentationsGL.IsArt χ μ) : c.IsFlatSystemOf (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S) (Θ * cS c.K χ) := by
  refine finiteLevel_mk ?_ ?_ fun ψ hψ => ?_
  · rw [CuspFormLocalComponents₂.rank_isobaricTwist]
    have := isCharacterSystem_mul_dim_mul Sc fl.1 (isCharacterSystem_one_charSystem Sc f)
    rwa [mul_one] at this
  · rw [resSystem_map_mul, fl.2.1, ← heckeSystem_eq_charSystem Ar f a, resSystem_heckeSystem_eq_compNorm c.D.le, w_tw Ws]
  · obtain ⟨y, uy, wy⟩ := fl.2.2 (χ * ψ) (hasFiniteLevel_monoidHom_mul f hψ)
    exact ⟨y, uy, by rw [wy, cS_mul, mul_assoc]⟩
theorem conj_K₁ (c : Kf) {t g : G} (ht : t ∈ Gal c.K) (hg : g ∈ Gal c.K) : t * g * t⁻¹ ∈ Gal c.K₁ ↔ g ∈ Gal c.K₁ := by
  obtain ⟨χ, hχ, -⟩ := c.D.eta
  have m : t * g * t⁻¹ ∈ Gal c.K := mul_mem (mul_mem ht hg) (inv_mem ht)
  rw [← hχ ⟨_, m⟩, ← hχ ⟨g, hg⟩]
  have e : (⟨_, m⟩ : Gal c.K) = ⟨t, ht⟩ * ⟨g, hg⟩ * ⟨t, ht⟩⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, mul_comm (χ ⟨t, ht⟩), mul_inv_cancel_right]
theorem inv_of (I : AutomorphicTensorProduct.In) (Ws : WsA) (c : Kf) {S₁ : Isob c.K₁} (u : AutomorphicTensorProduct.Unit S₁) {m : ℕ} {Ω : PrimeIndexedFunctionSystem} (hΩ : IsCharacterSystem c.K m Ω)
    (r : CharacterSystemRestriction c.K₁ Ω = wS S₁) : c.Inv S₁ := by
  refine And.intro u (weilSystem_injective_on_unitary I Ws (unitary_galoisConj u _) u ?_)
  funext P g
  rw [(Ws _ S₁ S₁).2.2.2.2.2.2 c.t c.τ c.D.res P g, ← r]
  have ht : c.t ∈ Gal c.K := c.D.mem
  by_cases hP : P.IsMaximal
  · have key : c.t * g * c.t⁻¹ ∈ WW c.K₁ (c.t • P) ↔ g ∈ WW c.K₁ P := by
      rw [weilGroup_sub c.D.le (mx _ hP), weilGroup_sub c.D.le hP]
      constructor
      · rintro ⟨a, b⟩
        have a' := (conj_mem_weilGroup_iff₂ ht hP g).1 a
        exact ⟨a', (conj_K₁ c ht (weilGroup_le_galoisGroup _ _ a')).1 b⟩
      · rintro ⟨a, b⟩
        exact ⟨(conj_mem_weilGroup_iff₂ ht hP g).2 a, (conj_K₁ c ht (weilGroup_le_galoisGroup _ _ a)).2 b⟩
    by_cases hg : g ∈ WW c.K₁ P
    · have := hΩ.2.2 c.t ht P g
      simpa [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, key.2 hg] using this
    · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, mt key.1 hg]
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hΩ.2.1 P hP, hΩ.2.1 _ (mx' c.t hP)]
end SystemCharacterLevels
open SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem SystemCharacterLevels.gMul0 (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (De : DeepEx) (Iu : InvariantsOfInductionProduct) : GMul := by
  intro n Q c hc fin dg fd S S' B Θ Θ' iS iS' tS flS flS' xB
  have sS := (Ws _ S S).1
  refine finiteLevel_mk ?_ ?_ fun χ hχ => ?_
  · obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
    have r : rank B = rank S * rank S' := by
      have := congrFun (congrFun xB.2 P₀) 1
      rw [Pi.mul_apply, Pi.mul_apply, rank_w Ws _ hP₀, rank_w Ws _ hP₀, rank_w Ws _ hP₀] at this
      exact_mod_cast this
    rw [r]; exact isCharacterSystem_mul_dim_mul Sc flS.1 flS'.1
  · rw [resSystem_map_mul, flS.2.1, flS'.2.1, xB.2]
  obtain ⟨μ, aμ, uμ⟩ := exists_artin_heckeChar_of_hasFiniteLevel Ar hχ
  have uN := LocalLanglandsCorrespondence.mr.unitary_heckeCharCompNorm₂ c.D.le uμ
  have flχ := Fl_twist_of_isArt Ar Ws Sc c flS hχ aμ
  have uSχ : AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S) := CuspFormLocalComponents₂.unitary_isobaricTwist uN iS.1
  have iSχ := inv_of I Ws c uSχ flχ.1 flχ.2.1
  have xχ : IsExactTensor (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S) S' (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) B) := And.intro (CuspFormLocalComponents₂.unitary_isobaricTwist uN xB.1)
    (by rw [w_tw Ws, w_tw Ws, xB.2, mul_right_comm])
  generalize hSχ : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S = Sχ at flχ uSχ iSχ xχ
  generalize hBχ : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) B = Bχ at xχ
  have sΩ := flχ.1
  have sΘ' := flS'.1
  generalize hΩ : Θ * cS c.K χ = Ω at flχ sΩ
  have sI := isCharacterSystem_ind_relfinrank Sc c.h (isCharacterSystem_mul_dim_mul Sc sΩ sΘ')
  have e0 : (Θ * Θ') * cS c.K χ = Ω * Θ' := by rw [← hΩ, mul_right_comm]
  rw [e0]
  have hFK₁ : c.F ≤ c.K₁ := c.h.trans c.D.le
  have hp : ∀ T : Finset (Ideal Zb), T.Nonempty → (∀ P ∈ T, P.IsMaximal) → ∃ i ∈ {y | c.IsInductionDescent Bχ y}, ∀ P ∈ T, wS i P = IndS c.F c.K (Ω * Θ') P := by
    intro T Tne Tm
    obtain ⟨N, fN, gN, lN, eN⟩ := exists_common_level_of_forall (({wS Sχ, wS S', Ω, Θ'} : Finset PrimeIndexedFunctionSystem) ×ˢ T) (by
      rintro ⟨θ, P⟩ hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      have mP : P.IsMaximal := Tm P h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h1 | h1 | h1 | h1 <;> subst h1
      · exact hasLevel_of_characterSystem_isMaximal Sc hFK₁ (Ws _ Sχ Sχ).1 mP
      · exact hasLevel_of_characterSystem_isMaximal Sc hFK₁ (Ws _ S' S').1 mP
      · exact hasLevel_of_characterSystem_isMaximal Sc c.h sΩ mP
      · exact hasLevel_of_characterSystem_isMaximal Sc c.h sΘ' mP) c.M c.sol.2.1 (gal_over c.sol)
    have lF : ∀ θ ∈ ({wS Sχ, wS S', Ω, Θ'} : Finset PrimeIndexedFunctionSystem), ∀ P ∈ T, LevAt c.F N θ P := fun θ hθ P hP =>
      eN (θ, P) (Finset.mem_product.2 ⟨hθ, hP⟩)
    have lM : Lvl c.F c.M N := And.intro fN (And.intro gN lN)
    have lK : Lvl c.F c.K N := And.intro fN (And.intro gN (c.hM.trans lN))
    obtain ⟨ψ, fψ, dψ⟩ := De c.F c.K c.h N T lK Tm
    obtain ⟨μ₁, a₁, -⟩ := exists_artin_heckeChar_of_hasFiniteLevel Ar fψ
    obtain ⟨μ₂, a₂, -⟩ := exists_artin_heckeChar_of_hasFiniteLevel Ar (hasFiniteLevel_monoidHom_inv fψ)
    obtain ⟨y₁, u₁, w₁⟩ := flχ.2.2 ψ fψ
    obtain ⟨y₂, u₂, w₂⟩ := flS'.2.2 ψ⁻¹ (hasFiniteLevel_monoidHom_inv fψ)
    have d₁ := fd Sχ _ Ω ψ y₁ uSχ flχ fψ (tw_mk c a₁ Sχ) u₁ w₁
    have d₂ := fd S' _ Θ' ψ⁻¹ y₂ iS'.1 flS' (hasFiniteLevel_monoidHom_inv fψ) (tw_mk c a₂ S') u₂ w₂
    obtain ⟨Z, dZ, iZ⟩ := dg Sχ S' _ _ Bχ y₁ y₂ T N ψ iSχ iS' tS Tne lM fψ
      (fun P hP => ⟨Tm P hP, dψ P hP, lF _ (by simp) P hP, lF _ (by simp) P hP⟩) (tw_mk c a₁ Sχ) (tw_mk c a₂ S') d₁ d₂ xχ
    refine ⟨Z, dZ, fun P hP => ?_⟩
    have i2 := Iu c.F c.K c.h N ψ P _ _ Ω Θ' lK fψ (Tm P hP) (dψ P hP) sΩ sΘ' (lF _ (by simp) P hP) (lF _ (by simp) P hP)
    rw [← w₁, ← w₂] at i2
    exact invariantPart_sys Sc (θ := wS y₁ * wS y₂) (isCharacterSystem_mul_dim_mul Sc (Ws _ y₁ y₁).1 (Ws _ y₂ y₂).1) fN gN (Tm P hP) (iZ P hP) i2
  obtain ⟨Z, hZ, e⟩ := exists_system_eq_of_forall_finset_primes {y | c.IsInductionDescent Bχ y} (fin.1 Bχ) (fun Z => wS Z) (IndS c.F c.K (Ω * Θ')) hp
  refine ⟨Z, (show c.IsInductionDescent Bχ Z from hZ).1, ?_⟩
  funext P
  by_cases hP : P.IsMaximal
  · exact e P hP
  · rw [(Ws _ Z Z).1.2.1 P hP, sI.2.1 P hP]
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {K : Fld} [NumberField K]
theorem hecke_eq_of_char_eq {a b : Hecke K} (h : a.χ = b.χ) : a = b := by
  cases a; cases b; cases h; rfl
theorem hecke_pow0 (η : Hecke K) : η.pow ((0 : ℕ) : ℤ) = Hecke.one K := hecke_eq_of_char_eq (MonoidHom.ext fun a => by
  show (η.χ ^ (((0 : ℕ) : ℤ))) a = 1
  rw [MonoidHom.zpow_apply]; simp)
theorem hecke_pows (η : Hecke K) (j : ℕ) : η.pow ((j + 1 : ℕ) : ℤ) = (η.pow (j : ℤ)).mul η := hecke_eq_of_char_eq (MonoidHom.ext fun a => by
  show (η.χ ^ (((j + 1 : ℕ) : ℤ))) a = (η.χ ^ ((j : ℤ)) * η.χ) a
  rw [MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.zpow_apply, zpow_natCast, zpow_natCast, pow_succ])
theorem heckeSystem_map_mul (a b : Hecke K) : LocalLanglandsCorrespondence.hq (a.mul b) = LocalLanglandsCorrespondence.hq a * LocalLanglandsCorrespondence.hq b :=
  funext fun P => funext fun g => LocalLanglandsCorrespondence.mr.heckeLocalChar_mul_apply a b P g
theorem heckeSystem_one_of_mem_weilGroup {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) : LocalLanglandsCorrespondence.hq (Hecke.one K) P g = 1 := by
  rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP, (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.1]
  simp only [WeilDeligneTheory.triv, subgroupExtendByZero₃]
  rw [dif_pos (show g ∈ (PolarisedDeformation.pt K P hP).W from hg)]
theorem heckeSystem_one : LocalLanglandsCorrespondence.hq (Hecke.one K) = cS K 1 := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · rw [heckeSystem_one_of_mem_weilGroup hP hg, cS_mem _ hP hg]; simp
    · rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_eq_zero_of_not_mem _ hg, cS_not _ hg]
  · simp [LocalLanglandsCorrespondence.hq, hP, cS]
theorem heckeSystem_pow_of_eq_charSystem {η : Hecke K} {e : Gal K →* ℂˣ} (h : LocalLanglandsCorrespondence.hq η = cS K e) (j : ℕ) : LocalLanglandsCorrespondence.hq (η.pow (j : ℤ)) = cS K (e ^ j) := by
  induction j with
  | zero => rw [hecke_pow0, heckeSystem_one]; exact congrArg _ (MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, pow_zero]; rfl)
  | succ j ih =>
    rw [hecke_pows, heckeSystem_map_mul, ih, h, ← cS_mul]
    exact congrArg _ (MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, pow_succ])
end
theorem e_spec (c : Cfg) : (∀ g : Gal c.F, c.sys.η g = 1 ↔ (g : G) ∈ Gal c.F₁) ∧ AutomorphicRepresentationsGL.IsArt c.sys.η c.η := c.C.eta.choose_spec
theorem finiteLevel_e (c : Cfg) : HasFiniteLevel₅ c.sys.η := ⟨c.F₁, inferInstance, fun g hg => ((e_spec c).1 g).2 hg⟩
theorem finiteLevel_eK (c : Kf) : HasFiniteLevel₅ c.ηK := ⟨c.F₁, inferInstance, fun g hg => ((e_spec c.toCfg).1 _).2 hg⟩
end SystemCharacterLevels
open SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem SystemCharacterLevels.flat_system_unique (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Ax : AxB) (De : DeepEx) (Cu : CliffU) : GUq := by
  intro n Q c hc des fd S₁ Θ Θ' iS cd fl fl'
  have es := e_spec c.toCfg
  have fe := finiteLevel_e c.toCfg
  have fK := finiteLevel_eK c
  have pe : c.toCfg.sys.η ^ c.p = 1 := (Ax c.toCfg).1.2.1
  have hqe : LocalLanglandsCorrespondence.hq c.η = cS c.F c.toCfg.sys.η := heckeSystem_eq_charSystem Ar fe es.2
  have rK : ∀ j, cS c.K (c.ηK ^ j) = CharacterSystemRestriction c.K (cS c.F (c.toCfg.sys.η ^ j)) := fun j => by
    rw [resSystem_charSystem_eq_comp c.h]
    congr 1
  have sF : ∀ j, IsCharacterSystem c.F 1 (cS c.F (c.toCfg.sys.η ^ j)) := fun j => isCharacterSystem_one_charSystem Sc (hasFiniteLevel_monoidHom_pow fe j)
  have sj : ∀ j, IsCharacterSystem c.K (rank S₁ * 1) (Θ * cS c.K (c.ηK ^ j)) := fun j => isCharacterSystem_mul_dim_mul Sc fl.1 (isCharacterSystem_one_charSystem Sc (hasFiniteLevel_monoidHom_pow fK j))
  have hp : ∀ T : Finset (Ideal Zb), T.Nonempty → (∀ P ∈ T, P.IsMaximal) → ∃ j ∈ {j | j < c.p}, ∀ P ∈ T, (Θ * cS c.K (c.ηK ^ j)) P = Θ' P := by
    intro T Tne Tm
    have hFK₁ : c.F ≤ c.K₁ := c.h.trans c.D.le
    obtain ⟨N, fN, gN, lN, eN⟩ := exists_common_level_of_forall ((insert (wS S₁) (insert Θ' ((Finset.range c.p).image fun j => Θ * cS c.K (c.ηK ^ j)))) ×ˢ T) (by
      rintro ⟨θ, P⟩ hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      have mP : P.IsMaximal := Tm P h2
      simp only [Finset.mem_insert, Finset.mem_image] at h1
      rcases h1 with h1 | h1 | ⟨j, -, h1⟩
      · subst h1; exact hasLevel_of_characterSystem_isMaximal Sc hFK₁ (Ws _ S₁ S₁).1 mP
      · subst h1; exact hasLevel_of_characterSystem_isMaximal Sc c.h fl'.1 mP
      · subst h1; exact hasLevel_of_characterSystem_isMaximal Sc c.h (sj j) mP) c.M c.sol.2.1 (gal_over c.sol)
    have lF : ∀ θ ∈ insert (wS S₁) (insert Θ' ((Finset.range c.p).image fun j => Θ * cS c.K (c.ηK ^ j))), ∀ P ∈ T, LevAt c.F N θ P :=
      fun θ hθ P hP => eN (θ, P) (Finset.mem_product.2 ⟨hθ, hP⟩)
    have lM : Lvl c.F c.M N := And.intro fN (And.intro gN lN)
    have lK : Lvl c.F c.K N := And.intro fN (And.intro gN (c.hM.trans lN))
    obtain ⟨ψ, fψ, dψ⟩ := De c.F c.K c.h N T lK Tm
    obtain ⟨μ, a, -⟩ := exists_artin_heckeChar_of_hasFiniteLevel Ar fψ
    obtain ⟨y, u, wy⟩ := fl.2.2 ψ fψ
    obtain ⟨y', u', wy'⟩ := fl'.2.2 ψ fψ
    have d := fd S₁ _ Θ ψ y iS.1 fl fψ (tw_mk c a S₁) u wy
    have d' := fd S₁ _ Θ' ψ y' iS.1 fl' fψ (tw_mk c a S₁) u' wy'
    obtain ⟨P₀, h₀⟩ := Tne
    obtain ⟨j, hj⟩ := ((des S₁ P₀ N ψ _ iS (Tm _ h₀) lM fψ (lF _ (by simp) _ h₀) (dψ P₀ h₀) (tw_mk c a S₁)).2.2 cd y y' d d').2
    have w : wS y' = wS y * cS c.F (c.toCfg.sys.η ^ j) := by rw [hj, w_tw Ws, heckeSystem_pow_of_eq_charSystem hqe]
    have e1 : c.toCfg.sys.η ^ j = c.toCfg.sys.η ^ (j % c.p) := MonoidHom.ext fun g => by
      rw [MonoidHom.pow_apply, MonoidHom.pow_apply]
      exact pow_eq_pow_mod j ((MonoidHom.pow_apply _ _ g).symm.trans (DFunLike.congr_fun pe g))
    refine ⟨j % c.p, Nat.mod_lt _ c.pp.pos, fun P hP => ?_⟩
    have key : IndS c.F c.K ((Θ * cS c.K (c.ηK ^ (j % c.p))) * cS c.K ψ) P = IndS c.F c.K (Θ' * cS c.K ψ) P := by
      rw [← wy', w, wy, e1, rK, mul_right_comm,
        ((Sc c.F c.K c.h _ 1 (Θ * cS c.K ψ) _).1 (isCharacterSystem_mul_dim_mul Sc fl.1 (isCharacterSystem_one_charSystem Sc fψ))).2.1 (sF _)]
    have := Cu c.F c.K c.h N ψ P _ _ (Θ * cS c.K (c.ηK ^ (j % c.p))) Θ' lK fψ (Tm P hP) (dψ P hP) (sj _) fl'.1
      (lF _ (by simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]; exact Or.inr (Or.inr ⟨_, Nat.mod_lt _ c.pp.pos, rfl⟩)) P hP)
      (lF _ (by simp) P hP) key 1 (one_mem _)
    simpa using this
  obtain ⟨j, -, h⟩ := exists_system_eq_of_forall_finset_primes {j | j < c.p} (Set.finite_lt_nat _) (fun j => Θ * cS c.K (c.ηK ^ j)) Θ' hp
  refine ⟨j, ?_⟩
  funext P
  by_cases hP : P.IsMaximal
  · exact (h P hP).symm
  · rw [fl'.1.2.1 P hP, (sj j).2.1 P hP]
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem sol_of {Γ : Type} [Group Γ] {n : ℕ} (ρ : Γ →* Mat n ℂ) (A : Subgroup Γ) [A.Normal] (hA : Group.IsSolvable (Γ ⧸ A))
    (hc : ∀ a ∈ A, ∀ b ∈ A, ρ a * ρ b = ρ b * ρ a) : Group.IsSolvable (Γ ⧸ ρ.ker) := by
  have := hA
  let q := QuotientGroup.mk' ρ.ker
  have qs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let B : Subgroup (Γ ⧸ ρ.ker) := A.map q
  have nB : B.Normal := Subgroup.Normal.map ‹_› q qs
  have sB : Group.IsSolvable B := Group.isSolvable_of_comm fun a b => by
    obtain ⟨x, hx, ex⟩ := a.2
    obtain ⟨y, hy, ey⟩ := b.2
    refine Subtype.ext ?_
    show (a : Γ ⧸ ρ.ker) * b = b * a
    rw [← ex, ← ey, ← map_mul, ← map_mul]
    refine (QuotientGroup.eq).2 ?_
    rw [MonoidHom.mem_ker, map_mul ρ _ (y * x), map_mul ρ y x, ← hc x hx y hy, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
  let f : Γ ⧸ A →* (Γ ⧸ ρ.ker) ⧸ B := QuotientGroup.map A B q (fun a ha => ⟨a, ha, rfl⟩)
  have fs : Function.Surjective f := fun z => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective B z
    obtain ⟨u, rfl⟩ := qs w
    exact ⟨(u : Γ ⧸ A), rfl⟩
  have s2 : Group.IsSolvable ((Γ ⧸ ρ.ker) ⧸ B) := Group.isSolvable_of_surjective fs
  exact Group.isSolvable_of_ker_le_range B.subtype (QuotientGroup.mk' B) fun x hx => ⟨⟨x, (QuotientGroup.eq_one_iff x).1 hx⟩, rfl⟩
section grp
variable {Γ : Type} [Group Γ] (H : Subgroup Γ)
theorem one_ap {X : Type} [MulAction Γ X] (e : Coc Γ X) (x : X) : e.1 1 x = 1 := by
  have := e.cocycle_mul₂ 1 1 x
  simpa using this
theorem conj_ap {X : Type} [MulAction Γ X] (e : Coc Γ X) (a b : Γ) (x : X) (hb : b • x = x) :
    e.1 (a * b * a⁻¹) (a • x) = e.1 b x := by
  have h1 := e.cocycle_mul₂ (a * b) a⁻¹ (a • x)
  have h2 := e.cocycle_mul₂ a b x
  have h3 := e.cocycle_mul₂ a⁻¹ a x
  rw [inv_mul_cancel, one_ap] at h3
  rw [inv_smul_smul] at h1
  rw [hb] at h2
  rw [h1, h2, mul_comm (e.1 a x), mul_assoc, mul_comm (e.1 a x), ← h3, mul_one]
theorem fix_iff (g a : Γ) : g • (a : Γ ⧸ H) = (a : Γ ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  constructor
  · intro h
    have := H.inv_mem h
    simpa [mul_assoc] using this
  · intro h
    have := H.inv_mem h
    simpa [mul_assoc] using this
theorem induced_character_term_eq {ψ : H →* ℂˣ} (e : Coc Γ (Γ ⧸ H)) (he : ∀ h : H, e.1 h ((1 : Γ) : Γ ⧸ H) = ψ h) (g : Γ) (x : Γ ⧸ H) (d : Decidable (g • x = x)) :
    (if g • x = x then (e.1 g x : ℂ) else 0) =
      if h : x.out⁻¹ * g * x.out ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0 := by
  have xe : ((x.out : Γ) : Γ ⧸ H) = x := QuotientGroup.out_eq' x
  have f := fix_iff H g x.out
  rw [xe] at f
  by_cases h : x.out⁻¹ * g * x.out ∈ H
  · rw [if_pos (f.2 h), dif_pos h, ← he ⟨_, h⟩]
    have hb : (x.out⁻¹ * g * x.out) • ((1 : Γ) : Γ ⧸ H) = ((1 : Γ) : Γ ⧸ H) := by
      have := (fix_iff H (x.out⁻¹ * g * x.out) 1).2 (by simpa using h)
      exact this
    have := conj_ap e x.out (x.out⁻¹ * g * x.out) _ hb
    have e1 : x.out * (x.out⁻¹ * g * x.out) * x.out⁻¹ = g := by group
    have e2 : x.out • ((1 : Γ) : Γ ⧸ H) = x := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, xe]
    rw [e1, e2] at this
    rw [this]
  · rw [if_neg (fun c => h (f.1 c)), dif_neg h]
end grp
theorem ind_real (Sc : SyA) (Eg : Eig) (Mo : MonomialRepresentationOfCocycle) (At : StrongArtinTotallyComplex) (c : Kf) {ω : Gal c.K →* ℂˣ} (fω : HasFiniteLevel₅ ω) :
    ∃ A : Isob c.F, AutomorphicTensorProduct.Unit A ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → ∀ g ∈ WW c.F P,
      IndS c.F c.K (cS c.K ω) P g = ((satI A (PolarisedDeformation.pt c.F P hP).v).map (· ^ (-deg c.F P g))).sum := by
  have sω := isCharacterSystem_one_charSystem Sc fω
  obtain ⟨N₀, f₀, h₀⟩ := fω
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have fM := c.sol.2.1
  obtain ⟨L, fL, gL, lL, -⟩ := hasLevel_of_characterSystem_isMaximal Sc c.h sω hP₀ (c.M ⊔ N₀) inferInstance
  have fi : (Gal c.K).FiniteIndex := gal_fi inferInstance
  have fq : Finite (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K) := inferInstance
  have hKL : c.K ≤ L := c.hM.trans (le_sup_left.trans lL)
  let x₀ : Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K := ((1 : Gal c.F) : Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K)
  have st : MulAction.stabilizer (Gal c.F) x₀ = RelativeGaloisSubgroup c.F c.K := MulAction.stabilizer_quotient _
  let ω' : RelativeGaloisSubgroup c.F c.K →* ℂˣ := MonoidHom.mk' (fun h => ω ⟨h.1.1, h.2⟩) (fun a b => by rw [← map_mul]; rfl)
  let ψ' : MulAction.stabilizer (Gal c.F) x₀ →* ℂˣ := ω'.comp (Subgroup.inclusion st.le)
  have trs : Trs (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K) (⊤ : Subgroup (Gal c.F)) := ⟨⟨x₀⟩, fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨b * a⁻¹, trivial, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]; simp⟩
  obtain ⟨e, e1, e2⟩ := (Eg.2 (Gal c.F) (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K) (1 : Coc (Gal c.F) (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K)) 1).2.2.2.2.2.2 x₀ ψ' trs
  have nL : (RelativeGaloisSubgroup c.F L).Normal := ⟨fun n hn g => gL.2 g g.2 n hn⟩
  have kill : e.Kill (RelativeGaloisSubgroup c.F L) := e2 _ nL fun n hn => ⟨st.ge (gal_anti hKL hn), h₀ _ (gal_anti (le_sup_right.trans lL) hn)⟩
  obtain ⟨-, -, nM, sM⟩ := c.sol
  have fix : Fix (Gal c.F ⧸ RelativeGaloisSubgroup c.F c.K) (RelativeGaloisSubgroup c.F c.M) := fun a ha x => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    refine (fix_iff _ a b).2 (gal_anti c.hM ?_)
    have := nM.conj_mem a ha b⁻¹
    rw [inv_inv] at this
    exact this
  obtain ⟨-, n, ρ, fρ, cm, hch, -⟩ := Mo c.F c.F c.M L _ e x₀ le_rfl c.sol.1 (gal_over c.sol) fL kill fix
  have sol : Sol ρ := sol_of ρ (RelativeGaloisSubgroup c.F c.M) sM fun a ha b hb => cm a b ha hb
  obtain ⟨A, uA, B, hB⟩ := At c.F n ρ c.tc fρ sol
  refine ⟨A, uA, B, fun P hP o g hg => ?_⟩
  rw [← hB P hP o g hg]
  have gF : g ∈ Gal c.F := weilGroup_le_galoisGroup _ _ hg
  have eO : chO e (RelativeGaloisSubgroup c.F c.F) x₀ = e.ch := by
    funext z
    have hT : ∀ y, ∃ h ∈ RelativeGaloisSubgroup c.F c.F, h • x₀ = y := fun y => by
      obtain ⟨h, -, m⟩ := trs.2 x₀ y
      exact ⟨h, h.2, m⟩
    simp only [chO, Coc.ch, hT, true_and]
    refine finsum_congr fun y => ?_
    congr
  rw [hch g gF, eO, subgroupExtendByZero₃, dif_pos gF, IndS]
  refine finsum_congr fun x => ?_
  rw [induced_character_term_eq (RelativeGaloisSubgroup c.F c.K) e (ψ := ω') (fun h => e1 ⟨h, st.ge h.2⟩) ⟨g, gF⟩ x _]
  by_cases h : x.out⁻¹ * ⟨g, gF⟩ * x.out ∈ RelativeGaloisSubgroup c.F c.K
  · rw [dif_pos h]
    have m : ((x.out : G))⁻¹ * g * (x.out : G) ∈ Gal c.K := h
    have w : ((x.out : G))⁻¹ * g * (x.out : G) ∈ WW c.K ((x.out : G)⁻¹ • P) := by
      rw [weilGroup_sub c.h (mx _ hP)]
      refine ⟨?_, m⟩
      have := (conj_mem_weilGroup_iff₂ (t := (x.out : G)⁻¹) (inv_mem x.out.2) hP g).2 hg
      rwa [inv_inv] at this
    rw [cS_mem _ (mx _ hP) w]
    rfl
  · rw [dif_neg h]
    exact cS_not _ fun w => h (weilGroup_le_galoisGroup _ _ w)
end SystemCharacterLevels
open SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem SystemCharacterLevels.flat_system_base (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Eg : Eig) (Mo : MonomialRepresentationOfCocycle) (At : StrongArtinTotallyComplex) (Xv : VirtualRealizationExact) : AllFlatSystemBase := by
  intro c χ hχ
  obtain ⟨χ', fχ', aχ'⟩ := (Ar c.K).2.1 χ hχ
  have hq1 : LocalLanglandsCorrespondence.hq χ = cS c.K χ' := heckeSystem_eq_charSystem Ar fχ' aχ'
  refine finiteLevel_mk ?_ ?_ fun ψ fψ => ?_
  · have := (Ws _ (CMBaseChange.heckeCharIsobaric χ) 0).1
    rw [w_one Ws] at this
    have e : rank (CMBaseChange.heckeCharIsobaric χ) = rank (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) := by simp [rank, CMBaseChange.heckeCharIsobaric]
    rwa [e] at this
  · rw [resSystem_heckeSystem_eq_compNorm c.D.le, w_one Ws]
  · rw [hq1, ← cS_mul]
    have fl := hasFiniteLevel_monoidHom_mul fχ' fψ
    obtain ⟨A, uA, B, hB⟩ := ind_real Sc Eg Mo At c fl
    obtain ⟨η, aη, uη⟩ := exists_artin_heckeChar_of_hasFiniteLevel Ar fl
    have hη := heckeSystem_eq_charSystem Ar fl aη
    let cc : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F := ⟨c.K, c.h, η, uη⟩
    have R : ∀ P, LocalLanglandsCorrespondence.RR {cc} P = IndS c.F c.K (cS c.K (χ' * ψ)) P := fun P => by
      rw [← hη]
      simp only [LocalLanglandsCorrespondence.RR, Multiset.map_singleton, Multiset.sum_singleton]
      rfl
    have R0 : ∀ P, LocalLanglandsCorrespondence.RR (0 : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F)) P = 0 := fun P => by simp [LocalLanglandsCorrespondence.RR]
    have re : LocalLanglandsCorrespondence.Real A (fun P => LocalLanglandsCorrespondence.RR {cc} P - LocalLanglandsCorrespondence.RR 0 P) := And.intro uA ⟨B, fun P hP o g hg => by
      show (LocalLanglandsCorrespondence.RR {cc} P - LocalLanglandsCorrespondence.RR 0 P) g = _
      rw [R0, sub_zero, R]
      exact hB P hP o g hg⟩
    have := Xv c.F A {cc} 0 c.tc re
    refine ⟨A, uA, ?_⟩
    funext P
    by_cases hP : P.IsMaximal
    · have t := this P hP
      rwa [R0, add_zero, R] at t
    · rw [(Ws _ A A).1.2.1 P hP, (isCharacterSystem_ind_relfinrank Sc c.h (isCharacterSystem_one_charSystem Sc fl)).2.1 P hP]
end SolubleTowers.N
end
end
