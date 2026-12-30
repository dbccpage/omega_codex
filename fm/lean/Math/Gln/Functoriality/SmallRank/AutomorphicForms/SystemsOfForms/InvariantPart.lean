import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NoSelfTwists
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneGlobalArgument
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N
namespace SystemInvariantPart
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem mx (s : G) {P : Ideal Zb} (h : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
theorem mx' (s : G) {P : Ideal Zb} (h : ¬ P.IsMaximal) : ¬ (s • P).IsMaximal := fun m => h (by
  have := mx s⁻¹ m; rwa [inv_smul_smul] at this)
theorem weilGroup_le_gal₂ (K : Fld) (P : Ideal Zb) : WW K P ≤ Gal K := (Subgroup.closure_le _).2 fun _ h => h.1
theorem gal_anti {K L : Fld} (h : K ≤ L) : Gal L ≤ Gal K := IntermediateField.fixingSubgroup_le h
section
variable {K L : Fld} [NumberField K] [NumberField L] {P : Ideal Zb}
theorem weilGroup_sub (h : K ≤ L) (hP : P.IsMaximal) : WW L P = WW K P ⊓ Gal L := (weil.sub (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt L P hP) ⟨h, rfl⟩).1
theorem conj_mem_weilGroup_smul_iff {t : G} (ht : t ∈ Gal K) (hP : P.IsMaximal) (g : G) : t * g * t⁻¹ ∈ WW K (t • P) ↔ g ∈ WW K P := by
  have := (weil.conj (PolarisedDeformation.pt K P hP) t (t * g * t⁻¹) ht).1
  have e : t⁻¹ * (t * g * t⁻¹) * t = g := by group
  rw [e] at this; exact this
theorem unitary_eq_of_weilSystem_eq (I : AutomorphicTensorProduct.In) (Ws : WsA) {A B : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (h : wS A = wS B) : A = B := by
  refine I.smo K A B uA uB ?_
  filter_upwards [sph_ev I A, sph_ev I B] with v a b
  rw [TensorLocalData.isobaric_satake_eq_map_support I A v a, TensorLocalData.isobaric_satake_eq_map_support I B v b]
  have e : (PolarisedDeformation.pt K _ (ptV K v).max).v = v := IsDedekindDomain.HeightOneSpectrum.ext (ptV K v).ov
  have := ((Ws K A B).2.2.2.2.2.1 _ (ptV K v).max).1 (congrFun h _)
  rw [e] at this; rw [this]
theorem cS_mem (ψ : Gal K →* ℂˣ) (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) : cS K ψ P g = ψ ⟨g, weilGroup_le_gal₂ K P hg⟩ := by
  simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, weilGroup_le_gal₂ K P hg]
theorem cS_not (ψ : Gal K →* ℂˣ) {g : G} (hg : g ∉ WW K P) : cS K ψ P g = 0 := by
  by_cases hP : P.IsMaximal <;> simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem charSystem_eq_zero_of_not_isMaximal (ψ : Gal K →* ℂˣ) (hP : ¬ P.IsMaximal) : cS K ψ P = 0 := by simp [cS, hP]
theorem cS_mul (a b : Gal K →* ℂˣ) : cS K (a * b) = cS K a * cS K b := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp [cS_mem _ hP hg]
    · simp [cS_not _ hg]
  · simp [charSystem_eq_zero_of_not_isMaximal _ hP]
theorem heckeSystem_eq_charSystem_of_artin (Ar : ArtinReciprocityForCharacters) {ψ : Gal K →* ℂˣ} {η : Hecke K} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ η) : LocalLanglandsCorrespondence.hq η = cS K ψ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · rw [cS_mem ψ hP hg]
      have := ((Ar K).2.2 ψ η f a).2 P hP ⟨g, weilGroup_le_gal₂ K P hg⟩ ⟨g, hg⟩ rfl
      rw [this, LocalLanglandsCorrespondence.hq, dif_pos hP, chQ, subgroupExtendByZero₃, dif_pos (show g ∈ (PolarisedDeformation.pt K P hP).W from hg)]; rfl
    · rw [cS_not ψ hg, LocalLanglandsCorrespondence.mr.heckeLocalChar_eq_zero_of_not_mem η hg]
  · simp [LocalLanglandsCorrespondence.hq, hP, cS]
theorem resSystem_mul (a b : PrimeIndexedFunctionSystem) : CharacterSystemRestriction K (a * b) = CharacterSystemRestriction K a * CharacterSystemRestriction K b := by
  funext P g
  by_cases h : g ∈ WW K P <;> simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, h]
theorem resSystem_heckeSystem (h : K ≤ L) (η : Hecke K) : CharacterSystemRestriction L (LocalLanglandsCorrespondence.hq η) = LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) :=
  funext fun P => LocalLanglandsCorrespondence.mr.restrict_heckeLocalChar_eq_compNorm LocalLanglandsCorrespondence.galA h η P
theorem resSystem_charSystem (h : K ≤ L) (e : Gal K →* ℂˣ) : CharacterSystemRestriction L (cS K e) = cS L (e.comp (inc h)) := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW L P
    · have hg' : g ∈ WW K P := by rw [weilGroup_sub h hP] at hg; exact hg.1
      have : CharacterSystemRestriction L (cS K e) P g = cS K e P g := by simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
      rw [this, cS_mem _ hP hg, cS_mem _ hP hg']; rfl
    · rw [cS_not _ hg]; simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · rw [charSystem_eq_zero_of_not_isMaximal _ hP]; simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, charSystem_eq_zero_of_not_isMaximal e hP]
end
theorem hasFiniteLevel_mul {H : Subgroup G} {A : Type} [CommMonoid A] {a b : H →* A} (ha : HasFiniteLevel₅ a) (hb : HasFiniteLevel₅ b) : HasFiniteLevel₅ (a * b) := by
  obtain ⟨N, f, h⟩ := ha
  obtain ⟨N', f', h'⟩ := hb
  refine ⟨N ⊔ N', inferInstance, fun g hg => ?_⟩
  rw [MonoidHom.mul_apply, h g (gal_anti le_sup_left hg), h' g (gal_anti le_sup_right hg), one_mul]
theorem hasFiniteLevel_inv {H : Subgroup G} {A : Type} [CommGroup A] {a : H →* A} (ha : HasFiniteLevel₅ a) : HasFiniteLevel₅ a⁻¹ := by
  obtain ⟨N, f, h⟩ := ha
  exact ⟨N, f, fun g hg => by rw [MonoidHom.inv_apply, h g hg, inv_one]⟩
theorem hasFiniteLevel_pow {H : Subgroup G} {A : Type} [CommMonoid A] {a : H →* A} (ha : HasFiniteLevel₅ a) (j : ℕ) : HasFiniteLevel₅ (a ^ j) := by
  obtain ⟨N, f, h⟩ := ha
  exact ⟨N, f, fun g hg => by rw [MonoidHom.pow_apply, h g hg, one_pow]⟩
def HasCofinalLevels (F : Fld) (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) : Prop := ∀ N₀ : Fld, FiniteDimensional ℚ N₀ →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver F N ∧ N₀ ≤ N ∧ LevAt F N Θ P
theorem lev_mono {F N N' : Fld} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (h : N ≤ N') (l : LevAt F N Θ P) : LevAt F N' Θ P :=
  fun t ht u hu g => l t ht u ⟨hu.1, gal_anti h hu.2⟩ g
theorem exists_common_galois_level {F : Fld} (X : Finset (PrimeIndexedFunctionSystem × Ideal Zb)) (h : ∀ x ∈ X, HasCofinalLevels F x.1 x.2) (N₀ : Fld) (f : FiniteDimensional ℚ N₀)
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
theorem hasLevel_of_isCharacterSystem (Sc : SyA) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hΘ : IsCharacterSystem K m Θ) {P : Ideal Zb}
    (hP : P.IsMaximal) : HasCofinalLevels F Θ P := fun N₀ f => by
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
  obtain ⟨N', f', g', l, e⟩ := hasLevel_of_isCharacterSystem Sc le_rfl hθ hP N f
  refine invariantPart_uq ha hb f' ⟨l, fun g hg h hh => g'.2 g (gal_anti hN.1 hg) h hh⟩ fun u hu g => ?_
  have := e 1 (one_mem _) u (by simpa using hu) g
  simpa using this
theorem exists_system_eq_of_forall_finset {ι : Type} (D : Set ι) (fD : D.Finite) (f : ι → PrimeIndexedFunctionSystem) (Ω : PrimeIndexedFunctionSystem)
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
theorem finiteLevel_mk {F K K₁ : Fld} [NumberField F] [NumberField K] [NumberField K₁] {S : Isob K₁} {Θ : PrimeIndexedFunctionSystem} (a : IsCharacterSystem K (rank S) Θ)
    (b : CharacterSystemRestriction K₁ Θ = wS S) (c : ∀ ψ : Gal K →* ℂˣ, HasFiniteLevel₅ ψ → ∃ y : Isob F, AutomorphicTensorProduct.Unit y ∧ wS y = IndS F K (Θ * cS K ψ)) : N.IsFlatSystem F K K₁ S Θ :=
  And.intro a (And.intro b c)
theorem unitaryHecke_of_isOfFinOrder {K : Fld} [NumberField K] {η : Hecke K} (h : IsOfFinOrder η.χ) : UH η := fun a => by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  have : (η.χ a : ℂ) ^ n = 1 := by
    have := congrArg (fun f => ((f a : ℂˣ) : ℂ)) e
    simpa using this
  exact Complex.norm_eq_one_of_pow_eq_one this hn.ne'
theorem exists_unitary_artin_heckeChar (Ar : ArtinReciprocityForCharacters) {K : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : ∃ μ : Hecke K, AutomorphicRepresentationsGL.IsArt ψ μ ∧ UH μ := by
  obtain ⟨η, a, o⟩ := (Ar K).1 ψ f
  exact ⟨η, a, unitaryHecke_of_isOfFinOrder o⟩
theorem isCharacterSystem_mul (Sc : SyA) {K : Fld} [NumberField K] {m m' : ℕ} {Θ Θ' : PrimeIndexedFunctionSystem} (a : IsCharacterSystem K m Θ) (b : IsCharacterSystem K m' Θ') : IsCharacterSystem K (m * m') (Θ * Θ') :=
  (((Sc K K le_rfl m m' Θ Θ').1 a).2.2.1 b).2.1
theorem isCharacterSystem_charSystem (Sc : SyA) {K : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : IsCharacterSystem K 1 (cS K ψ) :=
  (Sc K K le_rfl 0 0 0 0).2.2.1 ψ f
theorem isCharacterSystem_ind (Sc : SyA) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (a : IsCharacterSystem K m Θ) :
    IsCharacterSystem F (m * F.relfinrank K) (IndS F K Θ) := ((Sc F K h m 0 Θ 0).1 a).1
theorem w_tw (Ws : WsA) {K : Fld} [NumberField K] (η : Hecke K) (A : Isob K) : wS (twI η A) = wS A * LocalLanglandsCorrespondence.hq η := ((Ws K A A).2.2.2.2.1 η).1
theorem w_one (Ws : WsA) {K : Fld} [NumberField K] (η : Hecke K) : wS (CMBaseChange.heckeCharIsobaric η) = LocalLanglandsCorrespondence.hq η := ((Ws K 0 0).2.2.2.2.1 η).2
theorem rank_w (Ws : WsA) {K : Fld} [NumberField K] (A : Isob K) {P : Ideal Zb} (hP : P.IsMaximal) : wS A P 1 = rank A :=
  ((LocalLanglandsCorrespondence.galA _ _ 0 _ 0).1 ((Ws K A A).1.1 P hP)).1
theorem tw_mk (c : Kf) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (a : AutomorphicRepresentationsGL.IsArt ψ μ) (S : Isob c.K₁) :
    c.IsArtinTwist ψ S (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S) := Exists.intro μ (And.intro a rfl)
theorem conj_K₁ (c : Kf) {t g : G} (ht : t ∈ Gal c.K) (hg : g ∈ Gal c.K) : t * g * t⁻¹ ∈ Gal c.K₁ ↔ g ∈ Gal c.K₁ := by
  obtain ⟨χ, hχ, -⟩ := c.D.eta
  have m : t * g * t⁻¹ ∈ Gal c.K := mul_mem (mul_mem ht hg) (inv_mem ht)
  rw [← hχ ⟨_, m⟩, ← hχ ⟨g, hg⟩]
  have e : (⟨_, m⟩ : Gal c.K) = ⟨t, ht⟩ * ⟨g, hg⟩ * ⟨t, ht⟩⁻¹ := rfl
  rw [e, map_mul, map_mul, map_inv, mul_comm (χ ⟨t, ht⟩), mul_inv_cancel_right]
theorem inv_of (I : AutomorphicTensorProduct.In) (Ws : WsA) (c : Kf) {S₁ : Isob c.K₁} (u : AutomorphicTensorProduct.Unit S₁) {m : ℕ} {Ω : PrimeIndexedFunctionSystem} (hΩ : IsCharacterSystem c.K m Ω)
    (r : CharacterSystemRestriction c.K₁ Ω = wS S₁) : c.Inv S₁ := by
  refine And.intro u (unitary_eq_of_weilSystem_eq I Ws (unitary_galoisConj u _) u ?_)
  funext P g
  rw [(Ws _ S₁ S₁).2.2.2.2.2.2 c.t c.τ c.D.res P g, ← r]
  have ht : c.t ∈ Gal c.K := c.D.mem
  by_cases hP : P.IsMaximal
  · have key : c.t * g * c.t⁻¹ ∈ WW c.K₁ (c.t • P) ↔ g ∈ WW c.K₁ P := by
      rw [weilGroup_sub c.D.le (mx _ hP), weilGroup_sub c.D.le hP]
      constructor
      · rintro ⟨a, b⟩
        have a' := (conj_mem_weilGroup_smul_iff ht hP g).1 a
        exact ⟨a', (conj_K₁ c ht (weilGroup_le_gal₂ _ _ a')).1 b⟩
      · rintro ⟨a, b⟩
        exact ⟨(conj_mem_weilGroup_smul_iff ht hP g).2 a, (conj_K₁ c ht (weilGroup_le_gal₂ _ _ a)).2 b⟩
    by_cases hg : g ∈ WW c.K₁ P
    · have := hΩ.2.2 c.t ht P g
      simpa [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, key.2 hg] using this
    · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, mt key.1 hg]
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hΩ.2.1 P hP, hΩ.2.1 _ (mx' c.t hP)]
section
variable {K : Fld} [NumberField K]
theorem hecke_ext_char {a b : Hecke K} (h : a.χ = b.χ) : a = b := by
  cases a; cases b; cases h; rfl
theorem hecke_pow0 (η : Hecke K) : η.pow ((0 : ℕ) : ℤ) = Hecke.one K := hecke_ext_char (MonoidHom.ext fun a => by
  show (η.χ ^ (((0 : ℕ) : ℤ))) a = 1
  rw [MonoidHom.zpow_apply]; simp)
theorem hecke_pows (η : Hecke K) (j : ℕ) : η.pow ((j + 1 : ℕ) : ℤ) = (η.pow (j : ℤ)).mul η := hecke_ext_char (MonoidHom.ext fun a => by
  show (η.χ ^ (((j + 1 : ℕ) : ℤ))) a = (η.χ ^ ((j : ℤ)) * η.χ) a
  rw [MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.zpow_apply, zpow_natCast, zpow_natCast, pow_succ])
theorem heckeSystem_mul (a b : Hecke K) : LocalLanglandsCorrespondence.hq (a.mul b) = LocalLanglandsCorrespondence.hq a * LocalLanglandsCorrespondence.hq b :=
  funext fun P => funext fun g => LocalLanglandsCorrespondence.mr.heckeLocalChar_mul_apply a b P g
theorem heckeSystem_one_apply {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) : LocalLanglandsCorrespondence.hq (Hecke.one K) P g = 1 := by
  rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_one hP, (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.2.1]
  simp only [WeilDeligneTheory.triv, subgroupExtendByZero₃]
  rw [dif_pos (show g ∈ (PolarisedDeformation.pt K P hP).W from hg)]
theorem heckeSystem_one_eq_charSystem_one : LocalLanglandsCorrespondence.hq (Hecke.one K) = cS K 1 := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · rw [heckeSystem_one_apply hP hg, cS_mem _ hP hg]; simp
    · rw [LocalLanglandsCorrespondence.mr.heckeLocalChar_eq_zero_of_not_mem _ hg, cS_not _ hg]
  · simp [LocalLanglandsCorrespondence.hq, hP, cS]
theorem heckeSystem_pow_eq_charSystem_pow {η : Hecke K} {e : Gal K →* ℂˣ} (h : LocalLanglandsCorrespondence.hq η = cS K e) (j : ℕ) : LocalLanglandsCorrespondence.hq (η.pow (j : ℤ)) = cS K (e ^ j) := by
  induction j with
  | zero => rw [hecke_pow0, heckeSystem_one_eq_charSystem_one]; exact congrArg _ (MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, pow_zero]; rfl)
  | succ j ih =>
    rw [hecke_pows, heckeSystem_mul, ih, h, ← cS_mul]
    exact congrArg _ (MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, pow_succ])
end
theorem e_spec (c : Cfg) : (∀ g : Gal c.F, c.sys.η g = 1 ↔ (g : G) ∈ Gal c.F₁) ∧ AutomorphicRepresentationsGL.IsArt c.sys.η c.η := c.C.eta.choose_spec
theorem finiteLevel_e (c : Cfg) : HasFiniteLevel₅ c.sys.η := ⟨c.F₁, inferInstance, fun g hg => ((e_spec c).1 g).2 hg⟩
theorem finiteLevel_eK (c : Kf) : HasFiniteLevel₅ c.ηK := ⟨c.F₁, inferInstance, fun g hg => ((e_spec c.toCfg).1 _).2 hg⟩
section
variable {K : Fld} [NumberField K]
theorem unitary_rankOne_of_unitaryHecke {a : Hecke K} (u : UH a) : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric a) := fun π m => by
  rw [CMBaseChange.heckeCharIsobaric, Multiset.mem_singleton] at m
  subst m
  exact (Hecke.unitary_iff _).2 u
theorem rank_heckeIsobaric (a : Hecke K) : rank (CMBaseChange.heckeCharIsobaric a) = 1 := by simp [rank, CMBaseChange.heckeCharIsobaric]
theorem tp1 (I : AutomorphicTensorProduct.In) {a : Hecke K} (u : UH a) : CMBaseChange.IsTemperedAlmostEverywhere₃ (CMBaseChange.heckeCharIsobaric a) := by
  obtain ⟨P₀, h₀⟩ := Ideal.exists_maximal Zb
  filter_upwards [sph_ev I (CMBaseChange.heckeCharIsobaric a), DworkFamily.FiniteOrderTwist.sat_unif I.glob (PolarisedDeformation.pt K P₀ h₀).v a] with v s e
  refine And.intro s fun α m => ?_
  rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton] at m
  have m' : α ∈ ({(a.loc v (SymplecticTransfer.unif v) : ℂ)} : Multiset ℂ) := e ▸ m
  rw [Multiset.mem_singleton.1 m', Hecke.loc_apply]
  exact u _
theorem unitaryHecke_pow_nat {φ : Hecke K} (u : UH φ) (k : ℕ) : UH (φ.pow (k : ℤ)) := by
  induction k with
  | zero => rw [hecke_pow0]; exact LocalLanglandsCorrespondence.mr.unitary_hecke_one
  | succ k ih => rw [hecke_pows]; exact LocalLanglandsCorrespondence.mr.unitary_hecke_mul ih u
end
end SystemInvariantPart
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
namespace SystemInvariantPart
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem deep_mono {F N N' K : Fld} {ψ : Gal K →* ℂˣ} {P : Ideal Zb} (h : N ≤ N') (d : Deep F N' ψ P) : Deep F N ψ P :=
  fun t ht t' ht' n => by
    obtain ⟨u, hu, e⟩ := d t ht t' ht' n
    exact ⟨u, ⟨hu.1, gal_anti h hu.2⟩, e⟩
theorem u_W {K N : Fld} [NumberField K] {P : Ideal Zb} (h : K ≤ N) (hP : P.IsMaximal) {u : G} (hu : u ∈ Ine P ⊓ Gal N) : u ∈ WW K P :=
  localInertiaGroup_le_weilGroup (show u ∈ LocalInertiaGroup K P from ⟨hu.1, gal_anti h hu.2⟩)
theorem lev_mul {F N : Fld} {Θ Θ' : PrimeIndexedFunctionSystem} {P : Ideal Zb} (l : LevAt F N Θ P) (l' : LevAt F N Θ' P) : LevAt F N (Θ * Θ') P :=
  fun t ht u hu g => by
    simp only [Pi.mul_apply]
    rw [l t ht u hu g, l' t ht u hu g]
theorem lev_res {F K N : Fld} [NumberField K] {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (h : K ≤ N) (hP : P.IsMaximal) (l : LevAt F N Θ P) : LevAt F N (CharacterSystemRestriction K Θ) P :=
  fun t ht u hu g => by
    have m := u_W h (mx t hP) hu
    by_cases hg : g ∈ WW K (t • P)
    · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, mul_mem hg m, l t ht u hu g]
    · have : g * u ∉ WW K (t • P) := fun a => hg ((mul_mem_cancel_right m).1 a)
      simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, this]
def IsTrivialOnGalois₂ {K : Fld} (N : Fld) (ψ : Gal K →* ℂˣ) : Prop := ∀ g : Gal K, (g : G) ∈ Gal N → ψ g = 1
theorem kl_mono {K N N' : Fld} {ψ : Gal K →* ℂˣ} (h : N ≤ N') (k : IsTrivialOnGalois₂ N ψ) : IsTrivialOnGalois₂ N' ψ := fun g hg => k g (gal_anti h hg)
theorem lev_cS {F K N : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} {P : Ideal Zb} (h : K ≤ N) (k : IsTrivialOnGalois₂ N ψ) : LevAt F N (cS K ψ) P :=
  fun t ht u hu g => by
    by_cases hP : (t • P).IsMaximal
    · have m := u_W h hP hu
      by_cases hg : g ∈ WW K (t • P)
      · rw [cS_mem _ hP hg, cS_mem _ hP (mul_mem hg m)]
        have e : (⟨g * u, weilGroup_le_gal₂ K _ (mul_mem hg m)⟩ : Gal K) = ⟨g, weilGroup_le_gal₂ K _ hg⟩ * ⟨u, weilGroup_le_gal₂ K _ m⟩ := rfl
        rw [e, map_mul, k ⟨u, _⟩ hu.2, mul_one]
      · have : g * u ∉ WW K (t • P) := fun a => hg ((mul_mem_cancel_right m).1 a)
        rw [cS_not _ hg, cS_not _ this]
    · rw [charSystem_eq_zero_of_not_isMaximal _ hP]; rfl
def EqOnOrbit (F : Fld) (P : Ideal Zb) (Θ Θ' : PrimeIndexedFunctionSystem) : Prop := ∀ t ∈ Gal F, Θ (t • P) = Θ' (t • P)
theorem ind_congr {F K : Fld} {Θ Θ' : PrimeIndexedFunctionSystem} {P : Ideal Zb} (h : EqOnOrbit F P Θ Θ') (Ω : PrimeIndexedFunctionSystem) : IndS F K (Θ * Ω) P = IndS F K (Θ' * Ω) P := by
  funext g
  refine finsum_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [h _ (inv_mem x.out.2)]
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem characterSystem_eq_on_orbit_of_eq {m m' : ℕ} {A B : PrimeIndexedFunctionSystem} {P : Ideal Zb} (a : IsCharacterSystem F m A) (b : IsCharacterSystem F m' B) (e : A P = B P) {t : G} (ht : t ∈ Gal F) :
    A (t • P) = B (t • P) := by
  funext g
  have e1 := a.2.2 t ht P (t⁻¹ * g * t)
  have e2 := b.2.2 t ht P (t⁻¹ * g * t)
  have : t * (t⁻¹ * g * t) * t⁻¹ = g := by group
  rw [this] at e1 e2
  rw [e1, e2, e]
theorem characterSystem_eq_zero_off_weilGroup {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (h : IsCharacterSystem K m Θ) {P : Ideal Zb} {g : G} (hg : g ∉ WW K P) : Θ P g = 0 := by
  by_cases hP : P.IsMaximal
  · exact ((LocalLanglandsCorrespondence.galA _ _ 0 _ 0).1 (h.1 P hP)).2.1 g hg
  · rw [h.2.1 P hP]; rfl
theorem mul_cS_one {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (h : IsCharacterSystem K m Θ) : Θ * cS K 1 = Θ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp [cS_mem _ hP hg]
    · simp [characterSystem_eq_zero_off_weilGroup h hg]
  · simp [h.2.1 P hP]
theorem mul_res {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (h : IsCharacterSystem K m Θ) (Ω : PrimeIndexedFunctionSystem) : Θ * CharacterSystemRestriction K Ω = Θ * Ω := by
  funext P g
  by_cases hg : g ∈ WW K P
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · simp [characterSystem_eq_zero_off_weilGroup h hg]
theorem ind_tw (Sc : SyA) (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hs : IsCharacterSystem K m Θ) {χ : Gal F →* ℂˣ} (f : HasFiniteLevel₅ χ) :
    IndS F K Θ * cS F χ = IndS F K (Θ * cS K (χ.comp (inc h))) := by
  rw [← resSystem_charSystem h χ]
  exact (((Sc F K h m 1 Θ _).1 hs).2.1 (isCharacterSystem_charSystem Sc f)).symm
theorem exists_isCharacterSystem (Sc : SyA) (m : ℕ) : ∃ Θ, IsCharacterSystem K m Θ := by
  induction m with
  | zero => exact ⟨0, fun P hP => (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.1, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨Θ, h⟩ := ih
    exact ⟨_, (((Sc K K le_rfl m 1 Θ _).1 h).2.2.1 (isCharacterSystem_charSystem Sc (ψ := 1) ⟨K, inferInstance, fun _ _ => rfl⟩)).1⟩
theorem exists_characterSystem_eqOnOrbit (Sc : SyA) (h : F ≤ K) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (hP : P.IsMaximal)
    (a : ∀ t ∈ Gal F, ∀ hP, LocalLanglandsCorrespondence.IC (PolarisedDeformation.pt K (t • P) hP) m (Θ (t • P)))
    (b : ∀ t ∈ Gal F, ∀ s ∈ Gal K, ∀ g, Θ (s • t • P) (s * g * s⁻¹) = Θ (t • P) g) : ∃ Θ', IsCharacterSystem K m Θ' ∧ EqOnOrbit F P Θ' Θ := by
  obtain ⟨Ω, hΩ⟩ := exists_isCharacterSystem (K := K) Sc m
  refine ⟨fun Q => if ∃ t ∈ Gal F, Q = t • P then Θ Q else Ω Q, ⟨fun Q hQ => ?_, fun Q hQ => ?_, fun s hs Q g => ?_⟩, fun t ht => ?_⟩
  · by_cases e : ∃ t ∈ Gal F, Q = t • P
    · simp only [if_pos e]
      obtain ⟨t, ht, rfl⟩ := e
      exact a t ht hQ
    · simp only [if_neg e]
      exact hΩ.1 Q hQ
  · have e : ¬ ∃ t ∈ Gal F, Q = t • P := fun ⟨t, _, e⟩ => hQ (e ▸ mx t hP)
    simp only [if_neg e]
    exact hΩ.2.1 Q hQ
  · have sF := gal_anti h hs
    by_cases e : ∃ t ∈ Gal F, Q = t • P
    · have e' : ∃ t ∈ Gal F, s • Q = t • P := by
        obtain ⟨t, ht, rfl⟩ := e
        exact ⟨s * t, mul_mem sF ht, (mul_smul _ _ _).symm⟩
      simp only [if_pos e, if_pos e']
      obtain ⟨t, ht, rfl⟩ := e
      exact b t ht s hs g
    · have e' : ¬ ∃ t ∈ Gal F, s • Q = t • P := fun ⟨t, ht, e1⟩ =>
        e ⟨s⁻¹ * t, mul_mem (inv_mem sF) ht, by rw [mul_smul, ← e1, inv_smul_smul]⟩
      simp only [if_neg e, if_neg e']
      exact hΩ.2.2 s hs Q g
  · exact if_pos ⟨t, ht, rfl⟩
end
def rep (F : Fld) (Q : Ideal Zb) : Ideal Zb := Classical.epsilon fun P => ∃ t ∈ Gal F, Q = t • P
theorem rep_spec (F : Fld) (Q : Ideal Zb) : ∃ t ∈ Gal F, Q = t • rep F Q :=
  Classical.epsilon_spec (p := fun P => ∃ t ∈ Gal F, Q = t • P) ⟨Q, 1, one_mem _, (one_smul _ _).symm⟩
theorem rep_smul {F : Fld} {s : G} (hs : s ∈ Gal F) (Q : Ideal Zb) : rep F (s • Q) = rep F Q := by
  unfold rep
  congr 1
  funext P
  refine propext ⟨fun ⟨t, ht, e⟩ => ⟨s⁻¹ * t, mul_mem (inv_mem hs) ht, by rw [mul_smul, ← e, inv_smul_smul]⟩,
    fun ⟨t, ht, e⟩ => ⟨s * t, mul_mem hs ht, by rw [mul_smul, ← e]⟩⟩
theorem rep_rep (F : Fld) (Q : Ideal Zb) : rep F (rep F Q) = rep F Q := by
  obtain ⟨t, ht, e⟩ := rep_spec F Q
  conv_rhs => rw [e, rep_smul ht]
theorem orbitRep_isMaximal {F : Fld} {Q : Ideal Zb} (h : Q.IsMaximal) : (rep F Q).IsMaximal := by
  obtain ⟨t, ht, e⟩ := rep_spec F Q
  by_contra n
  exact mx' t n (e ▸ h)
theorem glue {F K : Fld} [NumberField K] (h : F ≤ K) {m : ℕ} (f : Ideal Zb → PrimeIndexedFunctionSystem) (hf : ∀ P, P.IsMaximal → IsCharacterSystem K m (f P)) :
    ∃ Θ, IsCharacterSystem K m Θ ∧ ∀ Q, Q.IsMaximal → EqOnOrbit F (rep F Q) Θ (f (rep F Q)) := by
  refine ⟨fun Q => if Q.IsMaximal then f (rep F Q) Q else 0, ⟨fun Q hQ => ?_, fun Q hQ => if_neg hQ, fun s hs Q g => ?_⟩,
    fun Q hQ t ht => ?_⟩
  · simp only [if_pos hQ]
    exact (hf _ (orbitRep_isMaximal hQ)).1 Q hQ
  · by_cases hQ : Q.IsMaximal
    · simp only [if_pos hQ, if_pos (mx s hQ), rep_smul (gal_anti h hs)]
      exact (hf _ (orbitRep_isMaximal hQ)).2.2 s hs Q g
    · simp only [if_neg hQ, if_neg (mx' s hQ)]; rfl
  · simp only [if_pos (mx t (orbitRep_isMaximal hQ)), rep_smul ht, rep_rep]
theorem big {ι : Type} (T : Finset ι) (f : ι → Fld) (h : ∀ i ∈ T, FiniteDimensional ℚ (f i)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ i ∈ T, f i ≤ N := by
  induction T using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N, fN, e⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h a (Finset.mem_insert_self _ _)
    refine ⟨f a ⊔ N, inferInstance, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_sup_left
    · exact (e i hi).trans le_sup_right
theorem weakInduction_eq_of_same_source (I : AutomorphicTensorProduct.In) {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {b : Isob K} {A A' : Isob k} (w : IsWeakAutomorphicInduction h b A)
    (w' : IsWeakAutomorphicInduction h b A') : A = A' := by
  have ne : ∀ {A : Isob k} {x} (s : ∀ π ∈ A, (π.f.loc x).Sph), ∀ a ∈ satI A x, a ≠ 0 := fun s a ha => by
    obtain ⟨π, m, ha⟩ := Multiset.mem_bind.1 ha
    exact BaseChangeAndInduction.SupportCharacterSeparation.sat_ne I.glob π.f π.2 (s π m) a ha
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k A A' ?_
  filter_upwards [w, w', UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.all_sph I.glob A'] with v a a' s s'
  exact BaseChangeAndInduction.eq_of_eulerPoly_eq (ne s) (ne s') (a.trans a'.symm)
theorem dec (c : Kf) : ∀ g ∈ Gal c.F, ∃ a ∈ Gal c.K, a⁻¹ * g ∈ Gal c.F₁ := by
  intro g hg
  obtain ⟨ξ, h1, h2⟩ := c.C.hom
  have : NeZero c.p := ⟨c.pp.ne_zero⟩
  have tF : c.t ∈ Gal c.F := CharactersWithLocalConditions.Gal_anti c.h c.D.mem
  have e : ξ ⟨c.t, tF⟩ = Multiplicative.ofAdd 1 := by
    have k1 : ξ (⟨c.t, tF⟩⁻¹ * ⟨c.s, c.C.mem⟩) = 1 := (h1 _).2 c.ts
    rw [map_mul, map_inv, h2, inv_mul_eq_one] at k1
    exact k1
  refine ⟨c.t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val, pow_mem c.D.mem _, ?_⟩
  have k2 : ξ ((⟨c.t, tF⟩ ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val)⁻¹ * ⟨g, hg⟩) = 1 := by
    rw [map_mul, map_inv, map_pow, e, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    simp
  exact (h1 _).1 k2
theorem k1M (c : Kf) : c.K₁ ≤ c.M := by rw [c.e]; exact sup_le c.hM c.le
theorem isobaricInner_nsmul_right₂ {k : Fld} [NumberField k] (A C : Isob k) (p : ℕ) : ipI C (p • A) = p * ipI C A := by
  induction p with
  | zero => simp [ipI]
  | succ p ih =>
    have : ipI C (p • A + A) = ipI C (p • A) + ipI C A := by simp [ipI, Multiset.sum_map_add]
    rw [succ_nsmul, this, ih]; ring
theorem cliffE' (Ce : CliffE) {F K F₁ K₁ N : Fld} [NumberField F] [NumberField K] [NumberField F₁] [NumberField K₁] (h : F ≤ K)
    (e : K₁ = K ⊔ F₁) {ψ : Gal K →* ℂˣ} {P : Ideal Zb} {m n : ℕ} {V Θ₁ : PrimeIndexedFunctionSystem} (g : GalOver F F₁)
    (d : ∀ g ∈ Gal F, ∃ a ∈ Gal K, a⁻¹ * g ∈ Gal F₁) (l : Lvl F K₁ N) (f : HasFiniteLevel₅ ψ) (hP : P.IsMaximal) (dp : Deep F N ψ P)
    (sV : IsCharacterSystem F n V) (s₁ : IsCharacterSystem K₁ m Θ₁) (lv : LevAt F N Θ₁ P) (r : CharacterSystemRestriction F₁ V = IndS F₁ K₁ (Θ₁ * cS K ψ)) :
    ∃ Θ : PrimeIndexedFunctionSystem, (∀ t ∈ Gal F, ∀ hP, LocalLanglandsCorrespondence.IC (PolarisedDeformation.pt K (t • P) hP) m (Θ (t • P)) ∧ restrictConjCharacter (WW K₁ (t • P)) 1 (Θ (t • P)) = Θ₁ (t • P) ∧
    ∀ s ∈ Gal K, ∀ g, Θ (s • t • P) (s * g * s⁻¹) = Θ (t • P) g) ∧ LevAt F N Θ P ∧ IndS F K (Θ * cS K ψ) P = V P := by
  subst e
  exact Ce F K h F₁ N ψ P m n V Θ₁ g d l f hP dp sV s₁ lv r
end SystemInvariantPart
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
namespace SystemInvariantPart
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

structure Hy : Prop where
  I : AutomorphicTensorProduct.In
  ws : WsA
  sc : SyA
  ar : ArtinReciprocityForCharacters
  de : DeepEx
  cu : CliffU
  ce : CliffE
  iu : InvariantsOfInductionProduct
  xw : ExactLiftsAreWeakLifts
  xc : WeakCyclicLiftsExact₂
  ax : AxB
structure Cx (c : Kf) : Prop where
  ai : AIx c.F₁ c.K₁
  des : c.DeepInductionsCuspidalDistinct
  diag : c.Diag
  fl0 : c.FiniteOrderCharactersFlat
  flatSystemDescent₂ : c.FlatSystemDescent
def A2 {K : Fld} [NumberField K] (ψ : Gal K →* ℂˣ) (μ : Hecke K) : Prop := HasFiniteLevel₅ ψ ∧ AutomorphicRepresentationsGL.IsArt ψ μ ∧ IsOfFinOrder μ.χ
abbrev tW (c : Kf) (μ : Hecke c.K) (S : Isob c.K₁) : Isob c.K₁ := twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S
abbrev InducedTwistSystem (c : Kf) (Θ : PrimeIndexedFunctionSystem) (ψ : Gal c.K →* ℂˣ) : PrimeIndexedFunctionSystem := IndS c.F c.K (Θ * cS c.K ψ)
abbrev ee (c : Kf) : Gal c.F →* ℂˣ := c.toCfg.sys.η
def IsOrbitExtensionAtLevel (c : Kf) (S₁ : Isob c.K₁) (N : Fld) (P : Ideal Zb) (Θ : PrimeIndexedFunctionSystem) : Prop := IsCharacterSystem c.K (rank S₁) Θ ∧ LevAt c.F N Θ P ∧
  EqOnOrbit c.F P (CharacterSystemRestriction c.K₁ Θ) (wS S₁)
theorem lvK {c : Kf} {N : Fld} (l : Lvl c.F c.M N) : Lvl c.F c.K N := ⟨l.1, l.2.1, c.hM.trans l.2.2⟩
variable (H : Hy) {c : Kf} (X : Cx c) {S₁ : Isob c.K₁} (iS : c.Inv S₁)
include H
theorem a2_ex {K : Fld} [NumberField K] {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : ∃ μ, A2 ψ μ := by
  obtain ⟨η, a, o⟩ := (H.ar K).1 ψ f
  exact ⟨η, f, a, o⟩
theorem isCharacterSystem_wS {K : Fld} [NumberField K] (A : Isob K) : IsCharacterSystem K (rank A) (wS A) := (H.ws K A A).1
theorem unitaryHecke_cyclicChar (c : Kf) : UH c.η := by
  obtain ⟨μ, a, u⟩ := exists_unitary_artin_heckeChar H.ar (finiteLevel_e c.toCfg)
  intro x
  rw [(e_spec c.toCfg).2 x, ← a x]
  exact u x
theorem w_eta (y : Isob c.F) (j : ℕ) : wS (twI (c.η.pow j) y) = wS y * cS c.F (ee c ^ j) := by
  rw [w_tw H.ws, heckeSystem_pow_eq_charSystem_pow (heckeSystem_eq_charSystem_of_artin H.ar (finiteLevel_e c.toCfg) (e_spec c.toCfg).2)]
theorem descent_twist_cyclicChar_pow {S : Isob c.K₁} {y : Isob c.F} (d : c.IsInductionDescent S y) (j : ℕ) : c.IsInductionDescent S (twI (c.η.pow j) y) := by
  obtain ⟨uy, Y, uY, w1, w2⟩ := d
  have u := CuspFormLocalComponents₂.unitary_isobaricTwist (unitaryHecke_pow_nat (unitaryHecke_cyclicChar H c) j) uy
  refine ⟨u, Y, uY, (H.xw c.F c.F₁ c.C.le _ Y).2.1 u ⟨uY, ?_⟩, w2⟩
  have x := ((H.xc c.F c.F₁ c.p c.s c.σ c.η c.C c.pp c.tc y Y uy uY).1 w1).2
  have e : (ee c ^ j).comp (inc c.C.le) = 1 := MonoidHom.ext fun g => by
    rw [MonoidHom.comp_apply, MonoidHom.pow_apply, ((e_spec c.toCfg).1 _).2 g.2, one_pow]; rfl
  rw [w_eta H, resSystem_mul, ← x, resSystem_charSystem c.C.le, e, mul_cS_one (isCharacterSystem_wS H Y)]
theorem ind_eta {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (s : IsCharacterSystem c.K m Θ) {ψ : Gal c.K →* ℂˣ} (f : HasFiniteLevel₅ ψ) (j : ℕ) :
    InducedTwistSystem c Θ ψ * cS c.F (ee c ^ j) = InducedTwistSystem c (Θ * cS c.K (c.ηK ^ j)) ψ := by
  have e : (ee c ^ j).comp (inc c.h) = c.ηK ^ j := rfl
  rw [ind_tw H.sc c.h (isCharacterSystem_mul H.sc s (isCharacterSystem_charSystem H.sc f)) (hasFiniteLevel_pow (finiteLevel_e c.toCfg) j), e, mul_right_comm]
theorem isOrbitExtensionAtLevel_mul_charSystem_pow {N : Fld} {P : Ideal Zb} {Θ : PrimeIndexedFunctionSystem} (l : c.M ≤ N) (a : IsOrbitExtensionAtLevel c S₁ N P Θ) (j : ℕ) : IsOrbitExtensionAtLevel c S₁ N P (Θ * cS c.K (c.ηK ^ j)) := by
  have k : IsTrivialOnGalois₂ c.F₁ (c.ηK ^ j) := fun g hg => by
    have : c.ηK g = 1 := ((e_spec c.toCfg).1 _).2 hg
    rw [MonoidHom.pow_apply, this, one_pow]
  refine ⟨?_, lev_mul a.2.1 (lev_cS (c.hM.trans l) (kl_mono (c.le.trans l) k)), fun t ht => ?_⟩
  · have := isCharacterSystem_mul H.sc a.1 (isCharacterSystem_charSystem H.sc (hasFiniteLevel_pow (finiteLevel_eK c) j))
    rwa [mul_one] at this
  · have e : (c.ηK ^ j).comp (inc c.D.le) = 1 := MonoidHom.ext fun g => k _ (gal_anti c.h₁ g.2)
    rw [resSystem_mul, resSystem_charSystem c.D.le, e, Pi.mul_apply, a.2.2 t ht]
    exact congrFun (mul_cS_one (isCharacterSystem_wS H S₁)) _
include iS
theorem unitary_twist_heckeChar {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (a : A2 ψ μ) : AutomorphicTensorProduct.Unit (tW c μ S₁) :=
  CuspFormLocalComponents₂.unitary_isobaricTwist (LocalLanglandsCorrespondence.mr.unitary_heckeCharCompNorm₂ c.D.le (unitaryHecke_of_isOfFinOrder a.2.2)) iS.1
include X
theorem exE {N : Fld} {P : Ideal Zb} {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} {y : Isob c.F} (l : Lvl c.F c.M N) (hP : P.IsMaximal)
    (lv : LevAt c.F N (wS S₁) P) (a : A2 ψ μ) (dp : Deep c.F N ψ P) (d : c.IsInductionDescent (tW c μ S₁) y) :
    ∃ Θ, IsOrbitExtensionAtLevel c S₁ N P Θ ∧ wS y P = InducedTwistSystem c Θ ψ P := by
  obtain ⟨uy, Y, uY, w1, w2⟩ := d
  have x := ((H.xc c.F c.F₁ c.p c.s c.σ c.η c.C c.pp c.tc y Y uy uY).1 w1).2
  have u₂ := unitary_twist_heckeChar H iS a
  obtain ⟨A, xA⟩ := X.ai _ u₂
  have e : A = Y := weakInduction_eq_of_same_source H.I c.h₁ ((H.xw c.F₁ c.K₁ c.h₁ A _).1 u₂ xA) w2
  have r : CharacterSystemRestriction c.F₁ (wS y) = IndS c.F₁ c.K₁ (wS S₁ * cS c.K ψ) := by
    rw [← x, ← e, xA.2, w_tw H.ws, ← resSystem_heckeSystem c.D.le, heckeSystem_eq_charSystem_of_artin H.ar a.1 a.2.1, mul_res (isCharacterSystem_wS H S₁)]
  obtain ⟨Θ, h1, h2, h3⟩ := cliffE' H.ce c.h c.e (AutomorphicTensorProduct.galOver_of_cyc c.C) (dec c) ⟨l.1, l.2.1, (k1M c).trans l.2.2⟩ a.1 hP dp
    (isCharacterSystem_wS H y) (isCharacterSystem_wS H S₁) lv r
  obtain ⟨Θ', s, o⟩ := exists_characterSystem_eqOnOrbit H.sc c.h hP (fun t ht hP => (h1 t ht hP).1) (fun t ht => (h1 t ht (mx t hP)).2.2)
  refine ⟨Θ', ⟨s, fun t ht u hu g => ?_, fun t ht => ?_⟩, ?_⟩
  · rw [o t ht]; exact h2 t ht u hu g
  · show restrictConjCharacter _ 1 (Θ' (t • P)) = _
    rw [o t ht]; exact (h1 t ht (mx t hP)).2.1
  · rw [← h3]; exact (ind_congr o _).symm
theorem exists_diagonal_part_inducedTwistSystem {N : Fld} {T : Finset (Ideal Zb)} {ψ χ : Gal c.K →* ℂˣ} {μ ν : Hecke c.K} {y : Isob c.F} (ne : T.Nonempty)
    (l : Lvl c.F c.M N) (a : A2 ψ μ) (b : A2 χ ν) (k : IsTrivialOnGalois₂ N χ)
    (hT : ∀ P ∈ T, P.IsMaximal ∧ Deep c.F N ψ P ∧ LevAt c.F N (wS S₁) P) (d : c.IsInductionDescent (tW c μ S₁) y) :
    ∃ Z, c.IsInductionDescent (tW c ν S₁) Z ∧ ∀ P ∈ T, ∀ m Θ, IsCharacterSystem c.K m Θ → LevAt c.F N Θ P → wS y P = InducedTwistSystem c Θ ψ P → wS Z P = InducedTwistSystem c Θ χ P := by
  have fl := X.fl0 ν b.2.2
  have hq := heckeSystem_eq_charSystem_of_artin H.ar b.1 b.2.1
  have uN := LocalLanglandsCorrespondence.mr.unitary_heckeCharCompNorm₂ c.D.le (unitaryHecke_of_isOfFinOrder b.2.2)
  have u' := unitary_rankOne_of_unitaryHecke uN
  obtain ⟨y', uy', wy'⟩ := fl.2.2 ψ⁻¹ (hasFiniteLevel_inv a.1)
  obtain ⟨μ', a'⟩ := a2_ex H (hasFiniteLevel_inv a.1)
  have d' := X.flatSystemDescent₂ _ _ _ ψ⁻¹ y' u' fl a'.1 (tw_mk c a'.2.1 _) uy' wy'
  have lc : ∀ P, LevAt c.F N (cS c.K χ) P := fun P => lev_cS (c.hM.trans l.2.2) k
  obtain ⟨Z, dZ, iZ⟩ := X.diag S₁ _ _ _ (tW c ν S₁) y y' T N ψ iS (inv_of H.I H.ws c u' fl.1 fl.2.1) (tp1 H.I uN) ne l a.1
    (fun P hP => ⟨(hT P hP).1, (hT P hP).2.1, (hT P hP).2.2, by
      rw [← fl.2.1, hq]; exact lev_res ((k1M c).trans l.2.2) (hT P hP).1 (lc P)⟩) (tw_mk c a.2.1 _) (tw_mk c a'.2.1 _) d d'
    ⟨unitary_twist_heckeChar H iS b, by rw [w_tw H.ws, w_one H.ws]⟩
  refine ⟨Z, dZ, fun P hP m Θ s lv w => ?_⟩
  have i2 := H.iu c.F c.K c.h N ψ P _ _ Θ (cS c.K χ) (lvK l) a.1 (hT P hP).1 (hT P hP).2.1 s (isCharacterSystem_charSystem H.sc b.1) lv (lc P)
  rw [hq] at wy'
  rw [← wy', ← show wS y P = IndS c.F c.K (Θ * cS c.K ψ) P from w] at i2
  exact invariantPart_sys H.sc (θ := wS y * wS y') (isCharacterSystem_mul H.sc (isCharacterSystem_wS H y) (isCharacterSystem_wS H y')) l.1 l.2.1 (hT P hP).1 (iZ P hP) i2
theorem descent_not_fixed_by_twist (cd : S₁.card = 1) {N : Fld} {P : Ideal Zb} {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} {y : Isob c.F} (l : Lvl c.F c.M N)
    (hP : P.IsMaximal) (lv : LevAt c.F N (wS S₁) P) (a : A2 ψ μ) (dp : Deep c.F N ψ P) (d : c.IsInductionDescent (tW c μ S₁) y) :
    ∃ P₀ : Ideal Zb, P₀.IsMaximal ∧ ∀ j : ℕ, (wS y * cS c.F (ee c ^ j)) P₀ = wS y P₀ → ee c ^ j = 1 := by
  have pe : ee c ^ c.p = 1 := (H.ax c.toCfg).1.2.1
  have ne : wS y * cS c.F (ee c) ≠ wS y := fun e => by
    have ej : ∀ j : ℕ, wS y * cS c.F (ee c ^ j) = wS y := fun j => by
      induction j with
      | zero =>
        have z : ee c ^ 0 = 1 := MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, pow_zero]; rfl
        rw [z]; exact mul_cS_one (isCharacterSystem_wS H y)
      | succ j ih =>
        have z : ee c ^ (j + 1) = ee c ^ j * ee c :=
          MonoidHom.ext fun g => by rw [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, pow_succ]
        rw [z, cS_mul, ← mul_assoc, ih, e]
    have tj : ∀ j : ℕ, twI (c.η.pow j) y = y := fun j => unitary_eq_of_weilSystem_eq H.I H.ws (descent_twist_cyclicChar_pow H d j).1 d.1 (by rw [w_eta H, ej])
    obtain ⟨uy, Y, uY, w1, w2⟩ := d
    have c2 : (tW c μ S₁).card = 1 := (Multiset.card_map _ _).trans cd
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 c2
    have m : b ∈ tW c μ S₁ := by rw [hb]; exact Multiset.mem_singleton_self b
    have o := (X.des S₁ P N ψ _ iS hP l a.1 lv dp (tw_mk c a.2.1 _)).2.1 b m b m Y Y uY uY (hb ▸ w2) (hb ▸ w2)
    have q := ((H.I.p1 c.F c.F₁ c.p c.s c.σ c.η c.C c.pp y y Y Y uy uy uY uY).1 w1).2.2.1 w1
    rw [o, if_pos rfl, twistOrbitSum, Finset.sum_congr rfl fun j _ => tj j, Finset.sum_const, Finset.card_range, isobaricInner_nsmul_right₂] at q
    exact c.pp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right q.symm)
  obtain ⟨P₀, h₀⟩ := Function.ne_iff.1 ne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h₀
  simp only [Pi.mul_apply] at hg
  have nz : wS y P₀ g ≠ 0 := fun z => hg (by rw [z, zero_mul])
  have mP : P₀.IsMaximal := by
    by_contra n
    exact nz (by rw [(isCharacterSystem_wS H y).2.1 P₀ n]; rfl)
  have mg : g ∈ WW c.F P₀ := by
    by_contra n
    exact nz (characterSystem_eq_zero_off_weilGroup (isCharacterSystem_wS H y) n)
  refine ⟨P₀, mP, fun j hj => ?_⟩
  have e := congrFun hj g
  simp only [Pi.mul_apply] at e
  rw [cS_mem _ mP mg] at e hg
  generalize (⟨g, weilGroup_le_gal₂ c.F P₀ mg⟩ : Gal c.F) = x at e hg
  have e1 : ee c x ^ j = 1 := by
    rw [← MonoidHom.pow_apply]
    exact Units.ext (mul_left_cancel₀ nz (e.trans (mul_one _).symm))
  have e2 : ee c x ≠ 1 := fun z => hg (by rw [z]; simp)
  have e3 : ∀ x, ee c x ^ c.p = 1 := fun x => (MonoidHom.pow_apply _ _ x).symm.trans (DFunLike.congr_fun pe x)
  have : Fact c.p.Prime := ⟨c.pp⟩
  have dv : c.p ∣ j := by
    rw [← orderOf_eq_prime (e3 x) e2]
    exact orderOf_dvd_of_pow_eq_one e1
  obtain ⟨r, rfl⟩ := dv
  exact MonoidHom.ext fun x => by rw [MonoidHom.pow_apply, pow_mul, e3, one_pow]; rfl
end SystemInvariantPart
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
namespace SystemInvariantPart
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

structure NormalisedDescentFixedData (c : Kf) (S₁ : Isob c.K₁) where
  n : Ideal Zb → Fld
  χ : Gal c.K →* ℂˣ
  ν : Hecke c.K
  y : Isob c.F
  P : Ideal Zb
  k : Fld
  hn : ∀ P, P.IsMaximal → Lvl c.F c.M (n P) ∧ LevAt c.F (n P) (wS S₁) P
  a : A2 χ ν
  fk : FiniteDimensional ℚ k
  kl : IsTrivialOnGalois₂ k χ
  mP : P.IsMaximal
  hu : ∀ Z, c.IsInductionDescent (tW c ν S₁) Z → ∃ j : ℕ, y = twI (c.η.pow j) Z
  h0 : ∀ j : ℕ, (wS y * cS c.F (ee c ^ j)) P = wS y P → ee c ^ j = 1
variable {c : Kf} {S₁ : Isob c.K₁}
def IsNormalisedDescent (b : NormalisedDescentFixedData c S₁) (ψ : Gal c.K →* ℂˣ) (μ : Hecke c.K) (y : Isob c.F) : Prop := A2 ψ μ ∧ c.IsInductionDescent (tW c μ S₁) y ∧
  ∃ Θ, IsOrbitExtensionAtLevel c S₁ (b.n b.P) b.P Θ ∧ wS y b.P = InducedTwistSystem c Θ ψ b.P ∧ wS b.y b.P = InducedTwistSystem c Θ b.χ b.P
def Gd (b : NormalisedDescentFixedData c S₁) (P : Ideal Zb) (k : Fld) (Θ : PrimeIndexedFunctionSystem) : Prop := FiniteDimensional ℚ k ∧ IsOrbitExtensionAtLevel c S₁ (b.n P) P Θ ∧ ∃ ψ μ y, IsNormalisedDescent b ψ μ y ∧
  IsTrivialOnGalois₂ k ψ ∧ Deep c.F (b.n P) ψ P ∧ Deep c.F (b.n b.P) ψ b.P ∧ wS y P = InducedTwistSystem c Θ ψ P
variable (H : Hy) (X : Cx c) (iS : c.Inv S₁)
include H
theorem lvl_ex {P : Ideal Zb} (hP : P.IsMaximal) (N₀ : Fld) (f : FiniteDimensional ℚ N₀) :
    ∃ N, Lvl c.F c.M N ∧ N₀ ≤ N ∧ LevAt c.F N (wS S₁) P := by
  obtain ⟨N, fN, gN, l, e⟩ := hasLevel_of_isCharacterSystem H.sc (c.h.trans c.D.le) (isCharacterSystem_wS H S₁) hP (N₀ ⊔ c.M) inferInstance
  exact ⟨N, ⟨fN, gN, le_sup_right.trans l⟩, le_sup_left.trans l, e⟩
include X iS
theorem nonempty_fixedData_of_card_eq_one (cd : S₁.card = 1) : Nonempty (NormalisedDescentFixedData c S₁) := by
  have h : ∀ P : Ideal Zb, ∃ N, P.IsMaximal → Lvl c.F c.M N ∧ LevAt c.F N (wS S₁) P := fun P => by
    by_cases hP : P.IsMaximal
    · obtain ⟨N, a, -, b⟩ := lvl_ex (S₁ := S₁) H hP ⊥ inferInstance
      exact ⟨N, fun _ => ⟨a, b⟩⟩
    · exact ⟨⊥, fun a => absurd a hP⟩
  choose n hn using h
  obtain ⟨P, hP⟩ := Ideal.exists_maximal Zb
  obtain ⟨χ, f, dp⟩ := H.de c.F c.K c.h (n P) {P} (lvK (hn P hP).1) (by simpa using hP)
  have dp := dp P (Finset.mem_singleton_self P)
  obtain ⟨ν, a⟩ := a2_ex H f
  have D := X.des S₁ P (n P) χ _ iS hP (hn P hP).1 f (hn P hP).2 dp (tw_mk c a.2.1 _)
  obtain ⟨y, d⟩ := D.1
  obtain ⟨P₀, m₀, h₀⟩ := descent_not_fixed_by_twist H X iS cd (hn P hP).1 hP (hn P hP).2 a dp d
  obtain ⟨k, fk, kl⟩ := f
  exact ⟨⟨n, χ, ν, y, P₀, k, hn, a, fk, kl, m₀, fun Z dZ => (D.2.2 cd Z y dZ d).2, h₀⟩⟩
theorem exN (b : NormalisedDescentFixedData c S₁) (T : Finset (Ideal Zb)) (hT : ∀ P ∈ T, P.IsMaximal) (N₀ : Fld) (f : FiniteDimensional ℚ N₀) :
    ∃ N ψ μ y, Lvl c.F c.M N ∧ N₀ ≤ N ∧ (∀ P ∈ insert b.P T, Deep c.F N ψ P ∧ b.n P ≤ N) ∧ IsNormalisedDescent b ψ μ y := by
  have hT' : ∀ P ∈ insert b.P T, P.IsMaximal := fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | hP
    · exact b.mP
    · exact hT P hP
  obtain ⟨N₁, f₁, l₁⟩ := big (insert b.P T) b.n fun P hP => (b.hn P (hT' P hP)).1.1
  have := b.fk
  obtain ⟨N, l, le, lv⟩ := lvl_ex (S₁ := S₁) H b.mP (N₀ ⊔ N₁ ⊔ b.k) inferInstance
  have l₂ : ∀ P ∈ insert b.P T, b.n P ≤ N := fun P hP => (l₁ P hP).trans ((le_sup_right.trans le_sup_left).trans le)
  obtain ⟨ψ, fψ, dp⟩ := H.de c.F c.K c.h N _ (lvK l) hT'
  obtain ⟨μ, a⟩ := a2_ex H fψ
  have m₀ := Finset.mem_insert_self b.P T
  have h₀ := b.hn _ b.mP
  obtain ⟨y, d⟩ := (X.des S₁ b.P N ψ _ iS b.mP l fψ lv (dp _ m₀) (tw_mk c a.2.1 _)).1
  obtain ⟨Θ, o, w⟩ := exE H X iS h₀.1 b.mP h₀.2 a (deep_mono (l₂ _ m₀) (dp _ m₀)) d
  obtain ⟨Z, dZ, e⟩ := exists_diagonal_part_inducedTwistSystem H X iS (T := {b.P}) (Finset.singleton_nonempty _) l a b.a (kl_mono (le_sup_right.trans le) b.kl)
    (fun P hP => by rw [Finset.mem_singleton.1 hP]; exact ⟨b.mP, dp _ m₀, lv⟩) d
  have wZ := e _ (Finset.mem_singleton_self _) _ Θ o.1 (lev_mono (l₂ _ m₀) o.2.1) w
  obtain ⟨j, hj⟩ := b.hu Z dZ
  refine ⟨N, ψ, μ, twI (c.η.pow j) y, l, (le_sup_left.trans le_sup_left).trans le, fun P hP => ⟨dp P hP, l₂ P hP⟩, a, descent_twist_cyclicChar_pow H d j,
    _, isOrbitExtensionAtLevel_mul_charSystem_pow H h₀.1.2.2 o j, ?_, ?_⟩
  · rw [w_eta H, ← ind_eta H o.1 fψ, Pi.mul_apply, Pi.mul_apply, w]
  · rw [hj, w_eta H, ← ind_eta H o.1 b.a.1, Pi.mul_apply, Pi.mul_apply, wZ]
theorem uq (cd : S₁.card = 1) (b : NormalisedDescentFixedData c S₁) {P : Ideal Zb} (hP : P.IsMaximal) {k N : Fld} {Θ Θ' : PrimeIndexedFunctionSystem} (g : Gd b P k Θ)
    (l : Lvl c.F c.M N) (lk : k ≤ N) (l₁ : b.n P ≤ N) (l₀ : b.n b.P ≤ N) {ψ' μ' y'} (d₁ : Deep c.F N ψ' P) (d₀ : Deep c.F N ψ' b.P)
    (nm : IsNormalisedDescent b ψ' μ' y') (o' : IsOrbitExtensionAtLevel c S₁ (b.n P) P Θ') (w' : wS y' P = InducedTwistSystem c Θ' ψ' P) : EqOnOrbit c.F P Θ' Θ := by
  obtain ⟨-, o, ψ, μ, y, ⟨a, d, Θ₀, o₀, w₀, v₀⟩, kl, e₁, e₀, w⟩ := g
  obtain ⟨a', d', Θ₁, o₁, w₁, v₁⟩ := nm
  have h₀ := b.hn _ b.mP
  have h₁ := b.hn _ hP
  obtain ⟨Z, dZ, e⟩ := exists_diagonal_part_inducedTwistSystem H X iS (T := {P, b.P}) (Finset.insert_nonempty _ _) l a' a (kl_mono lk kl) (fun Q hQ => by
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact ⟨hP, d₁, lev_mono l₁ h₁.2⟩
    · rw [Finset.mem_singleton.1 hQ]; exact ⟨b.mP, d₀, lev_mono l₀ h₀.2⟩) d'
  have z₁ := e P (by simp) _ Θ' o'.1 (lev_mono l₁ o'.2.1) w'
  have z₀ := e b.P (by simp) _ Θ₁ o₁.1 (lev_mono l₀ o₁.2.1) w₁
  obtain ⟨j, hj⟩ := ((X.des S₁ b.P _ ψ _ iS b.mP h₀.1 a.1 h₀.2 e₀ (tw_mk c a.2.1 _)).2.2 cd y Z d dZ).2
  have wZ : wS Z = wS y * cS c.F (ee c ^ j) := by rw [hj, w_eta H]
  have oj := isOrbitExtensionAtLevel_mul_charSystem_pow H h₀.1.2.2 o₀ j
  have q : EqOnOrbit c.F b.P Θ₁ (Θ₀ * cS c.K (c.ηK ^ j)) := H.cu c.F c.K c.h _ ψ b.P _ _ _ _ (lvK h₀.1) a.1 b.mP e₀ o₁.1 oj.1 o₁.2.1 oj.2.1 (by
    have := congrFun (ind_eta H o₀.1 a.1 j) b.P
    rw [Pi.mul_apply, ← w₀] at this
    exact z₀.symm.trans (by rw [wZ]; exact this))
  have j1 : ee c ^ j = 1 := b.h0 j (by
    have := congrFun (ind_eta H o₀.1 b.a.1 j) b.P
    rw [Pi.mul_apply, ← v₀] at this
    exact this.trans ((ind_congr q _).symm.trans v₁.symm))
  rw [j1, mul_cS_one (isCharacterSystem_wS H y)] at wZ
  exact H.cu c.F c.K c.h _ ψ P _ _ _ _ (lvK h₁.1) a.1 hP e₁ o'.1 o.1 o'.2.1 o.2.1 (z₁.symm.trans (by rw [wZ]; exact w))
theorem exists_goodOrbitExtension (b : NormalisedDescentFixedData c S₁) (P : Ideal Zb) : ∃ k Θ, P.IsMaximal → Gd b P k Θ := by
  by_cases hP : P.IsMaximal
  · obtain ⟨N, ψ, μ, y, l, -, dp, nm⟩ := exN H X iS b {P} (by simpa using hP) ⊥ inferInstance
    have d₁ := dp P (by simp)
    have d₀ := dp b.P (by simp)
    have h₁ := b.hn _ hP
    obtain ⟨Θ, o, w⟩ := exE H X iS h₁.1 hP h₁.2 nm.1 (deep_mono d₁.2 d₁.1) nm.2.1
    obtain ⟨k, fk, kl⟩ := nm.1.1
    exact ⟨k, Θ, fun _ => ⟨fk, o, ψ, μ, y, nm, kl, deep_mono d₁.2 d₁.1, deep_mono d₀.2 d₀.1, w⟩⟩
  · exact ⟨⊥, 0, fun a => absurd a hP⟩
theorem main (fin : c.Fin) (cd : S₁.card = 1) : ∃ Θ, c.IsFlatSystemOf S₁ Θ := by
  obtain ⟨b⟩ := nonempty_fixedData_of_card_eq_one H X iS cd
  choose k f hf using exists_goodOrbitExtension H X iS b
  obtain ⟨Θ, s, hΘ⟩ := glue c.h f fun P hP => (hf P hP).2.1.1
  refine ⟨Θ, finiteLevel_mk s ?_ fun χ fχ => ?_⟩
  · funext Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨t, ht, e⟩ := rep_spec c.F Q
      have e1 := hΘ Q hQ t ht
      have e2 := (hf _ (orbitRep_isMaximal (F := c.F) hQ)).2.1.2.2 t ht
      rw [← e] at e1 e2
      rw [← e2]
      show restrictConjCharacter _ 1 (Θ Q) = restrictConjCharacter _ 1 (f _ Q)
      rw [e1]
    · rw [(isCharacterSystem_wS H S₁).2.1 Q hQ]
      funext g
      simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, s.2.1 Q hQ]
  obtain ⟨ν, a⟩ := a2_ex H fχ
  have sI := isCharacterSystem_ind H.sc c.h (isCharacterSystem_mul H.sc s (isCharacterSystem_charSystem H.sc fχ))
  have hp : ∀ T : Finset (Ideal Zb), T.Nonempty → (∀ P ∈ T, P.IsMaximal) →
      ∃ i ∈ {y | c.IsInductionDescent (tW c ν S₁) y}, ∀ P ∈ T, wS i P = InducedTwistSystem c Θ χ P := by
    intro T ne hT
    have hT' : ∀ P ∈ T.image (rep c.F), P.IsMaximal := fun P hP => by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
      exact orbitRep_isMaximal (hT Q hQ)
    obtain ⟨N₁, f₁, l₁⟩ := big (T.image (rep c.F)) k fun P hP => (hf P (hT' P hP)).1
    obtain ⟨k₀, fk, kl⟩ := fχ
    obtain ⟨N, ψ, μ, y, l, le, dp, nm⟩ := exN H X iS b _ hT' (N₁ ⊔ k₀) inferInstance
    have d₀ := dp b.P (by simp)
    obtain ⟨Z, dZ, e⟩ := exists_diagonal_part_inducedTwistSystem H X iS (ne.image (rep c.F)) l nm.1 a (kl_mono (le_sup_right.trans le) kl) (fun P hP =>
      ⟨hT' P hP, (dp P (Finset.mem_insert_of_mem hP)).1, lev_mono (dp P (Finset.mem_insert_of_mem hP)).2 (b.hn P (hT' P hP)).2⟩) nm.2.1
    refine ⟨Z, dZ, fun Q hQ => ?_⟩
    have m := Finset.mem_image_of_mem (rep c.F) hQ
    have mP := hT' _ m
    have d₁ := dp _ (Finset.mem_insert_of_mem m)
    have h₁ := b.hn _ mP
    obtain ⟨Θ', o, w⟩ := exE H X iS h₁.1 mP h₁.2 nm.1 (deep_mono d₁.2 d₁.1) nm.2.1
    have q := uq H X iS cd b mP (hf _ mP) l ((l₁ _ m).trans (le_sup_left.trans le)) d₁.2 d₀.2 d₁.1 d₀.1 nm o w
    have q' : EqOnOrbit c.F (rep c.F Q) Θ' Θ := fun t ht => (q t ht).trans (hΘ Q (hT Q hQ) t ht).symm
    have z := (e _ m _ Θ' o.1 (lev_mono d₁.2 o.2.1) w).trans (ind_congr q' _)
    obtain ⟨t, ht, e⟩ := rep_spec c.F Q
    have := characterSystem_eq_on_orbit_of_eq (isCharacterSystem_wS H Z) sI z ht
    rwa [← e] at this
  obtain ⟨Z, hZ, e⟩ := exists_system_eq_of_forall_finset _ (fin.1 _) (fun Z => wS Z) _ hp
  refine ⟨Z, (show c.IsInductionDescent _ Z from hZ).1, ?_⟩
  funext P
  by_cases hP : P.IsMaximal
  · exact e P hP
  · rw [(isCharacterSystem_wS H Z).2.1 P hP, sI.2.1 P hP]
end SystemInvariantPart
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem gEx (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Ax : AxB) (Tw : TwF) (De : DeepEx) (Cu : CliffU) (Ce : CliffE) (Iu : InvariantsOfInductionProduct)
    (Xw : ExactLiftsAreWeakLifts) (Xc : WeakCyclicLiftsExact₂) : GEx := by
  intro n Q c hc des fin dg f0 fd S₁ iS cd
  have ai : AIx c.F₁ c.K₁ := (Q c.F₁ c.M c.F₁ c.K₁ (InductionConfiguration.tc₁ c.toCfg) (InductionConfiguration.sol₁ c.toCfg Tw) ((InductionConfiguration.rank_lt c.toCfg).trans_le hc)
    le_rfl c.h₁ (SystemInvariantPart.k1M c)).1
  exact SystemInvariantPart.main ⟨I, Ws, Sc, Ar, De, Cu, Ce, Iu, Xw, Xc, Ax⟩ ⟨ai, des, dg, f0, fd⟩ iS fin cd
end SolubleTowers.N
end
end
