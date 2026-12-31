import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtensionSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InvariantPart
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SplitMultiplicityOne
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneGlobalArgument
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ConverseTheorem
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Qb
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N
open LocalLanglandsCorrespondence (IC)
open LocalLanglandsCorrespondence.ga (chi)
open SolubleTowers.DeepCharacterCliffordTheory (tm p0 mx)
section loc
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}
def IsConstantOnInertia (x : Pt) (θ : G → ℂ) : Prop := ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = θ 1
def IsUnramifiedWithClasses (x : Pt) (θ : G → ℂ) (t : Multiset ℂ) : Prop := 0 ∉ t ∧ ∀ g ∈ x.W, θ g = (t.map (· ^ (-deg x.k x.P g))).sum
def UnramifiedEigenvalues (x : Pt) (θ : G → ℂ) : Multiset ℂ := Classical.epsilon (IsUnramifiedWithClasses x θ)
theorem isConstantOnInertia_of_unramified (h : IC x n θ) (u : ∀ p ∈ dec x.k x.P θ, IsUnramifiedIrreducible p.1) : IsConstantOnInertia x θ := fun g hg => by
  have : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = ((dec x.k x.P θ).map fun _ => (1 : ℂ)).sum := fun g hg => by
    conv_lhs => rw [← LocalLanglandsCorrespondence.ga.dec_sum h, multiset_map_sum_apply₃]
    exact congrArg _ (Multiset.map_congr rfl fun a m => by simp [chi, nrm_I weil x _ hg, u a m g hg])
  rw [this g hg, this 1 (one_mem _)]
theorem isConstantOnInertia_of_add_left (h : IC x n θ) (h' : IC x n' θ') (c : IsConstantOnInertia x (θ + θ')) : IsConstantOnInertia x θ := by
  have u := UnramifiedConstituents.unr_all (LocalLanglandsCorrespondence.ga.isWeilChar_add h h') c
  rw [LocalLanglandsCorrespondence.ga.dec_eq (LocalLanglandsCorrespondence.ga.isWeilChar_add h h') (M := dec x.k x.P θ + dec x.k x.P θ')
    (by rw [Multiset.map_add, Multiset.sum_add, LocalLanglandsCorrespondence.ga.dec_sum h, LocalLanglandsCorrespondence.ga.dec_sum h'])] at u
  exact isConstantOnInertia_of_unramified h fun p m => u p (Multiset.mem_add.2 (.inl m))
theorem isConstantOnInertia_of_sum {ι : Type} [Fintype ι] {f : ι → G → ℂ} (h : ∀ i, IC x n (f i)) (c : IsConstantOnInertia x (∑ i, f i)) (i : ι) : IsConstantOnInertia x (f i) := by
  obtain ⟨m, hm⟩ := LocalLanglandsCorrespondence.ga.exists_ic_multiset_sum (x := x) ((Finset.univ.erase i).val.map f) fun c m => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨n, h j⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i)] at c
  exact isConstantOnInertia_of_add_left (h i) hm c
theorem isUnramifiedWithClasses_eigenvalues (h : IC x n θ) (c : IsConstantOnInertia x θ) : IsUnramifiedWithClasses x θ (UnramifiedEigenvalues x θ) := by
  refine Classical.epsilon_spec (p := IsUnramifiedWithClasses x θ) ⟨(dec x.k x.P θ).map fun p => chi x p (Phi x.k x.P), fun m => ?_, fun g hg => ?_⟩
  · obtain ⟨p, m, e⟩ := Multiset.mem_map.1 m
    have n1 := (UnramifiedConstituents.unr_all h c p m).norm weil x
    refine mul_ne_zero (fun e => by simp [e] at n1) (fun e => ?_) e
    exact q_ne weil x ((Complex.cpow_eq_zero_iff _ _).1 e).1
  · conv_lhs => rw [← LocalLanglandsCorrespondence.ga.dec_sum h, multiset_map_sum_apply₃]
    rw [Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun p m => ?_)
    simp only [chi, Function.comp, Pi.mul_apply, mul_zpow, nrm]
    rw [← (UnramifiedConstituents.unr_all h c p m).val weil x hg, ← Complex.cpow_int_mul, (weil.phi x).2.1]
    congr 2
    push_cast; ring
theorem IsUnramifiedWithClasses.cn {t} (u : IsUnramifiedWithClasses x θ t) : IsConstantOnInertia x θ := fun g hg => by
  rw [u.2 g ((weil.le x).1 hg), u.2 1 (one_mem _), (weil.ker x g ((weil.le x).1 hg)).1.2 hg,
    (weil.ker x 1 (one_mem _)).1.2 (one_mem _)]
theorem IsUnramifiedWithClasses.add {t t'} (u : IsUnramifiedWithClasses x θ t) (u' : IsUnramifiedWithClasses x θ' t') : IsUnramifiedWithClasses x (θ + θ') (t + t') :=
  ⟨by simp [u.1, u'.1], fun g hg => by simp [u.2 g hg, u'.2 g hg]⟩
theorem ur0 : IsUnramifiedWithClasses x 0 0 := ⟨by simp, fun g hg => by simp⟩
theorem isUnramifiedWithClasses_sum {ι : Type} (s : Finset ι) {f : ι → G → ℂ} {t : ι → Multiset ℂ} (h : ∀ i, IsUnramifiedWithClasses x (f i) (t i)) :
    IsUnramifiedWithClasses x (∑ i ∈ s, f i) (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ur0
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n]; exact (h a).add ih
end loc
variable {k k₁ F K : Fld} [NumberField k] [NumberField k₁] [NumberField F] [NumberField K] {P : Ideal Zb} {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {g t : G}
theorem Ur_unique (hP : P.IsMaximal) {θ t t'} (u : IsUnramifiedWithClasses (PolarisedDeformation.pt K P hP) θ t) (u' : IsUnramifiedWithClasses (PolarisedDeformation.pt K P hP) θ t') : t = t' :=
  InductionMatching.sat_eq (k := K) P hP fun g hg => (u.2 g hg).symm.trans (u'.2 g hg)
def fr (K : Fld) [NumberField K] (hP : P.IsMaximal) : Gal K := ⟨Phi K P, InductionMatching.W_le P hP (weil.phi (PolarisedDeformation.pt K P hP)).1⟩
theorem unramifiedChar_eq_frobenius_zpow (hP : P.IsMaximal) (χ : Gal K →* ℂˣ) (hχ : ∀ g : Gal K, (g : G) ∈ Ine P → χ g = 1) (g : Gal K) (hg : (g : G) ∈ WW K P) :
    χ g = χ (fr K hP) ^ (-deg K P g) := by
  have h1 : Phi K P ∈ WW K P := (weil.phi (PolarisedDeformation.pt K P hP)).1
  have h2 : deg K P (Phi K P) = -1 := (weil.phi (PolarisedDeformation.pt K P hP)).2.1
  have mm : (g : G) * Phi K P ^ deg K P g ∈ WW K P := mul_mem hg (zpow_mem h1 _)
  have d0 : deg K P ((g : G) * Phi K P ^ deg K P g) = deg K P g + deg K P (Phi K P ^ deg K P g) :=
    weil.mul (PolarisedDeformation.pt K P hP) g hg _ (zpow_mem h1 (deg K P g))
  have d : deg K P ((g : G) * Phi K P ^ deg K P g) = 0 := by rw [d0, InductionMatching.deg_zpow P hP h1, h2]; ring
  have i : (g : G) * Phi K P ^ deg K P g ∈ LocalInertiaGroup K P := (weil.ker (PolarisedDeformation.pt K P hP) _ mm).1.1 d
  have e := hχ (g * fr K hP ^ deg K P g) (by rw [Subgroup.coe_mul, Subgroup.coe_zpow]; exact i.1)
  rwa [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at e
theorem isUnramifiedWithClasses_mul_charSystem (hP : P.IsMaximal) {θ t} (u : IsUnramifiedWithClasses (PolarisedDeformation.pt K P hP) θ t) (χ : Gal K →* ℂˣ) (hχ : ∀ g : Gal K, (g : G) ∈ Ine P → χ g = 1) :
    IsUnramifiedWithClasses (PolarisedDeformation.pt K P hP) (θ * cS K χ P) (t.map ((χ (fr K hP) : ℂ) * ·)) := by
  refine ⟨fun m => ?_, fun g hg => ?_⟩
  · obtain ⟨a, m, e⟩ := Multiset.mem_map.1 m
    exact u.1 (((mul_eq_zero.1 e).resolve_left (Units.ne_zero _)) ▸ m)
  have hg' : g ∈ WW K P := hg
  have e := unramifiedChar_eq_frobenius_zpow hP χ hχ ⟨g, InductionMatching.W_le P hP hg'⟩ hg'
  have e1 : θ g = (t.map (· ^ (-deg K P g))).sum := u.2 g hg
  show θ g * cS K χ P g = ((t.map ((χ (fr K hP) : ℂ) * ·)).map (· ^ (-deg K P g))).sum
  rw [e1, DeepCharacterCliffordTheory.cS_of hP hg', p0, subgroupExtendByZero_of_mem₂ _ (InductionMatching.W_le P hP hg'), e, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp [mul_zpow, mul_comm]
theorem inv_conj_mem_weilGroup (h : F ≤ K) (h₁ : k₁ ≤ K) (G₀ : ∀ g ∈ Gal K, t⁻¹ * g * t ∈ Gal k₁) (hF : k ≤ F) (hk : k ≤ k₁) (hP : P.IsMaximal) (ht : t ∈ Gal F)
    (hg : g ∈ WW K P) : t⁻¹ * g * t ∈ WW k₁ (t⁻¹ • P) := by
  rw [DeepCharacterCliffordTheory.w_sub (mx hP _) hk]
  rw [DeepCharacterCliffordTheory.w_sub hP (hF.trans h)] at hg
  exact ⟨(DeepCharacterCliffordTheory.mem_weilGroup_smul_iff hP (inv_mem (Gal_anti hF ht))).2 (by simpa [mul_assoc] using hg.1), G₀ g hg.2⟩
theorem inv_conj_mem_gal (G₀ : GalOver F K) (ht : t ∈ Gal F) : ∀ g ∈ Gal K, t⁻¹ * g * t ∈ Gal K := fun g hg => by
  simpa using G₀.2 _ (inv_mem ht) g hg
theorem w_iff (G₀ : GalOver F K) (hP : P.IsMaximal) (ht : t ∈ Gal F) : t⁻¹ * g * t ∈ WW K (t⁻¹ • P) ↔ g ∈ WW K P :=
  ⟨fun h => by simpa [mul_assoc] using inv_conj_mem_weilGroup G₀.1 le_rfl (inv_conj_mem_gal G₀ (inv_mem ht)) le_rfl G₀.1 (mx hP _) (inv_mem ht) h,
    inv_conj_mem_weilGroup G₀.1 le_rfl (inv_conj_mem_gal G₀ ht) le_rfl G₀.1 hP ht⟩
theorem inv_conj_mem_inertia (hg : g ∈ Ine P) : t⁻¹ * g * t ∈ Ine (t⁻¹ • P) := mem_Ine_smul.2 (by simpa [mul_assoc] using hg)
theorem isCharacter_conj_system (G₀ : GalOver F K) (S : IsCharacterSystem K m Θ) (hP : P.IsMaximal) (ht : t ∈ Gal F) : IC (PolarisedDeformation.pt K P hP) m fun g => tm Θ P g t := by
  obtain ⟨ρ, ⟨N, fd, sm⟩, e⟩ := S.1 _ (mx hP t⁻¹)
  obtain ⟨N', fd', le, nr⟩ := exists_normal N
  let c : WW K P →* WW K (t⁻¹ • P) := MonoidHom.mk' (fun g => ⟨_, (w_iff G₀ hP ht).2 g.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
  refine ⟨ρ.comp c, ⟨N', fd', fun g a b => sm _ ⟨inv_conj_mem_inertia a.1, inv_conj_mem_gal G₀ ht _ a.2⟩ (Gal_anti le (show t⁻¹ * g * t ∈ _ by simpa using nr t⁻¹ _ b))⟩, funext fun g => ?_⟩
  rw [tm, e, WeilDeligneTheory.ch, WeilDeligneTheory.ch]
  by_cases hg : g ∈ WW K P
  · rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ ((w_iff G₀ hP ht).2 hg)]; rfl
  · rw [subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (mt (w_iff G₀ hP ht).1 hg)]
theorem res_ind (G₀ : GalOver F K) (S : IsCharacterSystem K m Θ) : CharacterSystemRestriction K (IndS F K Θ) = IndS F K Θ := by
  funext P g
  by_cases hg : g ∈ WW K P
  · rw [CharacterSystemRestriction, restrictConjCharacter_of_mem hg]; simp
  rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg]
  refine (finsum_eq_zero_of_forall_eq_zero fun i => ?_).symm
  by_cases hP : P.IsMaximal
  · exact SystemInvariantPart.characterSystem_eq_zero_off_weilGroup S (mt (w_iff G₀ hP i.out.2).1 hg)
  · rw [S.2.1 _ fun h => hP (by simpa using mx h i.out)]; rfl
theorem place_smul_eq_of_mem_gal₃ (hP : P.IsMaximal) (ht : t ∈ Gal K) : (PolarisedDeformation.pt K (t • P) (mx hP t)).v = (PolarisedDeformation.pt K P hP).v := by
  exact IsDedekindDomain.HeightOneSpectrum.ext (LocalLanglandsCorrespondence.ml.under_smul ht)
def FiniteLevelCharacters (K : Fld) : Subgroup (Gal K →* ℂˣ) where
  carrier := {ψ | HasFiniteLevel₅ ψ}
  one_mem' := ⟨⊥, inferInstance, fun _ _ => rfl⟩
  mul_mem' h h' := ClassFieldsTheory.D.HasFiniteLevel₄.mul h h'
  inv_mem' h := ClassFieldsTheory.D.HasFiniteLevel₄.inv h
def lam (t : G) (G₀ : ∀ g ∈ Gal K, t⁻¹ * g * t ∈ Gal k₁) : FiniteLevelCharacters k₁ →* FiniteLevelCharacters K where
  toFun ψ := ⟨ψ.1.comp (MonoidHom.mk' (fun g => ⟨_, G₀ g g.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])), by
    obtain ⟨N, fd, sm⟩ := ψ.2
    obtain ⟨N', fd', le, nr⟩ := exists_normal N
    exact ⟨N', fd', fun g b => sm _ (Gal_anti le (by simpa using nr t⁻¹ _ b))⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem weilSystem_injective (I : AutomorphicTensorProduct.In) (WS : WsA) {A B : Isob k} (e : wS A = wS B) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k A B ?_
  filter_upwards [UnitarityOfLifts.all_sph I.glob A, UnitarityOfLifts.all_sph I.glob B] with v a b
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt v
  have s := ((WS k A B).2.2.2.2.2.1 P hP).1 (congrFun e P)
  rw [AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I A _ a, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I B _ b, s]
theorem exAct (I : AutomorphicTensorProduct.In) (WS : WsA) (hA : ArtinReciprocityForCharacters) (SY : SyA) : ∃ a : MulAction (FiniteLevelCharacters K) (CF K), ∀ χ ρ, wS {a.smul χ ρ} = wS {ρ} * cS K χ.1 := by
  choose η hη fo using fun χ : FiniteLevelCharacters K => (hA K).1 χ.1 χ.2
  have e : ∀ (χ : FiniteLevelCharacters K) (ρ : CF K), wS {cf (ρ.f.tw (η χ)) ρ.2} = wS {ρ} * cS K χ.1 := fun χ ρ =>
    (WS K {ρ} 0).2.2.2.1 χ.1 (η χ) χ.2 (hη χ)
  refine ⟨{ smul χ ρ := cf (ρ.f.tw (η χ)) ρ.2, one_smul := fun ρ => ?o, mul_smul := fun a b ρ => ?m }, e⟩
  case o => exact Multiset.singleton_inj.1 (weilSystem_injective I WS ((e 1 ρ).trans (SystemInvariantPart.mul_cS_one (WS K {ρ} 0).1)))
  case m =>
    refine Multiset.singleton_inj.1 (weilSystem_injective I WS ((e (a * b) ρ).trans (.trans ?_ (e a (cf (ρ.f.tw (η b)) ρ.2)).symm)))
    rw [e b ρ, Subgroup.coe_mul, SystemInvariantPart.cS_mul]; ring
theorem isUnramifiedWithClasses_satake (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hP : P.IsMaximal) {A : Isob K} (s : SphI A (PolarisedDeformation.pt K P hP).v) :
    IsUnramifiedWithClasses (PolarisedDeformation.pt K P hP) (wS A P) (satI A (PolarisedDeformation.pt K P hP).v) :=
  ⟨fun m => S1.satake_ne_zero_of_spherical I.glob s 0 m rfl, fun g hg => SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum I Z A P hP s hg⟩
theorem isUnramifiedWithClasses_bind (WS : WsA) (hP : P.IsMaximal) (A : Isob K) (c : ∀ ρ ∈ A, IsConstantOnInertia (PolarisedDeformation.pt K P hP) (wS {ρ} P)) :
    IsUnramifiedWithClasses (PolarisedDeformation.pt K P hP) (wS A P) (A.bind fun ρ => UnramifiedEigenvalues (PolarisedDeformation.pt K P hP) (wS {ρ} P)) := by
  induction A using Multiset.induction_on with
  | empty =>
    have : wS (0 : Isob K) = 0 := by simpa using (WS K 0 0).2.1
    rw [this]; exact ur0
  | cons a A ih =>
    rw [Multiset.cons_bind, ← Multiset.singleton_add, (WS K {a} A).2.1]
    exact (isUnramifiedWithClasses_eigenvalues ((WS K {a} 0).1.1 P hP) (c a (by simp))).add (ih fun ρ m => c ρ (Multiset.mem_cons_of_mem m))
theorem isConstantOnInertia_singleton_of_mem (WS : WsA) (hP : P.IsMaximal) (A : Isob K) (c : IsConstantOnInertia (PolarisedDeformation.pt K P hP) (wS A P)) : ∀ ρ ∈ A, IsConstantOnInertia (PolarisedDeformation.pt K P hP) (wS {ρ} P) := by
  intro ρ m
  obtain ⟨A, rfl⟩ := Multiset.exists_cons_of_mem m
  rw [← Multiset.singleton_add, (WS K {ρ} A).2.1] at c
  exact isConstantOnInertia_of_add_left ((WS K {ρ} 0).1.1 P hP) ((WS K A 0).1.1 P hP) c
end SolubleTowers.Qb
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Qb
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N
open LocalLanglandsCorrespondence (IC)
open LocalLanglandsCorrespondence.ga (chi)
open SolubleTowers.DeepCharacterCliffordTheory (tm p0 mx)
structure FourFieldConfiguration (k k₁ F K : Fld) : Prop where
  hF : k ≤ F
  g1 : GalOver k k₁
  hK : F ≤ K
  h1 : k₁ ≤ K
  sup : ∀ g, g ∈ Gal F → g ∈ Gal k₁ → g ∈ Gal K
abbrev GaloisCosetSpace (F K : Fld) : Type := Gal F ⧸ (Gal K).subgroupOf (Gal F)
variable {k k₁ F K : Fld} [NumberField k] [NumberField k₁] [NumberField F] [NumberField K] {P : Ideal Zb} {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {g t : G}
instance ftI : Fintype (GaloisCosetSpace F K) := DeepCharacterCliffordTheory.ft F K
theorem FourFieldConfiguration.g0 (s : FourFieldConfiguration k k₁ F K) (ht : t ∈ Gal F) : ∀ g ∈ Gal K, t⁻¹ * g * t ∈ Gal k₁ := fun g hg =>
  inv_conj_mem_gal s.g1 (Gal_anti s.hF ht) g (Gal_anti s.h1 hg)
theorem FourFieldConfiguration.gal (s : FourFieldConfiguration k k₁ F K) : GalOver F K := ⟨s.hK, fun t ht g hg =>
  s.sup _ (mul_mem (mul_mem ht (Gal_anti s.hK hg)) (inv_mem ht)) (s.g1.2 _ (Gal_anti s.hF ht) _ (Gal_anti s.h1 hg))⟩
def lm (s : FourFieldConfiguration k k₁ F K) (i : GaloisCosetSpace F K) : FiniteLevelCharacters k₁ →* FiniteLevelCharacters K := lam (i.out : G) (s.g0 i.out.2)
def pk (k₁ : Fld) [NumberField k₁] (hP : P.IsMaximal) (i : GaloisCosetSpace F K) : AutomorphicTensorProduct.Pl k₁ := (PolarisedDeformation.pt k₁ ((i.out : G)⁻¹ • P) (mx hP _)).v
theorem und_pk_eq_pt (s : FourFieldConfiguration k k₁ F K) (hP : P.IsMaximal) (i : GaloisCosetSpace F K) : und s.g1.1 (pk k₁ hP i) = (PolarisedDeformation.pt k P hP).v :=
  (S1.under_place_eq _ _ _).trans (place_smul_eq_of_mem_gal₃ hP (inv_mem (Gal_anti s.hF i.out.2)))
theorem same {Q} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (e : (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt K Q hQ).v) : ∃ s ∈ Gal K, Q = s • P :=
  (CMBaseChange.f1 K K ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩).2.2.2.2.1 P hP Q hQ e
theorem pk_injective_of_dec_inf_le (s : FourFieldConfiguration k k₁ F K) (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁) {i j : GaloisCosetSpace F K} (e : pk k₁ hP i = pk k₁ hP j) : i = j := by
  obtain ⟨a, ha, e⟩ := same _ _ e
  have hi := Gal_anti s.hF i.out.2
  have d : (j.out : G) * a * (i.out : G)⁻¹ ∈ Gal k₁ := sp ⟨show ((j.out : G) * a * (i.out : G)⁻¹) • P = P by
    rw [mul_smul, mul_smul, ← e, smul_inv_smul], (Gal k).mul_mem ((Gal k).mul_mem (Gal_anti s.hF j.out.2) (Gal_anti s.g1.1 ha)) ((Gal k).inv_mem hi)⟩
  rw [← i.out_eq', ← j.out_eq']
  refine QuotientGroup.eq.2 (s.sup _ (i.out⁻¹ * j.out).2 ?_)
  simpa [mul_assoc] using mul_mem (inv_conj_mem_gal s.g1 hi _ d) (inv_mem ha)
def UnramifiedFiniteLevelCharacters (K : Fld) (P : Ideal Zb) : Subgroup (FiniteLevelCharacters K) where
  carrier := {χ | ∀ g : Gal K, (g : G) ∈ Ine P → χ.1 g = 1}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb g hg := by simp [ha g hg, hb g hg]
  inv_mem' {a} ha g hg := by simp [ha g hg]
def U (s : FourFieldConfiguration k k₁ F K) (P : Ideal Zb) : Subgroup (FiniteLevelCharacters k₁) := ⨅ i, (UnramifiedFiniteLevelCharacters K P).comap (lm s i)
def vl (g : Gal K) : FiniteLevelCharacters K →* ℂˣ where
  toFun χ := χ.1 g
  map_one' := rfl
  map_mul' _ _ := rfl
def HasUnramifiedValuesOn (T : Finset (AutomorphicTensorProduct.Pl k₁)) (z : AutomorphicTensorProduct.Pl k₁ → ℂˣ) (χ : Gal k₁ →* ℂˣ) : Prop :=
  ∀ P hP, (PolarisedDeformation.pt k₁ P hP).v ∈ T → ∀ g : Gal k₁, (g : G) ∈ WW k₁ P → χ g = z (PolarisedDeformation.pt k₁ P hP).v ^ (-deg k₁ P g)
variable {T : Finset (AutomorphicTensorProduct.Pl k₁)} {z : AutomorphicTensorProduct.Pl k₁ → ℂˣ} {ψ : FiniteLevelCharacters k₁}
theorem FourFieldConfiguration.w (s : FourFieldConfiguration k k₁ F K) (hP : P.IsMaximal) (ht : t ∈ Gal F) (hg : g ∈ WW K P) : t⁻¹ * g * t ∈ WW k₁ (t⁻¹ • P) :=
  inv_conj_mem_weilGroup s.hK s.h1 (s.g0 ht) s.hF s.g1.1 hP ht hg
theorem conjChar_value_eq_zpow_neg_deg (s : FourFieldConfiguration k k₁ F K) (c : HasUnramifiedValuesOn T z ψ.1) (hP : P.IsMaximal) {i : GaloisCosetSpace F K} (m : pk k₁ hP i ∈ T) (g : Gal K) (hg : (g : G) ∈ WW K P) :
    vl g (lm s i ψ) = z (pk k₁ hP i) ^ (-deg k₁ ((i.out : G)⁻¹ • P) ((i.out : G)⁻¹ * g * i.out)) :=
  c _ _ m ⟨_, s.g0 i.out.2 g g.2⟩ (s.w hP i.out.2 hg)
theorem mem_weilGroup_of_mem_inertia (hP : P.IsMaximal) {g : Gal K} (hg : (g : G) ∈ Ine P) : (g : G) ∈ WW K P := (weil.le (PolarisedDeformation.pt K P hP)).1 ⟨hg, g.2⟩
theorem deg0 (s : FourFieldConfiguration k k₁ F K) (hP : P.IsMaximal) (ht : t ∈ Gal F) (hg : g ∈ WW K P) : deg k₁ (t⁻¹ • P) (t⁻¹ * g * t) = 0 ↔ g ∈ Ine P :=
  (weil.ker (PolarisedDeformation.pt k₁ _ (mx hP t⁻¹)) _ (s.w hP ht hg)).1.trans
    ⟨fun h => by simpa [mul_assoc] using inv_conj_mem_inertia (t := t⁻¹) (P := t⁻¹ • P) h.1, fun h => ⟨inv_conj_mem_inertia h, s.g0 ht g (InductionMatching.W_le P hP hg)⟩⟩
theorem mem_unramified_of_hasUnramifiedValuesOn (s : FourFieldConfiguration k k₁ F K) (c : HasUnramifiedValuesOn T z ψ.1) (hP : P.IsMaximal) (m : ∀ i : GaloisCosetSpace F K, pk k₁ hP i ∈ T) : ψ ∈ U s P :=
  Subgroup.mem_iInf.2 fun i g hg => (conjChar_value_eq_zpow_neg_deg s c hP (m i) g (mem_weilGroup_of_mem_inertia hP hg)).trans (by
    rw [(deg0 s hP i.out.2 (mem_weilGroup_of_mem_inertia hP hg)).2 hg]; simp)
theorem exists_char_conj_ratio_orderOf_gt (s : FourFieldConfiguration k k₁ F K) (hX : GaloisCharactersWithGivenValues) (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁) {Q} (hQ : Q.IsMaximal) (i₀ : GaloisCosetSpace F K) (N : ℕ) :
    ∃ ψ ∈ U s P ⊓ U s Q, ∀ i, i ≠ i₀ → N < orderOf (vl (fr K hP) (lm s i ψ / lm s i₀ ψ)) := by
  have fw : ((fr K hP : Gal K) : G) ∈ WW K P := (weil.phi (PolarisedDeformation.pt K P hP)).1
  obtain ⟨n, hn⟩ : ∃ n, n = -deg k₁ ((i₀.out : G)⁻¹ • P) ((i₀.out : G)⁻¹ * fr K hP * i₀.out) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := fun e => by
    have a := (deg0 s hP i₀.out.2 fw).1 (neg_eq_zero.1 (hn.symm.trans e))
    have b := (weil.ker (PolarisedDeformation.pt K P hP) _ fw).1.2 ⟨a, (fr K hP).2⟩
    have c := (weil.phi (PolarisedDeformation.pt K P hP)).2.1
    exact absurd (b.symm.trans c) (by decide)
  have M0 : n.natAbs * N + 1 ≠ 0 := by omega
  have pr := (Complex.isPrimitiveRoot_exp _ M0).isUnit_unit M0
  generalize ((Complex.isPrimitiveRoot_exp _ M0).isUnit M0).unit = ζ at pr
  have fo : IsOfFinOrder ζ := pr.isOfFinOrder M0
  let T := Finset.univ.image (pk (F := F) (K := K) k₁ hP) ∪ Finset.univ.image (pk (F := F) (K := K) k₁ hQ)
  have : Infinite (AutomorphicTensorProduct.Pl k₁) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset T
  obtain ⟨χ, f, -, c, -⟩ := hX k₁ T (fun v => if v = pk k₁ hP i₀ then ζ else 1) u 1
    (fun v _ => by split_ifs; exacts [fo, IsOfFinOrder.one]) hu one_pos (one_dvd _)
  replace c : HasUnramifiedValuesOn T (fun v => if v = pk k₁ hP i₀ then ζ else 1) (⟨χ, f⟩ : FiniteLevelCharacters k₁).1 := c
  have m : ∀ i : GaloisCosetSpace F K, pk k₁ hP i ∈ T := fun i => by simp [T]
  refine ⟨⟨χ, f⟩, ⟨mem_unramified_of_hasUnramifiedValuesOn s c hP m, mem_unramified_of_hasUnramifiedValuesOn s c hQ fun i => by simp [T]⟩, fun i ne => ?_⟩
  rw [map_div, conjChar_value_eq_zpow_neg_deg (ψ := ⟨χ, f⟩) s c hP (m i) _ fw, conjChar_value_eq_zpow_neg_deg (ψ := ⟨χ, f⟩) s c hP (m i₀) _ fw, if_pos rfl,
    if_neg fun e => ne (pk_injective_of_dec_inf_le s hP sp e), ← hn, one_zpow, one_div, orderOf_inv]
  have po := (fo.zpow (i := n)).orderOf_pos
  have e := pow_orderOf_eq_one (ζ ^ n)
  generalize orderOf (ζ ^ n) = r at po e
  rw [← zpow_natCast, ← zpow_mul, pr.zpow_eq_one_iff_dvd, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at e
  have := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.2 n0) po) e
  by_contra q
  have := Nat.mul_le_mul_left n.natAbs (not_lt.1 q)
  omega
theorem exists_char_conj_ratio_prod_ramified (s : FourFieldConfiguration k k₁ F K) (hX : GaloisCharactersWithGivenValues) (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁) (ur : Ine P ≤ Gal K)
    (big : ∀ x, und s.g1.1 x = (PolarisedDeformation.pt k P hP).v → Fintype.card (GaloisCosetSpace F K) + 1 < Ideal.absNorm x.asIdeal)
    {W : Type} (Q : W → Ideal Zb) (hQ : ∀ w, (Q w).IsMaximal) (R : Finset W)
    (hR : ∀ w ∈ R, (PolarisedDeformation.pt k (Q w) (hQ w)).v ≠ (PolarisedDeformation.pt k P hP).v) (i₀ : GaloisCosetSpace F K) : ∃ ψ, (∀ w ∈ R, ψ ∈ U s (Q w)) ∧
      ∀ J : Finset (GaloisCosetSpace F K), J.Nonempty → i₀ ∉ J → ∏ i ∈ J, (lm s i ψ / lm s i₀ ψ) ∉ UnramifiedFiniteLevelCharacters K P := by
  let T := (Finset.univ.erase i₀).image (pk (F := F) (K := K) k₁ hP) ∪ R.biUnion fun w => Finset.univ.image (pk (F := F) (K := K) k₁ (hQ w))
  have b := big _ (und_pk_eq_pt s hP i₀)
  obtain ⟨χ, f, -, c, d⟩ := hX k₁ T (fun _ => 1) (pk k₁ hP i₀) (Ideal.absNorm (pk k₁ hP i₀).asIdeal - 1)
    (fun v _ => IsOfFinOrder.one) (fun m => by
      rcases Finset.mem_union.1 m with m | m
      · obtain ⟨j, a, e⟩ := Finset.mem_image.1 m
        exact Finset.ne_of_mem_erase a (pk_injective_of_dec_inf_le s hP sp e)
      · obtain ⟨w, a, m⟩ := Finset.mem_biUnion.1 m
        obtain ⟨j, -, e⟩ := Finset.mem_image.1 m
        exact hR w a ((und_pk_eq_pt s _ j).symm.trans ((congrArg _ e).trans (und_pk_eq_pt s hP i₀)))) (by omega) dvd_rfl
  replace c : HasUnramifiedValuesOn T (fun _ => 1) (⟨χ, f⟩ : FiniteLevelCharacters k₁).1 := c
  obtain ⟨a, ha, o⟩ := d _ (mx hP (i₀.out : G)⁻¹) rfl
  refine ⟨⟨χ, f⟩, fun w m => mem_unramified_of_hasUnramifiedValuesOn s c (hQ w) fun i => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, m, by simp⟩), fun J ne n un => ?_⟩
  have gi : (i₀.out : G) * a * (i₀.out : G)⁻¹ ∈ Ine P := by simpa using inv_conj_mem_inertia (t := (i₀.out : G)⁻¹) ha
  have e : vl ⟨_, ur gi⟩ _ = 1 := un ⟨_, ur gi⟩ gi
  have v0 : vl ⟨_, ur gi⟩ (lm s i₀ ⟨χ, f⟩) = χ a := congrArg χ (Subtype.ext (show _ * (_ * _ * _) * _ = _ by simp [mul_assoc]))
  rw [map_prod, Finset.prod_congr rfl (g := fun _ => (χ a)⁻¹) fun i m => by
    rw [map_div, v0, conjChar_value_eq_zpow_neg_deg (ψ := ⟨χ, f⟩) s c hP (i := i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_erase.2 ⟨fun e => n (e ▸ m), Finset.mem_univ _⟩))) _ (mem_weilGroup_of_mem_inertia hP gi)]
    simp, Finset.prod_const, inv_pow, inv_eq_one] at e
  have := orderOf_le_of_pow_eq_one ne.card_pos e
  have := Finset.card_le_univ J
  omega
abbrev pP (w : AutomorphicTensorProduct.Pl K) : Ideal Zb := (ptV K w).P
theorem pm (w : AutomorphicTensorProduct.Pl K) : (pP w).IsMaximal := (ptV K w).max
theorem pv (w : AutomorphicTensorProduct.Pl K) : (PolarisedDeformation.pt K (pP w) (pm w)).v = w := IsDedekindDomain.HeightOneSpectrum.ext (ptV K w).ov
theorem pu (h : k ≤ K) (w : AutomorphicTensorProduct.Pl K) : (PolarisedDeformation.pt k (pP w) (pm w)).v = und h w := (S1.under_place_eq h _ _).symm.trans (congrArg _ (pv w))
theorem eq_of_satake_eq_split_places (I : AutomorphicTensorProduct.In) {d s σ η} (C : CycExt k k₁ d s σ η) (hd : d.Prime) (h₁ : k₁ ≤ K) (A B : Isob K)
    (h : ∀ᶠ w in cofinite, Dec (pP w) ⊓ Gal k ≤ Gal k₁ → satI A w = satI B w) : A = B := by
  refine splitSMO I K d hd A B ?_
  filter_upwards [h, BaseChangeAndInduction.eventually_placeUnder (h := h₁) (TotallyRealFunctoriality.x2.eventually_cofinite_under₂ C.le (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae C.le))] with w₁ a u nd
  refine a (((CMBaseChange.f1 k k₁ (AutomorphicTensorProduct.galOver_of_cyc C)).1 _ (pm w₁)).1 ?_)
  rw [pu (C.le.trans h₁), BaseChangeAndInduction.placeUnder_trans₂ C.le h₁]
  have nd' : ¬ d ∣ fQ (und h₁ w₁) := fun q => nd (by
    rw [fQ, BaseChangeAndInduction.fd_trans (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le k₁) h₁ w₁]; exact q.mul_right _)
  generalize und h₁ w₁ = w at u nd'
  by_contra ns
  have P := AutomorphicTensorProduct.places k k₁ d s σ η C hd (und C.le w)
  obtain ⟨w', hw'⟩ := P.2.2.1.1 ns
  have one : {x | und C.le x = und C.le w} = {w'} := Set.ext fun x => by
    have := P.1 x
    rw [hw'] at this
    simpa using this.symm
  have ww : w = w' := by
    have : w ∈ ({w'} : Set (AutomorphicTensorProduct.Pl k₁)) := one ▸ rfl
    exact this
  have f1 : fd C.le w = d := by
    have := u
    rw [UnrIn, one, finsum_mem_singleton, AutomorphicTensorProduct.relfinrank_cyc C hd, ← ww] at this
    exact this
  refine nd' ?_
  rw [fQ, BaseChangeAndInduction.fd_trans (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le k) C.le w, f1]
  exact Dvd.intro_left _ rfl
theorem big_ae (c : ℕ) : ∀ᶠ x : AutomorphicTensorProduct.Pl K in cofinite, c < Ideal.absNorm x.asIdeal :=
  eventually_cofinite.2 (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) c).preimage
    (f := fun x : AutomorphicTensorProduct.Pl K => x.asIdeal) fun a _ b _ e => IsDedekindDomain.HeightOneSpectrum.ext e).subset fun x h => not_lt.1 h)
theorem ram (N : Fld) (fd : FiniteDimensional ℚ N) : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, Ine (pP w) ≤ Gal N :=
  (ClassFieldsTheory.A.ram_ae K N).mono fun w h => h _ (ptV K w).ov
theorem eventually_cofinite_mem_Un (χ : FiniteLevelCharacters K) : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, χ ∈ UnramifiedFiniteLevelCharacters K (pP w) := by
  obtain ⟨N, fd, h⟩ := χ.2
  exact (ram N fd).mono fun w a g hg => h g (a hg)
theorem U_ae (s : FourFieldConfiguration k k₁ F K) (ψ : FiniteLevelCharacters k₁) : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, ψ ∈ U s (pP w) :=
  (eventually_all.2 fun i => eventually_cofinite_mem_Un (lm s i ψ)).mono fun w a => Subgroup.mem_iInf.2 a
def cj (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) (i : GaloisCosetSpace F K) : G → ℂ := fun g => tm Θ P g i.out
theorem ind_eq (s : FourFieldConfiguration k k₁ F K) (S : IsCharacterSystem K m Θ) (hP : P.IsMaximal) (ψ : FiniteLevelCharacters k₁) :
    IndS F K (Θ * cS k₁ ψ.1) P = ∑ i : GaloisCosetSpace F K, cj Θ P i * cS K (lm s i ψ).1 P := by
  funext g
  rw [DeepCharacterCliffordTheory.ind_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cj, tm, Pi.mul_apply]
  by_cases hg : g ∈ WW K P
  · rw [DeepCharacterCliffordTheory.cS_of hP hg, DeepCharacterCliffordTheory.cS_of (mx hP _) (s.w hP i.out.2 hg), p0, p0, subgroupExtendByZero_of_mem₂ _ (InductionMatching.W_le P hP hg),
      subgroupExtendByZero_of_mem₂ _ (s.g0 i.out.2 g (InductionMatching.W_le P hP hg))]; rfl
  · rw [SystemInvariantPart.characterSystem_eq_zero_off_weilGroup S (mt (w_iff s.gal hP i.out.2).1 hg), zero_mul, zero_mul]
theorem res_cS (h₁ : k₁ ≤ K) (S : IsCharacterSystem K m Θ) (ψ : Gal k₁ →* ℂˣ) : Θ * cS k₁ ψ = Θ * cS K (ψ.comp (inc h₁)) := by
  funext P g
  simp only [Pi.mul_apply]
  by_cases hP : P.IsMaximal
  swap; · simp [S.2.1 P hP]
  by_cases hg : g ∈ WW K P
  · have hg' := hg
    rw [DeepCharacterCliffordTheory.w_sub hP h₁] at hg'
    rw [DeepCharacterCliffordTheory.cS_of hP hg, DeepCharacterCliffordTheory.cS_of hP hg'.1, p0, p0, subgroupExtendByZero_of_mem₂ _ hg'.2, subgroupExtendByZero_of_mem₂ _ (Gal_anti h₁ hg'.2)]; rfl
  · rw [SystemInvariantPart.characterSystem_eq_zero_off_weilGroup S hg, zero_mul, zero_mul]
theorem hasFiniteLevel_restrict_of_le (h₁ : k₁ ≤ K) {ψ : Gal k₁ →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (ψ.comp (inc h₁)) := let ⟨N, fd, h⟩ := f; ⟨N, fd, fun g hg => h _ hg⟩
end SolubleTowers.Qb
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.Qb
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N
open LocalLanglandsCorrespondence (IC)
open LocalLanglandsCorrespondence.ga (chi)
open SolubleTowers.DeepCharacterCliffordTheory (tm p0 mx)
variable {k k₁ F K : Fld} [NumberField k] [NumberField k₁] [NumberField F] [NumberField K] {P : Ideal Zb} {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {g t : G}
def IsSplitPrimeIn (k k₁ : Fld) (P : Ideal Zb) : Prop := Dec P ⊓ Gal k ≤ Gal k₁
def Gd (k k₁ F K : Fld) (Θ : PrimeIndexedFunctionSystem) (P : Ideal Zb) : Prop := IsSplitPrimeIn k k₁ P ∧ ∀ t ∈ Gal F, ∀ g ∈ LocalInertiaGroup K (t • P), Θ (t • P) g = Θ (t • P) 1
theorem good_prime_gal_smul (s : FourFieldConfiguration k k₁ F K) (h : Gd k k₁ F K Θ P) (ht : t ∈ Gal F) : Gd k k₁ F K Θ (t • P) := by
  have hk := Gal_anti s.hF ht
  refine ⟨fun g hg => ?_, fun a ha => by simpa only [mul_smul] using h.2 _ (mul_mem ha ht)⟩
  have e : g • t • P = t • P := hg.1
  have := h.1 (x := t⁻¹ * g * t) ⟨show (t⁻¹ * g * t) • P = P by rw [mul_smul, mul_smul, e, inv_smul_smul],
    (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem hk) hg.2) hk⟩
  simpa [mul_assoc] using s.g1.2 _ hk _ this
theorem Cn_cj_of_Gd (s : FourFieldConfiguration k k₁ F K) (h : Gd k k₁ F K Θ P) (hP : P.IsMaximal) (i : GaloisCosetSpace F K) : IsConstantOnInertia (PolarisedDeformation.pt K P hP) (cj Θ P i) := fun g hg => by
  have := h.2 _ (inv_mem i.out.2) _ ⟨inv_conj_mem_inertia hg.1, inv_conj_mem_gal s.gal i.out.2 _ hg.2⟩
  simpa [cj, tm] using this
def i1 (F K : Fld) : GaloisCosetSpace F K := QuotientGroup.mk 1
theorem conjSystem_one (S : IsCharacterSystem K m Θ) : cj Θ P (i1 F K) = Θ P := funext fun g => by
  have := DeepCharacterCliffordTheory.q_eq (QuotientGroup.out_eq' (i1 F K))
  exact (DeepCharacterCliffordTheory.Eqv.tm (H := Gal K) S.2.2 this).trans (by simp [tm])
theorem eventually_good_of_split (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (s : FourFieldConfiguration k k₁ F K) (S : IsCharacterSystem K m Θ) (A : Isob K) (e : wS A = IndS F K (Θ * cS k₁ 1)) :
    ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, IsSplitPrimeIn k k₁ (pP w) → Gd k k₁ F K Θ (pP w) := by
  rw [res_cS s.h1 S, show (1 : Gal k₁ →* ℂˣ).comp (inc s.h1) = 1 from rfl, SystemInvariantPart.mul_cS_one S] at e
  filter_upwards [S1.ev_fib s.hK (p := fun x => SphI A x) (UnitarityOfLifts.all_sph I.glob A)] with w a sp
  refine ⟨sp, fun t ht => ?_⟩
  have hQ := mx (pm w) t
  have c := (isUnramifiedWithClasses_satake I Z hQ (a _ ((S1.under_place_eq _ _ _).trans ((place_smul_eq_of_mem_gal₃ (pm w) ht).trans (pu s.hK w))))).cn
  have e2 : wS A (t • pP w) = ∑ i : GaloisCosetSpace F K, cj Θ (t • pP w) i := funext fun g => by rw [e, DeepCharacterCliffordTheory.ind_sum, Finset.sum_apply]; rfl
  rw [e2] at c
  have := isConstantOnInertia_of_sum (f := cj Θ (t • pP w)) (fun i => isCharacter_conj_system s.gal S hQ i.out.2) c (i1 F K)
  rwa [conjSystem_one S] at this
theorem ev_sph (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (WS : WsA) (A : Isob K) : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite,
    IsUnramifiedWithClasses (PolarisedDeformation.pt K (pP w) (pm w)) (wS A (pP w)) (satI A w) := (UnitarityOfLifts.all_sph I.glob A).mono fun w a => by
  have := isUnramifiedWithClasses_satake I Z (pm w) (A := A) (by rw [pv]; exact a)
  rwa [pv] at this
theorem core (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (WS : WsA) (hA : ArtinReciprocityForCharacters) (SY : SyA) (hS : AlgebraicTwistSeparation) (hX : GaloisCharactersWithGivenValues) (s : FourFieldConfiguration k k₁ F K) (hΘ : IsCharacterSystem K m Θ)
    (sm : ∀ A B : Isob K, (∀ᶠ w in cofinite, IsSplitPrimeIn k k₁ (pP w) → satI A w = satI B w) → A = B)
    (S : FiniteLevelCharacters k₁ → Isob K) (e : ∀ ψ, wS (S ψ) = IndS F K (Θ * cS k₁ ψ.1)) :
    ∃ X : Isob K, X ≤ S 1 ∧ ∀ P, P.IsMaximal → Gd k k₁ F K Θ P → wS X P = Θ P := by
  obtain ⟨act, ha⟩ := exAct (K := K) I WS hA SY
  have ga := eventually_good_of_split I Z s hΘ (S 1) (e 1)
  let W := {w : AutomorphicTensorProduct.Pl K // Gd k k₁ F K Θ (pP w)}
  have dn : ∀ {q : AutomorphicTensorProduct.Pl K → Prop}, (∀ᶠ w in cofinite, q w) → ∀ᶠ w : W in cofinite, q w.1 := fun e =>
    Subtype.val_injective.tendsto_cofinite.eventually e
  have ic : ∀ (A : Isob K) (w : AutomorphicTensorProduct.Pl K), IC (PolarisedDeformation.pt K (pP w) (pm w)) _ (wS A (pP w)) := fun A w => (WS K A 0).1.1 _ _
  have uY : ∀ (w : W) i, IsUnramifiedWithClasses _ _ _ := fun w i => isUnramifiedWithClasses_eigenvalues (isCharacter_conj_system s.gal hΘ (pm w.1) i.out.2) (Cn_cj_of_Gd s w.2 (pm w.1) i)
  obtain ⟨B, b1, b2⟩ := hS (FiniteLevelCharacters K) (FiniteLevelCharacters k₁) (CF K) W (GaloisCosetSpace F K) (lm s) (fun w => UnramifiedFiniteLevelCharacters K (pP w.1)) (fun w => U s (pP w.1))
    (fun w => vl (fr K (pm w.1))) (fun w ρ => IsConstantOnInertia (PolarisedDeformation.pt K (pP w.1) (pm w.1)) (wS {ρ} (pP w.1)))
    (fun w ρ => UnramifiedEigenvalues (PolarisedDeformation.pt K (pP w.1) (pm w.1)) (wS {ρ} (pP w.1))) (fun i w => UnramifiedEigenvalues (PolarisedDeformation.pt K (pP w.1) (pm w.1)) (cj Θ (pP w.1) i)) S
    (fun w ψ i u => Subgroup.mem_iInf.1 u i) (fun ψ => dn (U_ae s ψ)) (fun ρ => dn ((ev_sph I Z WS {ρ}).mono fun w a => a.cn))
    (fun w ρ χ sp => by
      have E : wS {χ • ρ} (pP w.1) = wS {ρ} (pP w.1) * cS K χ.1 (pP w.1) := congrFun (ha χ ρ) _
      have u := fun u => isUnramifiedWithClasses_mul_charSystem (pm w.1) (isUnramifiedWithClasses_eigenvalues (ic {ρ} w.1) sp) χ.1 u
      rw [← E] at u
      refine ⟨⟨fun c g hg => ?_, fun x => (u x).cn⟩, fun x => Ur_unique (pm w.1) (isUnramifiedWithClasses_eigenvalues (ic _ _) (u x).cn) (u x)⟩
      have a := c g ⟨hg, g.2⟩
      rw [E, Pi.mul_apply, Pi.mul_apply, sp g ⟨hg, g.2⟩, DeepCharacterCliffordTheory.cS_of (pm w.1) (mem_weilGroup_of_mem_inertia (pm w.1) hg), DeepCharacterCliffordTheory.cS_of (pm w.1) (one_mem _),
        DeepCharacterCliffordTheory.p0_mu.1, p0, subgroupExtendByZero_coe, DeepCharacterCliffordTheory.characterSystem_apply_one (WS K {ρ} 0).1 (pm w.1)] at a
      have r : (rank {ρ} : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by simpa [rank] using ρ.2.ne')
      exact Units.ext (mul_left_cancel₀ r a))
    (fun w ρ sp => (isUnramifiedWithClasses_eigenvalues (ic {ρ} w.1) sp).1) (fun i w => (uY w i).1)
    (fun A B e => sm A B (by
      filter_upwards [((Filter.eventually_cofinite.1 e).image Subtype.val).compl_mem_cofinite, ga, ev_sph I Z WS A, ev_sph I Z WS B]
        with w a g uA uB sp
      rw [Ur_unique (pm w) uA (isUnramifiedWithClasses_bind WS (pm w) A (isConstantOnInertia_singleton_of_mem WS (pm w) A uA.cn)), Ur_unique (pm w) uB (isUnramifiedWithClasses_bind WS (pm w) B (isConstantOnInertia_singleton_of_mem WS (pm w) B uB.cn))]
      by_contra n
      exact a ⟨⟨w, g sp⟩, n, rfl⟩))
    (fun ψ w u => by
      have a := isUnramifiedWithClasses_sum Finset.univ fun i => isUnramifiedWithClasses_mul_charSystem (pm w.1) (uY w i) (lm s i ψ).1 (Subgroup.mem_iInf.1 u i)
      have E := ind_eq s hΘ (pm w.1) ψ
      rw [← e ψ] at E
      have a' : IsUnramifiedWithClasses _ (wS (S ψ) (pP w.1)) _ := E ▸ a
      have c := isConstantOnInertia_singleton_of_mem WS (pm w.1) _ a'.cn
      exact ⟨c, Ur_unique (pm w.1) (isUnramifiedWithClasses_bind WS (pm w.1) _ c) a'⟩)
    (fun i₀ T => by
      have fq : ∃ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, IsSplitPrimeIn k k₁ (pP w) := fun e =>
        Multiset.singleton_ne_zero _ (sm (CMBaseChange.heckeCharIsobaric (Hecke.one K)) 0 (e.mono fun w n sp => absurd sp n))
      have hk := s.hF.trans s.hK
      have ev := BaseChangeAndInduction.eventually_placeUnder (h := hk) ((T.image fun x => und hk x.1).finite_toSet.eventually_cofinite_notMem)
      have bg := BaseChangeAndInduction.eventually_placeUnder (h := hk) ((BaseChangeAndInduction.ev_ov' (h := s.g1.1)).1 (big_ae (K := k₁) (Fintype.card (GaloisCosetSpace F K) + 1)))
      obtain ⟨w, sp, g, n, b, r⟩ := (fq.and_eventually (ga.and (ev.and (bg.and (ram K inferInstance))))).exists
      obtain ⟨ψ, a1, a2⟩ := exists_char_conj_ratio_prod_ramified s hX (pm w) sp r (by rw [pu hk]; exact b) (fun x : W => pP x.1) (fun x => pm x.1) T
        (fun x m e => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, m, (pu hk _).symm.trans (e.trans (pu hk _))⟩))) i₀
      exact ⟨⟨w, g sp⟩, fun m => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, m, rfl⟩)), ψ, a1, a2⟩)
    (fun i₀ w w₀ N => exists_char_conj_ratio_orderOf_gt s hX (pm w.1) w.2.1 (pm w₀.1) i₀ N)
  refine ⟨B (i1 F K), b1 ▸ Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ _), fun P hP g => ?_⟩
  obtain ⟨a, ha, ea⟩ := same (K := K) hP (pm _) (pv _).symm
  have g' : Gd k k₁ F K Θ (pP (PolarisedDeformation.pt K P hP).v) := ea ▸ good_prime_gal_smul s g (Gal_anti s.hK ha)
  obtain ⟨c1, c2⟩ := b2 (i1 F K) ⟨_, g'⟩
  have u1 := isUnramifiedWithClasses_bind WS (pm _) _ c1
  have u2 := uY ⟨_, g'⟩ (i1 F K)
  have E : wS (B (i1 F K)) (pP (PolarisedDeformation.pt K P hP).v) = Θ (pP (PolarisedDeformation.pt K P hP).v) := funext fun x => by
    by_cases hx : x ∈ WW K (pP (PolarisedDeformation.pt K P hP).v)
    · exact (u1.2 x hx).trans ((congrArg (fun t => (Multiset.map _ t).sum) c2).trans
        ((u2.2 x hx).symm.trans (congrFun (conjSystem_one hΘ) x)))
    · rw [SystemInvariantPart.characterSystem_eq_zero_off_weilGroup hΘ hx, SystemInvariantPart.characterSystem_eq_zero_off_weilGroup (WS K _ 0).1 hx]
  funext x
  rw [← hΘ.2.2 a ha, ← (WS K _ 0).1.2.2 a ha, ← ea, E]
end SolubleTowers.Qb
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.Qb
open SolubleTowers.DeepCharacterCliffordTheory (tm p0 mx)
theorem sep1 (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (WS : WsA) (SY : SyA) (hA : ArtinReciprocityForCharacters) (hS : AlgebraicTwistSeparation) (hX : GaloisCharactersWithGivenValues) (TF : TwF) (hE : ExactTransferSolubleClosure) (hD : DeepEx) :
    OneVariableTwistSeparation := by
  intro k k₁ _ _ d s₀ σ η C hd F K _ _ hF m Θ tc eK _ hΘ H
  have s : FourFieldConfiguration k k₁ F K := ⟨hF, AutomorphicTensorProduct.galOver_of_cyc C, eK ▸ le_sup_left, eK ▸ le_sup_right, fun g a b => eK ▸ mem_Gal_sup.2 ⟨a, b⟩⟩
  obtain ⟨κ, hκ, -⟩ := C.eta
  obtain ⟨L, sl, hL⟩ := TF.2.2.2.2.1 F (κ.comp (inc hF)) (hasFiniteLevel_restrict_of_le hF ⟨k₁, inferInstance, fun g => (hκ g).2⟩)
  obtain ⟨ai, bc, -⟩ := hE F K ((TF.2.2.2.2.2.1 F).2.1 (.inr tc)) ⟨s.hK, L, fun x hx => mem_of_fixed fun g hg =>
    mem_Gal.1 (s.sup g (Gal_anti sl.1 hg) ((hκ _).1 ((hL ⟨g, Gal_anti sl.1 hg⟩).1 hg))) x hx, sl⟩
  have sy : ∀ {n} {Ω : PrimeIndexedFunctionSystem} (ψ : FiniteLevelCharacters k₁), IsCharacterSystem K n Ω → IsCharacterSystem K (n * 1) (Ω * cS k₁ ψ.1) := fun ψ h => by
    rw [res_cS s.h1 h]; exact SystemInvariantPart.isCharacterSystem_mul SY h ((SY K K le_rfl 0 0 0 0).2.2.1 _ (hasFiniteLevel_restrict_of_le s.h1 ψ.2))
  have ex : ∀ ψ : FiniteLevelCharacters k₁, ∃ S : Isob K, AutomorphicTensorProduct.Unit S ∧ wS S = IndS F K (Θ * cS k₁ ψ.1) := fun ψ => by
    obtain ⟨Y, u, e⟩ := H ψ.1 ψ.2
    obtain ⟨S, uS, eS⟩ := bc Y u
    exact ⟨S, uS, by rw [eS, e, res_ind s.gal (sy ψ hΘ)]⟩
  choose S uS e using ex
  have sm := eq_of_satake_eq_split_places I C hd s.h1
  obtain ⟨X, le, hX⟩ := core I Z WS hA SY hS hX s hΘ sm S e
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
  obtain ⟨ψ, f, D⟩ := hD k k₁ C.le N {P} ⟨fd, ⟨hF.trans (s.hK.trans KN), fun g _ => nr g⟩, s.h1.trans KN⟩ (by simpa using hP)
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
    filter_upwards [eventually_good_of_split I Z s hΘ (S 1) (e 1), ev_sph I Z WS B, ev_sph I Z WS (S ⟨ψ, f⟩)] with w g u1 u2 sp
    have E : wS B (pP w) = wS (S ⟨ψ, f⟩) (pP w) := by
      rw [eB, e, ind_eq s sX (pm w) ⟨ψ, f⟩, ind_eq s hΘ (pm w)]
      refine Finset.sum_congr rfl fun i _ => congrArg (· * _) (funext fun x => ?_)
      exact congrFun (hX _ (mx (pm w) _) (good_prime_gal_smul s (g sp) (inv_mem i.out.2))) _
    exact Ur_unique (pm w) u1 (E ▸ u2))
  rw [BS, e, res_cS s.h1 sX, res_cS s.h1 hΘ] at eB
  simpa using (DeepCharacterCliffordTheory.cliffU F K s.hK N _ P _ _ Θ (wS X) ⟨fd, ⟨s.hK.trans KN, fun g _ => nr g⟩, KN⟩ f' hP D' hΘ sX
    (SystemInvariantPart.lev_mono (le₂.trans le₃) l₁) (SystemInvariantPart.lev_mono le₃ l₂) (congrFun eB P) 1 (one_mem _)).symm
end SolubleTowers.N
end
end
