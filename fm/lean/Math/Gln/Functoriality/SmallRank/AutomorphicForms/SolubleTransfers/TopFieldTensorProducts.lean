import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TwoCharacterSums
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InvariantPart
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.RegularCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CyclicCompositum
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.TwoCharacterSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.DeepCharacterCliffordTheory
variable {F k K M N N' : Fld} [NumberField F] [NumberField k] [NumberField K] [NumberField M] {P : Ideal Zb} {Θ Θ' V V' : PrimeIndexedFunctionSystem} {m m' : ℕ}
  {χ ψ : Gal K →* ℂˣ} {a b g u : G}

structure Hy : Prop where
  I : AutomorphicTensorProduct.In
  Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  t3 : T3n
  bc : BCn
  orb : GaloisOrbitFiniteDescents
  du : DeepCharactersUnramifiedAtPlaces
  tp : TPc
  ex : ExactTransferSolubleClosure
  ws : WsA
  sy : SyA
  wa : WXa
  tf : TwF
  ar : ArtinReciprocityForCharacters
structure Fd (F k K M : Fld) [NumberField F] [NumberField k] : Prop where
  h : F ≤ k
  h' : k ≤ K
  hM : K ≤ M
  tr : IsTotallyReal F
  cm : IsCMField k
  sol : SolStep k M
theorem eq_of_eventually_system_eq (H : Hy) {A B : Isob K} (e : ∀ᶠ v : AutomorphicTensorProduct.Pl K in cofinite, ∀ P hP, (PolarisedDeformation.pt K P hP).v = v → wS A P = wS B P) : A = B := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds H.I K A B ?_
  filter_upwards [sph_ev H.I A, sph_ev H.I B, e] with v a b c
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt v
  have s := ((H.ws K A B).2.2.2.2.2.1 P hP).1 (c P hP rfl)
  rw [AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support H.I A _ a, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support H.I B _ b, s]
theorem strong_multiplicity_one_weilSystem (H : Hy) {A B : Isob K} (e : ∀ P, P.IsMaximal → ∀ g ∈ WW K P, wS A P g = wS B P g) : A = B :=
  eq_of_eventually_system_eq H (.of_forall fun v P hP _ => funext fun g => by
    by_cases hg : g ∈ WW K P
    · exact e P hP g hg
    · rw [characterSystem_eq_zero_of_notMem (H.ws K A A).1 hP hg, characterSystem_eq_zero_of_notMem (H.ws K B B).1 hP hg])
theorem w0 (H : Hy) : wS (0 : Isob K) = 0 := by
  have := (H.ws K 0 0).2.1
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem w_sum (H : Hy) {ι : Type} (s : Finset ι) (Y : ι → Isob K) : wS (∑ i ∈ s, Y i) P g = ∑ i ∈ s, wS (Y i) P g := by
  induction s using Finset.induction_on with
  | empty => simp [w0 H]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, (H.ws K _ _).2.1, ← ih]; rfl
theorem w_bind (H : Hy) (f : CF K → Isob M) (hf : ∀ z, wS (f z) = CharacterSystemRestriction M (wS {z})) (S : Isob K) :
    wS (S.bind f) = CharacterSystemRestriction M (wS S) := by
  induction S using Multiset.induction_on with
  | empty => funext P g; simp [w0 H, CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃]
  | cons z S ih =>
    rw [Multiset.cons_bind, ← Multiset.singleton_add, (H.ws M _ _).2.1, (H.ws K _ _).2.1, ih, hf]
    funext P g
    by_cases hg : g ∈ WW M P <;> simp [CharacterSystemRestriction, res_of, res_not, hg]
theorem w_tw (H : Hy) {η : Hecke K} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ η) (A : Isob K) : wS (twI η A) = wS A * cS K ψ :=
  (H.ws K A A).2.2.2.1 ψ η f a
theorem sph_tw (H : Hy) {η : Hecke K} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ η) {A : Isob K} (hP : P.IsMaximal)
    (u : ∀ g : Gal K, (g : G) ∈ Ine P → ψ g = 1) (s : SphI A (PolarisedDeformation.pt K P hP).v) : SphI (twI η A) (PolarisedDeformation.pt K P hP).v := fun π m => by
  obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
  exact S1.sph_tw _ (InductionConfiguration.unramified_loc_of_trivial_on_inertia H.ar f a hP u) (s ρ m')
theorem sph_add {X Z : Isob K} {w : AutomorphicTensorProduct.Pl K} : SphI (X + Z) w ↔ SphI X w ∧ SphI Z w :=
  ⟨fun s => ⟨fun π m => s π (Multiset.mem_add.2 (.inl m)), fun π m => s π (Multiset.mem_add.2 (.inr m))⟩,
    fun s π m => (Multiset.mem_add.1 m).elim (s.1 π) (s.2 π)⟩
theorem weakTensor_of_isTensorAt₂ (H : Hy) {h : F ≤ K} {X Z B : Isob K} (t : IsTensorAt h (fun _ => True) X Z B) : IsWeakTensorProduct₂ X Z B :=
  (S1.eventually_good_place₂ H.I.glob h (X + Z)).mono fun w g => (t w trivial g).2
namespace Fd
variable (H : Hy) (c : Fd F k K M)
include H c
theorem adk : Adm k := (H.tf.2.2.2.2.2.1 k).1 (.inr c.cm)
theorem adK : Adm K := by
  obtain ⟨F₀, L, nF, tr, a, b, S⟩ := c.adk H
  obtain ⟨n, hn⟩ := H.tf.2.1 k M inferInstance c.sol
  obtain ⟨L', a', b', S'⟩ := CyclicCompositum.exists_solubleStep_of_primeCyclicTower hn ⟨L, a, b, S⟩
  exact ⟨F₀, L', nF, tr, a.trans c.h', c.hM.trans b', S'⟩
theorem soluble_top_extension : SolStep K M := by
  have := (H.tf.2.2.2.1 k M K inferInstance c.h' c.sol).1
  rwa [sup_eq_left.2 c.hM] at this
theorem exY {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (ha : a ∈ Gal k) (hb : b ∈ Gal k) : ∃ Y : Isob M,
    ∀ P, P.IsMaximal → ∀ g ∈ WW M P, wS Y P g = tm (wS X) P g a * tm (wS Z) P g b := by
  have gl := SystemInvariantPart.gal_over c.sol
  obtain ⟨n, tw⟩ := H.tf.2.1 k M inferInstance c.sol
  have e : ∀ {X : Isob K} {a : G}, AutomorphicTensorProduct.Unit X → a ∈ Gal k → ∃ X' : Isob M, AutomorphicTensorProduct.Unit X' ∧
      ∀ P, P.IsMaximal → ∀ g ∈ WW M P, wS X' P g = tm (wS X) P g a := fun {X a} uX ha => by
    obtain ⟨X₁, u₁, e₁⟩ := (H.ex K M (c.adK H) ⟨c.hM, M, le_rfl, c.soluble_top_extension H⟩).2.1 X uX
    obtain ⟨σ, hσ⟩ := LocalLanglandsCorrespondence.fx.ex_sig (K := M) (gl.2 _ (inv_mem ha)) (gl.2 _ (inv_mem (inv_mem ha)) · · |> fun h => by simpa using h)
    refine ⟨cjI σ X₁, AutomorphicTensorProduct.unitary_galoisConj u₁ σ, fun P hP g hg => ?_⟩
    rw [(H.ws M X₁ X₁).2.2.2.2.2.2 _ σ hσ, e₁, inv_inv]
    exact res_of (inv_conj_mem_weilGroup₂ gl hP ha hg)
  obtain ⟨X', uX', eX⟩ := e uX ha
  obtain ⟨Z', uZ', eZ⟩ := e uZ hb
  obtain ⟨Y, t⟩ := H.tp n F k M c.h c.sol.1 c.tr c.cm tw X' Z' uX' uZ'
  refine ⟨Y, fun P hP g hg => ?_⟩
  rw [H.t3 M X' Z' Y ⟨k, inferInstance, n, c.cm, tw⟩ uX' uZ' (weakTensor_of_isTensorAt₂ H t), ← eX P hP g hg, ← eZ P hP g hg]; rfl
theorem exA {X : Isob K} (uX : AutomorphicTensorProduct.Unit X) (f : HasFiniteLevel₅ ψ) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ wS A = IndS k K (wS X * cS K ψ) ∧
    ∀ v, (∀ P hP, (PolarisedDeformation.pt k P hP).v = v → Ine P ⊓ Gal k ≤ Gal K ∧ SphI X (PolarisedDeformation.pt K P hP).v ∧
      ∀ g : Gal K, (g : G) ∈ Ine P → ψ g = 1) → SphI A v := by
  obtain ⟨η, ar, uh⟩ := SystemInvariantPart.exists_unitary_artin_heckeChar H.ar f
  have u := CuspFormLocalComponents₂.unitary_isobaricTwist uh uX
  obtain ⟨A, uA, e⟩ := (H.ex k K (c.adk H) ⟨c.h', M, c.hM, c.sol⟩).1 _ u
  refine ⟨A, uA, by rw [e, w_tw H f ar], fun v hv => (H.wa k K c.h' _ A v u uA (SystemsOfFormsBasic.xa H.I H.Z c.h' A _ e) ?_ fun w hw => ?_).1⟩
  · exact TotallyRealFunctoriality.V4.unrIn_of c.h' v fun P hP o => (hv P hP (IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k P hP).ov.symm.trans o))).1
  · obtain ⟨P, hP, rfl⟩ := S1.ex_pt w
    obtain ⟨-, s, t⟩ := hv P hP ((S1.under_place_eq c.h' P hP).symm.trans hw)
    exact sph_tw H f ar hP t s
theorem exS {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (fχ : HasFiniteLevel₅ χ) (fψ : HasFiniteLevel₅ ψ) : ∃ S : Isob K, wS S = AuxiliaryFormSystem k (wS X) (wS Z) χ ψ ∧
    ∀ w, Gd (c.h.trans c.h') (X + Z) w → (∀ P hP, (PolarisedDeformation.pt F P hP).v = und (c.h.trans c.h') w →
      ∀ g : Gal K, (g : G) ∈ Ine P → χ g = 1 ∧ ψ g = 1) → SphI S w := by
  obtain ⟨A, uA, eA, sA⟩ := c.exA H uX (SystemInvariantPart.hasFiniteLevel_mul fχ fψ)
  obtain ⟨B, uB, eB, sB⟩ := c.exA H uZ (SystemInvariantPart.hasFiniteLevel_inv fψ)
  obtain ⟨T, t⟩ := H.tp 0 F k k c.h le_rfl c.tr c.cm (.refl 0 k) A B uA uB
  have eT := H.t3 k A B T ⟨k, inferInstance, 0, c.cm, .refl 0 k⟩ uA uB (weakTensor_of_isTensorAt₂ H t)
  obtain ⟨T', e', -, s'⟩ := H.bc k K c.h' (c.adk H) ⟨c.h', M, c.hM, c.sol⟩ T
  obtain ⟨η, ar, -⟩ := SystemInvariantPart.exists_unitary_artin_heckeChar H.ar (SystemInvariantPart.hasFiniteLevel_inv fχ)
  refine ⟨twI η T', by rw [w_tw H (SystemInvariantPart.hasFiniteLevel_inv fχ) ar, e', eT, eA, eB]; rfl, fun w gd ur => ?_⟩
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt w
  have e0 := S1.under_place_eq (c.h.trans c.h') P hP
  refine sph_tw H (SystemInvariantPart.hasFiniteLevel_inv fχ) ar hP (fun g hg => by simp [(ur P hP e0.symm g hg).1]) (s' _ (t _ trivial fun P₁ hP₁ e₁ => ?_).1).1
  rw [S1.under_place_eq c.h' P hP, S1.under_place_eq _ P hP, ← e0] at e₁
  have k2 : ∀ P₂ hP₂, (PolarisedDeformation.pt k P₂ hP₂).v = (PolarisedDeformation.pt k P₁ hP₁).v → (PolarisedDeformation.pt F P₂ hP₂).v = und (c.h.trans c.h') (PolarisedDeformation.pt K P hP).v :=
    fun P₂ hP₂ e₂ => by rw [← e₁, ← S1.under_place_eq c.h P₂ hP₂, e₂, S1.under_place_eq c.h P₁ hP₁]
  have k3 : ∀ P₂ hP₂, (PolarisedDeformation.pt k P₂ hP₂).v = (PolarisedDeformation.pt k P₁ hP₁).v → Ine P₂ ⊓ Gal k ≤ Gal K := fun P₂ hP₂ e₂ =>
    (inf_le_inf_left _ (Gal_anti c.h)).trans (gd P₂ hP₂ (k2 P₂ hP₂ e₂)).1
  refine ⟨(gd P₁ hP₁ e₁).1.trans (Gal_anti c.h'), sph_add.2 ⟨sA _ fun P₂ hP₂ e₂ => ⟨k3 P₂ hP₂ e₂,
    (sph_add.1 (gd P₂ hP₂ (k2 P₂ hP₂ e₂)).2).1, fun g hg => ?_⟩, sB _ fun P₂ hP₂ e₂ => ⟨k3 P₂ hP₂ e₂,
    (sph_add.1 (gd P₂ hP₂ (k2 P₂ hP₂ e₂)).2).2, fun g hg => ?_⟩⟩⟩
  · simp [ur P₂ hP₂ (k2 P₂ hP₂ e₂) g hg]
  · simp [ur P₂ hP₂ (k2 P₂ hP₂ e₂) g hg]
end Fd
end SolubleTowers.TwoCharacterSums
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
namespace SolubleTowers.TwoCharacterSums
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SolubleTowers.DeepCharacterCliffordTheory
variable {F k K M N N' : Fld} [NumberField F] [NumberField k] [NumberField K] [NumberField M] {P : Ideal Zb} {Θ Θ' V V' : PrimeIndexedFunctionSystem} {m m' : ℕ}
  {χ ψ : Gal K →* ℂˣ} {a b g u : G}

def SpR (h : F ≤ K) (k : Fld) [NumberField k] (R : Finset (AutomorphicTensorProduct.Pl k)) (A B : Isob K) : Prop :=
  ∀ w, Gd h A w → (∀ P hP, (PolarisedDeformation.pt F P hP).v = und h w → (PolarisedDeformation.pt k P hP).v ∈ R) → SphI B w
def InertiaLevelActsTrivially (k N : Fld) (P : Ideal Zb) (y : CF M) : Prop := ∀ t ∈ Gal k, ∀ u ∈ InertiaOfLevel N (t • P), wS {y} (t • P) u = wS {y} (t • P) 1
theorem apply_eq_apply_one_of_level (l : LevAt k N Θ P) (hu : u ∈ InertiaOfLevel N P) : Θ P u = Θ P 1 := by
  simpa using l 1 (one_mem _) u (by simpa using hu) 1
namespace Fd
variable (H : Hy) (c : Fd F k K M)
include H c
theorem cand {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (Y : Q k K × Q k K → Isob M)
    (hY : ∀ i P, P.IsMaximal → ∀ g ∈ WW M P, wS (Y i) P g = tm (wS X) P g i.1.out * tm (wS Z) P g i.2.out)
    (R : Finset (AutomorphicTensorProduct.Pl k)) (T : Finset (Ideal Zb)) (ne : T.Nonempty) (hT : ∀ P ∈ T, ∃ hP : P.IsMaximal, (PolarisedDeformation.pt k P hP).v ∉ R) :
    ∃ B : Isob K, (WBC c.hM B (Y (oo k K, oo k K)) ∧ SpR (c.h.trans c.h') k R (X + Z) B) ∧ ∀ P ∈ T, wS B P = (wS X * wS Z) P := by
  let _ := ft k K
  have gl := SystemInvariantPart.gal_over c.sol
  have sy : ∀ A : Isob K, IsCharacterSystem K (rank A) (wS A) := fun A => (H.ws K A A).1
  have syM : ∀ A : Isob M, IsCharacterSystem M (rank A) (wS A) := fun A => (H.ws M A A).1
  have mT : ∀ P ∈ T, P.IsMaximal := fun P h => (hT P h).1
  obtain ⟨N, fN, gN, lN, lv⟩ := SystemInvariantPart.exists_common_galois_level (F := k) (({wS X, wS Z} ∪ (∑ i, Y i).toFinset.image fun y => wS {y}) ×ˢ T) (fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1
    rcases h1 with (e | e) | ⟨y, -, e⟩
    · rw [e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy c.h' (sy X) (mT _ h2)
    · rw [e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy c.h' (sy Z) (mT _ h2)
    · rw [← e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy gl.1 (syM _) (mT _ h2)) M inferInstance gl
  have lX : ∀ P ∈ T, LevAt k N (wS X) P := fun P h => lv (wS X, P) (Finset.mem_product.2 ⟨by simp, h⟩)
  have lZ : ∀ P ∈ T, LevAt k N (wS Z) P := fun P h => lv (wS Z, P) (Finset.mem_product.2 ⟨by simp, h⟩)
  have lY : ∀ P ∈ T, ∀ i, ∀ y ∈ Y i, LevAt k N (wS {y}) P := fun P h i y m => lv (wS {y}, P) (Finset.mem_product.2
    ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, Multiset.mem_toFinset.2 (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, m⟩), rfl⟩), h⟩)
  have L : SolubleTowers.N.Lvl k K N := ⟨fN, gN, c.hM.trans lN⟩
  obtain ⟨χ, fχ, dχ, uχ⟩ := H.du k K c.h' N T R L hT
  obtain ⟨N₁, f₁, t₁⟩ := id fχ
  obtain ⟨N', fN', le', g'⟩ := clo (N ⊔ N₁) inferInstance
  have lN' : N ≤ N' := le_sup_left.trans le'
  have L' : SolubleTowers.N.Lvl k K N' := ⟨fN', g' k (gN.1.trans lN'), L.2.2.trans lN'⟩
  obtain ⟨ψ, fψ, dψ, uψ⟩ := H.du k K c.h' N' T R L' hT
  have dp : ∀ P ∈ T, DeepDataAt k N χ ψ P := fun P h =>
    ⟨L, dχ P h, N', L', lN', fun g hg => t₁ g (Gal_anti (le_sup_right.trans le') hg), dψ P h⟩
  obtain ⟨S, eS, sS⟩ := c.exS H uX uZ fχ fψ
  choose f ef wf _ using fun z : CF K => H.bc K M c.hM (c.adK H) ⟨c.hM, M, le_rfl, c.soluble_top_extension H⟩ {z}
  choose ν fν eν using fun i : Q k K × Q k K => muM gl c.hM fχ fψ i.1.out.2 i.2.out.2
  choose η ar _ using fun i => SystemInvariantPart.exists_unitary_artin_heckeChar H.ar (fν i)
  have o := (out_iff (oo k K)).2 rfl
  have tw : ∀ i (A : Isob M) P, P.IsMaximal → ∀ g ∈ WW M P, wS (twI (η i) A) P g = wS A P g * mu χ ψ i.1.out i.2.out g :=
    fun i A P hP g hg => by rw [w_tw H (fν i) (ar i), Pi.mul_apply, Pi.mul_apply, cS_of hP hg, eν i g (w_le hP hg).2]
  have e : S.bind f = ∑ i, twI (η i) (Y i) := strong_multiplicity_one_weilSystem H fun P hP g hg => by
    rw [w_bind H f ef, w_sum H, CharacterSystemRestriction, res_of hg, eS, fM gl c.hM hP hg]
    exact Finset.sum_congr rfl fun i _ => by rw [tw i _ P hP g hg, hY i P hP g hg]
  have eo : twI (η (oo k K, oo k K)) (Y (oo k K, oo k K)) = Y (oo k K, oo k K) := strong_multiplicity_one_weilSystem H fun P hP g hg => by
    rw [tw _ _ P hP g hg, mu_o o o (Gal_anti c.hM (w_le hP hg).2), mul_one]
  obtain ⟨P₀, h₀⟩ := ne
  have m₀ := mT P₀ h₀
  obtain ⟨B, B', eB, bB⟩ := sel S f (InertiaLevelActsTrivially k N P₀) _ (oo k K, oo k K) e
    (fun y hy t ht u hu => by
      rw [eo] at hy
      simpa using lY P₀ h₀ _ y hy t ht u hu 1)
    (fun i hi y hy p => hi ((triv_o (dp P₀ h₀) i).1 fun u hu => by
      obtain ⟨y₀, m, rfl⟩ := Multiset.mem_map.1 hy
      have q := p 1 (one_mem _) u (by simpa using hu)
      have a := tw i {y₀} P₀ m₀ u (u_le m₀ lN hu)
      have b := tw i {y₀} P₀ m₀ 1 (one_mem _)
      rw [(mu_M gl c.hM i.1.out.2 i.2.out.2).1, mul_one] at b
      rw [apply_eq_apply_one_of_level (lY P₀ h₀ i y₀ m) hu] at a
      rw [one_smul] at q
      have z : wS {y₀} P₀ 1 ≠ 0 := by
        rw [characterSystem_apply_one (syM _) m₀]; simpa [rank] using y₀.2.ne'
      exact mul_left_cancel₀ z (a.symm.trans ((q.trans b).trans (mul_one _).symm))))
    (fun z y hy y' hy' p t ht u hu => by
      obtain ⟨s, σ, hs, hσ, e⟩ := (H.orb K M c.hM (c.adK H) (c.soluble_top_extension H)).1 z _ (wf z) y' hy' y hy
      have sk := Gal_anti c.h' hs
      rw [e, (H.ws M {y} 0).2.2.2.2.2.2 s σ hσ, (H.ws M {y} 0).2.2.2.2.2.2 s σ hσ, smul_smul, mul_one, mul_inv_cancel]
      exact p _ (mul_mem sk ht) _ (by rw [← smul_smul]; exact (mem_inertiaOfLevel_iff_conj_mem gN sk u).1 hu))
  rw [eo] at bB
  have rB : wS (Y (oo k K, oo k K)) = CharacterSystemRestriction M (wS B) := by rw [← bB, w_bind H f ef]
  refine ⟨B, ⟨SystemsOfFormsBasic.xb H.I H.Z c.hM B _ rB, fun w gd r => (sph_add.1 (eB ▸ sS w gd fun P hP e g hg =>
    ⟨uχ P hP (r P hP e) g hg, uψ P hP (r P hP e) g hg⟩)).1⟩, fun P h => funext fun g => ?_⟩
  have hP := mT P h
  by_cases hg : g ∈ WW K P
  · refine loc (sy B) (sy B') hP fN L.2.2 (fun (i : Q k K × Q k K) g => dd (wS X) (wS Z) χ ψ P i.1.out i.2.out g)
      (fun i => mu χ ψ i.1.out i.2.out) (fun i => mu_U gN L.2.2 i.1.out.2 i.2.out.2) ((wS X * wS Z) P)
      (fun g hg => f3 (dp P h) hP (sy X).2.2 (sy Z).2.2 hg) (fun g hg u hu => ?_) (fun u hu => ?_) hg
    · rw [← f1 L hP (lX P h) (lZ P h) hg hu, ← eS, eB, (H.ws K B B').2.1]; rfl
    · have w := u_le hP lN hu
      have := hY (oo k K, oo k K) P hP u w
      rw [rB, CharacterSystemRestriction, res_of w, tm_eq_of_mem_gal (sy X).2.2 o, tm_eq_of_mem_gal (sy Z).2.2 o, apply_eq_apply_one_of_level (lX P h) hu, apply_eq_apply_one_of_level (lZ P h) hu] at this
      exact this
  · rw [characterSystem_eq_zero_of_notMem (sy B) hP hg, Pi.mul_apply, Pi.mul_apply, characterSystem_eq_zero_of_notMem (sy X) hP hg, zero_mul]
theorem tp : HasTensorProducts (c.h.trans c.h') := fun X Z uX uZ => by
  choose Y hY using fun i : Q k K × Q k K => c.exY H uX uZ i.1.out.2 i.2.out.2
  have ex : ∀ R : Finset (AutomorphicTensorProduct.Pl k), ∃ B : Isob K, SpR (c.h.trans c.h') k R (X + Z) B ∧
      ∀ P hP, (PolarisedDeformation.pt k P hP).v ∉ R → wS B P = (wS X * wS Z) P := fun R => by
    have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset R
    obtain ⟨P₀, m₀, rfl⟩ := S1.ex_pt v
    obtain ⟨B, hB, q⟩ := exists_forall_of_forall_finset {B | WBC c.hM B (Y (oo k K, oo k K)) ∧ SpR (c.h.trans c.h') k R (X + Z) B}
      (((H.orb K M c.hM (c.adK H) (c.soluble_top_extension H)).2 _).subset fun B h => h.1)
      (fun P : Ideal Zb => ∃ hP : P.IsMaximal, (PolarisedDeformation.pt k P hP).v ∉ R) (fun B P => wS B P = (wS X * wS Z) P) P₀ ⟨m₀, hv⟩
      (c.cand H uX uZ Y hY R)
    exact ⟨B, hB.2, fun P hP h => q P ⟨hP, h⟩⟩
  obtain ⟨B, -, e⟩ := ex ∅
  refine ⟨B, fun w _ gd => ?_⟩
  obtain ⟨B', s', e'⟩ := ex (ov c.h (und (c.h.trans c.h') w))
  obtain rfl : B = B' := eq_of_eventually_system_eq H ((BaseChangeAndInduction.eventually_placeUnder (h := c.h') (Finset.eventually_cofinite_notMem _)).mono fun v hv P hP ev => by
    rw [e P hP (by simp), e' P hP (by rwa [← S1.under_place_eq c.h' P hP, ev])])
  have s := s' w gd fun P hP h => BaseChangeAndInduction.mem_placesOver₆.2 ((S1.under_place_eq c.h P hP).trans h)
  refine ⟨s, ?_⟩
  have sXZ := sph_add.1 (S1.spherical_of_good_place gd rfl)
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt w
  refine InductionMatching.sat_eq (k := K) P hP fun g hg => ?_
  rw [← SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z B P hP s hg, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, e P hP (by simp), Pi.mul_apply, Pi.mul_apply,
    SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z X P hP sXZ.1 hg, SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z Z P hP sXZ.2 hg]
end Fd
end SolubleTowers.TwoCharacterSums
namespace SolubleTowers
open SolubleTowers.N
theorem tPn (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (t3 : T3n) (bc : BCn) (orb : GaloisOrbitFiniteDescents) (du : DeepCharactersUnramifiedAtPlaces) (tp : TPc) (ex : ExactTransferSolubleClosure) (ws : WsA) (sy : SyA)
    (wa : WXa) (tf : TwF) (ar : ArtinReciprocityForCharacters) : TPn := fun F k K M _ _ _ _ h h' tr cm sol hM =>
  TwoCharacterSums.Fd.tp ⟨I, Z, t3, bc, orb, du, tp, ex, ws, sy, wa, tf, ar⟩ ⟨h, h', hM, tr, cm, sol⟩
end SolubleTowers
end
end
