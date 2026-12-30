import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.Statements.ArchimedeanParameters.ExistenceUniquenessWeights
import Gln.Functoriality.Statements.ArchimedeanExactness.CuspFormTransport
import Gln.Functoriality.Statements.ArchimedeanExactness.FrobeniusMatching
import Gln.Functoriality.Statements.ArchimedeanParameters.FormalSums
import Gln.Functoriality.Statements.ArchimedeanExactness.TensorSymmetricPower
import Gln.Functoriality.Statements.ArchimedeanExactness.InductionRestriction
import Gln.Functoriality.Statements.ArchimedeanExactness.GaloisMatching
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.GaloisRepresentations
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
namespace SymmetricPowerRecursion
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction SymmetricPowerDeduction.Loc
open TotallyRealAndCMFunctoriality.RealParameterComparison
open TotallyRealFunctoriality (realParameterOfSum coI)
open AdmissibleField.In (tenC)
section bounded
def symPowerOfPair (a b : ℤ × ℂ) (j : ℕ) : Multiset (ℤ × ℂ) :=
  (Multiset.range (j + 1)).map fun i : ℕ => (j - i) • a + i • b
theorem symPowerOfPair_zero (a b : ℤ × ℂ) : symPowerOfPair a b 0 = {0} := by
  simp [symPowerOfPair]
theorem symPowerOfPair_succ (a b : ℤ × ℂ) (n : ℕ) : symPowerOfPair a b (n + 1) = (symPowerOfPair a b n).map (a + ·) + {(n + 1) • b} := by
  unfold symPowerOfPair
  rw [Multiset.range_succ (n + 1), Multiset.map_cons, Multiset.map_map, ← Multiset.singleton_add, add_comm]
  refine congrArg₂ (· + ·) (Multiset.map_congr rfl fun i hi => ?_) (by simp)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Multiset.mem_range.1 hi)
  simp only [Function.comp]
  rw [Nat.succ_sub hi', succ_nsmul', add_assoc]
theorem symPowerOfPair_one (a b : ℤ × ℂ) : symPowerOfPair a b 1 = {a, b} := by
  rw [symPowerOfPair_succ, symPowerOfPair_zero]
  simp [Multiset.insert_eq_cons, ← Multiset.singleton_add]
theorem tensorComplexParameter_pair_left (a b : ℤ × ℂ) (φ : Multiset (ℤ × ℂ)) : tensorComplexParameter₂ {a, b} φ = φ.map (a + ·) + φ.map (b + ·) := by
  simp [tensorComplexParameter₂, Multiset.insert_eq_cons]
theorem tensorComplexParameter_singleton_right (φ : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : tensorComplexParameter₂ φ {c} = φ.map (· + c) := by
  simp only [tensorComplexParameter₂, Multiset.map_singleton]
  exact Multiset.bind_singleton _ _
theorem tensor_pair_symPowerOfPair_succ (a b : ℤ × ℂ) (k : ℕ) :
    tensorComplexParameter₂ {a, b} (symPowerOfPair a b (k + 1)) = symPowerOfPair a b (k + 2) + tensorComplexParameter₂ (symPowerOfPair a b k) {a + b} := by
  have e : (symPowerOfPair a b (k + 1)).map (b + ·) = (symPowerOfPair a b k).map (· + (a + b)) + {(k + 2) • b} := by
    rw [symPowerOfPair_succ a b k, Multiset.map_add, Multiset.map_map, Multiset.map_singleton, succ_nsmul' b (k + 1)]
    refine congrArg (· + _) (Multiset.map_congr rfl fun x _ => ?_)
    simp only [Function.comp]
    abel
  rw [tensorComplexParameter_pair_left, tensorComplexParameter_singleton_right, e, symPowerOfPair_succ a b (k + 1)]
  abel
theorem eq_of_tensor_recursion_of_le {φ ω : M} {ψ ψ' : ℕ → M} {N : ℕ} (h0 : ψ 0 = ψ' 0) (h1 : 1 ≤ N → ψ 1 = ψ' 1)
    (h : ∀ k, k + 2 ≤ N → tn φ (ψ (k + 1)) = ψ (k + 2) + tn (ψ k) ω)
    (h' : ∀ k, tn φ (ψ' (k + 1)) = ψ' (k + 2) + tn (ψ' k) ω) (k : ℕ) (hk : k ≤ N) : ψ k = ψ' k := by
  induction k using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1 hk
  | more k a b =>
    have := h k hk
    rw [a (by omega), b (by omega), h' k] at this
    exact (add_right_cancel this).symm
theorem symmetricPower_real_of_recursion_le (φ ω : Multiset (SymmetricPowerDeduction.RI × ℝ)) (ψ : ℕ → Multiset (SymmetricPowerDeduction.RI × ℝ)) (N : ℕ) (h2 : parameterDim (l := locR) φ = 2)
    (h1 : parameterDim (l := locR) ω = 1) (hd : tenP (l := locR) (dualP (l := locR) φ) ω = φ)
    (hs : SymmetricPowerDeduction.detSign ω = SymmetricPowerDeduction.detSign φ) (h0 : ψ 0 = {(.inl (false, 0), 0)}) (h1' : 1 ≤ N → ψ 1 = φ)
    (hr : ∀ k, k + 2 ≤ N → tn φ (ψ (k + 1)) = ψ (k + 2) + tn (ψ k) ω) :
    TotallyRealAndCMFunctoriality.IsSymPowerRealPlace N φ (ψ N) := by
  obtain ⟨b, s, y, rfl⟩ := param_of_dim_one h1
  rcases param_of_dim_two h2 with ⟨e, t, x, e', t', x', rfl⟩ | ⟨m, t, x, hφ⟩
  · have a1 := congrArg (fun z : M => (z.map fun a => a.2).sum) hd
    have a2 := congrArg (fun z : M => (z.map fun a => Sum.elim (·.2) (·.2) a.1).sum) hd
    simp [tenP, dualP, locR, RI.realWeilTensorDecomposition, RI.dual] at a1 a2
    have w : ({(.inl (b, s), y)} : M) = {c e e' t t' x x' 1 1} := by
      simp only [c, Multiset.singleton_inj, Prod.mk.injEq, Sum.inl.injEq]
      refine ⟨⟨?_, by push_cast; linarith⟩, by push_cast; linarith⟩
      revert hs; cases b <;> cases e <;> cases e' <;> simp [detSign]
    have w' : ({(.inl (e, t), x), (.inl (e', t'), x')} : M) = {c e e' t t' x x' 1 0} + {c e e' t t' x x' 0 1} := by
      cases e <;> cases e' <;> simp [c]
    refine .inl ⟨e, e', t, t', x, x', rfl, ?_⟩
    rw [w, w'] at hr
    rw [eq_of_tensor_recursion_of_le (ψ' := S e e' t t' x x') (by simp [h0, S, c]) (fun q => by rw [h1' q, w']; simp [S, Finset.sum_range_succ]) hr
      (S_rec e e' t t' x x') N le_rfl, S, sum_sing]
    refine Multiset.map_congr rfl fun j hj => ?_
    rw [c, Nat.cast_sub (Nat.lt_succ_iff.1 (Multiset.mem_range.1 hj))]
  · subst hφ
    simp [tenP, dualP, locR, RI.realWeilTensorDecomposition, RI.dual] at hd
    have w : ({(.inl (b, s), y)} : M) = {(.inl (decide (Odd ((m : ℕ) + 1)), 2 * t), 2 * x)} := by
      simp only [Multiset.singleton_inj, Prod.mk.injEq, Sum.inl.injEq]
      refine ⟨⟨?_, by linarith [hd.1]⟩, by linarith [hd.2]⟩
      have : ((b.toNat : ℕ) : ZMod 2) = ((m : ℕ) + 1 : ℕ) := by simpa [detSign] using hs
      rw [ZMod.natCast_eq_natCast_iff'] at this
      cases b <;> simp [Nat.odd_iff] at this ⊢ <;> omega
    refine .inr ⟨m, t, x, rfl, ?_⟩
    rw [w] at hr
    rw [eq_of_tensor_recursion_of_le (ψ' := T m t x) (by simp [h0, T, A]) (fun q => by rw [h1' q]; simp [T, A, E_pos m 0]; rfl) hr (T_rec m t x) N le_rfl,
      T, A_eq, Multiset.map_add, Multiset.map_bind]
    congr 1
    split_ifs <;> rfl
theorem symmetricPower_complex_of_recursion_le (a b : ℤ × ℂ) (ψ : ℕ → Multiset (ℤ × ℂ)) (N : ℕ) (h0 : ψ 0 = {0}) (h1 : 1 ≤ N → ψ 1 = {a, b})
    (hr : ∀ k, k + 2 ≤ N → tensorComplexParameter₂ {a, b} (ψ (k + 1)) = ψ (k + 2) + tensorComplexParameter₂ (ψ k) {a + b}) (j : ℕ) (hj : j ≤ N) :
    ψ j = symPowerOfPair a b j := by
  induction j using Nat.twoStepInduction with
  | zero => exact h0.trans (symPowerOfPair_zero a b).symm
  | one => exact (h1 hj).trans (symPowerOfPair_one a b).symm
  | more k p q =>
    have e := hr k hj
    rw [p (by omega), q (by omega), tensor_pair_symPowerOfPair_succ] at e
    exact (add_right_cancel e).symm
end bounded
section pc
variable {K : Fld} [NumberField K]
theorem exists_complexParameter_eq_pair (I : T.LocInf) (f : Cusp K (Fin 2)) {ω : Hecke K} (h : f.IsCC ω) (w : CP K) :
    ∃ a b, f.parC w = {a, b} ∧ ω.cusp.parC w = {a + b} := by
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.1 (BaseChangeAndInduction.Ar.card_complexParam I f w)
  obtain ⟨c, e'⟩ := Multiset.card_eq_one.1 (BaseChangeAndInduction.Ar.card_complexParam I ω.cusp w)
  refine ⟨a, b, e, ?_⟩
  have x := ((I _ _ f).2 w).2.2.2 _ h
  have y := ((I _ _ ω.cusp).2 w).2.2.2 _ (Cusp.IsChar.isCentralCharacter_of_isChar (π := ω.cusp) (χ := ω) rfl)
  rw [e] at x
  rw [e'] at y
  obtain ⟨p, q⟩ := complexCharacter_injective fun z => (y z).symm.trans (x z)
  rw [e']
  simp [Multiset.insert_eq_cons] at p q
  exact congrArg _ (Prod.ext p q)
theorem complexParameter_trivial_heckeCharacter (w : CP K) : (Hecke.one K).cusp.parC w = {(0, 0)} :=
  Hecke.complexParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
end pc
section par
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem tw_parR' (π : Cusp K (Fin n)) (χ : Hecke K) (w : RP K) :
    (π.tw χ).parR w = tenP (l := locR) (π.parR w) (χ.cusp.parR w) := by
  let c : ℝˣ →* ℂˣ := χ.χ.comp (adelicDetHom.comp ((jR w).comp (GeneralLinearGroup.scalar (Fin 1))))
  have cc : Continuous c := χ.cont.comp (continuous_adelicDet.comp (Continuous.comp (g := jR w) (by
    refine ((continuous_pi fun i => ?_).prodMk continuous_const).prodMk continuous_const
    by_cases h : i = w
    · subst h; simpa using continuous_id'
    · simpa [h] using continuous_const) scalar_cont))
  obtain ⟨e, t, x, h⟩ := real_char c cc
  rw [((LocalCoefficients.locInf K n π).1 w).2.2.2.1 χ e t x h, ← χ.one_tw,
    ((LocalCoefficients.locInf K 1 _).1 w).2.2.2.1 χ e t x h, ArtinSatoTate.Wt.one_parR']
  simp [tenP, locR, RI.realWeilTensorDecomposition]
theorem cc_sign' (π : Cusp K (Fin n)) {ω : Hecke K}
    (h : π.IsCC ω) (w) : SymmetricPowerDeduction.detSign (ω.cusp.parR w) = SymmetricPowerDeduction.detSign (π.parR w) := by
  have a := ((LocalCoefficients.locInf _ _ π).1 w).2.2.2.2 _ h
  have b := ((LocalCoefficients.locInf _ _ ω.cusp).1 w).2.2.2.2 _ (Cusp.IsChar.isCentralCharacter_of_isChar (π := ω.cusp) (χ := ω) rfl)
  rw [a] at b
  generalize SymmetricPowerDeduction.detSign (π.parR w) = d at b
  generalize SymmetricPowerDeduction.detSign (ω.cusp.parR w) = d' at b
  fin_cases d <;> fin_cases d'
  · rfl
  · have : (-1 : ℂ) ^ 0 = (-1) ^ 1 := b
    norm_num at this
  · have : (-1 : ℂ) ^ 1 = (-1) ^ 0 := b
    norm_num at this
  · rfl
end par
section sat
variable {k : Fld} [NumberField k]
theorem symPowParam_comm (a b : ℂ) (j : ℕ) : TensorProductLocalParameters.hsym a b j = TensorProductLocalParameters.hsym b a j := by
  induction j with
  | zero => simp [TensorProductLocalParameters.hsym]
  | succ j ih => rw [CMBaseChange.symPowWeights_succ_left, ih, ← CMBaseChange.symPowWeights_succ_right]
theorem symPowParam_congr {a b a' b' : ℂ} (e : ({a, b} : Multiset ℂ) = {a', b'}) (j : ℕ) : TensorProductLocalParameters.hsym a b j = TensorProductLocalParameters.hsym a' b' j := by
  have : (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
    have h1 : a ∈ ({a', b'} : Multiset ℂ) := e ▸ (by simp)
    have h2 : b ∈ ({a', b'} : Multiset ℂ) := e ▸ (by simp)
    have h3 : a' ∈ ({a, b} : Multiset ℂ) := e.symm ▸ (by simp)
    have h4 : b' ∈ ({a, b} : Multiset ℂ) := e.symm ▸ (by simp)
    have c := congrArg Multiset.sum e
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.sum_cons, Multiset.sum_singleton] at h1 h2 h3 h4 c
    rcases h1 with rfl | rfl
    · left; exact ⟨rfl, add_left_cancel c⟩
    · right; refine ⟨rfl, ?_⟩
      have := add_comm a' a ▸ c
      exact add_left_cancel (a := a) (by rw [c, add_comm])
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact symPowParam_comm _ _ _
theorem centralCharacter_uniformizer_eq_prod_satake (P : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (P.f.loc v).Sph) :
    ((lch (CMBaseChange.om P) v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = (sat (P.f.loc v)).prod := by
  obtain ⟨t, h, e⟩ := BaseChangeAndInduction.LocalBaseChange₃.cc_sph BaseChangeAndInduction.Main.glob P v s
  rw [show lch (CMBaseChange.om P) v = nu _ t from (BaseChangeAndInduction.LocalBaseChange₃.localChar_globalCentralChar P v).trans h, ← e]
  exact QuadraticCharacterInduction.nu_unif (x := ptV k v) t
theorem eq_of_cf_eq_cf {n : ℕ} {f g : Cusp k (Fin n)} {h : 0 < n} (e : (cf f h : CF k) = cf g h) : f = g := by
  have := congrArg Subtype.val e
  exact eq_of_heq (Sigma.mk.inj this).2
theorem unit_one (P : CF k) (u : P.f.Unitary) : AutomorphicTensorProduct.Unit {P} := fun _ m => by
  rw [Multiset.mem_singleton.1 m]; exact u
theorem dual_tw' {f : Cusp k (Fin 2)} (u : f.Unitary)
    (hp : ∀ᶠ v in cofinite, ∃ a b, sat (f.loc v) = {a, b}) : f.dual.tw (CMBaseChange.om (cf f two_pos)) = f := by
  have ud : f.dual.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (A := {cf f two_pos}) (fun _ m => by rw [Multiset.mem_singleton.1 m]; exact u)
    (cf f.dual two_pos) (by simp [dualI])
  have ut : (f.dual.tw (CMBaseChange.om (cf f two_pos))).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (CMBaseChange.UH_om_of_unitary u) ud
  have := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k {cf (f.dual.tw (CMBaseChange.om (cf f two_pos))) two_pos} {cf f two_pos}
    (unit_one _ ut) (unit_one _ u) ?_
  · exact eq_of_cf_eq_cf (Multiset.singleton_inj.1 this)
  filter_upwards [hp, BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (cf f two_pos),
    BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (cf (f.dual.tw (CMBaseChange.om (cf f two_pos))) two_pos)] with v h s s'
  obtain ⟨a, b, hab⟩ := h
  have s : (f.loc v).Sph := s
  obtain ⟨d1, d2⟩ := AutomorphicTensorProduct.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds two_pos u s
  have a0 : a ≠ 0 := BaseChangeAndInduction.SupportCharacterSeparation.sat_ne BaseChangeAndInduction.Main.glob f two_pos s a (by rw [hab]; simp)
  have b0 : b ≠ 0 := BaseChangeAndInduction.SupportCharacterSeparation.sat_ne BaseChangeAndInduction.Main.glob f two_pos s b (by rw [hab]; simp)
  have w := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw BaseChangeAndInduction.Main.glob f.dual two_pos (CMBaseChange.om (cf f two_pos)) d1 s'
  have o := centralCharacter_uniformizer_eq_prod_satake (cf f two_pos) (v := v) s
  have o' : ((CMBaseChange.om (cf f two_pos)).loc v (SymplecticTransfer.unif v) : ℂ) = a * b := by
    refine o.trans ?_
    show (sat (f.loc v)).prod = _
    rw [hab]; simp [Multiset.insert_eq_cons]
  simp only [satI, Multiset.singleton_bind]
  refine Eq.trans w ?_
  show Multiset.map _ (sat (f.dual.loc v)) = sat (f.loc v)
  rw [d2, hab, o']
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [inv_mul_cancel_left₀ a0, show b⁻¹ * (a * b) = a by field_simp]
  exact Multiset.cons_swap _ _ _ |>.trans (by simp [Multiset.insert_eq_cons])
theorem realParameterOfSum_twist (χ : Hecke k) (A : Isob k) (w : RP k) :
    realParameterOfSum (twI χ A) w = tn (realParameterOfSum A w) (χ.cusp.parR w) := by
  induction A using Multiset.induction_on with
  | empty => simp [realParameterOfSum, twI, tn, tenP]
  | cons a A ih =>
    have e : realParameterOfSum (twI χ (a ::ₘ A)) w = (a.f.tw χ).parR w + realParameterOfSum (twI χ A) w := by
      simp [realParameterOfSum, twI, cf]
    have e' : realParameterOfSum (a ::ₘ A) w = a.f.parR w + realParameterOfSum A w := by simp [realParameterOfSum]
    rw [e, e', tn_add_left₂, ih, tw_parR']
theorem complexParameterOfSum_twist (χ : Hecke k) (A : Isob k) (w : CP k) (c : ℤ × ℂ)
    (h : ∀ y : ℂˣ, (χ.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chC c.1 c.2 y) :
    coI (twI χ A) w = tensorComplexParameter₂ (coI A w) {c} := by
  rw [tensorComplexParameter_singleton_right]
  induction A using Multiset.induction_on with
  | empty => simp [coI, twI]
  | cons a A ih =>
    have e : coI (twI χ (a ::ₘ A)) w = (a.f.tw χ).parC w + coI (twI χ A) w := by
      simp [coI, twI, cf]
    have e' : coI (a ::ₘ A) w = a.f.parC w + coI A w := by simp [coI]
    rw [e, e', Multiset.map_add, ih, ((LocalCoefficients.locInf _ _ a.f).2 w).2.2.1 χ c.1 c.2 h]
    rfl
theorem wTen_symmetricPower_recursion {f : Cusp k (Fin 2)} (S : ℕ → AutomorphicTensorProduct.Isob k) (j : ℕ)
    (h0 : ∀ᶠ v in cofinite, ∃ a b, AutomorphicTensorProduct.sat (f.loc v) = {a, b} ∧ satI (S j) v = TensorProductLocalParameters.hsym a b j)
    (h1 : ∀ᶠ v in cofinite, ∃ a b, AutomorphicTensorProduct.sat (f.loc v) = {a, b} ∧ satI (S (j + 1)) v = TensorProductLocalParameters.hsym a b (j + 1))
    (h2 : ∀ᶠ v in cofinite, ∃ a b, AutomorphicTensorProduct.sat (f.loc v) = {a, b} ∧ satI (S (j + 2)) v = TensorProductLocalParameters.hsym a b (j + 2)) :
    IsWeakTensorProduct₂ {cf f two_pos} (S (j + 1)) (S (j + 2) + twI (CMBaseChange.om (cf f two_pos)) (S j)) := by
  filter_upwards [h0, h1, h2, TotallyRealFunctoriality.eventually_satake_twist BaseChangeAndInduction.Main.glob (CMBaseChange.om (cf f two_pos)) (S j),
    BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (cf f two_pos)] with v p0 p1 p2 p3 s
  obtain ⟨a, b, e, p0⟩ := p0
  obtain ⟨a1, b1, e1, p1⟩ := p1
  obtain ⟨a2, b2, e2, p2⟩ := p2
  have o := centralCharacter_uniformizer_eq_prod_satake (cf f two_pos) (v := v) s
  have o' : ((lch (CMBaseChange.om (cf f two_pos)) v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = a * b := by
    refine o.trans ?_
    show (sat (f.loc v)).prod = _
    rw [e]; simp [Multiset.insert_eq_cons]
  rw [symPowParam_congr (e1.symm.trans e)] at p1
  rw [symPowParam_congr (e2.symm.trans e)] at p2
  have q : satI {cf f two_pos} v = {a, b} := by
    simp only [satI, Multiset.singleton_bind]; exact e
  rw [TotallyRealFunctoriality.satakeOfIsobaric_add, p3, q, p0, p1, p2, o']
  exact (CMBaseChange.clebschGordan_tens_hsym a b j).symm
end sat
end SymmetricPowerRecursion
end ArchimedeanWeilGroup
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open TotallyRealFunctoriality (realParameterOfSum coI)
open SymmetricPowerRecursion
theorem infSym : InfSym := by
  intro k _ π N S u hS
  obtain ⟨-, -, iT, -⟩ := infAll
  let P : CF k := cf π two_pos
  let ω : Hecke k := CMBaseChange.om P
  have hω : π.IsCC ω := π.exists_cc.choose_spec
  have uH : UH ω := CMBaseChange.UH_om_of_unitary (P := P) u
  have uP : AutomorphicTensorProduct.Unit {P} := unit_one P u
  have uS : ∀ j, j ≤ N → AutomorphicTensorProduct.Unit (S j) := fun j h => (hS j h).1
  have sS := fun j (h : j ≤ N) => (hS j h).2
  have hp : ∀ᶠ v in cofinite, ∃ a b, sat (π.loc v) = {a, b} :=
    (sS 0 (Nat.zero_le _)).mono fun v ⟨a, b, e, _⟩ => ⟨a, b, e⟩
  have dt := dual_tw' u hp
  let O : CF k := cf (Hecke.one k).cusp one_pos
  have V0 : S 0 = {O} := BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k _ _ (uS 0 (Nat.zero_le _)) (unit_one O AutomorphicTensorProduct.one_unit) (by
    filter_upwards [sS 0 (Nat.zero_le _)] with v h
    obtain ⟨a, b, -, h⟩ := h
    rw [h]
    simp only [satI, Multiset.singleton_bind]
    exact (by simp [TensorProductLocalParameters.hsym] : TensorProductLocalParameters.hsym a b 0 = {1}).trans (AutomorphicTensorProduct.one_sat BaseChangeAndInduction.Main.glob v).2.symm)
  have V1 : 1 ≤ N → S 1 = {P} := fun q => BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ k _ _ (uS 1 q) uP (by
    filter_upwards [sS 1 q] with v h
    obtain ⟨a, b, e, h⟩ := h
    rw [h]
    simp only [satI, Multiset.singleton_bind]
    refine Eq.trans ?_ e.symm
    rw [CMBaseChange.symPowWeights_succ_left]; simp [TensorProductLocalParameters.hsym, Multiset.insert_eq_cons])
  have uB : ∀ j, j + 2 ≤ N → AutomorphicTensorProduct.Unit (S (j + 2) + twI ω (S j)) := fun j h ρ m => by
    rcases Multiset.mem_add.1 m with m | m
    · exact uS _ h ρ m
    · obtain ⟨ρ', m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ uH (uS j (by omega) ρ' m')
  have T := fun j (h : j + 2 ≤ N) => iT k {P} (S (j + 1)) (S (j + 2) + twI ω (S j)) uP (uS _ (by omega)) (uB j h)
    (wTen_symmetricPower_recursion S j (sS _ (by omega)) (sS _ (by omega)) (sS _ h))
  have rP : ∀ w, realParameterOfSum {P} w = π.parR w := fun w => Multiset.singleton_bind _ _
  have cP : ∀ w, coI {P} w = π.parC w := fun w => Multiset.singleton_bind _ _
  refine ⟨fun w ht => ?_, fun w ht => ?_⟩
  · refine symmetricPower_real_of_recursion_le (π.parR w) (ω.cusp.parR w) (fun k => realParameterOfSum (S k) w) N (AutomorphicRepresentationsGL.parR_dim (((LocalCoefficients.locInf _ _ π).1 w).1 _ |>.2 rfl))
      (AutomorphicRepresentationsGL.parR_dim (((LocalCoefficients.locInf _ _ ω.cusp).1 w).1 _ |>.2 rfl)) ?_ (cc_sign' π hω _) ?_ ?_ ?_
    · have := tw_parR' π.dual ω w
      rw [show π.dual.tw ω = π from dt, ((LocalCoefficients.locInf _ _ π).1 w).2.1] at this
      exact this.symm
    · show realParameterOfSum (S 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (ArtinSatoTate.Wt.one_parR' w)
    · intro q
      show realParameterOfSum (S 1) w = _
      rw [V1 q]
      exact rP w
    · intro j h
      have a := (T j h).1 w (by rw [rP]; exact ht)
      rw [rP] at a
      refine a.symm.trans ?_
      exact (Multiset.add_bind _ _ _).trans (congrArg _ (realParameterOfSum_twist ω (S j) w))
  · obtain ⟨p, q, e1, -⟩ := exists_complexParameter_eq_pair LocalCoefficients.locInf π hω w
    refine ⟨p, q, e1, symmetricPower_complex_of_recursion_le p q (fun k => coI (S k) w) N ?_ ?_ ?_ N le_rfl⟩
    · show coI (S 0) w = _
      rw [V0]
      exact (Multiset.singleton_bind _ _).trans (complexParameter_trivial_heckeCharacter w)
    · intro h
      show coI (S 1) w = _
      rw [V1 h]
      exact (cP w).trans e1
    · intro j h
      have a := (T j h).2 w (by rw [cP]; exact ht)
      have c : ∀ y : ℂˣ, (ω.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chC (p + q).1 (p + q).2 y := fun y => by
        have x := ((LocalCoefficients.locInf _ _ π).2 w).2.2.2 _ hω y
        rw [e1] at x
        simpa [Multiset.insert_eq_cons] using x
      rw [cP, e1] at a
      refine a.symm.trans ?_
      exact (Multiset.add_bind _ _ _).trans (congrArg _ (complexParameterOfSum_twist ω (S j) w (p + q) c))
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
namespace CentralCharacterParameterSum
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open SymmetricPowerDeduction (RI)
def sA (a : RI × ℝ) : ℂ := ((restrictRealParameterToComplex {a}).map Prod.snd).sum
theorem res_sum (φ : Multiset (RI × ℝ)) : ((restrictRealParameterToComplex φ).map Prod.snd).sum = (φ.map sA).sum := by
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | cons a φ ih =>
    have e : restrictRealParameterToComplex (a ::ₘ φ) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex φ := by
      rw [← Multiset.singleton_add]; exact Multiset.add_bind _ _ _
    rw [e, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons]
    rfl
theorem realChar_eq_exp_of_pos (e : ℕ) (u : ℂ) {y : ℝ} (hy : 0 < y) : chR e u y = Complex.exp (Real.log y * u) := by
  rw [chR, sign_pos hy, abs_of_pos hy, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hy.ne'),
    ← Complex.ofReal_log hy.le]
  simp
theorem prod_pos {n : ℕ} (β : SymplecticTransfer.Blocks n) (a : Fin β.r → RI × ℝ) (ε : Fin β.r → ℕ)
    (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) {y : ℝ} (hy : 0 < y) :
    ∏ b, realInducingCharacter β a ε b y = Complex.exp (Real.log y * ((restrictRealParameterToComplex (Finset.univ.val.map a)).map Prod.snd).sum) := by
  rw [res_sum, Multiset.map_map, show (Multiset.map (sA ∘ a) Finset.univ.val).sum = ∑ i, sA (a i) from rfl, Finset.mul_sum,
    Complex.exp_sum, ← Fintype.prod_fiberwise β.blk]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := a0 i
  rcases e : a i with ⟨c | c, x⟩ <;> rw [e] at this
  · rw [Finset.prod_congr rfl (g := fun _ => Complex.exp (Real.log y * (x + c.2 * Complex.I))) fun b _ => by
      simp only [realInducingCharacter, b.2, e, realChar_eq_exp_of_pos _ _ hy],
      Finset.prod_const, Finset.card_univ, this]
    simp [sA, restrictRealParameterToComplex, RI.dim]
  · obtain ⟨p, q, h1, h2⟩ := two this
    rw [Fintype.prod_eq_mul p q (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, p.1 < b ∧ β.blk b = i := ⟨q, h1, q.2⟩
    have hy' : ¬ ∃ b, q.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [realInducingCharacter, p.2, q.2, e, hx, hy', if_true, if_false, realChar_eq_exp_of_pos _ _ hy]
    rw [← Complex.exp_add]
    congr 1
    simp [sA, restrictRealParameterToComplex, Multiset.insert_eq_cons]
    ring
theorem parR_pos {n : ℕ} {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)} {j : GL (Fin n) ℝ →* H} {φ : Multiset (RI × ℝ)}
    (om : ℝˣ →* ℂ) (hV : ∀ f ∈ V, ∀ z g, f (g * j (GeneralLinearGroup.scalar _ z)) = om z * f g)
    (h : HasRealParameter j V φ) (y : ℝˣ) (hy : 0 < y.val) :
    om y = Complex.exp (Real.log y * ((restrictRealParameterToComplex φ).map Prod.snd).sum) := by
  obtain ⟨β, a, ε, a0, -, rfl, T, t1, f, hf, t2⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  generalize hσ : ((restrictRealParameterToComplex (Finset.univ.val.map a)).map Prod.snd).sum = σ
  let z : ℝ := Real.log y
  let u : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp (t * z)) (Real.exp_ne_zero _)
  have u1 : ∀ s t, u (s + t) = u s * u t := fun s t => Units.ext (by simp [u, add_mul, Real.exp_add])
  have u0 : u 0 = 1 := Units.ext (by simp [u])
  have e : ∀ t, matrixExpGL (diagonal fun _ : Fin n => z) t = GeneralLinearGroup.scalar _ (u t) := fun t => Units.ext (by
    rw [expG_val, ← diagonal_smul, exp_diagonal]
    ext i k; simp [u, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def, Real.exp_eq_exp_ℝ])
  let c : ℝ → ℂ := fun t => Complex.exp (t * (z * σ))
  have c1 : ∀ s t, c (s + t) = c s * c t := fun s t => by
    simp only [c, ← Complex.exp_add]; congr 1; push_cast; ring
  have c0 : c 0 = 1 := by simp [c]
  have cd : HasDerivAt c (z * σ) 0 := by
    have q : HasDerivAt (fun t : ℝ => (t : ℂ) * (z * σ)) (z * σ) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((z : ℂ) * σ)
    simpa [c] using q.cexp
  have hf' := hf
  rw [realStandardModule_eq_span] at hf'
  have fs : ∀ x t, f (x * matrixExpGL (diagonal fun _ : Fin n => z) t) = c t * f x := fun x t => by
    have pu : 0 < ((u t : ℝˣ) : ℝ) := Real.exp_pos _
    have lu : Real.log ((u t : ℝˣ) : ℝ) = t * z := Real.log_exp _
    rw [e, span_scalar (fun _ h => h.1) hf', prod_pos β a ε a0 pu, hσ, lu]
    simp only [c]
    congr 2
    push_cast
    ring
  have d := (t1 f hf).2.2 (diagonal fun _ => z) g
  rw [show lieDerivativeAlong _ _ f = ((z : ℂ) * σ) • f from funext fun x => lD_eq_of_hasDerivAt (by
    simp only [fs]; exact cd.mul_const _), map_smul] at d
  simp only [e, hV _ (t1 f hf).1] at d
  have := hom_eq (h := fun t => om (u t)) (c := c) (by simp [u1]) c1 (by simp [u0]) c0
    (by simpa [mul_assoc, show T f g ≠ 0 from hg] using d.mul_const (T f g)⁻¹) cd 1
  rw [show u 1 = y from Units.ext (by simp [u, z, Real.exp_log hy])] at this
  simpa [c, z] using this
theorem prod_map_complexChar (φ : Multiset (ℤ × ℂ)) {z : ℂ} (hz : z ≠ 0) :
    (φ.map fun a => chC a.1 a.2 z).prod = chC (φ.map (·.1)).sum (φ.map (·.2)).sum z := by
  induction φ using Multiset.induction_on with
  | empty => simp [chC]
  | cons a φ ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, chC_mul _ _ _ _ hz]
end CentralCharacterParameterSum
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
namespace CentralCharacterDiagonal
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
theorem diagonal_eq_scalar {A : Type} [CommRing A] (n : ℕ) (y : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal n y : GL (Fin n) A) = GeneralLinearGroup.scalar _ y := Units.ext (by
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.scalar, diagonal_apply])
theorem sq_norm (x : (Quaternion ℝ)ˣ) :
    ‖x.val‖ ^ 2 = x.val.re ^ 2 + x.val.imI ^ 2 + x.val.imJ ^ 2 + x.val.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
end CentralCharacterDiagonal
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc CentralCharacterDiagonal CentralCharacterParameterSum
theorem cenInf : CenInf := by
  intro K _ _ n π hn
  obtain ⟨ω, hω⟩ := π.exists_cc
  refine ⟨fun w x y hx hy φ hφ => ?_, fun w x y hxy φ hφ => ?_⟩
  · let om : ℝˣ →* ℂ := (Units.coeHom ℂ).comp (ω.χ.comp (Loc.adelicDetHom₂.comp ((jR w).comp (GeneralLinearGroup.scalar (Fin 1)))))
    have hV : ∀ f ∈ π.1, ∀ z g, f (g * jR w (GeneralLinearGroup.scalar _ z)) = om z * f g := fun f h z g => by
      rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω f h]; rfl
    have pos := parR_pos om hV (((LocalCoefficients.locInf _ _ π).1 w).1 _ |>.2 rfl)
    have neg : om (-1) = (-1) ^ (SymmetricPowerDeduction.detSign (π.parR w)).val := ((LocalCoefficients.locInf _ _ π).1 w).2.2.2.2 ω hω
    have hr : SymplecticTransfer.rt (jR w (RamanujanSelberg.blockScalarDiagonal n y)) φ = om y • φ := funext fun g => by
      rw [diagonal_eq_scalar]; exact hV φ hφ y g
    rw [hr]
    congr 1
    have N0 : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
    let s : ℝˣ := Units.mk0 (‖x.val‖ ^ 2) (pow_ne_zero _ N0.ne')
    have hs : om s = (‖x.val‖ : ℂ) ^ (2 * ((restrictRealParameterToComplex (π.parR w)).map Prod.snd).sum) := by
      rw [pos s (by simp [s, N0]), Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 N0.ne'), ← Complex.ofReal_log N0.le]
      congr 1
      simp only [s, Units.val_mk0]
      rw [Real.log_pow]
      push_cast
      ring
    have nq := sq_norm x
    by_cases c : InC x
    · have e : y = s := Units.ext (by
        simp only [s, Units.val_mk0, hy, nq, c.1, c.2]; ring)
      rw [realParameterDet, if_pos c, one_mul, e, hs]
    · obtain ⟨j1, j2⟩ := hx.resolve_left c
      have e : y = -1 * s := Units.ext (by
        simp only [s, Units.val_mk0, Units.val_mul, Units.val_neg, Units.val_one, hy, nq, j1, j2]; ring)
      rw [realParameterDet, if_neg c, e, map_mul, neg, hs]
  · let om : ℂˣ →* ℂ := (Units.coeHom ℂ).comp (ω.χ.comp (Loc.adelicDetHom₂.comp ((jC w).comp (GeneralLinearGroup.scalar (Fin 1)))))
    have hV : ∀ f ∈ π.1, ∀ z g, f (g * jC w (GeneralLinearGroup.scalar _ z)) = om z * f g := fun f h z g => by
      rw [jC_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω f h]; rfl
    have hr : SymplecticTransfer.rt (jC w (RamanujanSelberg.blockScalarDiagonal n y)) φ = om y • φ := funext fun g => by
      rw [diagonal_eq_scalar]; exact hV φ hφ y g
    rw [hr]
    congr 1
    have hz : (⟨x.val.re, x.val.imI⟩ : ℂ) = y := Complex.ext (by rw [hxy]; simp) (by rw [hxy]; simp)
    have := ((LocalCoefficients.locInf _ _ π).2 w).2.2.2 ω hω y
    refine this.trans ?_
    rw [complexParameterDet, hz]
    exact (prod_map_complexChar _ y.ne_zero).symm
end ArchimedeanWeilGroup
end
end
section
open NumberField Filter IsDedekindDomain Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArchimedeanWeilGroup
namespace ReversePolynomialTransport
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicTensorProduct (eulerPolynomial₂)
theorem rev_lin (z : ℂ) : (X - C z : ℂ[X]).reverse = 1 - C z * X := by
  rw [reverse, natDegree_X_sub_C, sub_eq_add_neg, reflect_add, ← C_neg, reflect_C,
    show (X : ℂ[X]) = X ^ 1 by simp, reflect_monomial]
  simp [Polynomial.revAt_le, sub_eq_add_neg]
theorem rev_pow {f : ℕ} (hf : 0 < f) (a : ℂ) : (X ^ f - C a : ℂ[X]).reverse = 1 - C a * X ^ f := by
  rw [reverse, natDegree_X_pow_sub_C, sub_eq_add_neg, reflect_add, ← C_neg, reflect_C, reflect_monomial]
  simp [Polynomial.revAt_le, sub_eq_add_neg]
theorem rev_prod (s : Multiset ℂ) : (s.map fun z => (X - C z : ℂ[X])).prod.reverse = (s.map fun z => 1 - C z * X).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [reverse, natDegree_one, ← C_1, reflect_C]
    simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, rev_lin]
theorem nth_prod {f : ℕ} (hf : 0 < f) (a : ℂ) : ((nthRoots f a).map fun z => 1 - C z * X).prod = 1 - C a * X ^ f := by
  have m : (X ^ f - C a : ℂ[X]).Monic := monic_X_pow_sub_C a hf.ne'
  have e := (IsAlgClosed.splits (X ^ f - C a : ℂ[X])).eq_prod_roots
  rw [m.leadingCoeff, C_1, one_mul] at e
  rw [← rev_pow hf, e, rev_prod]
  rfl
theorem eul_add (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂]
theorem eul_zero : eulerPolynomial₂ 0 = 1 := by simp [eulerPolynomial₂]
theorem eul_bind {f : ℕ} (hf : 0 < f) (c : Multiset ℂ) : eulerPolynomial₂ (c.bind (nthRoots f)) = expand ℂ f (eulerPolynomial₂ c) := by
  induction c using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a c ih =>
    rw [Multiset.cons_bind, eul_add, ih, show a ::ₘ c = {a} + c from rfl, eul_add, map_mul]
    congr 1
    simp only [eulerPolynomial₂, nth_prod hf, Multiset.map_singleton, Multiset.prod_singleton]
    simp
theorem eul_sum {ι : Type} (t : Finset ι) (g : ι → Multiset ℂ) : eulerPolynomial₂ (∑ i ∈ t, g i) = ∏ i ∈ t, eulerPolynomial₂ (g i) := by
  induction t using Finset.induction_on with
  | empty => simp [eul_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eul_add, ih]
theorem eulP_finsum_mem {ι : Type} {S : Set ι} (hS : S.Finite) (g : ι → Multiset ℂ) :
    eulerPolynomial₂ (∑ᶠ i ∈ S, g i) = ∏ᶠ i ∈ S, eulerPolynomial₂ (g i) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, finprod_mem_eq_finite_toFinset_prod _ hS, eul_sum]
theorem cof {α β : Type} (e : α ≃ β) (P : β → Prop) : (∀ᶠ b in cofinite, P b) ↔ ∀ᶠ a in cofinite, P (e a) := by
  simp only [eventually_cofinite]
  exact ⟨fun h => h.preimage e.injective.injOn, fun h => Set.Finite.of_preimage h e.surjective⟩
section
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] {h : f ≤ k} {s : f ≃+* F} {σ : k ≃+* K}
theorem und_plE_eq_plE_under (hσ : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) (w : RamanujanSelberg.Pl K) :
    AutomorphicTensorProduct.und h (plE σ w) = plE s (w.under (𝓞 F)) := by
  refine BaseChangeAndInduction.below_eq.2 (Ideal.ext fun x => ?_)
  have e : algebraMap (𝓞 F) (𝓞 K) (RingOfIntegers.mapRingHom s.toRingHom x) =
      RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (incl h) x) :=
    RingOfIntegers.ext (hσ _).symm
  show algebraMap (𝓞 F) (𝓞 K) (RingOfIntegers.mapRingHom s.toRingHom x) ∈ w.asIdeal ↔ _ ∈ w.asIdeal
  rw [e]
  exact Iff.rfl
theorem norm_tr {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] (τ : L ≃+* M) (w : RamanujanSelberg.Pl M) :
    Ideal.absNorm (plE τ w).asIdeal = Ideal.absNorm w.asIdeal := by
  have := Over.residue_card_eq_of_over (over_placeTransport τ w)
  unfold SymplecticTransfer.qv at this
  exact_mod_cast this.symm
theorem fd_tr (hσ : ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) (w : RamanujanSelberg.Pl K) :
    AutomorphicTensorProduct.fd h (plE σ w) = w.asIdeal.inertiaDeg (𝓞 F) := by
  unfold AutomorphicTensorProduct.fd
  rw [und_plE_eq_plE_under hσ, norm_tr, norm_tr]
  have := w.isPrime
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 F)).asIdeal w.asIdeal (R := 𝓞 F)]
  refine Nat.log_pow ?_ _
  have h0 : Ideal.absNorm (w.under (𝓞 F)).asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (w.under (𝓞 F)).ne_bot
  have h1 : Ideal.absNorm (w.under (𝓞 F)).asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact (w.under (𝓞 F)).isPrime.ne_top
  omega
theorem deg_pos (w : RamanujanSelberg.Pl K) : 0 < w.asIdeal.inertiaDeg (𝓞 F) := by
  have := w.isPrime
  exact Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
theorem finite_places_over₄ (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite :=
  (Finset.finite_toSet (placesOver₃ K v)).subset fun w hw =>
    mem_placesOver_iff₃.2 (congrArg HeightOneSpectrum.asIdeal hw)
end
end ReversePolynomialTransport
open ReversePolynomialTransport AutomorphicRepresentationsGL AutomorphicTensorProduct in
theorem trW : TrW := by
  intro f k _ _ F K _ _ _ _ _ h s σ hσ A B
  refine ⟨(cof (plE s) _).trans (eventually_congr (Eventually.of_forall fun v => ?_)),
    (cof (plE σ) _).trans (eventually_congr (Eventually.of_forall fun w => ?_))⟩
  · rw [eulP_finsum_mem (finite_places_over₄ v)]
    have : ∏ᶠ w ∈ {w | AutomorphicTensorProduct.und h w = plE s v}, expand ℂ (AutomorphicTensorProduct.fd h w) (eulerPolynomial₂ (AutomorphicTensorProduct.satI B w)) =
        ∏ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}, eulerPolynomial₂ ((AutomorphicTensorProduct.satI B (plE σ w)).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) := by
      symm
      refine finprod_mem_eq_of_bijOn (plE σ) ((plE σ).bijOn fun w => ?_) fun w _ => ?_
      · show AutomorphicTensorProduct.und h (plE σ w) = plE s v ↔ w.under (𝓞 F) = v
        rw [und_plE_eq_plE_under hσ, (plE s).injective.eq_iff]
      · rw [eul_bind (deg_pos w), fd_tr hσ]
    rw [← this]
  · rw [und_plE_eq_plE_under hσ, fd_tr hσ]
end ArchimedeanWeilGroup
end
end
section
namespace ArchimedeanWeilGroup
theorem exactRep : ArchimedeanLanglandsParameter.ExactRep := fun F _ _ =>
  have r := cuspidalRepOnModel_of_dictionary archimedeanDictionary_holds trS
  have s := unitarySumOnModel_of_dictionary wAll archimedeanDictionary_holds r
  ⟨exactTen wAll archimedeanDictionary_holds mods r s F, exactSym wAll archimedeanDictionary_holds mods r s infSym F, exactGal wAll mods s trG WeilDeligneDictionary.galEx F,
    fun K _ _ _ => ⟨exactInd wAll archimedeanDictionary_holds mods r s trW F K, exactRes wAll archimedeanDictionary_holds mods r s (unitarySumFromIsobaric_of_transport trS) trS trW F K⟩⟩
end ArchimedeanWeilGroup
end
