import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.VirtualAtSplitPlaces
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.UnramifiedConstituents
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open LocalLanglandsCorrespondence.ga (chi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section loc
variable {x : Pt} {n : ℕ} {θ : G → ℂ}
theorem cnt (h : IC x n θ) (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : m1 x (θ * dv (chi x p)) = (dec x.k x.P θ).count p := by
  conv_lhs => rw [← ga.dec_sum h]
  generalize dec x.k x.P θ = M
  obtain ⟨d, hd⟩ := ga.exists_isWeilChar_chi p
  rw [← Multiset.sum_map_mul_right, ga.m1_multiset_sum _ fun c m => by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨e, he⟩ := ga.exists_isWeilChar_chi a
    exact ⟨_, ga.isWeilChar_mul he (ga.isWeilChar_dual hd)⟩, Multiset.map_map]
  simp only [Function.comp_def, ga.m1_chi]
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_comm]; simp [eq_comm]
theorem unramified_constituent_character_degree_one {p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ} (u : IsUnramifiedIrreducible p.1) : IC x 1 (chi x p) :=
  (((isWeilCharacter_iff.1 u.isB.isWeilCharacter₂)).tw weil False.elim).isWeilCharacter₂
theorem chi_one (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : ∃ d : ℕ, 0 < d ∧ p.1.1 1 = d ∧ chi x p 1 = d := by
  obtain ⟨d, d0, h⟩ := p.1.isB (b := True)
  exact ⟨d, d0, h.one, by simp [chi, h.one, nrm_I weil x _ (one_mem _)]⟩
theorem nat_zero {α : Type} (M : Multiset α) (f : α → ℂ) (h : ∀ a ∈ M, ∃ d : ℕ, f a = d) (z : (M.map f).sum = 0) :
    ∀ a ∈ M, f a = 0 := by
  choose! d hd using h
  have e : (M.map f).sum = ((M.map d).sum : ℕ) := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl hd)
  rw [e, Nat.cast_eq_zero, Multiset.sum_eq_zero_iff] at z
  intro a m
  rw [hd a m, z _ (Multiset.mem_map_of_mem d m), Nat.cast_zero]
theorem unr_all (h : IC x n θ) (u : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = θ 1) : ∀ p ∈ dec x.k x.P θ, IsUnramifiedIrreducible p.1 := by
  have hs := ga.dec_sum h
  generalize dec x.k x.P θ = M at hs
  choose N₀ k1 k2 using fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.avg weil
  obtain ⟨N, hN, hn, hle⟩ := exists_big (fun i : M.toFinset => N₀ i.1.1) fun i => k1 _
  have := gal_fi hN
  obtain ⟨T, _, r, hr⟩ := exists_reps (LocalInertiaGroup x.k x.P) (Gal N) inferInstance
  have hT : (Fintype.card T : ℂ) ≠ 0 := by
    obtain ⟨t, -⟩ := hr.ex 1 (one_mem _)
    have : Nonempty T := ⟨t⟩
    simp
  have v : ∀ g ∈ LocalInertiaGroup x.k x.P, θ g = (M.map fun a => a.1.1 g).sum := fun g hg => by
    rw [← hs, multiset_map_sum_apply₃]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => by simp [chi, nrm_I weil x _ hg])
  have e : (Fintype.card T : ℂ) * (M.map fun a => if IsUnramifiedIrreducible a.1 then 0 else a.1.1 1).sum = 0 := by
    have a1 : ∑ t, θ (r t) = Fintype.card T * θ 1 := by
      rw [Finset.sum_congr rfl fun t _ => u _ (hr.mem t)]; simp
    have a2 : ∑ t, θ (r t) = (M.map fun a => if IsUnramifiedIrreducible a.1 then (Fintype.card T : ℂ) * a.1.1 1 else 0).sum := by
      rw [Finset.sum_congr rfl fun t _ => v _ (hr.mem t), ← Multiset.sum_map_sum]
      refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
      have := (k2 a.1 N hn (hle ⟨a, Multiset.mem_toFinset.2 m⟩)).2 T r hr 1 (one_mem _)
      simpa using this
    rw [a1, v 1 (one_mem _), ← Multiset.sum_map_mul_left, ← sub_eq_zero, ← Multiset.sum_map_sub] at a2
    refine Eq.trans ?_ a2
    rw [← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    split_ifs <;> simp
  intro p m
  have := nat_zero M _ (fun a _ => by
    obtain ⟨d, -, e, -⟩ := chi_one a
    split_ifs
    exacts [⟨0, by simp⟩, ⟨d, e⟩]) ((mul_eq_zero.1 e).resolve_left hT) p m
  by_contra q
  obtain ⟨d, d0, e, -⟩ := chi_one p
  rw [if_neg q, e] at this
  exact d0.ne' (by exact_mod_cast this)
end loc
variable {k : Fld} [NumberField k] {n : ℕ}
theorem continuous_of_hasFiniteLevel {ρ : Gal k →* Mat n ℂ} (f : HasFiniteLevel₅ ρ) : Continuous ρ := by
  obtain ⟨N, hN, h⟩ := f
  exact continuous_of_continuousAt_one ρ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (h g hg).symm))
theorem weilGroup_le_gal₄ {P : Ideal Zb} (hP : P.IsMaximal) : WW k P ≤ Gal k := fun _ hg => ((weil.le (PolarisedDeformation.pt k P hP)).2 hg).2
theorem res_val (ρ : Gal k →* Mat n ℂ) {P : Ideal Zb} {g : G} (hg : g ∈ WW k P) : restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ) g = WeilDeligneTheory.ch ρ g := by
  rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg]; simp
theorem res_isB {ρ : Gal k →* Mat n ℂ} (f : HasFiniteLevel₅ ρ) {P : Ideal Zb} (hP : P.IsMaximal) : IsSmoothCharacterBounded True k P n (restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ)) := by
  obtain ⟨L, fd, t⟩ := f
  refine ⟨ρ.comp (Subgroup.inclusion (weilGroup_le_gal₄ hP)), ⟨L, fd, fun g _ hg => t _ hg⟩, fun _ => bdd_of t (weilGroup_le_gal₄ hP), funext fun g => ?_⟩
  by_cases hg : g ∈ WW k P
  · rw [res_val ρ hg, WeilDeligneTheory.ch, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (weilGroup_le_gal₄ hP hg)]; rfl
  · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg, WeilDeligneTheory.ch, subgroupExtendByZero_of_not_mem _ hg]
theorem real_one (I : In) : ∃ F : Multiset (UnitaryHeckeCharacterOver k), Real {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} (RR F) ∧ ∀ P hP, RR F P = chQ (PolarisedDeformation.pt k P hP) 1 := by
  obtain ⟨-, ⟨c₁, e⟩, -⟩ := mMul galA k ⟨k, le_refl k, Hecke.one k, fun _ => norm_one⟩
  have r : ∀ Q, RR {c₁} Q = c₁.R Q := fun Q => by simp [RR]
  refine ⟨{c₁}, ⟨fun π m => ?_, ∅, fun Q hQ _ g hg => ?_⟩, fun P hP => (r P).trans (e P hP)⟩
  · rw [Multiset.mem_singleton.1 m]; exact BaseChangeAndInduction.SupportCharacterSeparation.o1_u
  · rw [r, e Q hQ, pg.satake_isobaric_singleton₂]
    show _ = ((sat ((Hecke.one k).cusp.loc _)).map _).sum
    rw [AutomorphicTensorProduct.Ar.sat_one I]
    simp [chQ, subgroupExtendByZero₃, hg]
theorem key1 (I : In) (Z : SupercuspidalCorrespondenceExists) {ρ : Gal k →* Mat n ℂ} (f : HasFiniteLevel₅ ρ) {S : Isob k} (M : MatchesAlmostEverywhere₂ S (WeilDeligneTheory.ch ρ)) (P : Ideal Zb) (hP : P.IsMaximal)
    {μ : Chr (PolarisedDeformation.pt k P hP)} (kμ : Continuous μ) : m1 (PolarisedDeformation.pt k P hP) (wI (PolarisedDeformation.pt k P hP) S * chQ _ μ) =
      m1 (PolarisedDeformation.pt k P hP) (restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ) * chQ _ μ) := by
  have A := galA
  have B := galB A
  have h1 := mLoc A
  obtain ⟨F, F', e⟩ := exists_inducedCharSum_sub_eq_artin A h1 (continuous_of_hasFiniteLevel f)
  obtain ⟨uS, B₀, hB⟩ := M
  have R : Real S fun P => RR F P - RR F' P := ⟨uS, B₀, fun P hP o g hg => by
    show (RR F P - RR F' P) g = _
    rw [e P hP]
    exact (res_val ρ hg).trans (hB P hP o g hg)⟩
  obtain ⟨Fg, Rg, rg⟩ := real_one (k := k) I
  have one : ∀ F : Multiset (UnitaryHeckeCharacterOver k), ∀ P, P.IsMaximal → RR F P = RR F P * RR Fg P := fun F P hP => by
    rw [rg P hP, iso.mul_trivialChar_of_properties A (ic_dg_RR A h1 F P hP)]
  obtain ⟨a, b, a0, b0, E⟩ := deligneGamma_inducedCharSum_mul_proportional (P := P) (hP := hP) I A B h1 (mGam A B) (mEul A) R.1 Rg.1 R Rg (one F') (one F)
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have gp : GoodPsi (PolarisedDeformation.pt k P hP) (psi _) := WeilDeligneTheory.F.psi_good _
  have wS : wI (PolarisedDeformation.pt k P hP) S = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP S P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob (recS A) (PolarisedDeformation.pt k P hP) S
  have iw : IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) S) := recs.isWeilChar_paramChar _
  have cS := cus_sP_holds S P hP
  have e1 : sP {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} P hP = ({BaseChangeAndInduction.ch 1} : Multiset (Cl (PolarisedDeformation.pt k P hP))) := (localSupport_eq_coe_isobaricSupport _ P hP).trans (isobaricSupport_singleton_trivial _)
  have i0 := isCharacter_chQ A kμ
  have i1 := isWeilChar_mul_dim_mul A iw i0
  have i2 := isWeilChar_mul_dim_mul A (ic_dg_RR A h1 F' P hP) i0
  have iθ : IC (PolarisedDeformation.pt k P hP) n _ := (res_isB f hP).isWeilCharacter₂
  have i3 := isWeilChar_mul_dim_mul A iθ i0
  have gm : ∀ z, multisetGammaFactor ((sP S P hP).map (tw μ)) (sP {BaseChangeAndInduction.SupportCharacterSeparation.o1 k} P hP) (psi _) z =
      gD (PolarisedDeformation.pt k P hP) (psi _) (wI (PolarisedDeformation.pt k P hP) S * chQ _ μ) z := fun z => by
    rw [continuous_galois_character_reciprocity.gmM A B Z hs gp (cS.tw kμ) (cus_sP_holds _ P hP), continuous_galois_character_reciprocity.W_tw Z hs cS kμ, ← wS, e1]
    congr 1
    simp only [continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_singleton, Multiset.sum_singleton]
    rw [continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs continuous_const, iso.mul_trivialChar_of_properties A i1]
  have eF : RR F P = restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ) + RR F' P := sub_eq_iff_eq_add.1 (e P hP)
  have E' := E μ kμ
  rw [← one F P hP, ← one F' P hP, eF, add_mul] at E'
  have m := virtualInductionSum_of_inputs.trivialMult_eq_of_deligneGamma_proportional A B gp (isWeilChar_add_dim_add A i1 i2) (isWeilChar_add_dim_add A i3 i2) a0 b0 ((MeromorphicEq.of_eq fun z => by
    rw [gm, iso.deligneGamma_add B gp i1 i2]; rfl).trans E')
  rw [iso.m1_add A i1 i2, iso.m1_add A i3 i2] at m
  exact Nat.add_right_cancel m
theorem key (I : In) (Z : SupercuspidalCorrespondenceExists) {ρ : Gal k →* Mat n ℂ} (f : HasFiniteLevel₅ ρ) {S : Isob k} (M : MatchesAlmostEverywhere₂ S (WeilDeligneTheory.ch ρ)) (P : Ideal Zb) (hP : P.IsMaximal)
    (p : BoundedIrreducibleWeilCharacter k P × ℝ) (u : IsUnramifiedIrreducible p.1) : (dec k P (wI (PolarisedDeformation.pt k P hP) S)).count p = (dec k P (restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ))).count p := by
  obtain ⟨μ, kμ, e⟩ := ga.ic1 (ga.isWeilChar_dual (unramified_constituent_character_degree_one (x := PolarisedDeformation.pt k P hP) u))
  have iw : IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) S) := recs.isWeilChar_paramChar _
  have a := cnt iw p
  have b := cnt (x := PolarisedDeformation.pt k P hP) (res_isB f hP).isWeilCharacter₂ p
  rw [e] at a b
  exact a.symm.trans ((key1 I Z f M P hP kμ).trans b)
theorem res_zero {ρ : Gal k →* Mat n ℂ} (f : HasFiniteLevel₅ ρ) {P : Ideal Zb} (hP : P.IsMaximal) :
    ∀ p ∈ dec k P (restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ)), p.2 = 0 := fun p m =>
  charParam_snd_eq_zero_of_bounded (x := PolarisedDeformation.pt k P hP) (res_isB f hP) ((p.1, 0), p.2) (Multiset.mem_map.2 ⟨p, m, rfl⟩)
end SolubleTowers.UnramifiedConstituents
