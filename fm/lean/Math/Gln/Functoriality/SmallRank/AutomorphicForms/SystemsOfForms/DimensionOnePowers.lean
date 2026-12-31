import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CharacterLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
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
theorem unitary_heckeIsobaric {a : Hecke K} (u : UH a) : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric a) := fun π m => by
  rw [CMBaseChange.heckeCharIsobaric, Multiset.mem_singleton] at m
  subst m
  exact (Hecke.unitary_iff _).2 u
theorem rank_heckeIsobaric_eq_one (a : Hecke K) : rank (CMBaseChange.heckeCharIsobaric a) = 1 := by simp [rank, CMBaseChange.heckeCharIsobaric]
theorem tp1 (I : AutomorphicTensorProduct.In) {a : Hecke K} (u : UH a) : CMBaseChange.IsTemperedAlmostEverywhere₃ (CMBaseChange.heckeCharIsobaric a) := by
  obtain ⟨P₀, h₀⟩ := Ideal.exists_maximal Zb
  filter_upwards [sph_ev I (CMBaseChange.heckeCharIsobaric a), DworkFamily.FiniteOrderTwist.sat_unif I.glob (PolarisedDeformation.pt K P₀ h₀).v a] with v s e
  refine And.intro s fun α m => ?_
  rw [CMBaseChange.heckeCharIsobaric, isobaric_satake_singleton] at m
  have m' : α ∈ ({(a.loc v (SymplecticTransfer.unif v) : ℂ)} : Multiset ℂ) := e ▸ m
  rw [Multiset.mem_singleton.1 m', Hecke.loc_apply]
  exact u _
theorem hecke_pow_one (φ : Hecke K) : φ.pow ((1 : ℕ) : ℤ) = φ := hecke_eq_of_char_eq (MonoidHom.ext fun a => by
  show (φ.χ ^ (((1 : ℕ) : ℤ))) a = φ.χ a
  rw [MonoidHom.zpow_apply]; simp)
theorem unitaryHecke_natCast_pow {φ : Hecke K} (u : UH φ) (k : ℕ) : UH (φ.pow (k : ℤ)) := by
  induction k with
  | zero => rw [hecke_pow0]; exact LocalLanglandsCorrespondence.mr.unitary_hecke_one
  | succ k ih => rw [hecke_pows]; exact LocalLanglandsCorrespondence.mr.unitary_hecke_mul ih u
theorem hq_pow_natCast_apply {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∈ WW K P) (φ : Hecke K) (k : ℕ) :
    LocalLanglandsCorrespondence.hq (φ.pow (k : ℤ)) P g = LocalLanglandsCorrespondence.hq φ P g ^ k := by
  induction k with
  | zero => rw [hecke_pow0, heckeSystem_one_of_mem_weilGroup hP hg, pow_zero]
  | succ k ih => rw [hecke_pows, LocalLanglandsCorrespondence.mr.heckeLocalChar_mul_apply, ih, pow_succ]
theorem localCharOnWeil_map_pow (x : Pt) (μ : x.Kˣ →* ℂˣ) {g : G} (hg : g ∈ x.W) (k : ℕ) : chQ x μ (g ^ k) = chQ x μ g ^ k := by
  have hk : g ^ k ∈ x.W := pow_mem hg k
  simp only [chQ, subgroupExtendByZero₃]
  rw [dif_pos hk, dif_pos hg]
  have e : (⟨g ^ k, hk⟩ : x.W) = ⟨g, hg⟩ ^ k := rfl
  rw [e, map_pow, map_pow, Units.val_pow_eq_pow_val]
end
theorem pow_K₁ (c : Kf) {g : G} (hg : g ∈ Gal c.K) : g ^ c.p ∈ Gal c.K₁ := by
  obtain ⟨ξ, hξ, -⟩ := c.D.hom
  have hk : g ^ c.p ∈ Gal c.K := pow_mem hg _
  have e : (⟨g ^ c.p, hk⟩ : Gal c.K) = ⟨g, hg⟩ ^ c.p := rfl
  have := (hξ ⟨g ^ c.p, hk⟩).1 (by
    rw [e, map_pow]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one])
  exact this
theorem pow_sys (c : Kf) {φ : Hecke c.K} {Θ : PrimeIndexedFunctionSystem} (s : IsCharacterSystem c.K 1 Θ) (r : CharacterSystemRestriction c.K₁ Θ = CharacterSystemRestriction c.K₁ (LocalLanglandsCorrespondence.hq φ)) :
    Θ ^ c.p = LocalLanglandsCorrespondence.hq (φ.pow (c.p : ℤ)) := by
  have p0 : c.p ≠ 0 := c.pp.ne_zero
  funext P g
  rw [Pi.pow_apply, Pi.pow_apply]
  by_cases hP : P.IsMaximal
  · obtain ⟨μ, -, e⟩ := (LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt c.K P hP) 1 0 (Θ P) 0).2.2.2.2.2.2.1 (s.1 P hP)
    by_cases hg : g ∈ WW c.K P
    · have hgp : g ^ c.p ∈ WW c.K₁ P := by
        rw [weilGroup_sub c.D.le hP]
        exact ⟨pow_mem hg _, pow_K₁ c (weilGroup_le_galoisGroup _ _ hg)⟩
      have t : Θ P (g ^ c.p) = LocalLanglandsCorrespondence.hq φ P (g ^ c.p) := by
        have := congrFun (congrFun r P) (g ^ c.p)
        simpa [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hgp] using this
      have eφ : LocalLanglandsCorrespondence.hq φ P = chQ (PolarisedDeformation.pt c.K P hP) (φ.loc _) := by rw [LocalLanglandsCorrespondence.hq, dif_pos hP]
      have hW : g ∈ (PolarisedDeformation.pt c.K P hP).W := hg
      calc Θ P g ^ c.p = Θ P (g ^ c.p) := by rw [e]; exact (localCharOnWeil_map_pow _ _ hW c.p).symm
        _ = LocalLanglandsCorrespondence.hq φ P (g ^ c.p) := t
        _ = LocalLanglandsCorrespondence.hq φ P g ^ c.p := by rw [eφ]; exact localCharOnWeil_map_pow _ _ hW c.p
        _ = LocalLanglandsCorrespondence.hq (φ.pow (c.p : ℤ)) P g := (hq_pow_natCast_apply hP hg φ c.p).symm
    · have z : Θ P g = 0 := by
        rw [e, chQ, subgroupExtendByZero₃, dif_neg (show g ∉ (PolarisedDeformation.pt c.K P hP).W from hg)]
      have hn : g ∉ WW c.K P := hg
      rw [z, zero_pow p0, LocalLanglandsCorrespondence.mr.heckeLocalChar_eq_zero_of_not_mem _ hn]
  · rw [s.2.1 P hP]
    simp [LocalLanglandsCorrespondence.hq, hP, zero_pow p0]
end SystemCharacterLevels
open SystemCharacterLevels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem SystemCharacterLevels.gP0 (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) : InductionOfFlatSystems := by
  intro n Q c hc ex mul φ uφ ψ fψ
  have uo : ∀ k : ℕ, UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow (k : ℤ))) := fun k => LocalLanglandsCorrespondence.mr.unitary_heckeCharCompNorm₂ c.D.le (unitaryHecke_natCast_pow uφ k)
  have wo : ∀ k : ℕ, wS (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow (k : ℤ)))) = CharacterSystemRestriction c.K₁ (LocalLanglandsCorrespondence.hq (φ.pow (k : ℤ))) := fun k => by
    rw [w_one Ws, resSystem_heckeSystem_eq_compNorm c.D.le]
  have so : ∀ k : ℕ, IsCharacterSystem c.K 1 (LocalLanglandsCorrespondence.hq (φ.pow (k : ℤ))) := fun k => by
    have := (Ws _ (CMBaseChange.heckeCharIsobaric (φ.pow (k : ℤ))) 0).1
    rwa [rank_heckeIsobaric_eq_one, w_one Ws] at this
  have io : ∀ k : ℕ, c.Inv (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow (k : ℤ)))) := fun k =>
    inv_of I Ws c (unitary_heckeIsobaric (uo k)) (so k) (wo k).symm
  obtain ⟨Θ, fΘ⟩ := ex _ (io 1) (by simp [CMBaseChange.heckeCharIsobaric])
  have fk : ∀ k : ℕ, c.IsFlatSystemOf (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow ((k + 1 : ℕ) : ℤ)))) (Θ ^ (k + 1)) := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]; exact fΘ
    | succ k ih =>
      have x : IsExactTensor (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow ((k + 1 : ℕ) : ℤ)))) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow ((1 : ℕ) : ℤ))))
          (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le (φ.pow ((k + 1 + 1 : ℕ) : ℤ)))) := And.intro (unitary_heckeIsobaric (uo _))
        (by rw [wo, wo, wo, ← resSystem_map_mul, hecke_pow_one, hecke_pows φ (k + 1), heckeSystem_map_mul])
      have := mul _ _ _ _ _ (io _) (io _) (tp1 I (uo 1)) ih fΘ x
      rwa [← pow_succ] at this
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero c.pp.ne_zero
  have r : CharacterSystemRestriction c.K₁ Θ = CharacterSystemRestriction c.K₁ (LocalLanglandsCorrespondence.hq φ) := by
    rw [fΘ.2.1, wo, hecke_pow_one]
  have s : IsCharacterSystem c.K 1 Θ := by
    have := fΘ.1
    rwa [rank_heckeIsobaric_eq_one] at this
  have e := pow_sys c s r
  obtain ⟨y, uy, wy⟩ := (fk m).2.2 ψ fψ
  refine ⟨y, uy, ?_⟩
  have w : wS {cf (φ.pow (c.p : ℤ)).cusp one_pos} = LocalLanglandsCorrespondence.hq (φ.pow (c.p : ℤ)) := w_one Ws _
  rw [w, ← e, wy, hm]
end SolubleTowers.N
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
theorem gMul (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (De : DeepEx) (Iu : InvariantsOfInductionProduct) : GMul := SystemCharacterLevels.gMul0 I Ws Sc Ar De Iu
theorem gUq (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Ax : AxB) (De : DeepEx) (Cu : CliffU) : GUq := SystemCharacterLevels.flat_system_unique I Ws Sc Ar Ax De Cu
theorem gP (I : AutomorphicTensorProduct.In) (Ws : WsA) (Sc : SyA) : InductionOfFlatSystems := SystemCharacterLevels.gP0 I Ws Sc
theorem allFlatSystemBase_of_hypotheses (Ws : WsA) (Sc : SyA) (Ar : ArtinReciprocityForCharacters) (Eg : Eig) (Mo : MonomialRepresentationOfCocycle) (At : StrongArtinTotallyComplex) (Xv : VirtualRealizationExact) : AllFlatSystemBase := SystemCharacterLevels.flat_system_base Ws Sc Ar Eg Mo At Xv
end SolubleTowers.N
end
end
