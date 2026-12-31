import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.ResidualAugmentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
theorem _root_.AutomorphyLifting.X.TaylorWilesPointsOccurrence.fix_true {k : c.κ} {x : (c.𝒜 k).X} {ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l}
    {f : c.Γ → c.ι → Ql c.l} (hψ : ψ.comp d.alg = io c.E) (hf0 : f ≠ 0)
    (hf : f ∈ (c.𝒜 k).V x ⊓ d.ResidualTaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)))
    (hT : ∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1)
    (hV : ∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
      ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0)
    (i : Fin d.q) (hψi : ψ (d.cyclicFactorGenerator i) = 1) :
    (c.𝒜 k).V x ⊓ Iso (c.D.tr (d.w i) _ _) (Kx (d.w i) c.a) 1 ≠ ⊥ := by
  set Tr : Module.End (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
    hkR (c.D.tr (d.w i) (Ql c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 with hTr
  have hfin : Finite (Kx (d.w i) c.a ⧸ cap (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1) :=
    (c.finIdx c.L (d.w i) c.a _ _ 1).1
  have hA := d.q2_adm ψ
  have hfS : f ∈ c.D.S c.Δ (fun g => (c.τ k g).map ((↑) : OE c.E → Ql c.l)) d.TaylorWilesPlaceSet d.bQ
      (fun v j y => ψ (d.χA v j y)) := by
    have h := hf.2
    rw [ResidualTaylorWilesLevelForms, hψ] at h
    exact h
  have hchi : chB (d.w i) (d.bQ (d.w i)) (fun j y => ψ (d.χA (d.w i) j y)) = 1 := by
    ext h
    simp only [chB, Pi.one_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [χA_w]
    split_ifs
    · rw [single_eq_cyclicFactorGenerator_pow, map_pow, hψi, one_pow]
    · exact map_one ψ
  have hfI : f ∈ Iso (c.D.tr (d.w i) (Ql c.l) c.ι) (Par (d.w i) (d.bQ (d.w i))) 1 := by
    have := HeckeOperatorCongruence.S_le_Iso_at c.D (by simp [(c.𝒜 k).rep.1]) (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h])
      hA (d.w_mem i) hfS
    rwa [hchi] at this
  rw [Submodule.ne_bot_iff]
  refine ⟨Tr f, ⟨?_, hecke_trace_mem_invariants hfin hfI⟩, ?_⟩
  · exact doubleCoset_hecke_mem_of_stable _ _ (fun h m hm => (c.𝒜 k).stab x (d.w i) (d.taylorWilesPlace_good₃ i) h m hm) _ _ _ _ hf.1
  · intro h0
    obtain ⟨ft, e, he, hft, hred0, hred⟩ := d.exists_smul_reduction_mem_localisedForms₂ k x hψ hf0 hf hT hV
    apply hred0
    refine ((taylorWilesResidualStep_holds₂ c d k i _ hred).2 ?_)
    have h1 : pf (residue (Ol c.l)) (hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i)))
        1 1 ft) = hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
          (pf (residue (Ol c.l)) ft) := by
      have := hk_pushforward' c.D c.ι (Ol c.l) (kl c.l) (d.w i) _ _ 1 1 (residue (Ol c.l)) hfin ft
      simp only [Pi.one_apply, map_one] at this
      exact this
    have h2 : pf (Ol c.l).subtype (hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i)))
        1 1 ft) = Tr (pf (Ol c.l).subtype ft) := by
      have := hk_pushforward' c.D c.ι (Ol c.l) (Ql c.l) (d.w i) _ _ 1 1 (Ol c.l).subtype hfin ft
      simp only [Pi.one_apply, map_one] at this
      exact this
    have h3 : hkR (c.D.tr (d.w i) (Ol c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 ft = 0 := by
      apply changeCoeff_injective (Ol c.l).subtype Subtype.val_injective
      rw [h2, hft, map_smul, h0, smul_zero]
      ext; simp [pf]
    rw [← h1, h3]
    ext; simp [pf]
theorem _root_.AutomorphyLifting.X.TaylorWilesPointsOccurrence.reg_false (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (i : Fin d.q) (hne : ψ (d.cyclicFactorGenerator i) ≠ 1)
    (j j' s s' : Fin c.a) (hb : d.bQ (d.w i) j ≠ d.bQ (d.w i) j') (hs : s.val = d.bQ (d.w i) j)
    (hs' : s'.val = d.bQ (d.w i) j') :
    ∃ y : Fv (d.w i), Valued.v y = 1 ∧ ψ (d.χA (d.w i) s y) ≠ ψ (d.χA (d.w i) s' y) := by
  obtain ⟨y₁, hy₁, hℓ⟩ := d.ℓ_surj i 1
  obtain ⟨ψ₁, hψdef⟩ : ∃ ψ₁ : Fv (d.w i) → Ql c.l,
      ψ₁ = fun y => ψ (AddMonoidAlgebra.single (Pi.single i (d.ℓ (d.w i) y)) 1) := ⟨_, rfl⟩
  have hψ₁ : ψ₁ y₁ ≠ 1 := by rw [hψdef]; beta_reduce; rw [hℓ]; exact hne
  have hχ : ∀ j y, ψ (d.χA (d.w i) ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt₂ i j⟩ y) =
      if j.val + d.n i < c.a then 1 else ψ₁ y := fun j y => by rw [hψdef]; exact d.character_blockIndex_eq_ite₂ ψ i j y
  obtain rfl : s = ⟨d.bQ (d.w i) j, d.blockIndex_taylorWilesPlace_lt₂ i j⟩ := Fin.ext hs
  obtain rfl : s' = ⟨d.bQ (d.w i) j', d.blockIndex_taylorWilesPlace_lt₂ i j'⟩ := Fin.ext hs'
  refine ⟨y₁, hy₁, ?_⟩
  rw [hχ, hχ]
  by_cases h1 : j.val + d.n i < c.a <;> by_cases h2 : j'.val + d.n i < c.a
  · exact absurd (d.blockIndex_eq_of_add_lt_iff₂ i (iff_of_true h1 h2)) hb
  · rw [if_pos h1, if_neg h2]; exact hψ₁.symm
  · rw [if_neg h1, if_pos h2]; exact hψ₁
  · exact absurd (d.blockIndex_eq_of_add_lt_iff₂ i (iff_of_false h1 h2)) hb
def _root_.AutomorphyLifting.X.TaylorWilesPointsOccurrence.TaylorWilesLevelSystemExt (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop :=
  ∃ (M : c.κ → PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (τ : Fin d.q → G),
    (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L) ∧
    (∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P ((M k).r x) ∧
      (∀ P ∈ c.T, c.S k P ((M k).r x) ∧ AutomorphyLifting.X.Ext (c.𝒜 k) ((M k).r x)) ∧ ∀ i, ∃ cst,
      PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) ((M k).r x) (τ i) cst ∧
      ∀ w ∈ (M k).W x, (PolarisedDeformation.diamondGenerator c.E d.q d.N c.dd i).baseChange (Ql c.l) w = cst • w) ∧
    (∀ k, ∀ g ∈ Gal c.L, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N ((M k).t g m j)) =
      (c.M0 k).t g fun j => PolarisedDeformation.aug c.E d.q d.N (m j)) ∧
    ∀ k k', ∀ g ∈ Gal c.L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂
noncomputable section
namespace Lat
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂.Lat
variable {c : Ctx} {d : ResidualTaylorWilesLevelData c} (B : Lat d) {k : c.κ} {t : DiamondGroup c.l d.q d.N} {x : (c.𝒜 k).X}
theorem _root_.AutomorphyLifting.X.TaylorWilesPointsOccurrence.ext_conj_of_ne_bot (hne : B.ResidualCharacterEigenPiece k t x ≠ ⊥) (X : GL (Fin c.a) (Ol c.l)) :
    AutomorphyLifting.X.Ext (c.𝒜 k) (cj X ((c.𝒜 k).r x)) := by
  obtain ⟨z, hz, h0, hV⟩ := B.common hne
  have hf0 : B.residualCharacterCombination k t z ≠ 0 := fun e => h0 (B.characterCombination_injective₂ k t (by rw [e, map_zero]))
  refine ⟨x, d.TaylorWilesPlaceSet, d.bQ, fun v j y => groupRingCharacterToField c.E t (d.χA v j y), d.q2_adm (groupRingCharacterToField c.E t),
    (Submodule.ne_bot_iff _).2 ⟨_, characterCombination_mem_of_mem_localisedPiece₂ hz, hf0⟩, iso_generic_conj₂ X _, fun w hw => ?_⟩
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceSet_iff.1 hw
  by_cases h : groupRingCharacterToField c.E t (d.cyclicFactorGenerator i) = 1
  · refine Or.inl (AutomorphyLifting.X.TaylorWilesPointsOccurrence.fix_true d (groupRingCharacterToField_comp_algebraMap c.E t) hf0 ?_ (fun j => close_T hz h0 j) ?_ i h)
    · refine ⟨(characterCombination_mem_of_mem_localisedPiece₂ hz).1, ?_⟩
      show _ ∈ d.ResidualBaseChangedLevelForms k (Ql c.l) (groupRingCharacterToField c.E t)
      rw [← B.range_characterCombination_eq₂]; exact ⟨z, rfl⟩
    · intro i
      obtain ⟨μ, hμ⟩ := hV i
      refine ⟨μ, B.eig_close k t z (B.mem_localisedPiece_iff₂.1 hz).1 h0 (.inr i) μ hμ, 1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
      have h1 := B.characterCombination_taylorWilesOperatorMatrix_mulVec k t (.inr i) z
      rw [hμ, map_smul] at h1
      exact h1.symm
  · exact Or.inr fun j j' s s' hb hs hs' => AutomorphyLifting.X.TaylorWilesPointsOccurrence.reg_false d _ i h j j' s s' hb hs hs'
end Lat
theorem _root_.AutomorphyLifting.X.TaylorWilesPointsOccurrence.taylorWilesLevelSystemExt_of {c : Ctx} {d : ResidualTaylorWilesLevelData c} (hTW : ResidualTaylorWilesLevelData.TaylorWilesForPiece c d) (hT : ResidualTaylorWilesLevelData.TauEx c d) (hL : ResidualTaylorWilesLevelData.HasTaylorWilesFormsLattice c d) :
    AutomorphyLifting.X.TaylorWilesPointsOccurrence.TaylorWilesLevelSystemExt c d := by
  obtain ⟨B⟩ := lat_of hL
  obtain ⟨τ, hτ⟩ := hT
  choose W t htop hne hact hDn hcont hdia using fun k => B.hm k
  let M : ∀ k, PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := fun k =>
    { X := B.TaylorWilesModulePoints k, fin := inferInstance, r := fun p => B.rrQ p, W := W k, top := htop k, ne := hne k,
      t := t k, act := hact k }
  refine ⟨M, τ, fun i => (hτ i).1, fun k x => ?_, fun k g hg m => ?_, fun k k' g hg m j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Lat.piece hTW hτ x.2.2 (B.XlQ x) (B.conj_taylorWilesModulePoint_mem_lifts x)
    exact ⟨h1, fun P hP => ⟨h2 P hP, AutomorphyLifting.X.TaylorWilesPointsOccurrence.ext_conj_of_ne_bot B x.2.2 (B.XlQ x)⟩,
      fun i => ⟨_, h3 i, fun w hw => hdia k x _ w hw⟩⟩
  · exact aug_ext k (t k) (fun g hg m => by rw [hDn k g hg]; exact B.aug_Dn k hg m) (hcont k) hg m
  · exact cong_ext (t k) (t k') (fun g hg m i => by
      rw [hDn k g hg, hDn k' g hg]; exact B.cong_Dn k k' hg m i) (hcont k) (hcont k') hg m j
end
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
theorem _root_.AutomorphyLifting.X.TaylorWilesPointsOccurrence.taylorWilesSystemWithOrigin_of (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hH2 : T.H2) (hTW : T.TaylorWilesLevelResidual) (hRc : T.LocalReciprocityProperties)
    (hHM : PolarisedDeformation.D.HeckeOperatorsExtend) (hQ : ∀ (c : ResidualHeckeModules.Ctx) (d : ResidualHeckeModules.ResidualTaylorWilesLevelData c), AutomorphyLifting.X.TaylorWilesPointsOccurrence.TaylorWilesLevelSystemExt c d) : AutomorphyLifting.X.TaylorWilesSystemWithOrigin := by
  intro l a _ E F L _ T ρb Γ _ U Δ' D ι _ _ κ _ τ 𝒜 S hres heig hcard hcong hS hex
  let c : ResidualHeckeModules.Ctx := ⟨l, a, E, F, L, T, ρb, Γ, U, Δ', D, ι, κ, τ, 𝒜, S, hres, heig, hcard, hcong, hS, hex, hFm, hLoc,
    ParahoricHeckeTheory.finIdx, hH1, hH2, hTW, hRc, hHM, TaylorWilesLevels.splitDense, TaylorWilesLevels.lift, TaylorWilesLevels.jointTri, TaylorWilesLevels.hkS, TaylorWilesLevels.hkC, TaylorWilesLevels.groupRingCompleteLocal_restated,
    TaylorWilesLevels.commonEig, TaylorWilesLevels.nilRed, TaylorWilesLevels.hyp, TaylorWilesLevels.tameLog, TaylorWilesLevels.tW0unr, TaylorWilesLevels.tW0ram, TaylorWilesLevels.irrGen, TaylorWilesLevels.galConj⟩
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  refine ⟨c.dd, c.M0, ⟨ResidualHeckeModules.baseModuleRankPos₂ c, ResidualHeckeModules.m0Base c, ⟨a, fun N hN q Q hOk => ?_⟩⟩, fun k => ResidualHeckeModules.baseLevelOccurrence₄ c k⟩
  exact hQ c ⟨q, N, Q, hOk, ResidualHeckeModules.galQ, (Nat.lt_pow_self hl).le.trans (Nat.pow_le_pow_right (by omega) hN)⟩
end
end LR
end
end AutomorphyLifting.E
