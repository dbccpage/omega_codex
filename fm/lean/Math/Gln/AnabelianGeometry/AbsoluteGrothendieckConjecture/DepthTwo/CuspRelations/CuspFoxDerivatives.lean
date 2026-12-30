import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.DenseSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CrossedHomCommutators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheorem

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def symplecticIndexSwap (g : ℕ) : Equiv.Perm (Fin (g * 2)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin g)).prodCongr (Equiv.swap 0 1))).trans
    finProdFinEquiv

theorem symplecticIndexSwap_apply {g : ℕ} (j : Fin (g * 2)) : symplecticIndexSwap g j =
    finProdFinEquiv ((finProdFinEquiv.symm j).1, Equiv.swap (0 : Fin 2) 1 (finProdFinEquiv.symm j).2) :=
  rfl

def surfaceRelatorFoxVector (g : ℕ) (j : Fin (g * 2)) : padicIntMvPowerSeries p (g * 2) :=
  if (finProdFinEquiv.symm j).2 = 0 then -X (symplecticIndexSwap g j) else X (symplecticIndexSwap g j)

def symplecticSign (g : ℕ) (j : Fin (g * 2)) : ℂ_[p] :=
  if (finProdFinEquiv.symm j).2 = 0 then -1 else 1

section

variable {G : Type} [Group G] [TopologicalSpace G] {g : ℕ} {gen : Fin g × Fin 2 → G}

def surfaceRelatorTop (gen : Fin g × Fin 2 → G) : (⊤ : Subgroup G) := ⟨w21_x gen, Subgroup.mem_top _⟩

def basisCommutatorTop (gen : Fin g × Fin 2 → G) (i : Fin g) : (⊤ : Subgroup G) :=
  surfaceBasisTop gen (finProdFinEquiv (i, 0)) * surfaceBasisTop gen (finProdFinEquiv (i, 1)) *
    (surfaceBasisTop gen (finProdFinEquiv (i, 0)))⁻¹ * (surfaceBasisTop gen (finProdFinEquiv (i, 1)))⁻¹

theorem surfaceRelatorTop_eq : surfaceRelatorTop gen = ((List.finRange g).map (basisCommutatorTop gen)).prod := by
  apply Subtype.ext
  have hL : ∀ L : List (⊤ : Subgroup G), ((L.prod : (⊤ : Subgroup G)) : G) = (L.map Subtype.val).prod :=
    fun L => map_list_prod (⊤ : Subgroup G).subtype L
  rw [hL, List.map_map]
  simp [surfaceRelatorTop, w21_x, basisCommutatorTop, surfaceBasisTop, Function.comp_def]

variable (hg : IsFreeProPBasis p (⊤ : Subgroup G) (g * 2) (surfaceBasisTop gen))
include hg

theorem theta_basisCommutatorTop (i : Fin g) : binomialAbelianization hg (basisCommutatorTop gen i) = 1 := theta_commutator hg _ _

theorem theta_surfaceRelatorTop : binomialAbelianization hg (surfaceRelatorTop gen) = 1 := by
  rw [surfaceRelatorTop_eq]
  refine θ_list hg _ fun c hc => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  exact theta_basisCommutatorTop hg i

theorem foxDerivative_surfaceRelatorTop (j : Fin (g * 2)) : padicFoxDerivative hg (surfaceRelatorTop gen) j = surfaceRelatorFoxVector (p := p) g j := by
  rw [surfaceRelatorTop_eq, D_list hg _ (fun c hc => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact theta_basisCommutatorTop hg i), List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_apply, basisCommutatorTop, foxDerivative_commutator₃, binomialAbelianization_gen, padicFoxDerivative_gen]
  obtain ⟨⟨i0, t0⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [surfaceRelatorFoxVector, symplecticIndexSwap_apply, Equiv.symm_apply_apply, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  fin_cases t0 <;> simp [Finset.sum_ite_eq]

end

theorem foxDerivativeEigenvector_holds : foxDerivativeEigenvector p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e hp2 hHyp H a U hFox
  obtain ⟨-, -, hpro, hg, hAct, he, he1, hρx, -, -⟩ := hHyp
  obtain ⟨-, hHH0, -, hF4, hF5⟩ := hFox
  have hK : actionPreservesSubgroup p ρ H (⊤ : Subgroup V) := fun _ _ _ =>
    ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have hA1 := free_basis_exists_homs p V (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen) hV hg
  have haa : ∀ σ (hσ : σ ∈ H) i j, a σ i j = abelianizationMatrix hg hK σ i j := by
    intro σ hσ i j
    obtain ⟨f, ⟨hfa, hfg⟩, -⟩ := hA1.2.1 (Pi.single j 1)
    have h4 := hF4 ⟨σ, hHH0 hσ⟩ hσ f hfa i
    have hex := hom_eq_sum_mul_padicAbelianization hg f hfa.2 (fun k => (isLocallyConstant_toZModPow₃ k).comp_continuous hfa.1)
      (restrictedAutomorphism hK ⟨σ, hHH0 hσ⟩ hσ (surfaceBasisTop gen i))
    rw [abelianizationMatrix_apply' hg hK σ (hHH0 hσ) hσ]
    have e1 : f (restrictedAutomorphism hK ⟨σ, hHH0 hσ⟩ hσ (surfaceBasisTop gen i)) =
        f ⟨ρ ⟨σ, hHH0 hσ⟩ (surfaceBasisTop gen i : V), Subgroup.mem_top _⟩ := rfl
    rw [e1, h4] at hex
    simpa [hfg, Pi.single_apply] using hex
  have hsub : ∀ σ (hσ : σ ∈ H) f, galoisSubst p a σ f = galoisSubst p (abelianizationMatrix hg hK) σ f := by
    intro σ hσ f
    have hP : galoisSubstSeries p a σ = galoisSubstSeries p (abelianizationMatrix hg hK) σ := by
      funext i
      simp only [galoisSubstSeries, haa σ hσ]
    simp only [galoisSubst, hP]
  have hUU : ∀ σ (hσ : σ ∈ H) i j, U σ i j = foxMatrix hg hK σ i j := by
    intro σ hσ i j
    refine sub_eq_zero.1 (torsionIdentityTheorem_holds (p := p) (g * 2) _ fun n z hz => ?_)
    have hzn : ∀ k, ‖z k‖ < 1 := norm_lt_one_of_isTorsionPointOfLevel hz
    rw [← torsionPointEvalRingHom_apply hz, ← evalPadicIntSeries_eq_torsionEvalRingHom hz, ← seriesEvalRingHom_apply p z hzn, map_sub,
      seriesEvalRingHom_apply, seriesEvalRingHom_apply, sub_eq_zero]
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have hP : IsPGroup p (rootsOfUnity (p ^ n) ℂ_[p]) := fun x =>
      ⟨n, Subtype.ext ((mem_rootsOfUnity _ _).1 x.2)⟩
    set u : Fin (g * 2) → rootsOfUnity (p ^ n) ℂ_[p] := fun k =>
      ⟨Units.ofPowEqOne (1 + z k) (p ^ n) (hz k) (NeZero.ne _),
        (mem_rootsOfUnity _ _).2 (Units.pow_ofPowEqOne _ _)⟩ with hu
    obtain ⟨f, ⟨hflc, hfg⟩, -⟩ := hg _ hP u
    set ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ := (rootsOfUnity (p ^ n) ℂ_[p]).subtype.comp f with hψ
    have hψc : IsPPowerOrderChar p (⊤ : Subgroup V) ψ :=
      ⟨by rw [hψ, MonoidHom.coe_comp]; exact hflc.comp _, n, fun v => (mem_rootsOfUnity _ _).1 (f v).2⟩
    have hψz : (fun k => (ψ (surfaceBasisTop gen k) : ℂ_[p]) - 1) = z := by
      funext k
      simp [hψ, hfg, hu]
    obtain ⟨φ, ⟨hφZ, hφg⟩, -⟩ := hA1.2.2 ψ hψc (Pi.single i 1)
    have h5 := hF5 ⟨σ, hHH0 hσ⟩ hσ ψ hψc φ hφZ j
    have hev := crossedHom_eq_sum_evalPadicIntSeries p hpro hV hg (padicFoxDerivative hg) (binomialAbelianization hg) (padicFoxDerivative_crossed hg)
      (padicFoxDerivative_gen hg) (binomialAbelianization_gen hg) (fun k l => padicFoxDerivative_lc hg k l) (binomialAbelianization_lc hg) ψ hψc φ hφZ
      (restrictedAutomorphism hK ⟨σ, hHH0 hσ⟩ hσ (surfaceBasisTop gen j))
    have e1 : φ (restrictedAutomorphism hK ⟨σ, hHH0 hσ⟩ hσ (surfaceBasisTop gen j)) =
        φ ⟨ρ ⟨σ, hHH0 hσ⟩ (surfaceBasisTop gen j : V), Subgroup.mem_top _⟩ := rfl
    rw [e1, h5, hψz] at hev
    simp only [hφg, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at hev
    rw [foxMatrix_apply' hg hK σ (hHH0 hσ) hσ]
    exact hev
  set e' : Multiplicative ℤ_[p] →* (⊤ : Subgroup V) :=
    e.codRestrict (⊤ : Subgroup V) fun _ => Subgroup.mem_top _ with he'
  have hec : Continuous e' := he.subtype_mk _
  have he'1 : e' (Multiplicative.ofAdd 1) = surfaceRelatorTop gen := Subtype.ext he1
  have hθ' : binomialAbelianization hg (e' (Multiplicative.ofAdd 1)) = 1 := by
    rw [he'1]
    exact theta_surfaceRelatorTop hg
  refine ⟨surfaceRelatorFoxVector g, symplecticSign g, fun _ _ _ => 0, symplecticIndexSwap g, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold symplecticSign
    split_ifs <;> norm_num
  · intro k z hz i
    have hzn : ∀ m, ‖z m‖ < 1 := norm_lt_one_of_isTorsionPointOfLevel hz
    simp only [ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one]
    unfold surfaceRelatorFoxVector symplecticSign
    split_ifs
    · rw [← seriesEvalRingHom_apply p z hzn, map_neg, seriesEvalRingHom_apply, evalPadicIntSeries_X]
      ring
    · rw [evalPadicIntSeries_X]
      ring
  · intro i m
    show (rankOneBaseCp p).ι (coeff (Finsupp.single m 1) (surfaceRelatorFoxVector g i)) = _
    unfold surfaceRelatorFoxVector symplecticSign
    split_ifs <;> simp_all [coeff_X, Finsupp.single_left_inj]
  · intro σ hσ
    funext i
    have hrv : restrictedAutomorphism hK ⟨σ, hHH0 hσ⟩ hσ (surfaceRelatorTop gen) =
        e' (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ)) := Subtype.ext (hρx ⟨σ, hHH0 hσ⟩)
    have hD := foxDerivative_restrictedAutomorphism hg hK hAct ⟨σ, hHH0 hσ⟩ hσ (surfaceRelatorTop gen) i
    rw [hrv, foxDerivative_padic_pow_eq_smul hg e' hec hθ' (inertiaCyclotomicCharVal p σ) i, he'1] at hD
    dsimp only at hD
    simp only [Matrix.mulVec, dotProduct]
    rw [← foxDerivative_surfaceRelatorTop hg i, hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hUU σ hσ i l, hsub σ hσ, foxDerivative_surfaceRelatorTop hg l]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
