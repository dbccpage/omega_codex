import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Equivariance

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F} {b : Fin R → V}
  {q : Fin m → F} {ab : F → Fin h → ℤ_[p]} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {act : OpenInertiaAction p h}

theorem foxDerivation_equivariant (hA : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isJointlyContinuousAction p H0 F ρ) (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) (hP : Pair p ρ V act ab) (hKW : actionPreservesSubgroup p ρ act.G W)
    (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) {y : F} (hy : y ∈ W) :
    foxDerivation hb ab W q (ρ σ y) = auxiliaryActionDatum p act (foxCocycleMatrix hb ab W q ρ act.G) σ (foxDerivation hb ab W q y) := by
  by_cases hyV : y ∈ V
  · exact eqv_V hA hb hB hab hP σ hσ hyV
  · obtain ⟨k, hk, -⟩ := hB.2.2.2 y hy hyV
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ V, y = u * q k := ⟨_, hk, by rw [inv_mul_cancel_right]⟩
    have hρu : ρ σ u ∈ V := (hP.2.1 σ hσ u).2 hu
    have hqW : ρ σ (q k) ∈ W := (hKW σ hσ _).2 (hB.2.2.1 k).1
    have hc : (fun i => foxCocycleMatrix hb ab W q ρ act.G σ i (Fin.natAdd R k)) =
        foxDerivation hb ab W q (ρ σ (q k)) := by
      funext i
      rw [foxCocycleMatrix_apply hb σ hσ, foxGenerators, Fin.append_right]
    rw [map_mul, D_crossed hb hB hab hρu hqW, foxDerivation_mul_coset_rep hb hB hu k, omv_add, omv_smul_semilinear,
      omv_single_eq_column, hc, ← binomialMonomial_action_eq_openActionSubst hP σ hσ hu, eqv_V hA hb hB hab hP σ hσ hu, D_V hb hu]

theorem foxCocycleMatrix_one (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) : foxCocycleMatrix hb ab W q ρ act.G 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  have e := foxCocycleMatrix_apply (ab := ab) (W := W) (q := q) (ρ := ρ) hb (1 : H0) act.G.one_mem i j
  change foxCocycleMatrix hb ab W q ρ act.G 1 i j = _ at e
  rw [e, map_one, MulAut.one_apply, foxDerivation_foxGenerators hb hB hab, Matrix.one_apply, Pi.single_apply]

theorem foxCocycleMatrix_mul (hA : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isJointlyContinuousAction p H0 F ρ) (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) (hP : Pair p ρ V act ab) (hKW : actionPreservesSubgroup p ρ act.G W)
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (hτ : τ ∈ act.G) :
    foxCocycleMatrix hb ab W q ρ act.G (σ * τ) =
      foxCocycleMatrix hb ab W q ρ act.G σ * (foxCocycleMatrix hb ab W q ρ act.G τ).map (openActionSubst p act σ) := by
  refine Matrix.ext fun i j => ?_
  have e := foxCocycleMatrix_apply (ab := ab) (W := W) (q := q) (ρ := ρ) hb
    ((⟨σ, hP.1 hσ⟩ : H0) * ⟨τ, hP.1 hτ⟩) (act.G.mul_mem hσ hτ) i j
  change foxCocycleMatrix hb ab W q ρ act.G (σ * τ) i j = _ at e
  have hyW : ρ ⟨τ, hP.1 hτ⟩ (foxGenerators b q j) ∈ W := (hKW ⟨τ, hP.1 hτ⟩ hτ _).2 (foxGenerators_mem hB j)
  rw [e, map_mul, MulAut.mul_apply, foxDerivation_equivariant hA hb hB hab hP hKW ⟨σ, hP.1 hσ⟩ hσ hyW,
    Matrix.mul_apply]
  simp only [auxiliaryActionDatum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, foxCocycleMatrix_apply hb ⟨τ, hP.1 hτ⟩ hτ]

theorem foxCocycleMatrix_sub_one_mem_pow [IsTopologicalGroup F] (hA : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isJointlyContinuousAction p H0 F ρ) (hb : IsFreeProPBasis p V R b)
    (hB : Bas p V W b q) (hab : ∀ i, IsHom p V fun y => ab y i) (hV : IsOpen (V : Set F))
    (hP : Pair p ρ V act ab) (hKW : actionPreservesSubgroup p ρ act.G W) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ act.G → ∀ i j, foxCocycleMatrix hb ab W q ρ act.G σ i j -
      (1 : Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k := by
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_mono hP.1 act.G_open
  have key : ∀ i j, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ act.G → foxCocycleMatrix hb ab W q ρ act.G σ i j -
      (1 : Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k := by
    intro i j
    obtain ⟨O, hO, hyO, hc⟩ := exists_open_eq_of_isLocallyConstant (isLocallyConstant_foxDerivation (ab := ab) hb hB hab hV k i)
      ⟨foxGenerators b q j, foxGenerators_mem hB j⟩
    have hcont : Continuous fun σ : H0 => ρ σ (foxGenerators b q j) :=
      hA.comp (continuous_id.prodMk continuous_const)
    have hS : IsOpen ((fun σ : H0 => ρ σ (foxGenerators b q j)) ⁻¹' O) := hO.preimage hcont
    have hT := hH0.isOpenMap_subtype_val _ hS
    have h1 : (1 : padicInertiaSubgroup p) ∈ Subtype.val '' ((fun σ : H0 => ρ σ (foxGenerators b q j)) ⁻¹' O) :=
      ⟨1, by
        show ρ 1 (foxGenerators b q j) ∈ O
        rw [map_one, MulAut.one_apply]
        exact hyO, rfl⟩
    filter_upwards [hT.mem_nhds h1] with σ hσT hσG
    obtain ⟨σ', hσ'S, rfl⟩ := hσT
    have h1j : (1 : Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)) i j =
        foxDerivation hb ab W q (foxGenerators b q j) i := by
      rw [foxDerivation_foxGenerators hb hB hab, Matrix.one_apply, Pi.single_apply]
    rw [foxCocycleMatrix_apply hb σ' hσG, h1j, ← Ideal.Quotient.eq]
    exact hc ⟨ρ σ' (foxGenerators b q j), (hKW σ' hσG _).2 (foxGenerators_mem hB j)⟩ hσ'S
  exact (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => key i j).mono
    fun σ h hG i j => h i j hG

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
