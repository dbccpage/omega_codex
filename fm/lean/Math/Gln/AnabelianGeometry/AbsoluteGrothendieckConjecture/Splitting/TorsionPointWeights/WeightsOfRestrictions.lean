import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.RowsKillingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.L0 (chi)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {ζ : Fin h → ℂ_[p]}
variable {N : Subgroup F} {χ : W →* ℂ_[p]ˣ} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {act : OpenInertiaAction p h}

theorem cyclotomicChar_zpow_eq_cyclotomicCharPow (σ : padicInertiaSubgroup p) (k : ℤ) : chi p (σ : padicAbsGaloisGroup p) ^ k = cyclotomicCharPow p σ k := by
  rw [chiPow_eq]
  rfl

theorem dotProduct_eq_mul_of_sub_smul_eq_smul {m : ℕ} (a b d z : Fin m → ℂ_[p]) (c e : ℂ_[p]) (h1 : a - c • b = e • d) (h2 : d ⬝ᵥ z = 0) :
    a ⬝ᵥ z = c * (b ⬝ᵥ z) := by
  have h3 := congrArg (· ⬝ᵥ z) h1
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, h2, mul_zero] at h3
  exact sub_eq_zero.1 h3

theorem exists_open_subgroup_fixing_ev (hA : isJointlyContinuousAction p H0 F ρ) (hP : Pair p ρ W act ab) (hT : Tor p ζ) :
    ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ act.G ∧
      ∀ σ ∈ Hz, ∀ f, ev p ζ (openActionSubst p act σ f) = ev p ζ f ∧ σ • ev p ζ f = ev p ζ f := by
  obtain ⟨n, hζ⟩ := id hT
  obtain ⟨Hz, h1, h2, h3⟩ := (OpenGroupFoxCalculus.coordinatesExist_holds₃ p H0 F ρ hA W h act ab hP).2.2 n
  have hE := (DeterminantFactorization.w64_EV p h).2.2 n ζ hζ
  refine ⟨Hz, h1, h2, fun σ hσ f => ⟨?_, ?_⟩⟩
  · show ev p ζ (DeterminantFactorization.push p (Matrix.of (openActionMatrixEntry p act σ)) f) = _
    rw [hE.2.2.1]
    congr 1
    funext i
    have h4 : ev p ζ (DeterminantFactorization.grp p (Pi.single i 1)) = ζ i := by
      rw [(DeterminantFactorization.w64_GR p h).2.2.2.1, ← torsionEvalHom_apply hT, map_add, map_one, torsionEvalHom_apply, ap_ev_X hT]
      ring
    rw [← h4, hE.2.1, hE.2.1]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 2
    obtain ⟨c, hc⟩ := (h3 σ hσ).2 i j
    rw [← sub_eq_zero, ← map_sub, Pi.single_apply, of_apply]
    simp only [eq_comm (a := j)]
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  · rw [hE.2.2.2.2.1]
    congr 1
    funext i
    exact D.smul_root_eq_of_dvd_cyclotomicChar_sub_one p (hζ i) σ (h3 σ hσ).1

theorem generatorValueRow_weight_iff_restrict_weight (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (hA : isJointlyContinuousAction p H0 F ρ) (hG : openSubgroupHomologyHodgeTate p H0 F ρ)
    (hP : Pair p ρ W act ab)
    {U : padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)}
    (hU : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ (y y' : W) k, (y' : F) = ρ σ y → IsChainOf₂ p s ψ y k →
      IsChainOf₂ p s ψ y' (auxiliaryActionDatum p act U σ k))
    {M : Subgroup F} (hMW : M ≤ W) (hMo : IsOpen (M : Set F))
    (hMn : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M) (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) {φ : W → ℂ_[p]}
    (hφ : ProPSurfaceGroupDuality.IsCoc χ φ) (k : ℤ) :
    (al p s ab ψ N).EigR act U ζ k (generatorValueRow s φ) ↔ (fun u : M => φ ⟨u, hMW u.2⟩) ∈ HomsOfWeight₂ p ρ M k := by
  obtain ⟨Hz, hzo, hzG, hz⟩ := exists_open_subgroup_fixing_ev hA hP D.tor
  have key : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ Hz → ∀ (y y' : W) c, (y' : F) = ρ σ y → IsChainOf₂ p s ψ y c →
      φ y' = (generatorValueRow s φ ᵥ* (U σ).map (ev p ζ)) ⬝ᵥ (fun r => ev p ζ (c r)) ∧
      (σ : padicInertiaSubgroup p) • φ y = (fun r => ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • generatorValueRow s φ r) ⬝ᵥ fun r => ev p ζ (c r) := by
    intro σ hσ y y' c hy hc
    constructor
    · rw [value_eq_generatorValueRow_dotProduct D hφ (hU σ (hzG hσ) y y' c hy hc), ← dotProduct_mulVec]
      congr 1
      funext r
      simp only [auxiliaryActionDatum, mulVec, dotProduct, map_apply, ← torsionEvalHom_apply D.tor, map_sum, map_mul]
      simp only [torsionEvalHom_apply, (hz σ hσ _).1]
    · rw [value_eq_generatorValueRow_dotProduct D hφ hc, dotProduct, CleanQuotientHodgeTate.cl_smul_sum]
      simp only [CleanQuotientHodgeTate.cl_smul_mul, (hz σ hσ _).2]
      rfl
  constructor
  · rintro ⟨-, H, hHo, hHG, hH⟩
    refine ⟨H ⊓ Hz, hHo.inter hzo, fun σ hσ => hP.1 (hHG hσ.1),
      ⟨hφ.1.comp (Continuous.subtype_mk continuous_subtype_val _), fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
    · have := hφ.2 ⟨u, hMW u.2⟩ ⟨v, hMW v.2⟩
      rw [hχM u, Units.val_one, one_mul] at this
      exact this
    · obtain ⟨c, hc⟩ := D.ch ⟨u, hMW u.2⟩
      obtain ⟨h1, h2⟩ := key σ hσ.2 ⟨u, hMW u.2⟩ ⟨_, hMW hu⟩ c rfl hc
      have h3 := hH σ hσ.1 (fun r => ev p ζ (c r)) (by
        have := value_eq_generatorValueRow_dotProduct D (isCocycle_character_sub_one D.chr D.tor.choose_spec χ D.chi) hc
        rw [hχM u, Units.val_one, sub_self, ← dz_eq_row_character_sub_one D] at this
        exact this.symm)
      rw [cyclotomicChar_zpow_eq_cyclotomicCharPow] at h3
      exact h1.trans (h3.trans (congrArg _ h2.symm))
  · rintro ⟨H, hHo, -, hH⟩
    obtain ⟨HK, hKo, -, hK, -⟩ := hG M hMo
    refine ⟨(dotProduct_relation_eq_zero_iff_generatorValueRow D _).2 ⟨φ, hφ, rfl⟩, H ⊓ HK ⊓ Hz, (hHo.inter hKo).inter hzo, fun σ hσ => hzG hσ.2,
      fun σ hσ z hdz => ?_⟩
    let τ : H0 := ⟨σ, hP.1 (hzG hσ.2)⟩
    obtain ⟨e, he⟩ := eq_smul_boundary_of_kills_subgroup_chains D hMW hMo hMn hχM (generatorValueRow s φ ᵥ* (U σ).map (ev p ζ) -
      chi p (σ : padicAbsGaloisGroup p) ^ k • fun r => (σ : padicAbsGaloisGroup p) • generatorValueRow s φ r) fun u c hc => by
        have hu := (hK τ hσ.1.2 u).2 u.2
        obtain ⟨h1, h2⟩ := key τ hσ.2 ⟨u, hMW u.2⟩ ⟨_, hMW hu⟩ c rfl hc
        rw [sub_dotProduct, smul_dotProduct, ← h1, ← h2, cyclotomicChar_zpow_eq_cyclotomicCharPow, smul_eq_mul, sub_eq_zero]
        exact hH.2 τ hσ.1.1 u hu
    exact dotProduct_eq_mul_of_sub_smul_eq_smul _ _ _ z _ e he hdz

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
