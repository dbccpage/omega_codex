import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.CrossedMapsToCycles

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Du
  AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V N : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
  {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {g n : ℕ} {s : Gen g n → V}

theorem omv_dotProduct {ι : Type} [Fintype ι] (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (A : ι → Fin R → padicIntMvPowerSeries p h) (k : ι → padicIntMvPowerSeries p h) (r : Fin R) :
    auxiliaryActionDatum p act U σ (fun r => (fun j => A j r) ⬝ᵥ k) r =
      (fun j => auxiliaryActionDatum p act U σ (A j) r) ⬝ᵥ fun j => openActionSubst p act σ (k j) := by
  simp only [auxiliaryActionDatum, openActionSubst_eq_galoisSubstRingHom, mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem crossedMapCycle_smul (ψ : V →* (padicIntMvPowerSeries p h)ˣ) (t : Fin n → F) (a : ℤ_[p]) (f : F → padicIntMvPowerSeries p h) (r : Fin R) :
    crossedMapCycle ψ D s t (fun y => a • f y) r = a • crossedMapCycle ψ D s t f r := by
  have : crossedMapRelativeCochain s t (fun y => a • f y) = a • crossedMapRelativeCochain s t f := by
    funext j
    rcases j with i | i | c <;> simp [crossedMapRelativeCochain, relativeCochain]
  rw [crossedMapCycle, crossedMapCycle, this, mulVec_smul, dotProduct_smul]

variable [CompactSpace V] [T2Space F] [TotallyDisconnectedSpace F]

theorem crossedMapCycle_equivariant (hA : isJointlyContinuousAction p H0 F ρ) (hPV : ProP p V) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (hs : Pres p s) (hn : 1 ≤ n)
    (hψ : ∀ v : V, (v : F) ∈ N → groupLikeCharacter hP v = 1) (hsN : ∀ c, (s (gx c) : F) ∈ N)
    (hN : ∀ σ : H0, ∀ r ∈ N, ρ σ r ∈ N) (t : Fin n → F) (ey : Fin n → Multiplicative ℤ_[p] →* V)
    (hey : ∀ c, Continuous (ey c)) (hey1 : ∀ c, ey c (Multiplicative.ofAdd 1) = s (gx c)) (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ act.G) (hT : ∀ c, ∃ v : V, (v : F) * t c = ρ σ (t c) ∧ ρ σ (s (gx c) : F) =
      ((v * ey c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * v⁻¹ : V) : F))
    {f : F → padicIntMvPowerSeries p h} (hf : isCrossedMap V N (groupLikeCharacter hP)⁻¹ f) :
    crossedMapCycle (groupLikeCharacter hP) D s t (fun y => inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) • openActionSubst p act σ (f (ρ σ⁻¹ y))) =
      auxiliaryActionDatum p act U σ (crossedMapCycle (groupLikeCharacter hP) D s t f) := by
  have hk := hP.2.1 σ hσ
  let e : V →* V :=
    { toFun := fun v => ⟨ρ σ v, (hk v).2 v.2⟩
      map_one' := by ext; simp
      map_mul' := fun v w => by ext; simp }
  choose T hT1 hT2 using hT
  have hO : Over p s (e ∘ s) (inertiaCyclotomicCharVal p σ) (Equiv.refl (Fin n)) (fun _ => inertiaCyclotomicCharVal p σ) T := by
    refine ⟨?_, ⟨ey, hey, hey1, fun c => Subtype.ext (hT2 c)⟩, fun c => ?_, fun hn => ?_⟩
    · rw [map_relG, hs.1, map_one]
    · rw [Finset.sum_eq_single c]
      · intro b hb hb'
        exact absurd (Finset.mem_filter.1 hb).2 hb'
      · intro h
        exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩)).elim
    · omega
  let θ : padicIntMvPowerSeries p h →+* padicIntMvPowerSeries p h := galoisSubstRingHom (openActionMatrix act) σ
  have hθ : ∀ f, θ f = openActionSubst p act σ f := fun f => (congrFun (openActionSubst_eq_galoisSubstRingHom act σ) f).symm
  let f' : F → padicIntMvPowerSeries p h := fun y => openActionSubst p act σ (f (ρ σ⁻¹ y))
  have hf' : isCrossedMap V N (groupLikeCharacter hP)⁻¹ f' := by simpa only [one_smul] using isCrossedMap_galois_twist hA hP hN σ hσ 1 hf
  have hff : ∀ y, f' (ρ σ y) = θ (f y) := fun y => by simp [f', hθ]
  have hrel : surfaceRelator₄ (groupLikeCharacter hP ∘ s) = 1 := by rw [map_relG, hs.1, map_one]
  have hrel' : surfaceRelator₄ (groupLikeCharacter hP ∘ (e ∘ s)) = 1 := by rw [map_relG, hO.1, map_one]
  have hG := (leafBaseOverGaussField_holds.1 _ _ θ g n (groupLikeCharacter hP ∘ s) (groupLikeCharacter hP ∘ (e ∘ s)) hrel fun j => by
    rw [hθ]
    exact (groupLikeCharacter_galois hP σ hσ _ _ rfl).symm).2.1
  funext r
  have key := (cupProductMulDegree_holds p V g n g n s (e ∘ s) _ _ _ T hPV hs hO (padicIntMvPowerSeries p h) ((coefficientProperties_holds p).2 h).1 (groupLikeCharacter hP)
    (continuous_groupLikeCharacter hP) (fun v : V => D v r) (fun v : V => f' v) (fun c => -f' (t c)) (fun c => θ (-f (t c)))
    (foxDerivationMatrix_cocycle_variant hP hD r) (isCoc_of_crossed_map hf') (Jc_relativeCochain_eq_comp hψ hsN hf' _) (fun c => by
      have := hf'.2.1 (T c) (t c)
      rw [hT1, hff, MonoidHom.inv_apply] at this
      rw [map_neg, this, Equiv.refl_apply]
      ring)).2
  rw [(openSubgroupFormulation_holds₃ _ g n _ hrel).2.2.2.1, (openSubgroupFormulation_holds₃ _ g n _ hrel').2.2.2.1, hG] at key
  have hw : relativeCochain (e ∘ s) (fun v : V => f' v) (fun c => θ (-f (t c))) = θ ∘ crossedMapRelativeCochain s t f := by
    funext j
    rcases j with i | i | c
    · exact hff _
    · exact hff _
    · rfl
  rw [crossedMapCycle_smul]
  refine key.symm.trans ?_
  refine Eq.trans ?_ (omv_dotProduct act U σ (fun j => D (s j)) _ r).symm
  rw [hw]
  congr 1
  · funext j
    exact congrFun (hD.2.2.2.2 σ hσ (s j) (s j).2) r
  · funext j
    rw [← hθ, RingHom.map_mulVec]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
