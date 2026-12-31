import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.GeneratorDerivatives

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Du
  AbsoluteGrothendieck.ProPSurfaceGroupDuality Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V N : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
  {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
  {g n : ℕ} {s : Gen g n → V}

def crossedMapRelativeCochain (s : Gen g n → V) (t : Fin n → F) (f : F → padicIntMvPowerSeries p h) : Gen g n → padicIntMvPowerSeries p h :=
  relativeCochain s (fun v : V => f v) fun c => -f (t c)

def crossedMapCycle (ψ : V →* (padicIntMvPowerSeries p h)ˣ) (D : F → Fin R → padicIntMvPowerSeries p h) (s : Gen g n → V) (t : Fin n → F)
    (f : F → padicIntMvPowerSeries p h) (r : Fin R) : padicIntMvPowerSeries p h := (fun j => D (s j) r) ⬝ᵥ (CupProductMatrix (ψ ∘ s) *ᵥ crossedMapRelativeCochain s t f)

omit [IsTopologicalGroup F] in
theorem Jc_relativeCochain_eq_comp {ψ : V →* (padicIntMvPowerSeries p h)ˣ} (hψ : ∀ v : V, (v : F) ∈ N → ψ v = 1) (hsN : ∀ c, (s (gx c) : F) ∈ N)
    {f : F → padicIntMvPowerSeries p h} (hf : isCrossedMap V N ψ⁻¹ f) (m : Fin n → padicIntMvPowerSeries p h) :
    UnderlyingCochain (ψ ∘ s) (relativeCochain s (fun v : V => f v) m) = (fun v : V => f v) ∘ s := by
  funext j
  rcases j with i | i | c
  · simp [UnderlyingCochain, jd, relativeCochain]
  · simp [UnderlyingCochain, jd, relativeCochain]
  · have h1 := hψ _ (hsN c)
    have h2 := hf.2.2 _ (hsN c)
    simp [UnderlyingCochain, jd, h1, h2]

theorem crossed_map_to_cycle_of_isFoxDerivationMatrix (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (k : Gen g n → padicIntMvPowerSeries p h) :
    dZ p (fun r => ab (b r)) (fun r => (fun j => D (s j) r) ⬝ᵥ k) = bd (groupLikeCharacter hP ∘ s) ⬝ᵥ k := by
  simp only [dZ, dotProduct, bd, Function.comp_apply, cycleJet_fund hb hP hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [CompactSpace V] [T2Space F] [TotallyDisconnectedSpace F]

theorem G_cyc (hPV : ProP p V) (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (hs : Pres p s)
    (hψ : ∀ v : V, (v : F) ∈ N → groupLikeCharacter hP v = 1) (hsN : ∀ c, (s (gx c) : F) ∈ N) (t : Fin n → F)
    {f : F → padicIntMvPowerSeries p h} (hf : isCrossedMap V N (groupLikeCharacter hP)⁻¹ f) :
    dZ p (fun r => ab (b r)) (crossedMapCycle (groupLikeCharacter hP) D s t f) = 0 := by
  have hrel : surfaceRelator₄ (groupLikeCharacter hP ∘ s) = 1 := by rw [map_relG, hs.1, map_one]
  have h1 := (cuspGroupConditionsImply_holds p V g n s hPV hs (padicIntMvPowerSeries p h) ((coefficientProperties_holds p).2 h).1 (groupLikeCharacter hP)⁻¹ (continuous_inv_character_val hP)).1 _
    (isCoc_of_crossed_map hf)
  refine (crossed_map_to_cycle_of_isFoxDerivationMatrix hb hP hD _).trans ?_
  rw [(compactSupportCohomologyCone_holds _ g n _ hrel).2.2.2.1, crossedMapRelativeCochain, Jc_relativeCochain_eq_comp hψ hsN hf, neg_eq_zero]
  exact h1

theorem crossedMapCycle_surjective [V.Normal] (hVo : IsOpen (V : Set F)) (hN : N ≤ V) (hPV : ProP p V) (hb : IsFreeProPBasis p V R b)
    (hP : Pair p ρ V act ab) (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (hs : Pres p s)
    (hn : 1 ≤ n) (hψ : ∀ v : V, (v : F) ∈ N → groupLikeCharacter hP v = 1) (hsN : ∀ c, (s (gx c) : F) ∈ N) (t : Fin n → F)
    (ht : Function.Injective fun c => (QuotientGroup.mk (t c) : F ⧸ V))
    (hkill : ∀ φ, IsCoc (groupLikeCharacter hP)⁻¹ φ → (∀ c, φ (s (gx c)) = 0) → ∀ v : V, (v : F) ∈ N → φ v = 0)
    (m : Fin R → padicIntMvPowerSeries p h) (hm : dZ p (fun r => ab (b r)) m = 0) :
    ∃ f, isCrossedMap V N (groupLikeCharacter hP)⁻¹ f ∧ crossedMapCycle (groupLikeCharacter hP) D s t f = m := by
  have hrel : surfaceRelator₄ (groupLikeCharacter hP ∘ s) = 1 := by rw [map_relG, hs.1, map_one]
  obtain ⟨hρ, hk⟩ := cycleJet_split hPV hb hP hD s hs hn
  obtain ⟨k, hk⟩ := hk m
  obtain ⟨hbij, hcb, -, hbd, -⟩ := compactSupportCohomologyCone_holds _ g n _ hrel
  obtain ⟨w, rfl⟩ := hbij.2 k
  have hm' : m = fun r => (fun j => D (s j) r) ⬝ᵥ (CupProductMatrix (groupLikeCharacter hP ∘ s) *ᵥ w) := funext hk
  rw [hm', crossed_map_to_cycle_of_isFoxDerivationMatrix hb hP hD, hbd, neg_eq_zero] at hm
  obtain ⟨φ, ⟨hφ, hφs⟩, -⟩ := (cuspGroupConditionsImply_holds p V g n s hPV hs (padicIntMvPowerSeries p h) ((coefficientProperties_holds p).2 h).1 (groupLikeCharacter hP)⁻¹
    (continuous_inv_character_val hP)).2 _ hm
  have hφ0 : ∀ c, φ (s (gx c)) = 0 := fun c => by
    have h1 := hψ _ (hsN c)
    have h2 := congrFun hφs (gx c)
    simpa [UnderlyingCochain, jd, h1] using h2
  obtain ⟨f, c, hf, hfv, hft⟩ := exists_crossedMap_extension V N hVo hN (groupLikeCharacter hP)⁻¹ (continuous_inv_character_val hP) φ hφ
    (fun v hv => ⟨by rw [MonoidHom.inv_apply, hψ v hv, inv_one], hkill φ hφ hφ0 v hv⟩) t ht fun e => -w (gx e)
  have hw : crossedMapRelativeCochain s t f = w + c • cb (groupLikeCharacter hP ∘ s) := by
    funext j
    have h2 := congrFun hφs j
    rcases j with i | i | e
    · simp only [UnderlyingCochain, jd, Function.comp_apply, Sum.elim_inl, one_mul] at h2
      simp only [crossedMapRelativeCochain, relativeCochain, cb, bd, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfv, h2]
      rfl
    · simp only [UnderlyingCochain, jd, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, one_mul] at h2
      simp only [crossedMapRelativeCochain, relativeCochain, cb, bd, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfv, h2]
      rfl
    · simp only [crossedMapRelativeCochain, relativeCochain, cb, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hft]
      ring
  refine ⟨f, hf, funext fun r => ?_⟩
  have h3 : (fun j => D (s j) r) ⬝ᵥ rho (groupLikeCharacter hP ∘ s) = 0 := hρ r
  rw [crossedMapCycle, hw, mulVec_add, mulVec_smul, hcb, dotProduct_add, dotProduct_smul, h3, smul_zero, add_zero, hm']

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
