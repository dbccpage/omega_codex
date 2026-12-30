import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.Spanning
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem exists_pair_spanning_homs_killing (hPro : ProP p F) (hAct : isJointlyContinuousAction p H0 F ρ) {V N : Subgroup F} (hV : IsOpen (V : Set F))
    (hNV : N ≤ V) (hN : ∀ σ : H0, ∀ y ∈ N, ρ σ y ∈ N) {R : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    {G : Subgroup (padicInertiaSubgroup p)} (hGo : IsOpen (G : Set (padicInertiaSubgroup p))) (hG0 : G ≤ H0) (hKG : actionPreservesSubgroup p ρ G V) :
    ∃ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab ∧ (∀ y ∈ N, ab y = 0) ∧
      ∀ φ, isContinuousHomToCp p V φ → (∀ r : V, (r : F) ∈ N → φ r = 0) →
        φ ∈ Submodule.span ℂ_[p] (Set.range fun i (v : V) => GaussFieldAbelConverse.zc p (ab v i)) := by
  classical
  let L : (V → ℂ_[p]) → (Fin R → ℤ_[p]) → ℂ_[p] := fun φ a => ∑ r, φ (b r) * (rankOneBaseCp p).ι (a r)
  have hLa : ∀ φ a a', L φ (a + a') = L φ a + L φ a' := fun φ a a' => by
    simp only [L, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  have hLs : ∀ φ (c : ℤ_[p]) a, L φ (c • a) = (rankOneBaseCp p).ι c * L φ a := fun φ c a => by
    simp only [L, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hLe : ∀ φ, isContinuousHomToCp p V φ → ∀ v, L φ (padicAbelianization hb v) = φ v := fun φ hφ v =>
    (cl_expand p hPro hV hb φ hφ v).symm
  let A : Submodule ℤ_[p] (Fin R → ℤ_[p]) :=
    { carrier := {a | ∀ φ, isContinuousHomToCp p V φ → (∀ r : V, (r : F) ∈ N → φ r = 0) → L φ a = 0}
      add_mem' := fun {a a'} ha ha' φ h1 h2 => by rw [hLa, ha φ h1 h2, ha' φ h1 h2, add_zero]
      zero_mem' := fun φ _ _ => by simp [L]
      smul_mem' := fun c a ha φ h1 h2 => by rw [hLs, ha φ h1 h2, mul_zero] }
  obtain ⟨h, κ, hκ, hker⟩ := cl_lat p A fun c a hc ha φ h1 h2 =>
    (mul_eq_zero.1 ((hLs φ c a).symm.trans (ha φ h1 h2))).resolve_left fun e => hc (cl_iota_inj p e)
  have h1 : ∀ a, a ᵥ* abelianizationMatrix hb hKG 1 = a := by
    intro a
    obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a
    refine (cl_ab_vecMul p ρ hAct hb hKG 1 G.one_mem v).trans ?_
    congr 1
    apply Subtype.ext
    rw [restrictedAutomorphism_coe, map_one, MulAut.one_apply]
  have hmul : ∀ σ ∈ G, ∀ τ ∈ G,
      abelianizationMatrix hb hKG (σ * τ) = abelianizationMatrix hb hKG τ * abelianizationMatrix hb hKG σ :=
    fun σ hσ τ hτ => abelianizationMatrix_mul hb hKG hAct hG0 hσ hτ
  have hst : ∀ σ ∈ G, ∀ a ∈ A, a ᵥ* abelianizationMatrix hb hKG σ ∈ A := by
    intro σ hσ a ha φ hφ h0
    obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a
    have hφ' : isContinuousHomToCp p V fun u => φ (restrictedAutomorphism hKG ⟨σ, hG0 hσ⟩ hσ u) :=
      ⟨hφ.1.comp (restrictedAutomorphism_cont hAct hKG ⟨σ, hG0 hσ⟩ hσ), fun u v => by simp only [map_mul, hφ.2]⟩
    have e1 := ha _ hφ' fun r hr => h0 _ (hN ⟨σ, hG0 hσ⟩ r hr)
    have e2 := (hLe _ hφ' v).symm.trans e1
    exact (congrArg (L φ) (cl_ab_vecMul p ρ hAct hb hKG ⟨σ, hG0 hσ⟩ hσ v)).trans ((hLe φ hφ _).trans e2)
  obtain ⟨M, hM1, hMm, hMκ⟩ := cl_mat p G A (abelianizationMatrix hb hKG) hst h1 hmul κ hκ hker
  refine ⟨h, cl_act p G hGo M hM1 hMm, cl_ab p hb κ, ⟨hG0, hKG, cl_ab_hom p hb κ, ?_, ?_⟩, ?_, ?_⟩
  · intro a
    obtain ⟨a', rfl⟩ := hκ a
    obtain ⟨v, rfl⟩ := cl_ab_onto p hV hb a'
    exact ⟨v, v.2, cl_ab_V p hb κ v⟩
  · intro σ hσ v hv i
    have e3 := cl_act_int (G := G) (hG := hGo) (h1 := hM1) (hmul := hMm) hσ (cl_ab p hb κ v) i
    refine Eq.trans (congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) ?_) e3.symm
    have e1 : cl_ab p hb κ (ρ σ v) = κ (padicAbelianization hb (restrictedAutomorphism hKG σ hσ ⟨v, hv⟩)) :=
      cl_ab_V p hb κ (restrictedAutomorphism hKG σ hσ ⟨v, hv⟩)
    have e2 : cl_ab p hb κ v = κ (padicAbelianization hb ⟨v, hv⟩) := cl_ab_V p hb κ ⟨v, hv⟩
    show cl_ab p hb κ (ρ σ v) i = (M σ *ᵥ cl_ab p hb κ v) i
    rw [e1, e2, hMκ σ hσ, cl_ab_vecMul p ρ hAct hb hKG σ hσ]
  · intro y hy
    rw [cl_ab_V p hb κ ⟨y, hNV hy⟩, hker]
    exact fun φ hφ h0 => (hLe φ hφ _).trans (h0 _ hy)
  · intro φ hφ h0
    obtain ⟨s, hs⟩ := κ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hκ)
    have hs' : ∀ y, κ (s y) = y := LinearMap.congr_fun hs
    let Lh : (Fin R → ℤ_[p]) →+ ℂ_[p] := AddMonoidHom.mk' (L φ) (hLa φ)
    have e : φ = ∑ i, L φ (s fun j => if i = j then 1 else 0) • fun v : V => GaussFieldAbelConverse.zc p (cl_ab p hb κ v i) := by
      funext v
      have e1 : Lh (padicAbelianization hb v - s (κ (padicAbelianization hb v))) = 0 :=
        (hker _).1 (by rw [map_sub, hs', sub_self]) φ hφ h0
      rw [map_sub, sub_eq_zero, LinearMap.pi_apply_eq_sum_univ s, map_sum] at e1
      rw [← hLe φ hφ v]
      refine e1.trans ?_
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cl_ab_V, ← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
      exact Finset.sum_congr rfl fun i _ => (hLs φ _ _).trans (mul_comm _ _)
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
