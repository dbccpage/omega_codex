import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.EigenvectorsModuloSubspaceKey

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_polynomialFunction_eq_comp {V W : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (i : W → V) (g : W → ℂ_[p])
    (hg : g ∈ PolynomialFunctionAlgebra p fun k w => φ k (i w)) : ∃ g' ∈ PolynomialFunctionAlgebra p φ, g = fun w => g' (i w) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact ⟨φ k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  | algebraMap r => exact ⟨_, (PolynomialFunctionAlgebra p φ).algebraMap_mem r, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, (PolynomialFunctionAlgebra p φ).add_mem ha hb, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, (PolynomialFunctionAlgebra p φ).mul_mem ha hb, rfl⟩

theorem cycleJetCondition_passesToQuotients : ConditionPassesToQuotients p (c1 p) := by
  intro H0 F _ _ _ _ _ _ ρ E _ _ _ _ _ _ ρ' π hH0 hA hπ hs he hJ U hU m φ w hl hφ j
  choose Hi hHo hH0i hE using fun i => (hφ i).2
  have hq : Topology.IsQuotientMap π := (hπ.isClosedMap).isQuotientMap hπ hs
  have hc : ∀ σ : H0, Continuous (ρ' σ) := fun σ => by
    rw [hq.continuous_iff]
    have : ρ' σ ∘ π = π ∘ ρ σ := funext fun z => (he σ z).symm
    rw [this]
    exact hπ.comp (continuous_action_apply₃ p hA σ)
  let q : U.comap π →* U := π.subgroupComap U
  have hqc : Continuous q := (hπ.comp continuous_subtype_val).subtype_mk _
  have hqs : Function.Surjective q := fun u => by
    obtain ⟨v, hv⟩ := hs u
    exact ⟨⟨v, show π v ∈ U from hv ▸ u.2⟩, Subtype.ext hv⟩
  let L : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U.comap π → ℂ_[p]) := LinearMap.funLeft ℂ_[p] ℂ_[p] q
  have hL : Function.Injective L := LinearMap.funLeft_injective_of_surjective _ _ _ hqs
  obtain ⟨H, hH, hHH, hK, hsp⟩ := hJ (U.comap π) (hU.preimage hπ) m (fun i u => φ i (q u)) w
    (hl.map' L (LinearMap.ker_eq_bot.2 hL)) (fun i => ⟨(hφ i).1, Hi i, hHo i, hH0i i,
      ⟨(hE i).1.1.comp hqc, fun u v => by beta_reduce; rw [map_mul, (hE i).1.2]⟩, fun σ hσ u h => by
        have h' : ρ' σ (q u : E) ∈ U := (he σ u) ▸ h
        exact (congrArg (φ i) (Subtype.ext (he σ u))).trans ((hE i).2 σ hσ (q u) h')⟩) j
  have hK' : actionPreservesSubgroup p ρ' H U := fun σ hσ u => by
    obtain ⟨v, rfl⟩ := hs u
    rw [← he]
    exact hK σ hσ v
  let r := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p (U.comap π) ρ H hHH hK
  let r' := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p U ρ' H hHH hK'
  have hr : ∀ (σ : H) v, q (r σ v) = r' σ (q v) := fun σ v => Subtype.ext (he ⟨σ, hHH σ.2⟩ v)
  have hr' : ∀ σ : H, Continuous (r' σ) := fun σ =>
    ((hc ⟨σ, hHH σ.2⟩).comp continuous_subtype_val).subtype_mk _
  have hφe : ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ ⨅ i, Hi i → ∀ k, ∃ c : ℂ_[p], ∀ v,
      inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (φ k (r' σ v)) = c * φ k v := fun σ hσ k =>
    ⟨inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (cyclotomicCharPow p σ (w k)), fun v => by
      have := (hE k).2 ⟨σ, hHH σ.2⟩ (Subgroup.mem_iInf.1 hσ k) v (r' σ v).2
      refine (congrArg (inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹) this).trans ?_
      rw [map_mul, smul_eq_inertiaRingHom, inertiaRingHom_inv_apply]⟩
  have h3 : IsOpen ((H ⊓ ⨅ i, Hi i : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH.inter (isOpen_iInter_of_finite hHo)
  refine ⟨_, h3, inf_le_left.trans hHH, fun σ hσ => hK' σ hσ.1, fun f hf => ?_⟩
  have hLA : ∀ (σ : H) g, semilinearPullback p r σ (L g) = L (semilinearPullback p r' σ g) := fun σ g =>
    funext fun v => congrArg (fun z => inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (g z)) (hr σ v)
  have h1 := hodgeTateJets_keyQ (fun σ : {σ : H // (σ : padicInertiaSubgroup p) ∈ ⨅ i, Hi i} => semilinearPullback p r σ.1)
    (fun σ => inertiaRingHom p ((σ.1 : H) : padicInertiaSubgroup p)⁻¹) (fun σ c v => by funext y; exact map_mul (inertiaRingHom p _) _ _)
    (fun (k : ℤ) σ => cyclotomicCharPow p σ.1 k) ((leafJetFunctionals p φ j).map L)
    (Subalgebra.toSubmodule (PolynomialFunctionAlgebra p fun i u => φ i (q u)))
    (by
      rintro σ _ ⟨g, hg, rfl⟩
      exact ⟨_, isLeafJetFunctional_comp p φ φ (r' σ.1).toMonoidHom (hr' _) _ (continuous_inertiaRingHom p _) (hφe σ.1 σ.2) j g hg,
        (hLA _ _).symm⟩)
    (fun σ g hg => map_comp_mem_polynomialFunctionAlgebra p _ _ (r σ.1) _ (fun k => by
      obtain ⟨c, hc⟩ := hφe σ.1 σ.2 k
      exact ⟨c, fun v => by rw [hr, hc]⟩) g hg) (L f) ⟨f, hf, rfl⟩
    (Submodule.span_mono (by
      rintro g ⟨-, k, hk⟩
      exact ⟨k, fun σ => hk ⟨σ.1, hHH σ.1.2⟩ σ.1.2⟩)
      (hsp _ (isLeafJetFunctional_comp p φ _ q hqc (RingHom.id _) continuous_id (fun k => ⟨1, fun _ => (one_mul _).symm⟩) j f hf)))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b', hb', rfl⟩ := exists_polynomialFunction_eq_comp p φ q b hb
  have ha' : a ∈ (Submodule.span ℂ_[p] {f' : U → ℂ_[p] | IsLeafJetFunctional p φ j f' ∧ ∃ k : ℤ, ∀ (σ : H0)
      (hσ : (σ : padicInertiaSubgroup p) ∈ H ⊓ ⨅ i, Hi i), (fun v : U => ((σ : padicInertiaSubgroup p)⁻¹ : padicInertiaSubgroup p) •
        f' ⟨ρ' σ v, (hK' σ hσ.1 v).2 v.2⟩ - cyclotomicCharPow p σ k * f' v) ∈ PolynomialFunctionAlgebra p φ}).map L := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ ha
    rintro _ ⟨⟨g, hg, rfl⟩, k, hk⟩
    refine ⟨g, ⟨hg, k, fun σ hσ => ?_⟩, rfl⟩
    have h2 := hk ⟨⟨σ, hσ.1⟩, hσ.2⟩
    rw [hLA, ← map_smul, ← map_sub] at h2
    obtain ⟨g', hg', e'⟩ := exists_polynomialFunction_eq_comp p φ q _ h2
    have := hL (e'.trans (rfl : _ = L g'))
    rw [← this] at hg'
    exact hg'
  obtain ⟨a', ha', rfl⟩ := ha'
  have e2 : f = a' + b' := hL (by rw [map_add, ← e]; rfl)
  have hb2 : b' ∈ leafJetFunctionals p φ j := by
    have : b' = f - a' := by rw [e2]; simp
    rw [this]
    exact (leafJetFunctionals p φ j).sub_mem hf (Submodule.span_le.2 (fun g hg => hg.1) ha')
  rw [e2]
  refine Submodule.add_mem _ ha' (Submodule.subset_span ⟨hb2, 0, fun σ hσ => ?_⟩)
  exact (PolynomialFunctionAlgebra p φ).sub_mem (map_comp_mem_polynomialFunctionAlgebra p φ φ (r' ⟨σ, hσ.1⟩) _ (hφe ⟨σ, hσ.1⟩ hσ.2) b' hb')
    ((PolynomialFunctionAlgebra p φ).smul_mem hb' _)

end
end AbsoluteGrothendieck.UniformWeights.Jet
