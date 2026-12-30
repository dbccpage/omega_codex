import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.MetabelianJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing

namespace AbsoluteGrothendieck.UniformWeights.Jet
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem T_chi (τ σ : padicInertiaSubgroup p) (k : ℤ) : inertiaRingHom p τ (cyclotomicCharPow p σ k) = cyclotomicCharPow p σ k :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) τ _

def leafJetFunctionals {V : Type} [Group V] [TopologicalSpace V] {m : ℕ} (φ : Fin m → V → ℂ_[p]) (j : ℕ) :
    Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {f | IsLeafJetFunctional p φ j f}
  add_mem' := by
    rintro f g ⟨f1, f2, f4⟩ ⟨g1, g2, g4⟩
    refine ⟨f1.add g1, fun y => ?_, fun l h2 y => ?_⟩
    · convert (PolynomialFunctionAlgebra p φ).add_mem (f2 y) (g2 y) using 1
      funext v
      simp only [Pi.add_apply]
      ring
    · have := dif_fun_add₂ l (fun z => f (z * y) - f z) fun z => g (z * y) - g z
      rw [f4 l h2 y, g4 l h2 y, add_zero] at this
      rw [← this]
      congr 1
      funext z
      simp only [Pi.add_apply]
      ring
  zero_mem' := ⟨continuous_const, fun _ => by simp only [Pi.zero_apply, sub_self]; exact (PolynomialFunctionAlgebra p φ).zero_mem,
    fun l _ _ => by simpa using dif_fun_zero₂ l⟩
  smul_mem' := by
    rintro c f ⟨f1, f2, f4⟩
    refine ⟨continuous_const.mul f1, fun y => ?_, fun l h2 y => ?_⟩
    · convert (PolynomialFunctionAlgebra p φ).smul_mem (f2 y) c using 1
      funext v
      simp [mul_sub]
    · have := dif_map_addMonoidHom (AddMonoidHom.mulLeft c) l fun z => f (z * y) - f z
      rw [f4 l h2 y, map_zero] at this
      rw [← this]
      congr 1
      funext z
      simp [mul_sub]

theorem map_comp_mem_polynomialFunctionAlgebra {V W : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (ψ : Fin m → W → ℂ_[p]) (i : W → V)
    (T : ℂ_[p] →+* ℂ_[p]) (h : ∀ k, ∃ c : ℂ_[p], ∀ w, T (φ k (i w)) = c * ψ k w) (g : V → ℂ_[p])
    (hg : g ∈ PolynomialFunctionAlgebra p φ) : (fun w => T (g (i w))) ∈ PolynomialFunctionAlgebra p ψ := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨c, hc⟩ := h k
    have : (fun w => T (φ k (i w))) = c • ψ k := funext hc
    rw [this]
    exact (PolynomialFunctionAlgebra p ψ).smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) c
  | algebraMap r => exact (PolynomialFunctionAlgebra p ψ).algebraMap_mem (T r)
  | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact (PolynomialFunctionAlgebra p ψ).add_mem hx hy
  | mul x y _ _ hx hy => simp only [Pi.mul_apply, map_mul]; exact (PolynomialFunctionAlgebra p ψ).mul_mem hx hy

theorem isLeafJetFunctional_comp {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] {m : ℕ}
    (φ : Fin m → V → ℂ_[p]) (ψ : Fin m → W → ℂ_[p]) (i : W →* V) (hi : Continuous i) (T : ℂ_[p] →+* ℂ_[p])
    (hT : Continuous T) (h : ∀ k, ∃ c : ℂ_[p], ∀ w, T (φ k (i w)) = c * ψ k w) (j : ℕ) (f : V → ℂ_[p])
    (hf : IsLeafJetFunctional p φ j f) : IsLeafJetFunctional p ψ j fun w => T (f (i w)) := by
  refine ⟨hT.comp (hf.1.comp hi), fun y => ?_, fun l h2 y => ?_⟩
  · simpa only [map_sub, map_mul] using map_comp_mem_polynomialFunctionAlgebra p φ ψ i T h _ (hf.2.1 (i y))
  · have e1 := dif_map_addMonoidHom T.toAddMonoidHom l fun z => f (i z * i y) - f (i z)
    rw [dif_comp_monoidHom₂ i l fun z => f (z * i y) - f z, hf.2.2 _ (by simpa using h2), map_zero] at e1
    rw [← e1]
    congr 1
    funext z
    simp

theorem eq_of_mem_polynomialFunctionAlgebra {V : Type} {m : ℕ} (φ : Fin m → V → ℂ_[p]) (g : V → ℂ_[p]) (hg : g ∈ PolynomialFunctionAlgebra p φ) (a b : V)
    (h : ∀ k, φ k a = φ k b) : g a = g b := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
  | algebraMap r => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

theorem conditionImplies_metabelian_cycleJets : ConditionImplies p (cM p) (c1 p) := by
  intro H0 F _ _ _ _ _ _ ρ hH0 hA hJ V hV m φ w _ hφ j
  choose Hi hHo hH0i hE using fun i => (hφ i).2
  obtain ⟨H2, hH2, h20, hK⟩ := ClosedSurfaceGroups.VertexGaloisAction.keeps_open p ρ hH0 hA _ hV
  let ρ1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.restrictedActionHom p V ρ H2 h20 hK
  have he : ∀ (σ : H2) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h20 σ.2⟩ v := fun _ _ => rfl
  have hA1 := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isAction_restrict_subgroup p (ρ := ρ) (h10 := h20) ρ1 he hA
  obtain ⟨s, hs, hm, h1⟩ := exists_equivariant_retraction_open_subgroup V hV
  have h3 : IsOpen ((H2 ⊓ ⨅ i, Hi i : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH2.inter (isOpen_iInter_of_finite hHo)
  obtain ⟨H, hH, hH2', hsp⟩ := Spd_restrict_of_stable p ρ h20 ρ1 (fun v => (v : F)) he _
    (hJ _ inferInstance (isOpen_normalCore_of_compactSpace _ hV) j) (leafJetFunctionals p φ j ⊓ LinearMap.ker (LinearMap.proj (1 : V)))
    (fun f hf => ⟨_, jetF_comp₂ p _ ⊤ (Subgroup.inclusion V.normalCore_le) (fun _ => trivial) s hs (h1 1)
      (fun u y => hm (Subgroup.inclusion V.normalCore_le u) y) (AddMonoidHom.id _) continuous_id j f
      ⟨hf.1.1, hf.2, fun u _ v _ t _ y => eq_of_mem_polynomialFunctionAlgebra p φ _ (hf.1.2.1 y) _ _ fun k => by
        simp only [(hE k).1.2]; ring, fun l _ h2 y => hf.1.2.2 l h2 y⟩, fun v => congrArg f (h1 v)⟩)
    _ h3 inf_le_left fun σ hσ f hf => ⟨isLeafJetFunctional_comp p φ φ (ρ1 σ).toMonoidHom (continuous_action_apply₃ p hA1 σ) _ (continuous_inertiaRingHom p _)
      (fun k => ⟨inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (cyclotomicCharPow p σ (w k)), fun v => by
        have := (hE k).2 ⟨σ, h20 σ.2⟩ (Subgroup.mem_iInf.1 hσ.2 k) v (ρ1 σ v).2
        refine (congrArg (inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹) this).trans ?_
        rw [map_mul, smul_eq_inertiaRingHom, inertiaRingHom_inv_apply]⟩) j f hf.1, by
      change inertiaRingHom p _ (f (ρ1 σ 1)) = 0
      have h0 : f 1 = 0 := hf.2
      rw [map_one, h0, map_zero]⟩
  have hc : IsLeafJetFunctional p φ j (fun _ : V => (1 : ℂ_[p])) := ⟨continuous_const,
    fun _ => by simp only [sub_self]; exact (PolynomialFunctionAlgebra p φ).zero_mem, fun l _ _ => by simpa using dif_fun_zero₂ l⟩
  refine ⟨H, hH, hH2'.trans h20, fun σ hσ => hK σ (hH2' hσ), fun f hf => ?_⟩
  have e : f = (f - f 1 • fun _ : V => (1 : ℂ_[p])) + f 1 • fun _ : V => (1 : ℂ_[p]) := by simp
  rw [e]
  refine Submodule.add_mem _ (Submodule.span_mono ?_ (hsp _ ⟨(leafJetFunctionals p φ j).sub_mem hf ((leafJetFunctionals p φ j).smul_mem _ hc),
    by simp⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hc, 0, fun σ _ => ?_⟩))
  · rintro g ⟨hg, k, hk⟩
    refine ⟨hg.1, k, fun σ hσ => ?_⟩
    convert (PolynomialFunctionAlgebra p φ).zero_mem using 1
    funext v
    refine sub_eq_zero.2 ((congrArg (inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹) (hk ⟨σ, hH2' hσ⟩ hσ v)).trans ?_)
    rw [map_mul, smul_eq_inertiaRingHom, inertiaRingHom_inv_apply, T_chi]
  · convert (PolynomialFunctionAlgebra p φ).zero_mem using 1
    funext v
    rw [chiPow_zero, smul_eq_inertiaRingHom, map_one]
    simp

theorem cycleJetCondition_passesToOpenSubgroups : PassesToOpenSubgroups₂ p (c1 p) := by
  intro H0 F _ _ _ _ _ _ ρ V H1 h ρ1 hV hH1 hA he hJ U hU m φ w hl hφ j
  let up : U →* U.map V.subtype := V.subtype.subgroupMap U
  let dn : U.map V.subtype →* U := MonoidHom.mk' (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.ofMapSubtype U) fun _ _ => rfl
  have hup : Continuous up := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hdn : Continuous dn := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hsur : Function.Surjective dn := fun u => ⟨up u, rfl⟩
  obtain ⟨H, hH, hH0, hK, hsp⟩ := hJ (U.map V.subtype) (GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isOpen_map_subtype_of_isOpen₂ hV U hU) m (fun i u => φ i (dn u)) w
    (hl.map' (LinearMap.funLeft ℂ_[p] ℂ_[p] dn)
      (LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective _ _ _ hsur)))
    (fun i => ⟨(hφ i).1, by
      obtain ⟨H, h1, h2, h3⟩ := (hφ i).2
      exact ⟨H, h1, h2.trans h, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.eig_dn p (ρ := ρ) (h10 := h) ρ1 he h2 h3⟩⟩) j
  have hK1 : actionPreservesSubgroup p ρ1 (H ⊓ H1) U := fun σ hσ u => by
    rw [← Subgroup.mem_map_iff_mem V.subtype_injective, ← Subgroup.mem_map_iff_mem V.subtype_injective (x := u)]
    rw [Subgroup.coe_subtype, he]
    exact hK ⟨σ, h σ.2⟩ hσ.1 u
  refine ⟨H ⊓ H1, by rw [Subgroup.coe_inf]; exact hH.inter hH1, inf_le_right, hK1, fun f hf => ?_⟩
  have h1 := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] up)
    (hsp _ (isLeafJetFunctional_comp p φ _ dn hdn (RingHom.id _) continuous_id (fun k => ⟨1, fun _ => (one_mul _).symm⟩) j f hf))
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨hg, k, hk⟩, rfl⟩
  refine ⟨isLeafJetFunctional_comp p _ φ up hup (RingHom.id _) continuous_id (fun k => ⟨1, fun _ => (one_mul _).symm⟩) j g hg,
    k, fun σ hσ => ?_⟩
  refine (congrArg (· ∈ PolynomialFunctionAlgebra p φ) (funext fun v => ?_)).mp (map_comp_mem_polynomialFunctionAlgebra p _ φ up (RingHom.id _)
    (fun k => ⟨1, fun _ => (one_mul _).symm⟩) _ (hk ⟨σ, h σ.2⟩ hσ.1))
  have e : (⟨ρ ⟨σ, h σ.2⟩ (up v), (hK ⟨σ, h σ.2⟩ hσ.1 _).2 (up v).2⟩ : U.map V.subtype) =
      up ⟨ρ1 σ v, (hK1 σ hσ v).2 v.2⟩ := Subtype.ext (he σ v).symm
  exact congrArg (fun z => inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (g z) - cyclotomicCharPow p σ k * g (up v)) e

end
end AbsoluteGrothendieck.UniformWeights.Jet
