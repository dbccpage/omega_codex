import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.CentreFreeSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.LocalRestriction.EigenHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

theorem hodgeTate_extension_of_action (l : ℕ) [Fact l.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ ℚ) (hc : Continuous pr)
    (ι : Kb ℚ →+* Qb l) {F : Type} [Group F] [TopologicalSpace F] [T2Space F]
    (hZ : Subgroup.center F = ⊥) (θ : pr.ker ≃* F) (hθ : Continuous θ)
    (ρ1 : (⊤ : Subgroup (padicAbsGaloisGroup l)) →* MulAut F) (H0 : Subgroup (padicInertiaSubgroup l)) (ρ0 : H0 →* MulAut F)
    (hA : AbsoluteGrothendieck.PuncturedLineInertia.Act1 l ρ1 ρ0) (hG : openSubgroupHomologyHodgeTate l H0 F ρ0)
    (h : ∀ σ : (⊤ : Subgroup (padicAbsGaloisGroup l)), ∃ e : E, (e, (σ : padicAbsGaloisGroup l)) ∈ Gam pr l ι ∧
      ∀ f : pr.ker, θ (MulAut.conjNormal e f) = ρ1 σ (θ f)) : G1E l pr ι := by
  intro V hV φ hφ
  have : CompactSpace pr.ker :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hc : IsClosed (pr.ker : Set E)).isCompact
  have : CompactSpace (Gam pr l ι) := isCompact_iff_compactSpace.1 (isClosed_localRestrictionGroup l hc ι).isCompact
  have hθ' : Continuous θ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := θ.toEquiv) hθ
  obtain ⟨s, hsc, hs1, hs⟩ := exists_section_of_centerFree_action l hc hZ θ hθ ρ1 hA.2.1 h
  let V' : Subgroup F := V.comap θ.symm.toMonoidHom
  have hVV : ∀ u : pr.ker, θ u ∈ V' ↔ u ∈ V := fun u => by
    show θ.symm (θ u) ∈ V ↔ u ∈ V
    rw [θ.symm_apply_apply]
  let r : V → V' := fun u => ⟨θ u, (hVV u).2 u.2⟩
  let r' : V' → V := fun v => ⟨θ.symm v, v.2⟩
  have hr : Continuous r := (hθ.comp continuous_subtype_val).subtype_mk _
  have hr' : Continuous r' := (hθ'.comp continuous_subtype_val).subtype_mk _
  have hm : ∀ u v : V, r (u * v) = r u * r v := fun u v => Subtype.ext (map_mul θ _ _)
  have hm' : ∀ u v : V', r' (u * v) = r' u * r' v := fun u v => Subtype.ext (map_mul θ.symm _ _)
  obtain ⟨H, hHo, hH0, hK, hsp⟩ := hG V' (hV.preimage hθ')
  obtain ⟨n, c, ψ, k, hψ, hφψ⟩ := hsp (φ ∘ r') ⟨hφ.1.comp hr', fun u v => by
    rw [Function.comp_apply, hm', hφ.2]; rfl⟩
  have e : φ = ∑ i : Fin n, c i • (ψ i ∘ r) := by
    funext u
    have h1 := congrFun hφψ (r u)
    have h2 : r' (r u) = u := Subtype.ext (θ.symm_apply_apply _)
    rw [Function.comp_apply, h2] at h1
    rw [h1, Finset.sum_apply]
    rfl
  obtain ⟨A, hAo, hA'⟩ := isOpen_induced_iff.1 hHo
  obtain ⟨B, hBo, hB'⟩ := isOpen_induced_iff.1 hV
  have h2 : ∀ τ : padicInertiaSubgroup l, (τ : padicAbsGaloisGroup l) ∈ A ↔ τ ∈ H := fun τ => Set.ext_iff.1 hA' τ
  have h3 : ∀ u : pr.ker, (u : E) ∈ B ↔ u ∈ V := fun u => Set.ext_iff.1 hB' u
  let q : Gam pr l ι → (⊤ : Subgroup (padicAbsGaloisGroup l)) := fun g => ⟨(g : E × padicAbsGaloisGroup l).2, Subgroup.mem_top _⟩
  have hq : Continuous q := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hO : IsOpen ((fun g : Gam pr l ι => (g : E × padicAbsGaloisGroup l).2) ⁻¹' A ∩
      (fun g : Gam pr l ι => (g : E × padicAbsGaloisGroup l).1 * (s (q g))⁻¹) ⁻¹' B) :=
    (hAo.preimage (continuous_snd.comp continuous_subtype_val)).inter
      (hBo.preimage ((continuous_fst.comp continuous_subtype_val).mul (hsc.comp hq).inv))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO ⟨(h2 1).2 (one_mem _), by
    show (1 : E) * (s 1)⁻¹ ∈ B
    rw [hs1, mul_inv_cancel]
    exact (h3 1).2 (one_mem _)⟩
  rw [e]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hi : isContinuousHomToCp l V (ψ i ∘ r) := ⟨(hψ i).1.1.comp hr, fun u v => by
    rw [Function.comp_apply, hm, (hψ i).1.2]; rfl⟩
  refine ⟨hi, k i, N.toSubgroup, N.isOpen, fun g hg hgI u y hy => ?_⟩
  have hτ : (⟨_, hgI⟩ : padicInertiaSubgroup l) ∈ H := (h2 ⟨_, hgI⟩).1 (hN hg).1
  let σ0 : H0 := ⟨⟨_, hgI⟩, hH0 hτ⟩
  have hρ : ρ1 (q g) = ρ0 σ0 := hA.2.2.2 σ0 (q g) rfl
  have hf : (g : E × padicAbsGaloisGroup l).1 * (s (q g))⁻¹ ∈ pr.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, pr_eq_of_mem_Gam l (τ := (g : E × padicAbsGaloisGroup l).2) g.2 (hs (q g)).1, mul_inv_cancel]
  have hfV : (⟨_, hf⟩ : pr.ker) ∈ V := (h3 ⟨_, hf⟩).1 (hN hg).2
  have hy1 : θ (MulAut.conjNormal (s (q g)) (u : pr.ker)) = ρ0 σ0 (θ u) := by rw [(hs (q g)).2, hρ]
  have hy2 : ρ0 σ0 (θ u) ∈ V' := (hK σ0 hτ _).2 (r u).2
  have hy3 : MulAut.conjNormal (s (q g)) (u : pr.ker) ∈ V := (hVV _).1 (hy1 ▸ hy2)
  let f : V := ⟨_, hfV⟩
  let w : V := ⟨_, hy3⟩
  have hy4 : y = ((f * w * f⁻¹ : V) : pr.ker) := Subtype.ext (by
    rw [hy]
    show _ = (g : E × padicAbsGaloisGroup l).1 * (s (q g))⁻¹ * (s (q g) * ((u : pr.ker) : E) * (s (q g))⁻¹) *
      ((g : E × padicAbsGaloisGroup l).1 * (s (q g))⁻¹)⁻¹
    group)
  subst hy4
  refine ⟨(f * w * f⁻¹).2, ?_⟩
  have h4 : (ψ i ∘ r) (f * w * f⁻¹) = (ψ i ∘ r) w := by
    have a1 := hi.2 (f * w * f⁻¹) f
    rw [inv_mul_cancel_right, hi.2] at a1
    linear_combination -a1
  have h5 : r w = ⟨ρ0 σ0 (r u : F), hy2⟩ := Subtype.ext hy1
  refine h4.trans ?_
  rw [Function.comp_apply, h5, (hψ i).2 σ0 hτ (r u) hy2, chi_zpow_eq_cyclotomicCharPow l ⟨_, hgI⟩ (k i)]
  rfl

end
end AbsoluteGrothendieck.ThricePuncturedLine
