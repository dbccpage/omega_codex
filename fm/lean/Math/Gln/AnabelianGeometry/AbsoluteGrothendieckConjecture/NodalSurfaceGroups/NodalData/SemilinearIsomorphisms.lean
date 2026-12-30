import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.VertexIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.Functoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.SemilinearStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InducedIsomorphism

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem semilinear_map_mem_graphFixing {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] {π : E →* Γ} {π' : E' →* Γ'}
    [CompactSpace π.ker] [CompactSpace π'.ker] {k k' : ℕ} {G : CuspidalGraphOfGroups π.ker k 0} {G' : CuspidalGraphOfGroups π'.ker k' 0} (Θ : E ≃* E')
    (φ : π.ker ≃* π'.ker) (hφc : Continuous φ) (hφ : ∀ y : π.ker, (φ y : E') = Θ y) {u : ℤ_[p]ˣ}
    {I : CuspidalGraphOfGroups.Iso G G'} (hI : G.NatBy p G' φ u I) {e : E} (he : e ∈ E1 G) : Θ e ∈ E1 G' := by
  obtain ⟨f, h1, h2⟩ := hI
  rw [as_E1, I.τ.surjective.forall]
  intro b
  obtain ⟨a, ha, h0⟩ := (as_E1 e).1 he b
  obtain ⟨d, hd, h3⟩ := h2 b
  obtain ⟨s, hs⟩ : ∃ s : π'.ker, s = f (G.vx b) * d := ⟨_, rfl⟩
  rw [← hs] at h3
  have q : π' s = 1 := s.2
  have h4 : ∀ w : π.ker, w ∈ G.D (G.vx b) ↔ s⁻¹ * φ w * s ∈ G'.D (G'.vx (I.τ b)) := fun w => by
    rw [h1, I.hvx, hs, show (f (G.vx b) * d)⁻¹ * φ w * (f (G.vx b) * d) =
      d⁻¹ * ((f (G.vx b))⁻¹ * φ w * f (G.vx b)) * d by group,
      Subgroup.mul_mem_cancel_right _ hd, Subgroup.mul_mem_cancel_left _ (inv_mem hd)]
  have key : ∀ w : π.ker, MulAut.conjNormal ((s : E')⁻¹ * Θ a * s) (s⁻¹ * φ w * s) =
      s⁻¹ * φ (MulAut.conjNormal a w) * s := fun w => Subtype.ext (by
    simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv, hφ]
    rw [map_mul, map_mul, map_inv]
    group)
  refine ⟨(s : E')⁻¹ * Θ a * s, ?_, fun w => ?_, ?_⟩
  · have q2 : π' (Θ (a * e⁻¹)) = 1 := by
      rw [show Θ (a * e⁻¹) = φ ⟨a * e⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, ha, mul_inv_cancel]⟩ from
        (hφ ⟨_, _⟩).symm]
      exact (φ _).2
    rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at q2
    rw [map_mul, map_mul, map_inv, q, q2, inv_one, one_mul, mul_one]
  · obtain ⟨w0, h5⟩ := φ.surjective (s * w * s⁻¹)
    rw [show w = s⁻¹ * φ w0 * s by rw [h5]; group, key, ← h4, ← h4]
    exact h0.1 w0
  · rw [← cyc_conjNormal_eq_of_cyc_eq _ (cyc_eq_of_padicPower_unit h3), key, ← cyc_eq_of_padicPower_unit h3]
    have h5 := cyc_conj_eq_cyc_conj s⁻¹ (show Cyc (φ (MulAut.conjNormal a (G.y b))) = Cyc (φ (G.y b)) by
      rw [← MonoidHom.coe_coe φ, grp_cyc_map _ hφc, grp_cyc_map _ hφc, h0.2])
    rwa [inv_inv] at h5

theorem semilinearTowerGluing_of_functoriality (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hF : TreeFunctorialityCommonUnit p) (hS : Stab_Cut p) : SemilinearTowerGluing p := by
  intro hp Γ E _ _ _ _ _ _ π g α β Γ' E' _ _ _ _ _ _ π' g' α' β' k k' G G' ε C C' h h' σ Θ φ hH hH' hG hN hG' hN'
    hε hC hC' hΘ hφ hσ
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hφc := as_cont Θ φ hΘ hφ
  have hφ' : ∀ y : π'.ker, (φ.symm y : E) = Θ.symm y := fun y => Θ.injective (by
    rw [← hφ, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
  refine (hF hp Γ E π g α β Γ' E' π' g' α' β' k k' G G' Θ φ (inertiaHypotheses_of_closedHypotheses hH) (inertiaHypotheses_of_closedHypotheses hH') hG hN hG' hN' hΘ hφ).elim
    fun u a => a.elim fun I hI0 => ⟨u, I, hI0, fun v => ?_⟩
  refine (hF hp Γ' E' π' g' α' β' Γ E π g α β k' k G' G Θ.symm φ.symm (inertiaHypotheses_of_closedHypotheses hH') (inertiaHypotheses_of_closedHypotheses hH) hG' hN' hG hN
    (as_symm_cont Θ hΘ) hφ').elim fun u1 a => a.elim fun I1 hI1 => ?_
  have hE : ∀ e : E, e ∈ E1 G ↔ Θ e ∈ E1 G' := fun e => ⟨semilinear_map_mem_graphFixing Θ φ hφc hφ hI0, fun he => by
    simpa using semilinear_map_mem_graphFixing Θ.symm φ.symm (as_symm_cont φ hφc) hφ' hI1 he⟩
  refine hI0.elim fun f h0 => ?_
  have b1 : Continuous (Θ.trans (MulAut.conj ((f v : E')⁻¹))) := (continuous_const.mul hΘ).mul continuous_const
  have b0 : ∀ y : π.ker, (φ.trans (MulAut.conj (f v)⁻¹)) y = (f v)⁻¹ * φ y * f v := fun y => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
  have b7 : ∀ e : E, (Θ.trans (MulAut.conj ((f v : E')⁻¹))) e = (f v : E')⁻¹ * Θ e * f v := fun e => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
  have b2 : ∀ y : π.ker, ((φ.trans (MulAut.conj (f v)⁻¹)) y : E') = (Θ.trans (MulAut.conj ((f v : E')⁻¹))) y :=
    fun y => by rw [b0, b7, Subgroup.coe_mul, Subgroup.coe_mul, hφ, Subgroup.coe_inv]
  have b6 : ∀ e : E, π' ((f v : E')⁻¹ * Θ e * f v) = π' (Θ e) := fun e => by
    have q : π' (f v) = 1 := (f v).2
    rw [map_mul, map_mul, map_inv, q, inv_one, one_mul, mul_one]
  have b3 : ∀ e : E, (π' ((Θ.trans (MulAut.conj ((f v : E')⁻¹))) e) : padicAbsGaloisGroup p) = σ * π e * σ⁻¹ := fun e => by
    rw [b7, b6, hσ]
  have b4 : ∀ d : π.ker, d ∈ G.D v ↔ (φ.trans (MulAut.conj (f v)⁻¹)) d ∈ G'.D (I.σ v) := fun d => by
    rw [b0]; exact h0.1 v d
  have b5 : ∀ b : FlagAtVertex G v, ∃ d ∈ G'.D (I.σ v), IsPadicPower₄ p (G'.y (as_tau I v b).1) (u : ℤ_[p])
      (d⁻¹ * (φ.trans (MulAut.conj (f v)⁻¹)) (G.y b.1) * d) := fun b => by
    rw [b0]
    obtain ⟨b, rfl⟩ := b
    refine (h0.2 b).imp fun d hd => ⟨hd.1, ?_⟩
    have := hd.2
    rwa [show (f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d) =
      d⁻¹ * ((f (G.vx b))⁻¹ * φ (G.y b) * f (G.vx b)) * d by group] at this
  have k0 := mem_vertexStabiliser_iff_and_unit_relation hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' _ _ b1 b2 σ b3
    (fun e => by
      rw [b7, hE]
      exact ⟨as_E1_sat (b6 e), as_E1_sat (b6 e).symm⟩) b4 (as_tau I v) _ b5
  refine k0.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  exact ⟨k0.2.1, f v, T, fun γ => by rw [← b7]; exact k0.1 γ, tower_semilinear_of_semilinear_of_over k2.1 k2.2.1,
    fun γ γ' e => k2.2.2.1 γ γ' (by rw [b7, e])⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
