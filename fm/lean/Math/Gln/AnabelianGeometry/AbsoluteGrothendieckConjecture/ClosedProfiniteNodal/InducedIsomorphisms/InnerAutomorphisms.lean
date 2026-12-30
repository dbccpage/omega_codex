import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.InnerAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.InducedIsomorphisms.ThicknessAgreement

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem eq_one_of_commute_flagStabiliser (hZ : H0_Cut p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (b : GraphFlag k n) {j : π.ker} (hj : ∀ γ ∈ St G b, (j : E) * γ = γ * j) : j = 1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have S := (hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2.1 b
  have hy : (G.y b : E) ∈ St G b :=
    (Subgroup.mem_inf.1 (S.2.2.2.1.symm ▸ ⟨G.y b, grp_self _, rfl⟩ : _ ∈ St G b ⊓ π.ker)).1
  have h1 : j * G.y b * j⁻¹ = G.y b := Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hj _ hy, Subgroup.coe_inv, mul_inv_cancel_right])
  obtain ⟨m, hm⟩ := exists_profinitePow_of_mem_procyclic ((Subgroup.inv_mem_iff _).1 (flagGroup_self_normalizing
    (hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).1 (fun w => (hG.1.1 w).1) hG.1.2.1 (f := j⁻¹)
    (by rw [inv_inv, h1]; exact grp_self _)))
  have h5 : m = 0 := by
    refine hZ _ m (cvA_vertexStabiliser_nodal hS hp hH hG (G.vx b)).2.2.2.1 ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨d, -, hγ⟩ := S.2.2.2.2.2.2 a a.2
    have q : π ((d : E)⁻¹ * a) = π a := by rw [map_mul, map_inv, show π d = 1 from d.2, inv_one, one_mul]
    have h2 := pwA_conjNormal_inv_mul hS hp hH hG hγ hm
    rw [cyclotomicCharacter_eq_of_proj_eq q] at h2
    generalize (d : E)⁻¹ * a = γ at hγ h2
    have h3 : MulAut.conjNormal γ j⁻¹ * j = j * j⁻¹ := Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv,
        show γ * (j : E)⁻¹ * γ⁻¹ * j = γ * (j : E)⁻¹ * γ⁻¹ * (j * γ) * γ⁻¹ by group, hj γ hγ]
      group)
    rw [h3] at h2
    have h4 := S.2.2.2.2.1 _ _ _ h2 (profinitePow_add hm (profinitePow_neg hm))
    rwa [add_neg_cancel, neg_eq_zero] at h4
  exact eq_one_of_profinitePow_zero (h5 ▸ hm)

theorem inner_of_inner_on_stabilisers : Inj_Cut p := by
  intro hS hL hZ hp Γ E _ _ _ _ _ _ π g n α β x k G Θ hH hG hΘ hπ hf
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  choose f hf using hf
  have hk : ∀ e : E, e ∈ π.ker ↔ Θ e ∈ π.ker := fun e => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hπ]
  obtain ⟨φ, hφ⟩ : ∃ φ : π.ker ≃* π.ker, ∀ y : π.ker, (φ y : E) = Θ y := ⟨as_res Θ _ _ hk, as_res_val Θ _ _ hk⟩
  have hφc := as_cont Θ φ hΘ hφ
  have S := (hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2.2.2.2
  have ht : ∀ e : Fin k, φ (G.t e) = f (G.vt e) * G.t e * (f (G.vo e))⁻¹ := fun e => by
    have h1 := eq_one_of_commute_flagStabiliser hZ hS hp hH hG (Sum.inl (e, true))
      (j := (f (G.vt e))⁻¹ * φ (G.t e) * f (G.vo e) * (G.t e)⁻¹) fun γ hγ => by
        have a1 := hf (G.vt e) γ ((S.1 _).2.1 hγ)
        have a2 := hf (G.vo e) _ ((S.1 _).2.1 (((S.2 _ _ _ ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩).2 γ).1 hγ))
        rw [map_mul, map_mul, map_inv, a1] at a2
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hφ]
        calc _ = (f (G.vt e) : E)⁻¹ * Θ (G.t e) * (f (G.vo e) * ((G.t e : E)⁻¹ * γ * G.t e) * (f (G.vo e) : E)⁻¹) *
            f (G.vo e) * (G.t e : E)⁻¹ := by group
          _ = _ := by rw [← a2]; group
    calc φ (G.t e) = f (G.vt e) * ((f (G.vt e))⁻¹ * φ (G.t e) * f (G.vo e) * (G.t e)⁻¹) * G.t e * (f (G.vo e))⁻¹ := by
          group
      _ = _ := by rw [h1, mul_one]
  have hu := (hL _ k n G hG.2.2.2.1 π.ker (fun v => (G.D v).subtype) G.t
    (fun _ => continuous_subtype_val) hG.1.2.1).unique
    (y₁ := ((MulAut.conj (f 0)⁻¹).toMonoidHom.comp φ.toMonoidHom, fun v => (f 0)⁻¹ * f v))
    (y₂ := (MonoidHom.id _, fun _ => 1))
    ⟨(continuous_const.mul hφc).mul continuous_const, inv_mul_cancel _, fun v d => by
      have a1 : φ d = f v * d * (f v)⁻¹ := Subtype.ext ((hφ d).trans (hf v _ (inc G v d).2))
      change (f 0)⁻¹ * φ d * (f 0)⁻¹⁻¹ = (f 0)⁻¹ * f v * d * ((f 0)⁻¹ * f v)⁻¹
      rw [a1]; group, fun e => by
      change (f 0)⁻¹ * φ (G.t e) * (f 0)⁻¹⁻¹ = (f 0)⁻¹ * f (G.vt e) * G.t e * ((f 0)⁻¹ * f (G.vo e))⁻¹
      rw [ht]; group⟩
    ⟨continuous_id, rfl, fun v d => by simp, fun e => by simp⟩
  have h1 : ∀ y : π.ker, Θ y = f 0 * y * (f 0 : E)⁻¹ := fun y => by
    have a1 : (f 0)⁻¹ * φ y * (f 0)⁻¹⁻¹ = y := DFunLike.congr_fun (congrArg Prod.fst hu) y
    have a2 : φ y = f 0 * y * (f 0)⁻¹ := by
      calc φ y = f 0 * ((f 0)⁻¹ * φ y * (f 0)⁻¹⁻¹) * (f 0)⁻¹ := by group
        _ = _ := by rw [a1]
    rw [← hφ, a2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  refine ⟨f 0, fun e => ?_⟩
  have h2 : (f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹ ∈ π.ker := by
    have q : π (f 0) = 1 := (f 0).2
    simp only [MonoidHom.mem_ker, map_mul, map_inv, q, hπ, inv_one, one_mul, mul_one, mul_inv_cancel]
  have S0 := (hS hp Γ E π g n α β x k G (isClosedSurfaceGroupExtension_transfer hH) hG).2.2.2.2
  have h4 : ∀ γ ∈ E1 G, Θ γ = f 0 * γ * (f 0 : E)⁻¹ := fun γ hγ => by
    obtain ⟨a, η, rfl⟩ := ex_dec (S0.2.2.1 0).2.1 γ hγ
    rw [map_mul, h1, hf 0 η η.2]
    group
  have h3 := congrArg Subtype.val (eq_one_of_commute_flagStabiliser hZ hS hp hH hG (Sum.inl (⟨0, hG.2.2.1.2⟩, true)) (j := ⟨_, h2⟩) fun s hs => by
    have a1 := h4 _ (S0.1.conj_mem s hs.1 e⁻¹)
    rw [map_mul, map_mul, map_inv, map_inv, map_inv, h4 s hs.1] at a1
    change (f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹ * s = s * ((f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹)
    symm
    calc _ = (f 0 : E)⁻¹ * Θ e * ((Θ e)⁻¹ * (f 0 * s * (f 0 : E)⁻¹) * (Θ e)⁻¹⁻¹) * f 0 * e⁻¹ := by group
      _ = _ := by rw [a1]; group)
  change (f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹ = 1 at h3
  calc Θ e = f 0 * ((f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹) * e * (f 0 : E)⁻¹ := by group
    _ = _ := by rw [h3, mul_one]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
