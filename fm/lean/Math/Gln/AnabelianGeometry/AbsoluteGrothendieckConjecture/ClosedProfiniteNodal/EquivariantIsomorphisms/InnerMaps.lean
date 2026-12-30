import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.InnerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivariantIsomorphisms.Stabilisers

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem graphFixing_inner_of_inner_on_stabilisers (hS : Stab_Cut p) (hL : Lim_Cut) (h0 : H0_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x)
    (hN : Nod p π x g G) (hk : π.ker ≤ E1 G) (L : E1 G →* E) (hLc : Continuous L) (hπ : ∀ e : E1 G, π (L e) = π e)
    (hf : ∀ v : Fin (G.r + 1), ∃ f : π.ker, ∀ γ : E1 G, (γ : E) ∈ VertexStabiliser₂ G v → L γ = f * γ * (f : E)⁻¹) :
    ∃ f : π.ker, ∀ e : E1 G, L e = f * e * (f : E)⁻¹ := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  choose f hf using hf
  have hm : ∀ y : π.ker, L (Subgroup.inclusion hk y) ∈ π.ker := fun y => by
    rw [MonoidHom.mem_ker, hπ]; exact y.2
  obtain ⟨φ, hφc, hφ⟩ : ∃ φ : π.ker →* π.ker, Continuous φ ∧ ∀ y : π.ker, (φ y : E) = L (Subgroup.inclusion hk y) :=
    ⟨(L.comp (Subgroup.inclusion hk)).codRestrict _ hm,
      (hLc.comp (continuous_subtype_val.subtype_mk fun y => hk y.2)).subtype_mk hm, fun _ => rfl⟩
  have S := (flagStabiliser_properties hS hp hH hN).2.2.2.2.2.2
  have ht : ∀ e : Fin k, φ (G.t e) = f (G.vt e) * G.t e * (f (G.vo e))⁻¹ := fun e => by
    have h1 := eq_one_of_centralises_flagStabiliser hS h0 hp hH hN (Sum.inl (e, true))
      (j := (f (G.vt e))⁻¹ * φ (G.t e) * f (G.vo e) * (G.t e)⁻¹) fun γ hγ => by
        have a1 : L ⟨γ, hγ.1⟩ = f (G.vt e) * γ * (f (G.vt e) : E)⁻¹ := hf (G.vt e) ⟨γ, hγ.1⟩ ((S.1 _).2.1 hγ)
        have a2 : L ((Subgroup.inclusion hk (G.t e))⁻¹ * ⟨γ, hγ.1⟩ * Subgroup.inclusion hk (G.t e)) =
            f (G.vo e) * ((G.t e : E)⁻¹ * γ * G.t e) * (f (G.vo e) : E)⁻¹ :=
          hf (G.vo e) _ ((S.1 _).2.1 (((S.2 _ _ _ ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩).2 γ).1 hγ))
        rw [map_mul, map_mul, map_inv, a1] at a2
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hφ]
        calc _ = (f (G.vt e) : E)⁻¹ * L (Subgroup.inclusion hk (G.t e)) *
            (f (G.vo e) * ((G.t e : E)⁻¹ * γ * G.t e) * (f (G.vo e) : E)⁻¹) * f (G.vo e) * (G.t e : E)⁻¹ := by group
          _ = _ := by rw [← a2]; group
    calc φ (G.t e) = f (G.vt e) * ((f (G.vt e))⁻¹ * φ (G.t e) * f (G.vo e) * (G.t e)⁻¹) * G.t e * (f (G.vo e))⁻¹ := by
          group
      _ = _ := by rw [h1, mul_one]
  have hu := (hL _ k n G hN.2.2.2.1 π.ker (fun v => (G.D v).subtype) G.t
    (fun _ => continuous_subtype_val) hN.1.2.1).unique
    (y₁ := ((MulAut.conj (f 0)⁻¹).toMonoidHom.comp φ, fun v => (f 0)⁻¹ * f v))
    (y₂ := (MonoidHom.id _, fun _ => 1))
    ⟨(continuous_const.mul hφc).mul continuous_const, inv_mul_cancel _, fun v d => by
      have a1 : φ d = f v * d * (f v)⁻¹ := Subtype.ext ((hφ d).trans (hf v _ (inc G v d).2))
      change (f 0)⁻¹ * φ d * (f 0)⁻¹⁻¹ = (f 0)⁻¹ * f v * d * ((f 0)⁻¹ * f v)⁻¹
      rw [a1]; group, fun e => by
      change (f 0)⁻¹ * φ (G.t e) * (f 0)⁻¹⁻¹ = (f 0)⁻¹ * f (G.vt e) * G.t e * ((f 0)⁻¹ * f (G.vo e))⁻¹
      rw [ht]; group⟩
    ⟨continuous_id, rfl, fun v d => by simp, fun e => by simp⟩
  refine ⟨f 0, fun e => ?_⟩
  obtain ⟨a, ha, e1⟩ : π e ∈ (VertexStabiliser₂ G 0).map π := by
    rw [(hN.2.2.2.2.2.2.2.2.1 0).1]
    exact ⟨e, e.2, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : π.ker, e = Subgroup.inclusion hk y * ⟨a, ha.1⟩ :=
    ⟨⟨e * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, e1, mul_inv_cancel]⟩,
      Subtype.ext (inv_mul_cancel_right (e : E) a).symm⟩
  have a1 : (f 0)⁻¹ * φ y * (f 0)⁻¹⁻¹ = y := DFunLike.congr_fun (congrArg Prod.fst hu) y
  have a2 : φ y = f 0 * y * (f 0)⁻¹ := by
    calc φ y = f 0 * ((f 0)⁻¹ * φ y * (f 0)⁻¹⁻¹) * (f 0)⁻¹ := by group
      _ = _ := by rw [a1]
  rw [hy, map_mul, hf 0 ⟨a, ha.1⟩ ha, ← hφ, a2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  change _ = (f 0 : E) * (y * a) * (f 0 : E)⁻¹
  group

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
