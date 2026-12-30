import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.EquivariantIsomorphisms.ExtensionToWholeGroup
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
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ProfiniteInt₂ˣ}

theorem exists_extension_of_graphFixing_iso₂ (hS : Stab_Cut p) (h0 : H0_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x)
    (hN : Nod p π x g G) (hH' : IsClosedSurfaceGroupExtension p π' α' β' x') (hN' : Nod p π' x' g' G')
    (hk : π.ker ≤ E1 G) (Ψ : E1 G ≃* E1 G') (hΨ : Continuous Ψ) (hπ : ∀ e : E1 G, π' (Ψ e) = π e)
    (hl : ∀ s : E, ∃ y : E', π' y = π s ∧ ∀ a a1 : E1 G,
      (a1 : E) = s * a * s⁻¹ → (Ψ a1 : E') = y * Ψ a * y⁻¹) :
    ∃ Θ : E ≃* E', Continuous Θ ∧ (∀ e : E, π' (Θ e) = π e) ∧ ∀ e : E1 G, Θ e = Ψ e := by
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have ho := (flagStabiliser_properties hS hp hH hN).2.2.1
  have hk' := (flagStabiliser_properties hS hp hH' hN').2.2.2.2.1
  have hn := (flagStabiliser_properties hS hp hH hN).2.2.2.1
  choose Y hY1 hY2 using hl
  have hsur : ∀ b : π'.ker, ∃ a : π.ker, (Ψ (Subgroup.inclusion hk a) : E') = b := fun b => by
    obtain ⟨c, hc⟩ := Ψ.surjective ⟨_, hk' b.2⟩
    have h4 : (c : E) ∈ π.ker := by rw [MonoidHom.mem_ker, ← hπ, hc]; exact b.2
    exact ⟨⟨c, h4⟩, congrArg Subtype.val hc⟩
  have hu : ∀ (s : E) (y : E'), π' y = π s → (∀ a a1 : E1 G,
      (a1 : E) = s * a * s⁻¹ → (Ψ a1 : E') = y * Ψ a * y⁻¹) →
      Y s = y := fun s y h1 h2 => by
    have h3 : y⁻¹ * Y s ∈ π'.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hY1, inv_mul_cancel]
    have h4 := congrArg Subtype.val (eq_one_of_centralises_flagStabiliser hS h0 hp hH' hN' (Sum.inl (⟨0, hN'.2.2.1.2⟩, true)) (j := ⟨_, h3⟩) fun b hb => by
      obtain ⟨a, ha⟩ := Ψ.surjective ⟨b, hb.1⟩
      have h5 := (h2 a ⟨_, hn.conj_mem _ a.2 s⟩ rfl).symm.trans (hY2 s a _ rfl)
      rw [ha] at h5
      change y * b * y⁻¹ = Y s * b * (Y s)⁻¹ at h5
      change y⁻¹ * Y s * b = b * (y⁻¹ * Y s)
      symm
      calc _ = y⁻¹ * (y * b * y⁻¹) * Y s := by group
        _ = _ := by rw [h5]; group)
    exact (inv_mul_eq_one.1 h4).symm
  have hmul : ∀ s t : E, Y (s * t) = Y s * Y t := fun s t =>
    hu _ _ (by rw [map_mul, map_mul, hY1, hY1]) fun a a1 e1 => by
      rw [hY2 s ⟨_, hn.conj_mem _ a.2 t⟩ a1 (e1.trans (by change _ = s * (t * a * t⁻¹) * s⁻¹; group)), hY2 t a _ rfl]
      group
  have hres : ∀ e : E1 G, Y e = Ψ e := fun e => hu _ _ (hπ e) fun a a1 e1 => by
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_inv, ← map_mul, ← map_mul,
      show a1 = e * a * e⁻¹ from Subtype.ext e1]
  have hb : Function.Bijective (MonoidHom.mk' Y hmul) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun s hs => ?_, fun y => ?_⟩
    · have h0 : Y s = 1 := hs
      have h1 : s ∈ π.ker := by rw [MonoidHom.mem_ker, ← hY1, h0, map_one]
      have h2 : Ψ ⟨s, hk h1⟩ = 1 := Subtype.ext ((hres ⟨s, hk h1⟩).symm.trans h0)
      exact congrArg Subtype.val ((map_eq_one_iff Ψ Ψ.injective).1 h2)
    · obtain ⟨s, hs⟩ := hH.2.2.1 (π' y)
      obtain ⟨a, ha⟩ := hsur ⟨y * (Y s)⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hY1, hs, mul_inv_cancel]⟩
      refine ⟨a * s, ?_⟩
      change Y (a * s) = y
      rw [hmul, show Y a = y * (Y s)⁻¹ from (hres (Subgroup.inclusion hk a)).trans ha, inv_mul_cancel_right]
  refine ⟨MulEquiv.ofBijective _ hb, ?_, hY1, hres⟩
  refine continuous_of_continuousAt_one (MonoidHom.mk' Y hmul) ?_
  refine ContinuousOn.continuousAt (s := (E1 G : Set E)) ?_ (ho.mem_nhds (one_mem _))
  rw [continuousOn_iff_continuous_restrict]
  exact (continuous_subtype_val.comp hΨ).congr fun e => (hres e).symm

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
