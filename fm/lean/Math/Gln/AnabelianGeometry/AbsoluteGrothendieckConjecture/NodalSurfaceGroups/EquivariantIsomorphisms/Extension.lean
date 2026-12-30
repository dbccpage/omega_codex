import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.EquivariantIsomorphisms.GlobalConjugation

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → (⊤ : Subgroup π'.ker)}
  {G' : CuspidalGraphOfGroups π'.ker k' 0} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem exists_continuous_extension_over_base (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hk : π.ker ≤ E1 G) (Ψ : E1 G ≃* E1 G') (hΨ : Continuous Ψ) (hπ : ∀ e : E1 G, π' (Ψ e) = π e)
    (hl : ∀ s : E, ∃ y : E', π' y = π s ∧ ∀ a : π.ker,
      (Ψ (Subgroup.inclusion hk (MulAut.conjNormal s a)) : E') = y * Ψ (Subgroup.inclusion hk a) * y⁻¹) :
    ∃ Θ : E ≃* E', Continuous Θ ∧ (∀ e : E, π' (Θ e) = π e) ∧ ∀ e : E1 G, Θ e = Ψ e := by
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have ho := (hS hp Γ E π g α β k G hH hG hN).2.2.1
  have hk' := (hS hp Γ E' π' g' α' β' k' G' hH' hG' hN').2.2.2.2.1
  choose Y hY1 hY2 using hl
  have hsur : ∀ b : π'.ker, ∃ a : π.ker, (Ψ (Subgroup.inclusion hk a) : E') = b := fun b => by
    obtain ⟨c, hc⟩ := Ψ.surjective ⟨_, hk' b.2⟩
    have h4 : (c : E) ∈ π.ker := by rw [MonoidHom.mem_ker, ← hπ, hc]; exact b.2
    exact ⟨⟨c, h4⟩, congrArg Subtype.val hc⟩
  have hu : ∀ (s : E) (y : E'), π' y = π s → (∀ a : π.ker,
      (Ψ (Subgroup.inclusion hk (MulAut.conjNormal s a)) : E') = y * Ψ (Subgroup.inclusion hk a) * y⁻¹) →
      Y s = y := fun s y h1 h2 => by
    have h3 : y⁻¹ * Y s ∈ π'.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hY1, inv_mul_cancel]
    have h4 := congrArg Subtype.val (as_center hH'.2.2.2.1 hH'.2.2.2.2.1 (c := ⟨_, h3⟩) fun b => Subtype.ext (by
      obtain ⟨a, ha⟩ := hsur b
      have h5 := (h2 a).symm.trans (hY2 s a)
      rw [ha] at h5
      change (b : E') * (y⁻¹ * Y s) = y⁻¹ * Y s * b
      calc _ = y⁻¹ * (y * b * y⁻¹) * Y s := by group
        _ = _ := by rw [h5]; group))
    exact (inv_mul_eq_one.1 h4).symm
  have hmul : ∀ s t : E, Y (s * t) = Y s * Y t := fun s t =>
    hu _ _ (by rw [map_mul, map_mul, hY1, hY1]) fun a => by
      rw [map_mul, MulAut.mul_apply, hY2, hY2]; group
  have hres : ∀ e : E1 G, Y e = Ψ e := fun e => hu _ _ (hπ e) fun a => by
    rw [← Subgroup.coe_inv, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_inv, ← map_mul, ← map_mul]
    rfl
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
end AbsoluteGrothendieck.NodalSurfaceGroup
