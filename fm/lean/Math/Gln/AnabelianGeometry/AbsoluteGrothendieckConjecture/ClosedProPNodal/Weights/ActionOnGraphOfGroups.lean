import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape grd Glued)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {B : Fin (S.r + 1) → Type}
  [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  {pr : ∀ v : Fin (S.r + 1), B v →* Γ} {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker}
  {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ} {i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker} {t : Fin k → π.ker}
  {J : ∀ v : Fin (S.r + 1), B v →* E} (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → (pr v).ker)

theorem gluedExtension_acts_on_graphOfGroups (hG : Glued pr y Q π i t J) (hs : ∀ v, Function.Surjective (pr v))
    (hM : ∀ v, CrossedProductExtension.IsMarkedExtension p (pr v) fun j : Fin (S.nv v) => y v (S.ev v j)) (e : E) :
    (grd y α β i t).gr.NatBy p (grd y α β i t).gr (MulAut.conjNormal e) (chE π e)
      ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩ := by
  obtain ⟨-, -, -, hU, hJ, -⟩ := hG
  choose γ hγ using fun v => hs v (π e)
  have hk : ∀ v, e * (J v (γ v))⁻¹ ∈ π.ker := fun v => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (hJ v).2.1, hγ, mul_inv_cancel]
  have hc : ∀ v (d : π.ker), (((⟨_, hk v⟩ : π.ker)⁻¹ * MulAut.conjNormal e d * ⟨_, hk v⟩ : π.ker) : E) =
      J v (γ v) * d * (J v (γ v))⁻¹ := fun v d => by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group
  have hi : ∀ v (c : B v) (d : (pr v).ker),
      ((i v (MulAut.conjNormal c d) : π.ker) : E) = J v c * i v d * (J v c)⁻¹ := fun v c d => by
    rw [← (hJ v).2.2, ← (hJ v).2.2, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
  refine ⟨fun v => ⟨_, hk v⟩, fun v d => ⟨?_, ?_⟩, fun b => ?_⟩
  · rintro ⟨c, rfl⟩
    exact ⟨MulAut.conjNormal (H := (pr v).ker) (γ v) c, Subtype.ext ((hi v _ c).trans (hc v _).symm)⟩
  · rintro ⟨c, h⟩
    have h' : ((i v c : π.ker) : E) = _ := (congrArg Subtype.val h).trans (hc v d)
    refine ⟨MulAut.conjNormal (γ v)⁻¹ c, Subtype.ext ((hi v _ c).trans ?_)⟩
    refine (congrArg (fun a => J v (γ v)⁻¹ * a * (J v (γ v)⁻¹)⁻¹) h').trans ?_
    rw [map_inv]
    group
  · obtain ⟨u, hu, hu1, h⟩ := hM (S.vx b) ((S.ev _).symm ⟨b, rfl⟩)
    obtain ⟨s, h3⟩ := h (γ _)
    simp only [Equiv.apply_symm_apply] at hu1 h3
    refine ⟨i _ s, ⟨s, rfl⟩, (i _).comp u, (hU.1 _).comp hu, congrArg (i _) hu1, Subtype.ext ?_⟩
    have h4 := hc (S.vx b) (i _ (y _ ⟨b, rfl⟩))
    have h5 := congrArg (J _) h3
    rw [(hJ _).2.2, map_mul, map_mul, map_inv, (hJ _).2.2, hγ, map_mul, map_mul, map_inv, ← h4] at h5
    have h6 := Subtype.ext h5
    refine congrArg Subtype.val ?_
    show i _ (u _) = (_ * i _ s)⁻¹ * MulAut.conjNormal e (i _ (y _ ⟨b, rfl⟩)) * (_ * i _ s)
    rw [mul_inv_rev, show ∀ a b c : π.ker, a⁻¹ * b⁻¹ * c * (b * a) = a⁻¹ * (b⁻¹ * c * b) * a from
      fun a b c => by group, h6, chE]
    group

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal.NodalWeights
