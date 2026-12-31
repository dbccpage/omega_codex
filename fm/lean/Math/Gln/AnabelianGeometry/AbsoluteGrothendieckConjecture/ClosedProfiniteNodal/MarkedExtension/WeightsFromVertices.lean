import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.ProPWeightCondition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.MarkedExtension.WeightsGluedExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.CorrespondingCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {π : E →* Γ} {k n : ℕ} {S : NodalGraphShape k n} {A : Grd π.ker S}

theorem st_zp_chA_eq_chG (σ : padicAbsGaloisGroup p) : padicComponent p (chA p σ) = MarkedGraphOfGroups.chG p σ := by
  refine PadicInt.ext_of_toZModPow.1 fun i => ?_
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicAlgClosure p (primePowPNat p i)
  have h := modEq_of_isPrimitiveRoot_pow_eq hζ ((profiniteCyclotomicChar_spec σ _ ζ hζ.pow_eq_one).symm.trans (padicCyclotomicChar_bar i ζ hζ.pow_eq_one σ))
  rw [toZModPow_padicComponent, ← ex_cast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).2 h).trans (ZMod.natCast_zmod_val _)

theorem natBy_conjNormal_refl {B : Fin (S.r + 1) → Subgroup E} (hc : ∀ (w : Fin (S.r + 1)) (d : π.ker), (d : E) ∈ B w ↔ d ∈ A.D w)
    (hs : ∀ w : Fin (S.r + 1), Function.Surjective (π.comp (B w).subtype)) (e : E)
    (hb : ∀ b : GraphFlag k n, ∃ η ∈ B (S.vx b), π η = π e ∧ MarkedGraphOfGroups.IsPadicPower₄ p (A.y b) (MarkedGraphOfGroups.chE π e) (MulAut.conjNormal η (A.y b))) :
    A.gr.NatBy p A.gr (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e) ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩ := by
  choose γ hγ using fun w => hs w (π e)
  have hγ' : ∀ w, π (γ w : E) = π e := hγ
  have hk : ∀ v, e * (γ v : E)⁻¹ ∈ π.ker := fun v => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγ', mul_inv_cancel]
  refine ⟨fun v => ⟨_, hk v⟩, fun v d => ?_, fun b => ?_⟩
  · refine ((MarkedGraphOfGroups.as_NE _ _).1 (le_NE_of_mem_ker_iff (hc v) (γ v).2) d).trans (iff_of_eq (congrArg (· ∈ A.D v) (Subtype.ext ?_)))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group
  · obtain ⟨η, h1, h2, h3⟩ := hb b
    refine ⟨⟨γ (S.vx b) * η⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hγ', h2, mul_inv_cancel]⟩,
      (hc _ _).1 (mul_mem (γ _).2 (inv_mem h1)), ?_⟩
    refine (congrArg (MarkedGraphOfGroups.IsPadicPower₄ p (A.y b) (MarkedGraphOfGroups.chE π e)) (Subtype.ext ?_)).mp h3
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    group

theorem weights_proP_extension_of_vertices (hHT : ClosedProPSurfaceNodal.HT_Cut p) (hp : p ≠ 2) (hπ : Continuous π) (hs : Function.Surjective π) (hP : ProP p π.ker)
    {g : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)} {x : Fin n → π.ker} (hM : SurfSys p ⊤ g α β) (hG : A.gr.Good p x g)
    (hME : ∀ e : E, NodalSurfaceGroup.ActsOnSecondHomologyBy p α β (MulAut.conjNormal e) (MarkedGraphOfGroups.chE π e)) {B : Fin (S.r + 1) → Subgroup E} (h1 : ∀ w : Fin (S.r + 1), IsClosed (B w : Set E))
    (h2 : ∀ w : Fin (S.r + 1), isFreeProPExtensionWithWeights (π.comp (B w).subtype))
    (hc : ∀ (w : Fin (S.r + 1)) (d : π.ker), (d : E) ∈ B w ↔ d ∈ A.D w)
    (he : ∀ (e : Fin k) (γ : E), ∃ η ∈ B (S.vt e), π η = π γ ∧ (A.t e : E)⁻¹ * η * A.t e ∈ B (S.vo e)) :
    CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π := by
  have : ∀ w, CompactSpace (B w) := fun w => isCompact_iff_compactSpace.1 (h1 w).isCompact
  let i : ∀ w, (π.comp (B w).subtype).ker →* π.ker := fun w =>
    ((B w).subtype.comp (π.comp (B w).subtype).ker.subtype).codRestrict _ fun d => d.2
  let y : ∀ w, S.Fa w → (π.comp (B w).subtype).ker := fun w b => vertexToRestrictedKer (hc w) ⟨A.y b.1, by have h := A.hy b.1; rwa [b.2] at h⟩
  let Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e)) := fun e => MonoidHom.eqLocus
    ((MulAut.conj (A.t e : E)).toMonoidHom.comp ((B _).subtype.comp (MonoidHom.snd _ _)))
    ((B _).subtype.comp (MonoidHom.fst _ _))
  have hQ : ∀ e η, η ∈ Q e ↔ (A.t e : E) * η.2 * (A.t e : E)⁻¹ = η.1 := fun _ _ => Iff.rfl
  refine weights_glued_extension p hHT hp (pr := fun w => π.comp (B w).subtype) (y := y) (Q := Q) (i := i) (t := A.t)
    (J := fun w => (B w).subtype) h2 (fun e => ⟨?_, fun η h => ?_, fun σ => ?_⟩)
    ⟨hπ, hs, hP, ⟨fun w => (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, hG.1.2.1,
      fun P _ _ hp φ s h3 h4 => ?_⟩, fun w => ⟨continuous_subtype_val, fun _ => rfl, fun _ => rfl⟩, fun e η h => h⟩
    (fun w a b h => Subtype.ext (Subtype.ext (congrArg (fun c : π.ker => (c : E)) h))) hM hME
  · exact isClosed_eq (f := fun η : B (S.vt e) × B (S.vo e) => (A.t e : E) * η.2 * (A.t e : E)⁻¹)
      (g := fun η => η.1) (by fun_prop) (by fun_prop)
  · show π η.1 = π η.2
    rw [← (hQ e η).1 h, map_mul, map_mul, map_inv, show π (A.t e) = 1 from (A.t e).2]
    group
  · obtain ⟨γ, rfl⟩ := hs σ
    obtain ⟨η, a1, a2, a3⟩ := he e γ
    exact ⟨(⟨η, a1⟩, ⟨_, a3⟩), (hQ e _).2 (by simp [mul_assoc]), a2⟩
  · refine (existsUnique_congr fun a => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      forall_congr' fun w => ?_).2 (hG.2.2.2.2.1 P hp (fun w => (φ w).comp (vertexToRestrictedKer (hc w))) s
      (fun w => (h3 w).comp_continuous (vertexToRestrictedKer_continuous_bijective (hc w)).1) h4)
    exact (vertexToRestrictedKer_continuous_bijective (hc w)).2.2.forall

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
