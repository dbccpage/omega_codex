import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.GluedExtensionWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.SubgroupLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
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

theorem le_NE_of_mem_ker_iff {B : Subgroup E} {D : Subgroup π.ker} (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) : B ≤ ExtensionNormaliser π D :=
  fun e he => (MarkedGraphOfGroups.as_NE _ _).2 fun d => by
    rw [← hc, ← hc, MulAut.conjNormal_apply, B.mul_mem_cancel_right (B.inv_mem he), B.mul_mem_cancel_left he]

theorem graph_stabilizer_eq_top {B : Fin (S.r + 1) → Subgroup E} (hc : ∀ (w : Fin (S.r + 1)) (d : π.ker), (d : E) ∈ B w ↔ d ∈ A.D w)
    (hb : ∀ (b : GraphFlag k n) (γ : E), ∃ η ∈ B (S.vx b), π η = π γ ∧ η ∈ ExtensionNormaliser π (Cyc (A.y b))) : E1 A.gr = ⊤ := by
  refine top_le_iff.1 fun e _ => Subgroup.mem_iInf.2 fun b => ?_
  obtain ⟨η, h1, h2, h3⟩ := hb b e
  rw [← inv_mul_cancel_right e η]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (by rw [MonoidHom.mem_ker, map_mul, map_inv, h2, mul_inv_cancel]))
    (Subgroup.mem_sup_left ⟨le_NE_of_mem_ker_iff (hc _) h1, h3⟩)

def vertexToRestrictedKer {B : Subgroup E} {D : Subgroup π.ker} (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) :
    D →* (π.comp B.subtype).ker :=
  ((π.ker.subtype.comp D.subtype).codRestrict B fun d => (hc _).2 d.2).codRestrict _ fun d => (d : π.ker).2
theorem vertexToRestrictedKer_continuous_bijective {B : Subgroup E} {D : Subgroup π.ker} (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) :
    Continuous (vertexToRestrictedKer hc) ∧ Function.Bijective (vertexToRestrictedKer hc) :=
  ⟨((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _,
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun c : (π.comp B.subtype).ker => ((c : B) : E)) h)),
    fun z => ⟨⟨⟨((z : B) : E), z.2⟩, (hc _).1 (z : B).2⟩, rfl⟩⟩

theorem weightCondition_of_vertex_weightCondition (hHT : NodalDataConverse.HT_Cut p) (hp : p ≠ 2) (hπ : Continuous π) (hs : Function.Surjective π) (hP : ProP p π.ker)
    {g : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hM : MarkSys p α β x) (hG : A.gr.Good p x g)
    (hME : CrossedProductExtension.IsMarkedExtension p π x) {B : Fin (S.r + 1) → Subgroup E} (h1 : ∀ w : Fin (S.r + 1), IsClosed (B w : Set E))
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
  refine glued_extension_weightCondition p hHT hp (pr := fun w => π.comp (B w).subtype) (y := y) (Q := Q) (i := i) (t := A.t)
    (J := fun w => (B w).subtype) h2 (fun e => ⟨?_, fun η h => ?_, fun σ => ?_⟩)
    ⟨hπ, hs, hP, ⟨fun w => (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, hG.1.2.1,
      fun P _ _ hp φ s h3 h4 => ?_⟩, fun w => ⟨continuous_subtype_val, fun _ => rfl, fun _ => rfl⟩, fun e η h => h⟩
    (fun w a b h => Subtype.ext (Subtype.ext (congrArg (fun c : π.ker => (c : E)) h))) hM hME hG.2.2.2.2.2.2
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

theorem nsv_of_maxCyc_mem_cusp (hπ : Continuous π) {B : Subgroup E} (h1 : IsClosed (B : Set E)) {D : Subgroup π.ker}
    (hD : IsClosed (D : Set π.ker)) (hc : ∀ d : π.ker, (d : E) ∈ B ↔ d ∈ D) {m : ℕ} (z : Fin m → D)
    (h : ∀ c : D, HasFiniteConjClassOrbit (π.comp B.subtype) (vertexToRestrictedKer hc c) → MaxCyc (vertexToRestrictedKer hc c) → c ∈ Cusp z) : NodalDataConverse.NSv p π D z := by
  classical
  rintro c a1 a2 ⟨T, hT⟩
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.1 h1.isCompact
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p (π := π.comp B.subtype) (hπ.comp continuous_subtype_val)
  let θ := MulEquiv.ofBijective _ (vertexToRestrictedKer_continuous_bijective hc).2
  refine a2 (h c ⟨T.image θ, fun γ c' e => ?_⟩ (MarkedGraphOfGroups.as_max θ (vertexToRestrictedKer_continuous_bijective hc).1 a1))
  obtain ⟨c', rfl⟩ := θ.surjective c'
  obtain ⟨w, w1, w2⟩ := hT γ (le_NE_of_mem_ker_iff hc γ.2) c' (congrArg Subtype.val e)
  exact ⟨θ w, Finset.mem_image_of_mem _ w1, conjProcyclic_map_mulEquiv θ (vertexToRestrictedKer_continuous_bijective hc).1 w2⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
