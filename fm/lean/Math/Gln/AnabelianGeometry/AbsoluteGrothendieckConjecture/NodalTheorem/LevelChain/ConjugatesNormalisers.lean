import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.TowerChain.Chain

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw cE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Gp
variable {F : Type} [Group F]
theorem mem_conjugate_iff (f d : F) (X : Subgroup F) : d ∈ cj f X ↔ f⁻¹ * d * f ∈ X := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [mul_assoc] using ha
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩
theorem conjugate_mul₃ (f g : F) (X : Subgroup F) : cj (f * g) X = cj f (cj g X) := by
  ext d; simp [mem_conjugate_iff, mul_assoc]
theorem conjugate_one₂ (X : Subgroup F) : cj 1 X = X := by
  ext d; simp [mem_conjugate_iff]
theorem conjugate_inv_conjugate (f : F) (X : Subgroup F) : cj f⁻¹ (cj f X) = X := by rw [← conjugate_mul₃, inv_mul_cancel, conjugate_one₂]
theorem conjugate_conjugate_inv₂ (f : F) (X : Subgroup F) : cj f (cj f⁻¹ X) = X := by rw [← conjugate_mul₃, mul_inv_cancel, conjugate_one₂]
theorem conjugate_mono₂ (f : F) {X Y : Subgroup F} (h : X ≤ Y) : cj f X ≤ cj f Y := Subgroup.map_mono h
theorem mem_normaliser_iff_conjugate_eq (f : F) (X : Subgroup F) : f ∈ nz X ↔ cj f X = X := by
  rw [← Subgroup.inv_mem_iff, Subgroup.mem_normalizer_iff, SetLike.ext_iff]
  simp only [mem_conjugate_iff, inv_inv]
  exact ⟨fun h d => (h d).symm, fun h d => (h d).symm⟩
theorem conjugate_eq_self_of_mem {f : F} {X : Subgroup F} (h : f ∈ X) : cj f X = X := (mem_normaliser_iff_conjugate_eq f X).1 (Subgroup.le_normalizer h)
theorem normaliser_conjugate (f : F) (X : Subgroup F) : nz (cj f X) = cj f (nz X) := by
  ext d
  rw [mem_conjugate_iff, mem_normaliser_iff_conjugate_eq, mem_normaliser_iff_conjugate_eq, conjugate_mul₃, conjugate_mul₃]
  exact ⟨fun h => by rw [h, conjugate_inv_conjugate], fun h => by rw [← conjugate_conjugate_inv₂ f (cj d (cj f X)), h]⟩
theorem conjugate_sup (f : F) (X Y : Subgroup F) : cj f (X ⊔ Y) = cj f X ⊔ cj f Y := Subgroup.map_sup _ _ _
theorem conjugate_inf (f : F) (X Y : Subgroup F) : cj f (X ⊓ Y) = cj f X ⊓ cj f Y := by
  ext d; simp [mem_conjugate_iff]
theorem conjSubgroup_eq_self_of_normal (f : F) {X : Subgroup F} (h : X.Normal) : cj f X = X :=
  (mem_normaliser_iff_conjugate_eq f X).1 (by rw [nz, Subgroup.normalizer_eq_top]; trivial)
theorem onto_one_iff_eq_conjugate (f : F) (A B : Subgroup F) : Onto 1 f A B ↔ A = cj f B := by
  simp [Onto, SetLike.ext_iff, mem_conjugate_iff]
variable [TopologicalSpace F] [IsTopologicalGroup F] (p : ℕ)
theorem procyclic_conj_eq_conjugate (f z : F) : Cyc (f * z * f⁻¹) = cj f (Cyc z) := by
  have key : ∀ (a w : F), cj a (Cyc w) ≤ Cyc (a * w * a⁻¹) := fun a w => by
    rw [cj, Subgroup.map_le_iff_le_comap]
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [Subgroup.zpowers_le]
      exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    · exact (Subgroup.isClosed_topologicalClosure _).preimage (f := fun d : F => a * d * a⁻¹) (by fun_prop)
  refine le_antisymm ?_ (key f z)
  have h := conjugate_mono₂ f (key f⁻¹ (f * z * f⁻¹))
  rw [conjugate_conjugate_inv₂] at h
  simpa [mul_assoc] using h
theorem mem_proPResidual_iff_forall_open_normal (N : Subgroup F) (d : F) : d ∈ Op p N ↔ ∃ h : d ∈ N, ∀ V : Subgroup N, V.Normal → IsOpen (V : Set N) →
    (∃ a : ℕ, V.index = p ^ a) → (⟨d, h⟩ : N) ∈ V := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, fun V h1 h2 h3 => Subgroup.mem_iInf.1 ha ⟨V, h1, h2, h3⟩⟩
  · rintro ⟨h, hV⟩
    exact ⟨⟨d, h⟩, Subgroup.mem_iInf.2 fun V => hV V.1 V.2.1 V.2.2.1 V.2.2.2, rfl⟩
theorem proPResidual_le_self (N : Subgroup F) : Op p N ≤ N := fun d hd => ((mem_proPResidual_iff_forall_open_normal p N d).1 hd).1
theorem map_mem_pResidual_of_mapsTo [Fact p.Prime] (ψ : F →* F) (hψ : Continuous ψ) {N' N : Subgroup F} (h : ∀ d ∈ N', ψ d ∈ N) {d : F}
    (hd : d ∈ Op p N') : ψ d ∈ Op p N := by
  obtain ⟨h1, h2⟩ := (mem_proPResidual_iff_forall_open_normal p N' d).1 hd
  refine (mem_proPResidual_iff_forall_open_normal p N _).2 ⟨h d h1, fun V a1 a2 ⟨a, a3⟩ => ?_⟩
  let κ : N' →* N := (ψ.comp N'.subtype).codRestrict N fun u => h u.1 u.2
  have hκ : Continuous κ := (hψ.comp continuous_subtype_val).subtype_mk _
  refine h2 (V.comap κ) (a1.comap κ) (a2.preimage hκ) ?_
  have hd : (V.comap κ).index ∣ p ^ a := by
    rw [Subgroup.index_comap, ← a3]; exact Subgroup.relIndex_dvd_index_of_normal V _
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
  exact ⟨b, hb⟩
theorem pResidual_mono₂ [Fact p.Prime] {N' N : Subgroup F} (h : N' ≤ N) : Op p N' ≤ Op p N :=
  fun _ hd => map_mem_pResidual_of_mapsTo p (MonoidHom.id F) continuous_id h hd
theorem isClosed_pResidual₂ {N : Subgroup F} (h : IsClosed (N : Set F)) : IsClosed (Op p N : Set F) := by
  rw [Op, Subgroup.coe_map]
  refine h.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun V => Subgroup.isClosed_of_isOpen (G := N) V.1 V.2.2.1
end Gp

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ}
theorem conjNormal_mem_pResidual {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (e : E) : ∀ u ∈ Op p N, MulAut.conjNormal e u ∈ Op p N :=
  fun _ hu => map_mem_pResidual_of_mapsTo p (MulAut.conjNormal e : MulAut π.ker).toMonoidHom (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π e) (h.2 e) hu
theorem conjNormal_coe_ker_apply (f u : π.ker) : MulAut.conjNormal (f : E) u = f * u * f⁻¹ := Subtype.ext (by simp)
theorem normal_pResidual_of_normalLevel {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) : (Op p N).Normal :=
  ⟨fun u hu f => conjNormal_coe_ker_apply f u ▸ conjNormal_mem_pResidual h f u hu⟩
theorem conjNormal_mem_conjSubgroup_iff (e : E) (d : π.ker) (X : Subgroup π.ker) : MulAut.conjNormal e d ∈ cE π e X ↔ d ∈ X :=
  Subgroup.mem_map_iff_mem (f := (MulAut.conjNormal e : MulAut π.ker).toMonoidHom) (MulAut.conjNormal e).injective
theorem extensionConj_eq_conjSubgroup (f : π.ker) (X : Subgroup π.ker) : cE π f X = cj f X := by
  rw [cE, cj]; congr 1
theorem conjSubgroup_eq_self_of_normalLevel {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (e : E) : cE π e N = N := by
  ext d
  obtain ⟨u, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
  rw [conjNormal_mem_conjSubgroup_iff, ProfiniteSurfaceGroupLocal.TowerChain.as_iff p h]
theorem levelImage_conj {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (f : π.ker) (X : Subgroup π.ker) :
    Im p N (cj f X) = cj f (Im p N X) := by
  rw [Im, Im, conjugate_sup, conjugate_inf, normaliser_conjugate, conjSubgroup_eq_self_of_normal f (ProfiniteSurfaceGroupLocal.TowerChain.as_normal p h), conjSubgroup_eq_self_of_normal f (normal_pResidual_of_normalLevel h)]

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
