import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtensionWeights.TrivialActionNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtensionWeights.EdgeGroupSmallElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {B : Fin (S.r + 1) → Type}
  [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  {pr : ∀ v : Fin (S.r + 1), B v →* Γ} {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker}
  {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ} {i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker} {t : Fin k → π.ker}
  {J : ∀ v : Fin (S.r + 1), B v →* E}
  [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
  [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]

theorem exists_small_inertia_subgroup_kills (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hpr : ∀ v, Continuous (pr v))
    (hE : ∀ e : Fin k, IsEdgeExtension (pr _) (pr _) (y _ (S.ft e)) (y _ (S.fo e)) (Q e)) (hG : Glued pr y Q π i t J)
    (s : ∀ v, InertiaOfOpenSubgroup p Γ →* B v) (hsc : ∀ v, Continuous (s v))
    (hs : ∀ v σ, ((pr v (s v σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) (V : Subgroup π.ker)
    (hV : IsOpen (V : Set π.ker)) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ InertiaOfOpenSubgroup p Γ ∧
      ∀ σ : InertiaOfOpenSubgroup p Γ, (σ : padicInertiaSubgroup p) ∈ H →
        (∀ v (f : π.ker), ∃ u : V, ((u : π.ker) : E) = f * J v (s v σ) * (f : E)⁻¹ * (J 0 (s 0 σ))⁻¹) ∧
        ∀ l : V → ℤ_[p], IsHom p ⊤ l → (∀ v (d : (pr v).ker) (f : π.ker) (h : f * i v d * f⁻¹ ∈ V), l ⟨_, h⟩ = 0) →
          ∀ (z : π.ker) (u : V), (u : π.ker) = z⁻¹ * MulAut.conjNormal (J 0 (s 0 σ)) z → l u = 0 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hG.1
  have hJ := hG.2.2.2.2.1
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (show ((1 : π.ker) : E) ∈ U from (hUV ▸ V.one_mem : (1 : π.ker) ∈ Subtype.val ⁻¹' U))
  have hOV : ∀ f : π.ker, (f : E) ∈ O.toSubgroup → f ∈ V := fun f hf => by
    have : f ∈ Subtype.val ⁻¹' U := hO hf
    rwa [hUV] at this
  have hOn : O.toSubgroup.Normal := O.isNormal'
  choose G hGo hGe using fun e => exists_open_small_edge_elements (hE e) (hpr _) (O.toSubgroup.comap (J _)) (O.isOpen.preimage (hJ _).1)
  let W : Subgroup (InertiaOfOpenSubgroup p Γ) :=
    (⨅ v, O.toSubgroup.comap ((J v).comp (s v))) ⊓ ⨅ e, (G e).comap ((pr 0).comp (s 0))
  have hWo : IsOpen (W : Set (InertiaOfOpenSubgroup p Γ)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf, Subgroup.coe_iInf]
    exact (isOpen_iInter_of_finite fun v => O.isOpen.preimage ((hJ v).1.comp (hsc v))).inter
      (isOpen_iInter_of_finite fun e => (hGo e).preimage ((hpr 0).comp (hsc 0)))
  refine ⟨W.map (InertiaOfOpenSubgroup p Γ).subtype, ?_, Subgroup.map_subtype_le W, fun σ hσ => ?_⟩
  · rw [Subgroup.coe_map]
    exact (InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ).isOpenMap_subtype_val _ hWo
  have hW : σ ∈ W := (Subgroup.mem_map_iff_mem (InertiaOfOpenSubgroup p Γ).subtype_injective).1 hσ
  have h1 : ∀ v, pr v (s v σ) = pr 0 (s 0 σ) := fun v => Subtype.ext ((hs v σ).trans (hs 0 σ).symm)
  have h2 : ∀ v, J v (s v σ) ∈ O.toSubgroup := fun v => Subgroup.mem_iInf.1 hW.1 v
  refine ⟨fun v f => ?_, fun l hl h0 z u hu => ?_⟩
  · have hk : f * J v (s v σ) * (f : E)⁻¹ * (J 0 (s 0 σ))⁻¹ ∈ π.ker := by
      have : π f = 1 := f.2
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv, this, (hJ _).2.1, h1]
      group
    exact ⟨⟨⟨_, hk⟩, hOV _ (O.toSubgroup.mul_mem (hOn.conj_mem _ (h2 v) _) (O.toSubgroup.inv_mem (h2 0)))⟩, rfl⟩
  refine character_eq_zero_of_kills_normal_set V hV l hl {x | ∃ (v : Fin (S.r + 1)) (d : (pr v).ker), J v d ∈ O.toSubgroup ∧ i v d = x} ?_ u
    fun N hN hNo hT => ?_
  · rintro _ ⟨v, d, hd, rfl⟩ f
    have h : f * i v d * f⁻¹ ∈ V := hOV _ (hOn.conj_mem _ ((hJ v).2.2 d ▸ hd) (f : E))
    exact ⟨h, h0 v d f h⟩
  · rw [hu]
    exact inv_mul_conjNormal_mem_near_one hG O.toSubgroup hOn N hNo (fun v d hd => hT ⟨v, d, hd, rfl⟩) _ (fun v => s v σ) h1 h2
      (fun e => hGe e _ (Subgroup.mem_iInf.1 hW.2 e)) z

theorem cusp_lift_eq_conj_vertex_element {D F : Type} [Group D] [TopologicalSpace D] [CompactSpace D] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [T2Space F] (i : D →* F) (hi : Continuous i) (d : D) (x : F) (hx : IsConj (i d) x)
    (V : Subgroup F) (z : F) (hz : IsLift V x z) : ∃ (f : F) (d' : D), z = f * i d' * f⁻¹ := by
  obtain ⟨f, rfl⟩ := isConj_iff.1 hx
  obtain ⟨t, ht⟩ := hz
  have h1 : z ∈ Cyc (t * (f * i d * f⁻¹) * t⁻¹) := (ht ▸ CuspGroups₂.grp_self z : z ∈ _ ⊓ V).1
  let κ : D →* F := (MulAut.conj (t * f)).toMonoidHom.comp i
  have hc : IsClosed (κ.range : Set F) :=
    (isCompact_range ((continuous_const.mul hi).mul continuous_const)).isClosed
  obtain ⟨d', hd⟩ := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem (H := κ.range) ⟨d, by
    show t * f * i d * (t * f)⁻¹ = _
    group⟩) hc h1
  exact ⟨t * f, d', hd.symm⟩

end
end AbsoluteGrothendieck.NodalDataConverse
