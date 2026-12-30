import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtensionWeights.SmallInertiaSubgroup

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)}
def isClosedSurjectiveEdgeSubgroup {E1 E2 : Type} [Group E1] [TopologicalSpace E1] [Group E2] [TopologicalSpace E2]
    (pr1 : E1 →* Γ) (pr2 : E2 →* Γ) (Q : Subgroup (E1 × E2)) : Prop :=
  IsClosed (Q : Set (E1 × E2)) ∧ (∀ η ∈ Q, pr1 η.1 = pr2 η.2) ∧ ∀ σ : Γ, ∃ η ∈ Q, pr1 η.1 = σ

theorem exists_open_subgroup_lifts_to_edge {E1 E2 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1] [CompactSpace E1] [Group E2]
    [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] {pr1 : E1 →* Γ} {pr2 : E2 →* Γ}
    {Q : Subgroup (E1 × E2)} (h : isClosedSurjectiveEdgeSubgroup pr1 pr2 Q) (hc : Continuous pr1) (W : Subgroup E1)
    (hW : IsOpen (W : Set E1)) : ∃ G : Subgroup Γ, IsOpen (G : Set Γ) ∧
      ∀ σ ∈ G, ∃ η ∈ Q, pr1 η.1 = σ ∧ pr2 η.2 = σ ∧ η.1 ∈ W := by
  obtain ⟨h1, h2, h3⟩ := h
  have : CompactSpace Q := isCompact_iff_compactSpace.1 h1.isCompact
  let a : Q →* E1 := (MonoidHom.fst E1 E2).comp Q.subtype
  have ha : Continuous a := continuous_fst.comp continuous_subtype_val
  have hWo : IsOpen ((W.comap a : Subgroup Q) : Set Q) := hW.preimage ha
  have := (W.comap a).quotient_finite_of_isOpen hWo
  have : (W.comap a).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hs : Function.Surjective (pr1.comp a) := fun σ => by
    obtain ⟨η, hη, e⟩ := h3 σ
    exact ⟨⟨η, hη⟩, e⟩
  have : ((W.comap a).map (pr1.comp a)).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd _ hs)⟩
  refine ⟨(W.comap a).map (pr1.comp a), Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact (((W.comap a).isClosed_of_isOpen hWo).isCompact.image (hc.comp ha)).isClosed
  · rintro _ ⟨η, hη, rfl⟩
    exact ⟨η, η.2, rfl, (h2 η η.2).symm, hη⟩

end
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {k n : ℕ} {S : NodalGraphShape k n} {B : Fin (S.r + 1) → Type}
  [∀ v : Fin (S.r + 1), Group (B v)] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  {pr : ∀ v : Fin (S.r + 1), B v →* Γ} {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker}
  {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ} {i : ∀ v : Fin (S.r + 1), (pr v).ker →* π.ker} {t : Fin k → π.ker}
  {J : ∀ v : Fin (S.r + 1), B v →* E}
  [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
  [∀ v : Fin (S.r + 1), T2Space (B v)] [∀ v : Fin (S.r + 1), TotallyDisconnectedSpace (B v)]

theorem exists_small_inertia_subgroup_killed (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hpr : ∀ v, Continuous (pr v))
    (hE : ∀ e : Fin k, isClosedSurjectiveEdgeSubgroup (pr _) (pr _) (Q e)) (hG : Glued pr y Q π i t J)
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
  choose G hGo hGe using fun e => exists_open_subgroup_lifts_to_edge (hE e) (hpr _) (O.toSubgroup.comap (J _)) (O.isOpen.preimage (hJ _).1)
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

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
