import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Eigenforms.ProPFactorization
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.FieldAction.OpenNormalSubgroup

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {U : Subgroup π.ker}

theorem exists_isOpen_subgroup_inter_ker_eq (hU : IsOpen (U : Set π.ker)) :
    ∃ EU : Subgroup E, IsOpen (EU : Set E) ∧ ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U := by
  obtain ⟨A, hA, hA'⟩ := isOpen_induced_iff.1 hU
  have h2 : ∀ u : π.ker, (u : E) ∈ A ↔ u ∈ U := fun u => Set.ext_iff.1 hA' u
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hA ((h2 1).2 U.one_mem)
  have := N.isNormal'
  refine ⟨U.map π.ker.subtype ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen, fun f => ⟨fun h => ?_,
    fun h => Subgroup.mem_sup_left ⟨f, h, rfl⟩⟩⟩
  have h1 : (f : E) ∈ ((U.map π.ker.subtype ⊔ N.toSubgroup : Subgroup E) : Set E) := h
  rw [Subgroup.mul_normal] at h1
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, e⟩ := h1
  have e1 : ((u⁻¹ * f : π.ker) : E) = v := by
    have e2 : (u : E) * v = f := e
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← e2, inv_mul_cancel_left]
  have h3 : u⁻¹ * f ∈ U := (h2 _).1 (e1 ▸ hN hv)
  simpa using U.mul_mem hu h3

theorem isOpen_range_proj_of_isOpen (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π) {EU : Subgroup E}
    (hE : IsOpen (EU : Set E)) : IsOpen ((FieldAction₂.subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p)) := by
  have h := FieldAction₂.ac_open p (EU := ⊤) hπ hE le_top isOpen_univ (by
    convert hΓ using 2
    refine le_antisymm ?_ fun σ hσ => ?_
    · rintro _ ⟨e, rfl⟩
      exact (π e).2
    · obtain ⟨e, he⟩ := hs ⟨σ, hσ⟩
      exact ⟨⟨e, trivial⟩, congrArg Subtype.val he⟩)
  rwa [FieldAction₂.subgroupGaloisProjection, ← MonoidHom.map_range, Subgroup.range_subtype]

theorem cuspElement_map_eq_zero {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F} [V.Normal]
    {w : F → ℂ_[p]} (ha : ∀ u ∈ V, ∀ v ∈ V, w (u * v) = w u + w v) {M : ℕ} (hM : 0 < M) (t z : F)
    (h1 : t * z ^ M * t⁻¹ ∈ V) (h2 : w (t * z ^ M * t⁻¹) = 0) : ∃ _ : cu V t z ∈ V, w (cu V t z) = 0 := by
  have h0 : cu V t z ∈ V := V.pow_relIndex_mem (Subgroup.mem_zpowers _)
  refine ⟨h0, ?_⟩
  have a1 : ∀ u v : V, w (u * v : V) = w u + w v := fun u v => ha _ u.2 _ v.2
  have e1 := ad_pow (w := fun u : V => w u) a1 ⟨_, h0⟩ M
  have e2 := ad_pow (w := fun u : V => w u) a1 ⟨_, h1⟩ (V.relIndex (Subgroup.zpowers (t * z * t⁻¹)))
  simp only [SubmonoidClass.coe_pow] at e1 e2
  rw [h2, mul_zero, ← conj_pow, ← pow_mul, mul_comm, pow_mul] at e2
  have e3 : (M : ℂ_[p]) * w (cu V t z) = 0 := e1.symm.trans e2
  exact (mul_eq_zero.1 e3).resolve_left (Nat.cast_ne_zero.2 hM.ne')

theorem nu_comap {K L : Type} [Field K] [Field L] (i : K →+* L) (O : ValuationSubring L) (z : K) :
    z ∈ (O.comap i).nonunits ↔ i z ∈ O.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
