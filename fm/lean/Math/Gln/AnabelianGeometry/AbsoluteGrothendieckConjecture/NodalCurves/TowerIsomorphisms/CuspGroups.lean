import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {z y : Fin n → F}

theorem is_max (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β z) {j : Fin n} {w : F} (hy : ConjCyc w (z j)) :
    MaxCyc w := by
  obtain ⟨t, ht⟩ := conjCyc_symm₂ hy
  exact ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq ht (maxCyc_conj_of_maxCyc t ((cuspDifferenceLowersWeight_holds₂ p hp F g n α β z hP hM).1 j))

theorem is_exp (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β z) (hy : ∀ j : Fin n, ConjCyc (y j) (z j))
    {j1 j2 : Fin n} {a b : ℤ_[p]} {A B : F} (h1 : IsPadicPower₄ p (y j1) a A) (h2 : IsPadicPower₄ p (y j2) b B) (hc : IsConj A B)
    (hA : A ≠ 1) : j1 = j2 ∧ a = b := by
  have hm := is_max hp hP hM (hy j1)
  choose t ht using hy
  obtain ⟨s, rfl⟩ := isConj_iff.1 hc
  have m1 : t j1 * A * (t j1)⁻¹ ∈ Cyc (z j1) := ht j1 ▸ conj_mem_cyc_conj_of_mem₂ _ (power_mem_aux h1)
  have m2 : t j2 * (s * A * s⁻¹) * (t j2)⁻¹ ∈ Cyc (z j2) := ht j2 ▸ conj_mem_cyc_conj_of_mem₂ _ (power_mem_aux h2)
  obtain ⟨rfl, -⟩ := (cuspDifferenceLowersWeight_holds₂ p hp F g n α β z hP hM).2.2 j1 j2 (t j2 * s * (t j1)⁻¹) _
    (fun h => hA (by simpa using h)) m1 (by convert m2 using 1; group)
  have hs : s ∈ Cyc (y j1) :=
    (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β z hP hM).2.1 (y j1) s A hm hA (power_mem_aux h1) (power_mem_aux h2)
  rw [as_comm hP hs (power_mem_aux h1), mul_inv_cancel_right] at h2
  exact ⟨rfl, padicPower_exponent_injective hP hM hm.1 h1 h2⟩

theorem is_keep {F' : Type} [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    (φ : F ≃* F') (hφ : Continuous φ) {a x : F} {a' x' f : F'} {u : ℤ_[p]} (ha : MaxCyc a) (hx : Cyc x = Cyc a)
    (hx' : Cyc x' = Cyc a') (h : IsPadicPower₄ p a' u (f⁻¹ * φ a * f)) (d : F) : d ∈ Cyc x ↔ φ d ∈ Cyc (f * x' * f⁻¹) := by
  have h1 : φ a ∈ Cyc (f * a' * f⁻¹) := by
    have := conj_mem_cyc_conj_of_mem₂ f (power_mem_aux h)
    rwa [show f * (f⁻¹ * φ a * f) * f⁻¹ = φ a by group] at this
  have h2 := le_antisymm (grp_le_of_mem h1) ((as_max φ hφ ha).2 _ (grp_le_of_mem h1))
  rw [hx, cyc_conj_eq_cyc_conj f hx', ← h2]
  refine ⟨grp_map_mem (φ : F →* F') hφ, fun h3 => ?_⟩
  simpa using grp_map_mem (φ.symm : F' →* F) (as_symm_cont φ hφ) h3
end

section
variable {F E G : Type} [Group F] [Group E] [Group G] {ι : F →* E} {pr : E →* G}

theorem is_kap (hi : Function.Injective ι) (hr : ι.range = pr.ker) (e : E) :
    ∃ κ : F ≃* F, ∀ d : F, ι (κ d) = e * ι d * e⁻¹ := by
  have : ι.range.Normal := hr ▸ inferInstance
  refine ⟨((MonoidHom.ofInjective hi).trans (MulAut.conjNormal e)).trans (MonoidHom.ofInjective hi).symm,
    fun d => ?_⟩
  rw [MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm]
  rfl

theorem is_open [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hc : Continuous pr) (ho : IsOpen (pr.range : Set G)) (U : Subgroup E)
    (hU : IsOpen (U : Set E)) : IsOpen (U.map pr : Set G) := by
  have h0 : Finite (E ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have h1 : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have h2 : (U.map pr.rangeRestrict).FiniteIndex :=
    ⟨fun h => h1.1 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd U pr.rangeRestrict_surjective))⟩
  have h3 : IsClosed (U.map pr.rangeRestrict : Set pr.range) :=
    ((U.isClosed_of_isOpen hU).isCompact.image (f := pr.rangeRestrict) (hc.subtype_mk _)).isClosed
  have h5 : IsOpen (U.map pr.rangeRestrict : Set pr.range) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ h3
  have h4 := ho.isOpenMap_subtype_val _ h5
  convert h4 using 1
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨e, he, rfl⟩

theorem exists_open_subgroup_lifts_fix_pair [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hc : Continuous pr) (ho : IsOpen (pr.range : Set G)) {K : Type} [Field K]
    (Φ : E →* RingAut K) (h : ∀ z : K, IsOpen {e : E | Φ e z = z}) (z1 z2 : K) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ τ ∈ U, ∃ e : E, pr e = τ ∧ Φ e z1 = z1 ∧ Φ e z2 = z2 := by
  refine ⟨_, is_open hc ho ((MulAction.stabilizer (RingAut K) z1).comap Φ ⊓
    (MulAction.stabilizer (RingAut K) z2).comap Φ) ((h z1).inter (h z2)), ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, rfl, he.1, he.2⟩
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
