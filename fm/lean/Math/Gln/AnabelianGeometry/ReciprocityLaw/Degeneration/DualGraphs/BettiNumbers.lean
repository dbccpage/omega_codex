import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.DoubleCosetsCharacters
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.SurfaceGroups.ProfiniteMaps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
open Subgroup DoubleCoset Module AbsoluteGrothendieck Weights.Filling
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll ListsCuspDoubleCosets)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

variable {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {k : F →* G} {g n m : ℕ}
  {a b : Fin g → F} {c : Fin n → F} {base : Fin m → Fin n} {t : Fin m → F}

theorem map_cyc (hk : Continuous k) (x : F) : (Cyc x).map k = Cyc (k x) := by
  rw [Cyc, map_topologicalClosure hk, k.map_zpowers, Cyc]

theorem ncard_cusps (hk : Continuous k) {U : Subgroup G} (h : ListsCuspDoubleCosets c (U.comap k) base t) :
    (cusps U k.range fun i => Cyc (k (c i))).ncard = m := by
  replace h (i z) : ∃! s, base s = i ∧ k z ∈ doubleCoset (k (t s)) U (Cyc (k (c i))) := by
    simp only [← map_cyc hk, apply_mem_doubleCoset]
    simpa only [mem_doubleCoset, SetLike.mem_coe] using h i z
  have e : (cusps U k.range fun i => Cyc (k (c i))) =
      Set.range fun s => (base s, doubleCoset (k (t s)) U (Cyc (k (c (base s))))) := by
    refine subset_antisymm ?_ (Set.range_subset_iff.2 fun s => ⟨_, ⟨t s, rfl⟩, rfl⟩)
    rintro ⟨i, T⟩ ⟨_, ⟨z, rfl⟩, e⟩
    obtain ⟨s, ⟨rfl, hs⟩, -⟩ := h i z
    exact ⟨s, Prod.ext rfl (e.trans (doubleCoset_eq_of_mem hs)).symm⟩
  rw [e, Set.ncard_range_of_injective fun s s' e => ?_, Nat.card_fin]
  obtain ⟨hb, e⟩ := Prod.mk.inj e
  rw [← hb] at e
  exact (h (base s) (t s)).unique ⟨rfl, mem_doubleCoset_self ..⟩
    ⟨hb.symm, e.le (mem_doubleCoset_self ..)⟩

omit [IsTopologicalGroup F] [CompactSpace F] in
theorem mem_homs_top {ℓ : ℕ} [Fact ℓ.Prime] {S : Set F} {φ : F → ℚ_[ℓ]} :
    φ ∈ homs ℚ_[ℓ] ⊤ S ↔ Continuous φ ∧ (∀ x y, φ (x * y) = φ x + φ y) ∧ ∀ x ∈ S, φ x = 0 :=
  and_congr continuousOn_univ (by simp)

variable [T2Space F] [TotallyDisconnectedSpace F]

theorem finrank_homs_top (ℓ : ℕ) [Fact ℓ.Prime] (h : PreAll a b c) :
    finrank ℚ_[ℓ] (homs ℚ_[ℓ] ⊤ (Set.range c)) = 2 * g := by
  let values : homs ℚ_[ℓ] ⊤ (Set.range c) →ₗ[ℚ_[ℓ]] Fin g ⊕ Fin g → ℚ_[ℓ] :=
    .pi fun i => .proj (Sum.elim a b i) ∘ₗ Submodule.subtype _
  have ker : LinearMap.ker values = ⊥ := LinearMap.ker_eq_bot'.2 fun φ e => by
    obtain ⟨hc, ha, h0⟩ := mem_homs_top.1 φ.2
    let H := (MonoidHom.mk' (fun x => Multiplicative.ofAdd (φ.1 x)) ha).ker
    have dense : H.topologicalClosure = ⊤ := Layers.Cusps.topologicalClosure_eq_top (a := a) (b := b)
      (c := c) (by simp only [IsSurfacePresentation, funext_iff]; exact h)
      (fun i => congrFun e (.inl i)) (fun i => congrFun e (.inr i)) fun i => h0 _ ⟨i, rfl⟩
    exact Subtype.ext (funext fun x => H.topologicalClosure_minimal le_rfl
      ((isClosed_singleton (x := (0 : ℚ_[ℓ]))).preimage hc) (dense.ge (mem_top x)))
  have integral (v : Fin g ⊕ Fin g → ℤ_[ℓ]) : (fun i => (v i : ℚ_[ℓ])) ∈ LinearMap.range values := by
    have : T2Space (Multiplicative ℤ_[ℓ]) := inferInstanceAs (T2Space ℤ_[ℓ])
    obtain ⟨ψ, hψ, ha, hb, hc⟩ := ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_continuous_hom_of_rel_eq_one h (a := fun i => Multiplicative.ofAdd (v (.inl i)))
      (b := fun i => .ofAdd (v (.inr i))) (ξ := 1) (by simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn])
    exact ⟨⟨fun x => ((ψ x).toAdd : ℤ_[ℓ]), mem_homs_top.2 ⟨continuous_subtype_val.comp hψ, by simp,
      by simp [hc]⟩⟩, by ext (i | i) <;> simp [values, ha, hb]⟩
  have range : LinearMap.range values = ⊤ :=
    (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun i => by
      convert integral (Pi.single i 1) with j
      by_cases e : j = i <;> simp [e]
  rw [← LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker), range]
  simp [two_mul]

theorem exists_cover (h : PreAll a b c) (hg : 2 < 2 * g + n) {U : Subgroup F} (hU : IsOpen (U : Set F))
    (hl : ListsCuspDoubleCosets c U base t) : ∃ (g' : ℕ) (a' b' : Fin g' → U) (y : Fin m → U), CurveGroupType.IsConjCuspElements c U base t y ∧
      PreAll a' b' y ∧ 2 * (g' : ℤ) - 2 + m = U.index * (2 * (g : ℤ) - 2 + n) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun h => (base ⟨0, h⟩).elim0
    obtain ⟨a', b', h', -⟩ := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType CurveGroupType.openSubgroupHasType_holds F g a b U (by omega)
      (Subsingleton.elim c (ClosedSurfaceTowers.nil F) ▸ h) hU
    refine ⟨_, a', b', _, (·.elim0), h', ?_⟩
    push_cast [show 1 ≤ g by omega]
    ring
  · exact CurveGroupType.openSubgroupHasType_holds F g n a b c U m base t hn h hU hl

theorem hasSurfaceRanks [CompactSpace G] [TotallyDisconnectedSpace G] (q : ℕ) (h : PreAll a b c)
    (hg : 2 < 2 * g + n) (hk : Continuous k)
    (h0 : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ q → ∀ φ : k.ker → ℚ_[ℓ], Continuous φ →
      (∀ x y, φ (x * y) = φ x + φ y) → ∀ x, φ x = 0) :
    HasSurfaceRanks q k.range (fun i => Cyc (k (c i))) (2 * g + n - 2) := by
  intro U hU ℓ _ hℓ
  have ho : IsOpen (U.comap k : Set F) := hU.isOpen.preimage (hk.subtype_mk fun x => ⟨x, rfl⟩)
  have : CompactSpace (U.comap k) := isCompact_iff_compactSpace.1 (isClosed_of_isOpen _ ho).isCompact
  obtain ⟨m, base, t, hl⟩ := ProfiniteSurfaceGroupLocal.ProPQuotientSignature.exists_lst_of_isOpen (x := c) ho
  obtain ⟨g', a', b', y, hy, h', hurwitz⟩ := exists_cover h hg ho hl
  let r := k.comp (U.comap k).subtype
  have top : U.comap r = ⊤ := top_unique fun x _ => x.2
  have ker (φ : U.comap k → ℚ_[ℓ]) (hc : Continuous φ) (ha : ∀ x y, φ (x * y) = φ x + φ y) (x)
      (hx : x ∈ r.ker) : φ x = 0 :=
    h0 ℓ hℓ (φ ∘ inclusion (ker_le_comap k U)) (hc.comp (continuous_subtype_val.subtype_mk _))
      (by simp [ha]) ⟨x, hx⟩
  have mem (S φ) : φ ∈ homs ℚ_[ℓ] (U.comap r) S ↔
      Continuous φ ∧ (∀ x y, φ (x * y) = φ x + φ y) ∧ ∀ x ∈ S, φ x = 0 := by
    rw [top, mem_homs_top]
  obtain ⟨e, -⟩ := exists_pullback (A := ℚ_[ℓ]) (f := r) (U := U) (hk.comp continuous_subtype_val)
    (fun x hx => by obtain ⟨x, rfl⟩ := hU.le hx; exact ⟨⟨x, hx⟩, rfl⟩) (by simp [top])
    (conjugates k.range fun i => Cyc (k (c i))) fun φ h => ker φ ((mem ..).1 h).1 ((mem ..).1 h).2.1
  have conj (d i z) : z ∈ conjugate (k d) (Cyc (k (c i))) ↔ z ∈ (Cyc (d * c i * d⁻¹)).map k := by
    rw [map_cyc hk, map_mul, map_mul, map_inv, CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc, mem_conjugate]
  have filled : homs ℚ_[ℓ] (U.comap r) (r ⁻¹' conjugates k.range fun i => Cyc (k (c i))) =
      homs ℚ_[ℓ] ⊤ (Set.range y) := by
    ext φ
    rw [mem, mem_homs_top, Set.forall_mem_range]
    refine and_congr_right fun hc => and_congr_right fun ha => Iff.trans ?_
      (cuspElements_subset_iff ho hl hy (MonoidHom.mk' (fun x => Multiplicative.ofAdd (φ x)) ha).ker
        ((isClosed_singleton (x := (0 : ℚ_[ℓ]))).preimage hc))
    refine ⟨fun H x ⟨i, d, hx⟩ => H x ⟨i, _, ⟨d, rfl⟩, (conj ..).2 ⟨x, hx, rfl⟩⟩, ?_⟩
    rintro H x ⟨i, _, ⟨d, rfl⟩, hx⟩
    obtain ⟨z, hz, e⟩ := (conj ..).1 hx
    lift z to U.comap k using show k z ∈ U from e ▸ x.2
    rw [← mul_inv_cancel_left z x, ha, ker φ hc ha (z⁻¹ * x) (r.eq_iff.1 e.symm), add_zero]
    exact H ⟨i, d, hz⟩
  rw [e.finrank_eq, filled, finrank_homs_top ℓ h', ncard_cusps hk hl, ← index_comap]
  push_cast
  linarith

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.AtPlace
