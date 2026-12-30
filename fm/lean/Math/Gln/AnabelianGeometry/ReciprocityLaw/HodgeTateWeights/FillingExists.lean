import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open AbsoluteGrothendieck AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

namespace Filling

section surface
variable {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}

private theorem presentation_iff : IsSurfacePresentation a b c ↔ PreAll a b c := by
  simp only [IsSurfacePresentation, funext_iff]
  rfl

theorem pow_six_ne_one (h : PreAll a b c) (hg : 2 < 2 * g + n) (i : Fin n) : c i ^ 6 ≠ 1 := by
  suffices ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (a' b' : Fin g → Q) (c' : Fin n → Q),
      CuspedSurfaceGroupWeights.rel a' b' c' = 1 ∧ c' i ^ 6 ≠ 1 by
    obtain ⟨Q, _, _, a', b', c', hr, hi⟩ := this
    obtain ⟨t, ⟨-, -, -, ht⟩, -⟩ := h.2 Q a' b' c' hr
    exact fun e => hi (by rw [← ht, ← map_pow, e, map_one])
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by have := i.2; omega
  · obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    obtain ⟨r, s, h⟩ : ∃ r s : DihedralGroup 5, (r * s * r⁻¹ * s⁻¹)⁻¹ ^ 6 ≠ 1 :=
      ⟨.r 1, .sr 0, by decide⟩
    exact ⟨_, _, inferInstance, Fin.cons r 1, Fin.cons s 1, fun _ => (r * s * r⁻¹ * s⁻¹)⁻¹,
      by simp [CuspedSurfaceGroupWeights.rel, mul_assoc], h⟩
  · have := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨z, h⟩ : ∃ z : Multiplicative (ZMod 5), z ^ 6 ≠ 1 := ⟨.ofAdd 1, by decide⟩
    exact ⟨Multiplicative (ZMod 5), inferInstance, inferInstance, 1, 1,
      Pi.mulSingle i z / Pi.mulSingle j z, by simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn],
      by simpa [hj.symm] using h⟩

variable [IsTopologicalGroup G] {U : Subgroup G} {m : ℕ} {base : Fin m → Fin n} {t : Fin m → G}

theorem four_mul_card_cusps_le [hU : U.Normal] [Finite (G ⧸ U)] (h : ListsCuspDoubleCosets c U base t)
    (h6 : ∀ i, c i ^ 6 ∉ U) : m * 4 ≤ n * U.index := by
  suffices Function.Injective fun p : Fin m × Fin 4 =>
      (base p.1, ((t p.1 * c (base p.1) ^ (p.2 : ℤ) : G) : G ⧸ U)) by
    simpa [Subgroup.index] using Nat.card_le_card_of_injective _ this
  rintro ⟨j, k⟩ ⟨j', k'⟩ e
  obtain ⟨hb, e⟩ := Prod.ext_iff.1 e
  dsimp only at hb e
  rw [← hb] at e
  obtain rfl : j = j' := (h (base j) (t j * c (base j) ^ (k : ℤ))).unique
    ⟨rfl, 1, one_mem _, _, zpow_mem (self_mem_procyclic _) k, by rw [one_mul]⟩
    ⟨hb.symm, _, QuotientGroup.eq_iff_div_mem.1 e, _, zpow_mem (self_mem_procyclic _) k',
      by rw [mul_assoc, div_mul_cancel]⟩
  have hk : c (base j) ^ ((k' : ℤ) - k) ∈ U := by
    convert QuotientGroup.eq.1 e using 1
    group
  obtain rfl | ⟨d, hd⟩ := (by decide : ∀ k k' : Fin 4, k = k' ∨ (k' : ℤ) - k ∣ 6) k k'
  · rfl
  · exact (h6 (base j) (by rw [← zpow_ofNat, hd, zpow_mul]; exact zpow_mem hk d)).elim

def cuspElements (c : Fin n → G) (U : Subgroup G) : Set U :=
  {u | ∃ i d, (u : G) ∈ Cyc (d * c i * d⁻¹)}

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem cuspElements_subset_iff (hU : IsOpen (U : Set G)) (h : ListsCuspDoubleCosets c U base t) {y : Fin m → U}
    (hy : CurveGroupType.IsConjCuspElements c U base t y) (M : Subgroup U) [hM : M.Normal] (hc : IsClosed (M : Set U)) :
    cuspElements c U ⊆ M ↔ ∀ j, y j ∈ M := by
  have key (j) : y j ∈ M ↔ ⟨_, cu_mem_of_isOpen hU (t j) (c (base j))⟩ ∈ M := by
    obtain ⟨u, hu⟩ := hy j
    rw [show y j = u * ⟨_, cu_mem_of_isOpen hU (t j) (c (base j))⟩ * u⁻¹ from Subtype.ext hu,
      hM.mem_comm_iff, inv_mul_cancel_left]
  refine ⟨fun H j => (key j).2 (H ⟨base j, t j, pow_mem (self_mem_procyclic _) _⟩), ?_⟩
  rintro H u ⟨i, d, hu⟩
  obtain ⟨j, ⟨rfl, v, hv, z, hz, rfl⟩, -⟩ := h i d
  lift v to U using hv
  suffices v⁻¹ * u * v ∈ M by rwa [hM.mem_comm_iff, mul_inv_cancel_left] at this
  have hle : Cyc (cu U (t j) (c (base j))) ≤ M.map U.subtype :=
    procyclic_le_of_isClosed₄ ((U.isClosed_of_isOpen hU).isClosedMap_subtype_val _ hc) ⟨_, (key j).1 (H j), rfl⟩
  refine (Subgroup.mem_map_iff_mem U.subtype_injective).1 (hle ?_)
  rw [procyclic_cuspElement_eq_inf hU, Subgroup.mem_inf]
  refine ⟨?_, (v⁻¹ * u * v).2⟩
  rw [CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc] at hu ⊢
  simpa [mul_assoc] using mul_mem (mul_mem hz hu) (inv_mem hz)

theorem exists_presentation (h : PreAll a b c) (hg : 2 < 2 * g + n) [U.Normal]
    (hU : IsOpen (U : Set G)) (h6 : ∀ i, c i ^ 6 ∉ U) :
    ∃ (g' m : ℕ) (a' b' : Fin g' → U) (y : Fin m → U), 2 ≤ g' ∧ PreAll a' b' y ∧
      ∀ M : Subgroup U, M.Normal → IsClosed (M : Set U) →
        (cuspElements c U ⊆ M ↔ ∀ j, y j ∈ M) := by
  have := U.quotient_finite_of_isOpen hU
  have hd : 0 < U.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain ⟨a', b', h', -⟩ := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.openSubgroupIsSurfaceGroup_of_hasType CurveGroupType.openSubgroupHasType_holds G g a b U (by omega)
      (Subsingleton.elim c (ClosedSurfaceTowers.nil G) ▸ h) hU
    exact ⟨_, 0, a', b', _, Nat.succ_le_succ (Nat.mul_pos hd (by omega)), h',
      by simp [cuspElements]⟩
  obtain ⟨m, base, t, hl⟩ := ProfiniteSurfaceGroupLocal.ProPQuotientSignature.exists_lst_of_isOpen (x := c) hU
  obtain ⟨g', a', b', y, hy, h', hurwitz⟩ := CurveGroupType.openSubgroupHasType_holds G g n a b c U m base t hn h hU hl
  refine ⟨g', m, a', b', y, ?_, h', fun M _ => cuspElements_subset_iff hU hl hy M⟩
  have hm := four_mul_card_cusps_le hl h6
  zify at hm hd
  have := mul_pos hd (show 0 < 8 * (g : ℤ) - 8 + 3 * n by omega)
  have : 1 < (g' : ℤ) := by linarith
  omega

theorem presentation_of_kill {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (h : PreAll a b c) {q : G →* Q}
    (hq : CurveGroupType.Kill (Set.range c) q) :
    ∃ y : Fin 0 → Q, IsSurfacePresentation (q ∘ a) (q ∘ b) y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 0 + k := ⟨n, by omega⟩
  have hs : Function.Surjective (Fin.natAdd 0 : Fin k → _) :=
    fun i => ⟨i.cast (zero_add k), by simp⟩
  rw [← hs.range_comp] at hq
  exact ⟨_, presentation_iff.2 (CurveGroupType.quotientByCuspInertia_holds G Q g 0 k a b c q h hq)⟩

end surface

variable {K : Type} [Field K] {X : Extension K}

theorem exists_filling (hX : X.IsHyperbolic) (Y : X.Level) :
    ∃ X' : Extension Y.L, Nonempty (Y.Filling X') := by
  have : IsTopologicalGroup Y.R := Y.toExtension.isTopologicalGroup
  have : CompactSpace Y.R := Y.toExtension.compact
  let S := Subgroup.closure {r : Y.R | (r : X.E) ∈ X.cuspidal}
  have : S.Normal := ⟨fun _ hx r => (Subgroup.closure_le (S.comap (MulAut.conj r).toMonoidHom)).2
    (fun x h => Subgroup.subset_closure (hX.conj_mem r x h)) hx⟩
  have := S.is_normal_topologicalClosure
  have hc := S.isClosed_topologicalClosure
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ hc
  have hle : S.topologicalClosure ≤ Y.proj.ker := by
    refine S.topologicalClosure_minimal ((Subgroup.closure_le _).2 ?_) Y.toExtension.isClosed_Δ
    rintro r ⟨I, hI, hr⟩
    obtain ⟨_, _, -, _, _, c, -, e⟩ := hX.type
    obtain ⟨i, d, rfl⟩ := e.le hI
    exact (Y.mem_ker_proj r).2 (procyclic_le_of_isClosed₄ X.isClosed_Δ (d * c i * d⁻¹).2 hr)
  exact ⟨{
    E := Y.R ⧸ S.topologicalClosure
    proj := QuotientGroup.lift _ Y.proj hle
    continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 Y.continuous_proj
    surjective := QuotientGroup.lift_surjective_of_surjective _ _ Y.surjective _
    cuspGroups := ∅ }, ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk,
    QuotientGroup.mk'_surjective _, fun _ => rfl,
    congrArg SetLike.coe (QuotientGroup.ker_mk' S.topologicalClosure), rfl⟩⟩

theorem exists_kill {Y : X.Level} {X' : Extension Y.L} (F : Y.Filling X') {m : ℕ}
    (y : Fin m → Y.R.toSubgroup.subgroupOf X.Δ)
    (hy : ∀ M : Subgroup (Y.R.toSubgroup.subgroupOf X.Δ), M.Normal → IsClosed M.carrier →
      ((∀ u, u.1.1 ∈ X.cuspidal → u ∈ M) ↔ ∀ j, y j ∈ M)) :
    ∃ q : _ →* X'.Δ, CurveGroupType.Kill (Set.range y) q := by
  let U := Y.R.toSubgroup.subgroupOf X.Δ
  have : CompactSpace U :=
    isCompact_iff_compactSpace.1 (Y.R.isClosed.preimage continuous_subtype_val).isCompact
  have hΔ (r : Y.R) : F.map r ∈ X'.Δ ↔ (r : X.E) ∈ X.Δ :=
    (F.proj_map r).congr_left.trans (Y.mem_ker_proj r)
  let i : U →* X.E := X.Δ.subtype.comp U.subtype
  have hi : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  let q : U →* X'.Δ :=
    (F.map.comp (i.codRestrict Y.R fun u => u.2)).codRestrict _ fun u => (hΔ _).2 u.1.2
  have hq : Continuous q := (F.continuous.comp (hi.subtype_mk _)).subtype_mk _
  refine ⟨q, hq, ?_, ?_, fun P _ _ t ht h1 u hu => ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := F.surjective x
    exact ⟨⟨⟨r, (hΔ r).1 hx⟩, r.2⟩, rfl⟩
  · exact Set.forall_mem_range.2 ((hy q.ker inferInstance (isClosed_singleton.preimage hq)).1
      fun u hu => Subtype.ext (map_cuspidal F _ hu))
  · have hker := (hy t.ker inferInstance (ht.isClosed_fiber 1)).2 fun j => h1 _ ⟨j, rfl⟩
    obtain ⟨v, hv, e⟩ := mem_of_map_eq_one F (t.ker.map i) (hi.isClosedMap _ (ht.isClosed_fiber 1))
      (fun r hr => ⟨⟨⟨r, (hΔ r).1 (map_cuspidal F r hr ▸ one_mem _)⟩, r.2⟩, hker _ hr, rfl⟩)
      ⟨i u, u.2⟩ (congrArg Subtype.val hu)
    obtain rfl : v = u := Subtype.ext (Subtype.ext e)
    exact hv

theorem coe_mem_cyc (x z : X.Δ) : (x : X.E) ∈ Cyc (z : X.E) ↔ x ∈ Cyc z := by
  refine Iff.trans ?_ (closure_subtype (x := x) (s := Subgroup.zpowers z)).symm
  rw [Cyc, ← X.Δ.subtype_apply z, ← MonoidHom.map_zpowers]
  rfl

end Filling

open Filling in
theorem fillingsExist : FillingsExist := by
  intro K _ _ X hX R
  obtain ⟨g, n, hg, a, b, c, h, hc⟩ := hX.type
  rw [presentation_iff] at h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (R.isOpen.sdiff (Set.finite_range fun i => ((c i ^ 6 : X.Δ) : X.E)).isClosed)
    ⟨one_mem R, fun ⟨i, e⟩ => pow_six_ne_one h hg i (Subtype.ext e)⟩
  obtain ⟨Y, hY⟩ := X.exists_level N.toOpenSubgroup
  obtain ⟨X', ⟨F⟩⟩ := exists_filling hX Y
  refine ⟨Y, X', fun x hx => (hN (hY.le hx)).1, ⟨F⟩, ?_⟩
  have : Y.R.toSubgroup.Normal := hY ▸ N.isNormal'
  let U := Y.R.toSubgroup.subgroupOf X.Δ
  have hU : IsOpen (U : Set X.Δ) := Y.R.isOpen.preimage continuous_subtype_val
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨g', m, a', b', y, hg', h', hy⟩ := exists_presentation h hg hU
    fun i hi => (hN (hY.le hi)).2 ⟨i, rfl⟩
  have hcusp : cuspElements c U = {u | u.1.1 ∈ X.cuspidal} := by
    ext u
    refine ⟨fun ⟨i, d, hu⟩ => ⟨_, hc.ge ⟨i, d, rfl⟩, (coe_mem_cyc _ _).2 hu⟩, fun ⟨I, hI, hu⟩ => ?_⟩
    obtain ⟨i, d, rfl⟩ := hc.le hI
    exact ⟨i, d, (coe_mem_cyc _ _).1 hu⟩
  rw [hcusp] at hy
  obtain ⟨q, hq⟩ := exists_kill F y hy
  obtain ⟨z, hz⟩ := presentation_of_kill h' hq
  exact ⟨g', hg', _, _, z, hz, by simp [F.cuspGroups]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
