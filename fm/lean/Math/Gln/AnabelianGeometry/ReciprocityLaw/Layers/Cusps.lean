import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Cusps

variable {G Q : Type} [Group G] [Group Q] {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}

theorem map_surfaceWord (f : G →* Q) :
    f (surfaceWord a b c) = surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) := by
  simp [surfaceWord, map_list_prod, Function.comp_def]

theorem prod_ofFn_zpow (x : Q) (k : Fin n → ℤ) :
    (List.ofFn fun i => x ^ k i).prod = x ^ ∑ i, k i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ, zpow_add]

variable [TopologicalSpace G]

theorem exists_hom_separating (h : IsSurfacePresentation a b c) (hgn : 2 < 2 * g + n)
    (i j : Fin n) : ∃ f : G →* Equiv.Perm (Fin 3),
      IsLocallyConstant f ∧ f (c i) ≠ 1 ∧ (j ≠ i → f (c j) = 1) := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : Equiv.Perm (Fin 3), x * y * x⁻¹ * y⁻¹ ≠ 1 :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  obtain ⟨a', b', k, hw, hi, hj⟩ : ∃ (a' b' : Fin g → Equiv.Perm (Fin 3)) (k : Fin n → ℤ),
      surfaceWord a' b' (fun l => (x * y * x⁻¹ * y⁻¹) ^ k l) = 1 ∧ k i = 1 ∧ (j ≠ i → k j = 0) := by
    simp only [surfaceWord, prod_ofFn_zpow]
    obtain _ | g := g
    · obtain ⟨l, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
      exact ⟨1, 1, Pi.single i 1 - Pi.single l 1, by simp, by simp [hi], fun h => by simp [h, hj]⟩
    · exact ⟨Fin.cons y 1, Fin.cons x 1, Pi.single i 1, by simp [mul_assoc], by simp,
        fun h => by simp [h]⟩
  obtain ⟨f, ⟨hf, -, -, hc⟩, -⟩ := h.2 _ _ _ _ hw
  have hc : ∀ l, f (c l) = (x * y * x⁻¹ * y⁻¹) ^ k l := congrFun hc
  exact ⟨f, hf, by rwa [hc, hi, zpow_one], fun h => by rw [hc, hj h, zpow_zero]⟩

variable [IsTopologicalGroup G]

theorem mem_closure_zpowers (x : G) : x ∈ (Subgroup.zpowers x).topologicalClosure :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem closure_zpowers_le {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : G} (hx : x ∈ H) :
    (Subgroup.zpowers x).topologicalClosure ≤ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 hx) hH

theorem conj_mem_of_mem_closure_zpowers {H : Subgroup G} (hH : IsClosed (H : Set G)) {e x y : G}
    (hx : e * x * e⁻¹ ∈ H) (hy : y ∈ (Subgroup.zpowers x).topologicalClosure) : e * y * e⁻¹ ∈ H :=
  closure_zpowers_le (H := H.comap (MulAut.conj e).toMonoidHom)
    (hH.preimage (f := fun y => e * y * e⁻¹) (by fun_prop)) hx hy

variable [CompactSpace G]

theorem inv_conj_mem {S : Set G} (hS : IsClosed S) {e : G} (he : ∀ x ∈ S, e * x * e⁻¹ ∈ S) {x : G}
    (hx : x ∈ S) : e⁻¹ * x * e ∈ S := by
  have hc : IsClosed {d : G | d * x * d⁻¹ ∈ S} := hS.preimage (by fun_prop)
  have hp (m : ℕ) : e ^ m * x * (e ^ m)⁻¹ ∈ S := by
    induction m with
    | zero => simpa using hx
    | succ m ih => simpa [pow_succ', mul_assoc] using he _ ih
  simpa using hc.mem_of_mapClusterPt
    (mapClusterPt_inv_atTop_pow.2 (mapClusterPt_self_atTop_pow e)) (.of_forall hp)

theorem topologicalClosure_eq_top [TotallyDisconnectedSpace G] (h : IsSurfacePresentation a b c)
    {H : Subgroup G} (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) (hc : ∀ i, c i ∈ H) :
    H.topologicalClosure = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun x => mem_closure_iff.2 fun U hU hx => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (f := (x * ·)) (by fun_prop)) (by simpa using hx)
  let q := QuotientGroup.mk' N.toSubgroup
  have hw : surfaceWord (q ∘ a) (q ∘ b) (q ∘ c) = 1 := by rw [← map_surfaceWord, h.1, map_one]
  obtain ⟨f, ⟨hf, fa, fb, fc⟩, -⟩ := h.2 (H.map q) (fun i => ⟨q (a i), _, ha i, rfl⟩)
    (fun i => ⟨q (b i), _, hb i, rfl⟩) (fun i => ⟨q (c i), _, hc i, rfl⟩)
    (Subtype.ext ((map_surfaceWord (H.map q).subtype).trans hw))
  have hq : (H.map q).subtype.comp f = q := (h.2 _ _ _ _ hw).unique
    ⟨hf.comp Subtype.val, congrArg (Subtype.val ∘ ·) fa, congrArg (Subtype.val ∘ ·) fb,
      congrArg (Subtype.val ∘ ·) fc⟩
    ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl, rfl, rfl⟩
  obtain ⟨y, hy, e⟩ := (f x).2
  exact ⟨y, by simpa using hN (QuotientGroup.eq.1 (e.trans (DFunLike.congr_fun hq x)).symm), hy⟩

variable {K : Type} [Field K] {X : Extension K} {I J : Subgroup X.E}

theorem cuspGroup_eq_of_le (hX : X.IsHyperbolic) (hI : I ∈ X.cuspGroups) (hJ : J ∈ X.cuspGroups)
    (hIJ : I ≤ J) : I = J := by
  obtain ⟨g, n, hgn, a, b, c, h, hc⟩ := hX.type
  rw [hc] at hI hJ
  obtain ⟨i, d, rfl⟩ := hI
  obtain ⟨j, e, rfl⟩ := hJ
  obtain rfl : j = i := by
    by_contra hji
    obtain ⟨f, hf, hi, hj⟩ := exists_hom_separating h hgn i j
    obtain ⟨y, hy, hyd⟩ := closure_zpowers_le (H := f.ker.map X.Δ.subtype)
      (X.isClosed_Δ.isClosedMap_subtype_val _ (hf.isClosed_fiber 1))
      ⟨e * c j * e⁻¹, by simp [hj hji], rfl⟩ (hIJ (mem_closure_zpowers _))
    obtain rfl := Subtype.ext hyd
    exact hi (by simpa using hy)
  refine hIJ.antisymm (closure_zpowers_le isClosed_closure ?_)
  set I := (Subgroup.zpowers ((d * c j * d⁻¹ : X.Δ) : X.E)).topologicalClosure
  have hd : ((d * c j * d⁻¹ : X.Δ) : X.E) ∈ I := mem_closure_zpowers _
  simpa [mul_assoc] using inv_conj_mem (S := (I : Set X.E)) isClosed_closure (e := d * (e : X.E)⁻¹)
    (fun y hy => conj_mem_of_mem_closure_zpowers (H := I) isClosed_closure
      (by simpa [mul_assoc] using hd) (hIJ hy)) hd

theorem exists_cuspGroup_conj_mem (hX : X.IsHyperbolic) (hI : I ∈ X.cuspGroups) (e : X.E) :
    ∃ J ∈ X.cuspGroups, ∀ x ∈ I, e * x * e⁻¹ ∈ J := by
  obtain ⟨g, n, -, a, b, c, -, hc⟩ := hX.type
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  obtain ⟨J, hJ, he⟩ := hX.conj_mem e _ ⟨_, hI, mem_closure_zpowers _⟩
  obtain ⟨j, d', rfl⟩ := hc.subset hJ
  exact ⟨_, hJ, fun x => conj_mem_of_mem_closure_zpowers isClosed_closure he⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.Cusps

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open Layers.Cusps

variable {K : Type} [Field K] {X : Extension K}

theorem IsHyperbolic.exists_finset_generating (hX : X.IsHyperbolic) :
    ∃ S : Finset X.Δ, (Subgroup.closure (S : Set X.Δ)).topologicalClosure = ⊤ := by
  obtain ⟨g, n, -, a, b, c, h, -⟩ := hX.type
  refine ⟨(Set.range a ∪ Set.range b ∪ Set.range c).toFinite.toFinset,
    topologicalClosure_eq_top h ?_ ?_ ?_⟩ <;> exact fun i => Subgroup.subset_closure (by simp)

theorem IsHyperbolic.cuspGroup_spec (hX : X.IsHyperbolic) {I : Subgroup X.E}
    (hI : I ∈ X.cuspGroups) : I ≤ X.Δ ∧ IsClosed (I : Set X.E) ∧ I ≠ ⊥ := by
  obtain ⟨g, n, hgn, a, b, c, h, hc⟩ := hX.type
  obtain ⟨i, d, rfl⟩ := hc.subset hI
  refine ⟨closure_zpowers_le X.isClosed_Δ (Subtype.prop _), isClosed_closure, fun hb => ?_⟩
  obtain ⟨f, -, hi, -⟩ := exists_hom_separating h hgn i i
  have : c i = 1 := by simpa using hb.le (mem_closure_zpowers _)
  exact hi (by rw [this, map_one])

theorem IsHyperbolic.conj_mem_cuspGroups (hX : X.IsHyperbolic) {I : Subgroup X.E}
    (hI : I ∈ X.cuspGroups) (e : X.E) : I.map (MulAut.conj e).toMonoidHom ∈ X.cuspGroups := by
  obtain ⟨J, hJ, hIJ⟩ := exists_cuspGroup_conj_mem hX hI e
  obtain ⟨I', hI', hJI⟩ := exists_cuspGroup_conj_mem hX hJ e⁻¹
  obtain rfl : I = I' :=
    cuspGroup_eq_of_le hX hI hI' fun x hx => by simpa [mul_assoc] using hJI _ (hIJ x hx)
  have : I.map (MulAut.conj e).toMonoidHom = J :=
    le_antisymm (Subgroup.map_le_iff_le_comap.2 hIJ) fun x hx => ⟨_, hJI x hx, by simp [mul_assoc]⟩
  rwa [this]

theorem mem_sUnion_inertiaSets (x : X.Δ) :
    x ∈ ⋃₀ X.inertiaSets ↔ x = 1 ∨ (x : X.E) ∈ X.cuspidal := by
  rw [inertiaSets, Set.sUnion_insert]
  refine or_congr Iff.rfl ⟨?_, fun ⟨I, hI, hx⟩ => ⟨_, ⟨I, hI, rfl⟩, hx⟩⟩
  rintro ⟨_, ⟨I, hI, rfl⟩, hx⟩
  exact ⟨I, hI, hx⟩

theorem inertiaSets_of_empty (h : X.cuspGroups = ∅) : X.inertiaSets = {{1}} := by
  simp [inertiaSets, h]

theorem IsHyperbolic.conj_mem_inertiaSets (hX : X.IsHyperbolic) (e : X.E) :
    ∀ x ∈ ⋃₀ X.inertiaSets, e * X.Δ.subtype x * e⁻¹ ∈ X.Δ.subtype '' ⋃₀ X.inertiaSets := by
  refine fun x hx => ⟨MulAut.conjNormal e x, ?_, rfl⟩
  rw [mem_sUnion_inertiaSets] at hx ⊢
  exact hx.imp (fun h => by rw [h, map_one]) (hX.conj_mem e x)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
