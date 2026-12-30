import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.DistinctPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MarkedGroups.RankPropertyRestriction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL

noncomputable section

namespace PadicSections
namespace G
namespace RankSeparationClauses

open QuotientSectionOrbits CharacterValueAtPlace PlaceRepresentativeSums UnramifiedCharacterSplitting UnramifiedCharacterExistence₃

variable {l : ℕ} (D : SdDatum l)

open Classical in
theorem exists_character_separating_places (hRes : sdRes D) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]
    (hN : IsOpen (N : Set (DatumQuotientGroup D))) (c : ℕ) (x₁ x₃ : Option (Fin D.r) × D.E)
    (h1 : x₁.1 ≠ none) (h3 : x₃.1 ≠ none) :
    ∃ ψ : N →* Multiplicative (ZMod (l ^ c)), IsOpen (ψ.ker : Set N) ∧ ∀ y,
      val D N ψ y =
        (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y then 1 else 0) -
        (if definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₃ y then 1 else 0) := by
  refine exists_character_val_eq_of_sum_eq_zero D N hRes hN c _ (fun x y hxy => ?_) (fun w => ?_) ?_
  · have e1 : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ x ↔
        definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ y :=
      ⟨fun h => definesSamePlace_trans D N h hxy, fun h => definesSamePlace_trans D N h (definesSamePlace_comap_symm D N hxy)⟩
    have e3 : definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₃ x ↔
        definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₃ y :=
      ⟨fun h => definesSamePlace_trans D N h hxy, fun h => definesSamePlace_trans D N h (definesSamePlace_comap_symm D N hxy)⟩
    simp only [e1, e3]
  · have n1 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₁ (none, w) :=
      fun h => h1 h.1
    have n3 : ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) x₃ (none, w) :=
      fun h => h3 h.1
    simp only [n1, n3, if_false, sub_zero]
  · rw [Finset.sum_sub_distrib, ind_sum, ind_sum, sub_self]

theorem gen_eq (i : Fin D.r) :
    quotientPlaceGenerators D i = QuotientGroup.mk' (sdJ D) (sdGen D (some i)) := rfl

open Classical in
theorem clause3 (hl : l.Prime) (hRes : sdRes D) {m : ℕ} (hm : 0 < m)
    (hrk : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → CgD l H (1 + H.index * m))
    (i : Fin D.r) : quotientPlaceGenerators D i ≠ 1 := by
  intro hi
  set x₁ : Option (Fin D.r) × D.E := (some i, 1)
  obtain ⟨N', hN'n, hN'o, -, n, -, hsp⟩ := two D hl hm hrk ⊤ isOpen_univ x₁
  have := hN'n
  obtain ⟨ψ, -, hψ⟩ := exists_character_separating_places D hRes N' hN'o 1 x₁ (x₁.1, n * x₁.2) (by simp [x₁]) (by simp [x₁])
  have hv := hψ x₁
  have n31 : ¬ definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) (x₁.1, n * x₁.2) x₁ :=
    fun h => hsp (definesSamePlace_comap_symm D N' h)
  have r11 : definesSamePlace (sdGen D) (N'.comap (QuotientGroup.mk' (sdJ D))) x₁ x₁ := (st D N').iseqv.refl _
  rw [if_pos r11, if_neg n31, sub_zero] at hv
  have h0 : val D N' ψ x₁ = 0 := by
    unfold val
    have : QuotientGroup.mk' (sdJ D) (sdGen D x₁.1) = 1 := by rw [← hi]; rfl
    rw [this]
    unfold placeElement₂
    rw [one_pow, mul_one, mul_inv_cancel]
    unfold sdEval
    rw [dif_pos N'.one_mem]
    have : (⟨1, N'.one_mem⟩ : N') = 1 := rfl
    rw [this, map_one, toAdd_one]
  rw [h0] at hv
  have : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  exact zero_ne_one hv

theorem sep_N (i j : Fin D.r) (w : D.E)
    (hcon : ¬ (i = j ∧ QuotientGroup.mk' (sdJ D) w ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure)) :
    ∃ N : Subgroup (DatumQuotientGroup D), N.Normal ∧ IsOpen (N : Set (DatumQuotientGroup D)) ∧
      ¬ definesSamePlace (sdGen D) (N.comap (QuotientGroup.mk' (sdJ D))) (some i, w) (some j, 1) := by
  have : TotallyDisconnectedSpace (DatumQuotientGroup D) := quotientTotallyDisconnected_holds l D
  by_cases hij : i = j
  · subst hij
    have hw : QuotientGroup.mk' (sdJ D) w ∉ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure :=
      fun h => hcon ⟨rfl, h⟩
    set Z := (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure
    set U : Set (DatumQuotientGroup D) := (fun y => y * QuotientGroup.mk' (sdJ D) w) ⁻¹' (Z : Set (DatumQuotientGroup D))ᶜ
    have hUo : IsOpen U :=
      (Subgroup.isClosed_topologicalClosure _).isOpen_compl.preimage (continuous_id.mul continuous_const)
    have h1U : (1 : DatumQuotientGroup D) ∈ U := by
      show 1 * QuotientGroup.mk' (sdJ D) w ∈ (Z : Set (DatumQuotientGroup D))ᶜ
      rw [one_mul]; exact hw
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1U
    refine ⟨H.toSubgroup, H.isNormal', H.isOpen', ?_⟩
    rintro ⟨-, h, hh, z, hz, e⟩
    have hz' := ClosedProcyclicSubgroups.map_mem (QuotientGroup.mk' (sdJ D)) QuotientGroup.continuous_mk _ z hz
    have e2 := congrArg (QuotientGroup.mk' (sdJ D)) e
    simp only [map_mul, map_one] at e2
    have hU := hH hh
    apply hU
    show QuotientGroup.mk' (sdJ D) h * QuotientGroup.mk' (sdJ D) w ∈ Z
    have : QuotientGroup.mk' (sdJ D) h * QuotientGroup.mk' (sdJ D) w =
        (QuotientGroup.mk' (sdJ D) z)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← e2]
    rw [this]
    exact Z.inv_mem hz'
  · exact ⟨⊤, inferInstance, isOpen_univ, fun h => hij (Option.some_injective _ h.1)⟩

open Classical in
theorem clause4 (hl : l.Prime) (hRes : sdRes D) (hL : CgLift l (DatumQuotientGroup D)) {m : ℕ} (hm : 0 < m)
    (hrk : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → CgD l H (1 + H.index * m))
    (i j : Fin D.r) (wb : DatumQuotientGroup D)
    (hz : ∃ z ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure,
      wb * z * wb⁻¹ ≠ 1 ∧ wb * z * wb⁻¹ ∈ (Subgroup.zpowers (quotientPlaceGenerators D j)).topologicalClosure) :
    i = j ∧ wb ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure := by
  have : TotallyDisconnectedSpace (DatumQuotientGroup D) := quotientTotallyDisconnected_holds l D
  have ht2 := DatumCharacterDescent.t2Space_datumQuotientGroup D
  have hP : CgProL l (DatumQuotientGroup D) := cgSdProL_holds D
  have hd0 : CgD l (⊤ : Subgroup (DatumQuotientGroup D)) (1 + m) := by
    have := hrk ⊤ isOpen_univ; rwa [Subgroup.index_top, one_mul] at this
  have htors := cgTorsFree_of hl hP hd0 (cgA2Off_holds l) cgSep_holds (cgStab_holds l)
    cgUnitOrd_holds hL
  obtain ⟨zb, hzb, hne1, hmem⟩ := hz
  by_contra hcon
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (sdJ D) wb
  obtain ⟨N, hNn, hNo, h12⟩ := sep_N D i j w hcon
  have := hNn
  obtain ⟨N', hN'n, hN'o, -, x₃, hx3, d12, d13, d23⟩ :=
    three D hl hm hrk N hNo (some i, w) (some j, 1) h12
  have := hN'n
  set π := QuotientGroup.mk' (sdJ D)
  set u := π w * zb * (π w)⁻¹
  obtain ⟨a, ha⟩ := hP N' hN'n hN'o
  have huM : u ^ (l ^ a) ∈ N' := by rw [← ha]; exact Subgroup.pow_index_mem N' u
  set gi := quotientPlaceGenerators D i
  set gj := quotientPlaceGenerators D j
  obtain ⟨hP1N, hyp244, he1, hmin1⟩ := placeElement_mem_and_minimal D N' hN'o gi (π w)
  obtain ⟨hP2N, hyp246, he2, hmin2⟩ := placeElement_mem_and_minimal D N' hN'o gj 1
  simp only [one_mul, inv_one, mul_one] at hyp246 hmin2 he2
  have hN'c : IsClosed (N' : Set (DatumQuotientGroup D)) := Subgroup.isClosed_of_isOpen N' hN'o
  have hA : u ^ (l ^ a) ∈ (Subgroup.zpowers (placeElement₂ N' gj 1)).topologicalClosure := by
    rw [hyp246]
    exact ClosedProcyclicSubgroups.inter N' hN'c gj (by omega) (by rw [← hyp246]; exact hP2N) hmin2 _
      (Subgroup.pow_mem _ hmem _) huM
  have hB : u ^ (l ^ a) ∈ (Subgroup.zpowers (placeElement₂ N' gi (π w))).topologicalClosure := by
    rw [hyp244]
    have hu1 : u ^ (l ^ a) = π w * zb ^ (l ^ a) * (π w)⁻¹ := conj_pow
    refine ClosedProcyclicSubgroups.inter N' hN'c _ (by omega) (by rw [← hyp244]; exact hP1N) hmin1 _ ?_ huM
    rw [hu1]
    exact ClosedProcyclicSubgroups.conj_mem _ _ _ (Subgroup.pow_mem _ hzb _)
  have hall : ∀ c : ℕ, u ^ (l ^ a) ∈
      (Subgroup.zpowers ((placeElement₂ N' gi (π w)) ^ (l ^ c))).topologicalClosure := by
    intro c
    obtain ⟨ψ, hψo, hψ⟩ := exists_character_separating_places D hRes N' hN'o c (some i, w) x₃ (by simp) (by rw [hx3]; simp)
    have r11 : definesSamePlace (sdGen D) (N'.comap π) (some i, w) (some i, w) := (st D N').iseqv.refl _
    have v1 := hψ (some i, w)
    rw [if_pos r11, if_neg (fun h => d13 (definesSamePlace_comap_symm D N' h)), sub_zero] at v1
    have v2 := hψ (some j, 1)
    rw [if_neg d12, if_neg (fun h => d23 (definesSamePlace_comap_symm D N' h)), sub_zero] at v2
    unfold val at v1 v2
    have eg1 : π (sdGen D (some i, w).1) = gi := rfl
    have eg2 : π (sdGen D (some j, (1 : D.E)).1) = gj := rfl
    rw [eg1] at v1
    rw [eg2, show π ((some j, (1 : D.E)).2) = 1 from map_one π] at v2
    unfold sdEval at v1 v2
    rw [dif_pos hP1N] at v1
    rw [dif_pos hP2N] at v2
    set K : Subgroup (DatumQuotientGroup D) := ψ.ker.map N'.subtype
    have hKo : IsOpen (K : Set (DatumQuotientGroup D)) := by
      have : (K : Set (DatumQuotientGroup D)) = Subtype.val '' (ψ.ker : Set N') := by
        ext y; simp [K, Subgroup.coe_map]
      rw [this]; exact hN'o.isOpenMap_subtype_val _ hψo
    have hP2K : placeElement₂ N' gj 1 ∈ K := ⟨⟨_, hP2N⟩, toAdd_eq_zero.1 v2, rfl⟩
    have huK : u ^ (l ^ a) ∈ K := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 hP2K) (Subgroup.isClosed_of_isOpen K hKo) hA
    obtain ⟨⟨y, hyN⟩, hy, hyu⟩ := huK
    have hψu : ψ ⟨u ^ (l ^ a), huM⟩ = 1 := by
      have : (⟨u ^ (l ^ a), huM⟩ : N') = ⟨y, hyN⟩ := Subtype.ext hyu.symm
      rw [this]; exact hy
    exact ProcyclicCharacterKernel.cut N' hN'o (pow_pos hl.pos c) ψ hψo _ hP1N v1 _ hB huM hψu
  have h1 := ProcyclicCharacterKernel.inter_pow hl hP hd0 _ _ hall
  exact hne1 (htors _ a h1)

end RankSeparationClauses

theorem rankSeparationOfLifting_holds : RankSeparationOfLifting := by
  intro l D hl hRes hL ⟨m, hm, hrk0⟩
  by_cases hr : D.r = 0
  · exact ⟨fun i => absurd i.2 (by omega), fun i => absurd i.2 (by omega)⟩
  · have hrk : ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) → CgD l H (1 + H.index * m) :=
      fun H hH => by have := hrk0 H hH; rwa [if_neg hr] at this
    exact ⟨RankSeparationClauses.clause3 D hl hRes hm hrk,
      fun i j w hz => RankSeparationClauses.clause4 D hl hRes hL hm hrk i j w hz⟩
end G
end PadicSections

end
