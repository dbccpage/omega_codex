import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_of_open_le_ker {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (f : G →* P)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hf : ∀ k ∈ K, f k = 1) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun w => x⁻¹ * w) ⁻¹' (K : Set G), hK.preimage (continuous_const.mul continuous_id), ?_,
    fun w hw => ?_⟩
  · show x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  · have := hf _ hw
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm

theorem isPGroup_multiplicative_zmod₇ : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
  rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod, pow_one])

theorem exists_finset_topologicalClosure_eq_top (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hP : ProP p F) (hF : IsFreeProP p (⊤ : Subgroup F)) :
    ∃ S : Finset F, (Subgroup.closure (S : Set F)).topologicalClosure = ⊤ := by
  classical
  obtain ⟨h, a, ha⟩ := hF
  refine ⟨Finset.univ.image fun i => (a i : F), ?_⟩
  set H := (Subgroup.closure ((Finset.univ.image fun i => (a i : F) : Finset F) : Set F)).topologicalClosure
    with hH
  have haH : ∀ i, (a i : F) ∈ H := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  by_contra hne
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
    by_contra hc
    push_neg at hc
    exact hne (eq_top_iff.2 fun z _ => hc z)
  have hU : IsOpen {w : F | z * w ∉ H} :=
    (Subgroup.isClosed_topologicalClosure _).isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simpa using hz)
  let K : Subgroup F := N.toSubgroup
  have hKo : IsOpen (K : Set F) := N.isOpen'
  have hKn : K.Normal := N.isNormal'
  obtain ⟨k, hk⟩ := hP K hKo hKn
  have hidx : K.index ≠ 0 := by rw [hk]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : K.FiniteIndex := ⟨hidx⟩
  have hQ : IsPGroup p (F ⧸ K) := IsPGroup.of_card (n := k) (by rw [← hk]; rfl)
  let M : Subgroup (F ⧸ K) := H.map (QuotientGroup.mk' K)
  have hM : M ≠ ⊤ := by
    intro hMt
    have hzM : QuotientGroup.mk' K z ∈ M := hMt ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hyz⟩ := hzM
    have h1 : y⁻¹ * z ∈ K := QuotientGroup.eq.1 hyz
    have h2 : z⁻¹ * y ∈ K := by simpa using K.inv_mem h1
    have h3 := hN h2
    simp only [Set.mem_setOf_eq, mul_inv_cancel_left] at h3
    exact h3 hy
  obtain ⟨χ, hχ1, hχ⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ge_char p (F ⧸ K) hQ M hM
  let t1 : (⊤ : Subgroup F) →* Multiplicative (ZMod p) :=
    (χ.comp (QuotientGroup.mk' K)).comp (⊤ : Subgroup F).subtype
  have lc0 : IsLocallyConstant (χ.comp (QuotientGroup.mk' K)) :=
    isLocallyConstant_of_open_le_ker _ K hKo fun w hw => by
      show χ (QuotientGroup.mk' K w) = 1
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).2 hw, map_one]
  have e : t1 = 1 := (ha _ (isPGroup_multiplicative_zmod₇ p) (fun _ => 1)).unique
    ⟨lc0.comp_continuous continuous_subtype_val, fun i => hχ _ ⟨_, haH i, rfl⟩⟩
    ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
  apply hχ1
  ext q
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e ⟨q, Subgroup.mem_top q⟩)

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
