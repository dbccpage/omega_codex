import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.EdgeCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem homP_apply_one {G : Subgroup F} {l : F → ZMod p} (h : isLocallyConstantHomZMod p G l) : l 1 = 0 := by
  have := h.2 1 G.one_mem 1 G.one_mem
  simpa using this

theorem homP_apply_inv {G : Subgroup F} {l : F → ZMod p} (h : isLocallyConstantHomZMod p G l) {z : F} (hz : z ∈ G) :
    l z⁻¹ = -l z := by
  have := h.2 z hz z⁻¹ (G.inv_mem hz)
  rw [mul_inv_cancel, homP_apply_one p h] at this
  linear_combination -this

theorem homP_apply_pow {G : Subgroup F} {l : F → ZMod p} (h : isLocallyConstantHomZMod p G l) {z : F} (hz : z ∈ G)
    (k : ℕ) : l (z ^ k) = k * l z := by
  induction k with
  | zero => simp [homP_apply_one p h]
  | succ k ih =>
    rw [pow_succ, h.2 _ (G.pow_mem hz k) _ hz, ih]
    push_cast; ring

def homOfQuotientImageHom (N : Subgroup F) [N.Normal] (G : Subgroup F)
    (χ : G.map (QuotientGroup.mk' N) →* Multiplicative (ZMod (p ^ 1))) (z : F) : ZMod p := by
  classical
  exact if h : z ∈ G then
    ZMod.ringEquivCongr (pow_one p) (Multiplicative.toAdd (χ ((QuotientGroup.mk' N).subgroupMap G ⟨z, h⟩)))
  else 0

theorem homP_lift_quotientCharacter (N : Subgroup F) [N.Normal] (hNo : IsOpen (N : Set F)) (G : Subgroup F)
    (χ : G.map (QuotientGroup.mk' N) →* Multiplicative (ZMod (p ^ 1))) :
    isLocallyConstantHomZMod p G (homOfQuotientImageHom p N G χ) := by
  classical
  refine ⟨?_, fun z hz w hw => ?_⟩
  · have he : (fun z : G => homOfQuotientImageHom p N G χ z) =
        (fun m => ZMod.ringEquivCongr (pow_one p) (Multiplicative.toAdd m)) ∘
          (χ.comp ((QuotientGroup.mk' N).subgroupMap G)) := by
      funext z
      simp only [homOfQuotientImageHom, dif_pos z.2, Function.comp_apply, MonoidHom.comp_apply]
    rw [he]
    exact (isLocallyConstant_comp_subgroupMap N hNo G χ).comp _
  · simp only [homOfQuotientImageHom, dif_pos hz, dif_pos hw, dif_pos (G.mul_mem hz hw)]
    rw [← map_add, ← toAdd_mul, ← map_mul]
    rfl

theorem quotientCharacter_eq_one_of_lift_eq_zero (N : Subgroup F) [N.Normal] (G : Subgroup F)
    (χ : G.map (QuotientGroup.mk' N) →* Multiplicative (ZMod (p ^ 1))) {z : F} (hz : z ∈ G)
    (h0 : homOfQuotientImageHom p N G χ z = 0) : χ ((QuotientGroup.mk' N).subgroupMap G ⟨z, hz⟩) = 1 := by
  classical
  simp only [homOfQuotientImageHom, dif_pos hz] at h0
  have h1 : Multiplicative.toAdd (χ ((QuotientGroup.mk' N).subgroupMap G ⟨z, hz⟩)) = 0 := by
    have := congrArg (ZMod.ringEquivCongr (pow_one p)).symm h0
    simpa using this
  exact h1

theorem le_cyc_of_forall_homP_eq_zero (hP : ProP p F) {G : Subgroup F} {x : F} (hx : x ∈ G)
    (hdec : ∀ y ∈ G, ∃ k : ℕ, ∀ l, isLocallyConstantHomZMod p G l → l ((x ^ k)⁻¹ * y) = 0) : G ≤ Cyc x := by
  intro y hy
  by_contra hyc
  obtain ⟨N, hNo, hNn, hyN⟩ := exists_open_normal_not_mem_closure hyc
  have := hNn
  obtain ⟨hFin, hpQ⟩ := finite_and_isPGroup_quotient p hP N hNo hNn
  let K : Set F := {w | w ∈ G ∧ ∀ l, isLocallyConstantHomZMod p G l → l w = 0}
  have hmain := le_zpowers_of_killed_by_zmod_homs p hpQ (G.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N x)
    ⟨x, hx, rfl⟩ ((QuotientGroup.mk' N) '' K) ?_ ?_ ?_
  · exact hyN (mem_closure_of_mk_mem_zpowers N (hmain ⟨y, hy, rfl⟩))
  · rintro q ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, rfl⟩
  · rintro q ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := hdec z hz
    have hw : (x ^ k)⁻¹ * z ∈ K :=
      ⟨G.mul_mem (G.inv_mem (G.pow_mem hx k)) hz, hk⟩
    have e : QuotientGroup.mk' N z =
        (QuotientGroup.mk' N x) ^ k * QuotientGroup.mk' N ((x ^ k)⁻¹ * z) := by
      rw [map_mul, map_inv, map_pow]; group
    rw [e]
    have h1 : QuotientGroup.mk' N x ∈
        Subgroup.closure ({QuotientGroup.mk' N x} ∪ (QuotientGroup.mk' N) '' K) :=
      Subgroup.subset_closure (Or.inl rfl)
    have h2 : QuotientGroup.mk' N ((x ^ k)⁻¹ * z) ∈
        Subgroup.closure ({QuotientGroup.mk' N x} ∪ (QuotientGroup.mk' N) '' K) :=
      Subgroup.subset_closure (Or.inr ⟨_, hw, rfl⟩)
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ h1 k) h2
  · rintro q hq ⟨w, hw, rfl⟩ χ
    exact quotientCharacter_eq_one_of_lift_eq_zero p N G χ hw.1 (hw.2 _ (homP_lift_quotientCharacter p N hNo G χ))

end

theorem procyclicOfNoTwoHoms_holds : procyclicOfNoTwoHoms p := by
  intro F _ _ _ _ _ _ hP G _ hT
  classical
  by_cases hA : ∃ l, isLocallyConstantHomZMod p G l ∧ ∃ x ∈ G, l x ≠ 0
  · obtain ⟨l, hl, x, hx, hlx⟩ := hA
    refine ⟨x, le_cyc_of_forall_homP_eq_zero p hP hx fun y hy => ?_⟩
    refine ⟨((l y) * (l x)⁻¹).val, fun l' hl' => ?_⟩
    have hw : l ((x ^ ((l y) * (l x)⁻¹).val)⁻¹ * y) = 0 := by
      rw [hl.2 _ (G.inv_mem (G.pow_mem hx _)) _ hy, homP_apply_inv p hl (G.pow_mem hx _),
        homP_apply_pow p hl hx, ZMod.natCast_zmod_val]
      field_simp
      ring
    have hmem : (x ^ ((l y) * (l x)⁻¹).val)⁻¹ * y ∈ G := G.mul_mem (G.inv_mem (G.pow_mem hx _)) hy
    have hrel : ¬ ∀ s s' : ZMod p, (∀ z ∈ G, s * l z + s' * l' z = 0) → s = 0 ∧ s' = 0 :=
      fun h => hT ⟨l, l', hl, hl', h⟩
    push Not at hrel
    obtain ⟨s, s', hss, hne⟩ := hrel
    by_cases hs' : s' = 0
    · have hs : s ≠ 0 := fun h0 => hne h0 hs'
      have := hss x hx
      rw [hs', zero_mul, add_zero] at this
      exact absurd ((mul_eq_zero.1 this).resolve_left hs) hlx
    · have := hss _ hmem
      rw [hw, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left hs'
  · push Not at hA
    refine ⟨1, le_cyc_of_forall_homP_eq_zero p hP G.one_mem fun y hy => ⟨0, fun l' hl' => ?_⟩⟩
    simpa using hA l' hl' y hy

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion
