import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Positivity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer Filter Zariski Boundary BDivisor GenericCurve
open scoped Pointwise

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N N' : OpenNormalSubgroup P}
  [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

namespace Boundary
variable (h𝒳 : 𝒳.HasPrymLevels p) {X : IntermediateField Qbar 𝒳.F} {t e : Set 𝒳.F} (hX : 𝒳.IsCompactLevel N X t)
  (hS : IsSmoothLevel X t) {C₀ : Coordinates 𝒳.F (3 * g - 3)} {C : Coordinates 𝒳.K (3 * g - 3)}
  (hC : ∀ i, 𝒳.val (C₀.x i) = C.x i) (hx : ∀ i, C₀.x i ∈ X) {f : 𝒳.F} (hf : f ∈ X)
include h𝒳 hX hS hC hx hf

theorem isCuspidal_iff {k : ℕ} :
    IsCuspidal C k f ↔ ∀ w, w.ring.valuation (𝒳.val f) ≤ (ideal 𝒳 N hg + k • logCanonical C hg) w := by
  have key {N} {M : 𝒳.LocalModel N} {w u} (h : M.HasCentre w u) f :
      Vanishes w f ↔ f ∈ w.ring ∧ (u M.boundary = 0 → w f = 0) := by
    simp [Vanishes, comap_mem_interior hg h]
  choose M hM using fun w => 𝒳.exists_localModel N w hg
  simp only [BDivisor.add_apply, BDivisor.nsmul_apply, ← div_le_iff₀ (pow_pos apply_pos k), ideal_apply hg hX hP (hM _)]
  refine ⟨fun H w => ?_, fun H _ M' w u h => (key h _).1 ((vanishes_equation hg (hM w)).mono ?_)⟩
  · obtain ⟨_, ⟨ℓ, hℓ, rfl⟩, h⟩ := logCanonical_mem_cartier hg hP h𝒳 hX hC hx hS w
    simpa [of_eventually h] using valuation_le_equation hg hX (hM w) (div_mem hf (pow_mem hℓ k)) <| h.mono fun w h =>
      ((key (hM w) _).2 (H _ _ _ _ (hM w))).mono (by simp [← logCanonical_apply hg hP h𝒳 (hM w), h])
  · simpa [logCanonical_apply hg hP h𝒳 h] using H w

theorem mem_topForms_iff (he : IsFree X t e) : f ∈ C₀.topForms e ↔
    ∀ w, w.ring.valuation (𝒳.val f) ≤ (of (isLinearSystem_image 𝒳.val he.1) + canonical N C hg) w := by
  choose s hs using he.1.exists_inChart
  choose C' hC' using hS.exists_isEtaleAt C₀
  have h0 z := mul_ne_zero (he.1.ne_zero (hs z).1) (C₀.jacobian_ne_zero (C' z))
  trans ∀ z, f / (s z * C₀.jacobian (C' z).x) ∈ z.ring
  · refine ⟨fun h z => Point.mem_ring_of_mem_stalk ((hC' z).div_mem_stalk hX.isLinearSystem hx (he.1.subset (hs z).1)
      (fun _ => he.div_mem_stalk hX.isLinearSystem (hs z)) h hf), fun h => Submodule.subset_span fun z => ?_⟩
    exact ⟨_, (hs z).1, _, fun i => Point.mem_ring_of_mem_stalk ((hC' z).x_mem i), _, h z,
      by rw [mul_assoc, div_mul_cancel₀ _ (h0 z)]⟩
  · refine (Point.comap_surjective 𝒳.val).forall.trans (forall_congr' fun w => ?_)
    rw [div_mem_iff (h0 _), valuation_comap_le, BDivisor.add_apply, of_image_apply he.1 (hs _),
      canonical_of_isEtaleAt hg hP h𝒳 hX hC (hC' _), map_mul, map_mul]

end Boundary

namespace GenericCurve

set_option linter.unusedSectionVars false in variable (𝒳 N) in
theorem exists_coordinates : ∃ (C₀ : Coordinates 𝒳.F (3 * g - 3)) (C : Coordinates 𝒳.K (3 * g - 3)),
    ∀ i, C₀.x i ∈ 𝒳.levelField N ∧ 𝒳.val (C₀.x i) = C.x i := by
  have := 𝒳.isAlgebraic_moduliField N hg
  have := (faithfulSMul_iff_algebraMap_injective Qbar (𝒳.moduliField N)).2 (RingHom.injective _)
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' Qbar (𝒳.moduliField N)
  replace hx := hx.algebraMap_comp (A := 𝒳.K)
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hx.cardinalMk_eq_trdeg.trans 𝒳.isGeneric.trdeg)
  let y i : 𝒳.F := ⟨_, le_iSup 𝒳.moduliField N (x (e.symm i)).2⟩
  have hy : IsTranscendenceBasis Qbar (𝒳.val ∘ y) := hx.comp_equiv e.symm
  obtain ⟨C, hC⟩ := Transfer.exists_coordinates hy
  obtain ⟨C₀, hC₀⟩ := Transfer.exists_coordinates (hy.of_comp 𝒳.val 𝒳.val.injective)
  exact ⟨C₀, C, by rw [hC, hC₀]; exact fun i => ⟨(x _).2, rfl⟩⟩

theorem logForm_div_mem (h𝒳 : 𝒳.HasPrymLevels p) (C : Coordinates 𝒳.K (3 * g - 3)) {M : 𝒳.LocalModel N}
    {M' : 𝒳.LocalModel N'} {w u u'} (h : M.HasCentre w u) (h' : M'.HasCentre w u') :
    M.logForm C ≠ 0 ∧ M'.logForm C / M.logForm C ∈ w.ring :=
  ⟨M.logForm_ne_zero C, (div_mem_iff (M.logForm_ne_zero C)).2
    ((logCanonical_apply hg hP h𝒳 h').ge.trans (logCanonical_apply hg hP h𝒳 h).le)⟩

theorem eventually_exists_topForms (h𝒳 : 𝒳.HasPrymLevels p) (hK : CanonicalIsAmple p) (A : PeriodMap p 𝒳.F)
    (hA : 𝒳.IsCompactLevel N A.X A.t) (C₀ : Coordinates 𝒳.F (3 * g - 3)) (C : Coordinates 𝒳.K (3 * g - 3))
    (hC : ∀ i, C₀.x i ∈ A.X ∧ 𝒳.val (C₀.x i) = C.x i) (j : ℕ) :
    ∀ᶠ k in atTop, ∃ e, IsFree A.X A.t e ∧ (∀ f, f ∈ C₀.topForms (e * A.t ^ j) ↔ IsCuspidal C k f) ∧
      ∀ (N) (M : 𝒳.LocalModel N) w u, M.HasCentre w u → u M.boundary ≠ 0 →
        ∃ f, IsCuspidal C k f ∧ w (𝒳.val f / M.logForm C ^ k) ≠ 0 := by
  obtain ⟨hx, hC⟩ := forall_and.1 hC
  have ht := A.isLinearSystem
  have hL := logCanonical_mem_cartier hg hP h𝒳 hA hC hx A.isSmoothLevel
  have hD := neg_mem (add_mem hL (nsmul_mem (of_mem_cartier (isLinearSystem_image 𝒳.val ht)) j))
  filter_upwards [eventually_add_logCanonical_mem_generated hg hP h𝒳 hK hA hC hx hD,
    eventually_add_logCanonical_mem_generated hg hP h𝒳 hK hA hC hx (ideal_mem_cartier hg hA hP)] with k h ⟨e', he', eq'⟩
  obtain ⟨e, he, eq⟩ := exists_isFree ht h (add_mem hD (nsmul_mem hL k))
  refine ⟨e, he, fun f => ?_, fun _ M w u h h0 => ?_⟩
  · obtain ⟨N', hN, -, B, hB, le, hf⟩ := exists_periodMap_ge h𝒳 A.fg N f
    have free : IsFree B.X B.t (e * A.t ^ j) := by
      simpa only [IsFree, hA.stalk_eq hg hP hB hN le] using (he.mul ht (ht.isFree.pow ht j)).mono le
    have : of (isLinearSystem_image 𝒳.val free.1) + canonical N' C hg = ideal 𝒳 N' hg + k • logCanonical C hg := by
      rw [show of (isLinearSystem_image 𝒳.val free.1) = _ from of_image_mul_pow he.1 ht j, eq, canonical]
      abel
    rw [mem_topForms_iff hg hP h𝒳 hB B.isSmoothLevel hC (fun i => le (hx i)) hf free, this,
      isCuspidal_iff hg hP h𝒳 hB B.isSmoothLevel hC (fun i => le (hx i)) hf]
  · obtain ⟨_, mem, hw⟩ := exists_eq_of he' w
    obtain ⟨f, hf, rfl⟩ := he'.subset mem
    refine ⟨f, (isCuspidal_iff hg hP h𝒳 hA A.isSmoothLevel hC hx hf).2 fun _ => eq' ▸ le_of he' mem,
      (value_div_ne_zero_iff (pow_ne_zero _ (M.logForm_ne_zero C))).2 (hw.trans ?_)⟩
    simp [eq', ideal_eq_one hg ((comap_mem_interior hg h).2 h0), logCanonical_apply hg hP h𝒳 h]

end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
