import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Canonical
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Inertia
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Boundary
open Transfer Zariski Filter GenericCurve BDivisor
open scoped Pointwise

section general
variable {F K : Type} [Field F] [Algebra Qbar F] [Field K] [Algebra Qbar K] {j : F →ₐ[Qbar] K} {w : Point K}
  {X : IntermediateField Qbar F} {t e : Set F} {s f : F}

theorem of_image_apply (ht : IsLinearSystem X t) (hs : (w.comap j).InChart t s) :
    of (isLinearSystem_image j ht) w = w.ring.valuation (j s) := of_apply _ ((inChart_comap j).1 hs)

theorem of_image_mul_pow (he : IsLinearSystem X e) (ht : IsLinearSystem X t) (m : ℕ) :
    of (isLinearSystem_image j (he.mul (ht.pow m))) =
      of (isLinearSystem_image j he) + m • of (isLinearSystem_image j ht) := by
  ext w
  obtain ⟨s, hs⟩ := he.exists_inChart (w.comap j)
  obtain ⟨s', hs'⟩ := ht.exists_inChart (w.comap j)
  rw [of_image_apply (he.mul (ht.pow m)) (hs.mul (hs'.pow m))]
  simp [of_image_apply he hs, of_image_apply ht hs']

theorem valuation_le_of_mem_span {c} (hf : f ∈ Submodule.span (w.comap j).ring e)
    (h : ∀ s ∈ e, w.ring.valuation (j s) ≤ c) : w.ring.valuation (j f) ≤ c := by
  induction hf using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add _ _ _ _ h h' => exact map_add j _ _ ▸ Valuation.map_add_le _ h h'
  | smul a f _ h => exact ((w.ring.valuation_le_iff _ _).2 ⟨⟨j a, a.2⟩, (map_mul j a.1 f).symm⟩).trans h

theorem exists_isFree (ht : IsLinearSystem X t) {D : BDivisor K} (h : D ∈ generated (X.map j))
    (hD : D ∈ cartier (X.map j) (j '' t)) : ∃ e, ∃ he : IsFree X t e, of (isLinearSystem_image j he.1) = D := by
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e, hX, rfl⟩ := (Set.subset_image_iff (f := j) (s := X)).1 he.subset
  have he' : IsLinearSystem X e :=
    ⟨he.finite.of_finite_image j.injective.injOn, he.nonempty.of_image, by simpa using he.zero_notMem, hX⟩
  refine ⟨e, ⟨he', (Point.comap_surjective j).forall.2 fun w => ?_⟩, rfl⟩
  obtain ⟨s, hs⟩ := he'.exists_inChart (w.comap j)
  exact ⟨s, hs.1, fun f hf => (mem_stalk_comap j ht).2 ⟨div_mem (hX hf) (hX hs.1), map_div₀ j f s ▸
    div_mem_stalk (isLinearSystem_image j ht) he (cartier_mono le_top hD) ((inChart_comap j).1 hs) ⟨f, hf, rfl⟩⟩⟩

end general

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {N : OpenNormalSubgroup P}
  {X : IntermediateField Qbar 𝒳.F} {t : Set 𝒳.F}

theorem exists_periodMap_ge (h𝒳 : 𝒳.HasPrymLevels p) (hX : X.FG) (N : OpenNormalSubgroup P) (f : 𝒳.F) :
    ∃ N' ≤ N, (∀ α : P ≃ₜ* P, ∀ γ ∈ N', α γ ∈ N') ∧
      ∃ B : PeriodMap p 𝒳.F, 𝒳.IsCompactLevel N' B.X B.t ∧ X ≤ B.X ∧ f ∈ B.X := by
  classical
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨N₀, hS⟩ := 𝒳.exists_subset_levelField (insert f S)
  obtain ⟨N', hN, char, B, hB⟩ := h𝒳.exists_characteristic (N ⊓ N₀)
  have h {f'} (h : f' ∈ insert f S) : f' ∈ B.X := hB.le (𝒳.moduliField_antitone (hN.trans inf_le_right) (hS h))
  exact ⟨N', hN.trans inf_le_left, char, B, hB,
    IntermediateField.adjoin_le_iff.2 fun _ hf => h (Finset.mem_insert_of_mem hf), h (by simp)⟩

theorem exists_mem_interior (hg : 2 ≤ g) (M : 𝒳.LocalModel N) : ∃ w : Point 𝒳.K, w.comap 𝒳.val ∈ 𝒳.interior := by
  by_contra! H
  have : M.boundary = 0 := Ideal.isRadical_bot <| mem_radical fun u _ => by
    obtain ⟨w, h⟩ := M.exists_hasCentre u
    simpa [comap_mem_interior hg h] using H w
  exact equation_ne_zero M (by simp [this])

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) (h𝒳 : 𝒳.HasPrymLevels p)
include hP h𝒳

theorem exists_sub_ideal_mem_generated (hX : 𝒳.IsCompactLevel N X t) (c : ℕ) : ∃ N₀ ≤ N, ∀ N' ≤ N₀,
    (∀ α : P ≃ₜ* P, ∀ γ ∈ N', α γ ∈ N') → ∀ X' t', 𝒳.IsCompactLevel N' X' t' →
      of (isLinearSystem_image 𝒳.val hX.isLinearSystem) - c • ideal 𝒳 N' hg ∈ generated ⊤ := by
  classical
  have := hX.isGalois_map hg
  have fg : (X.map 𝒳.val).FG := hX.fg.elim fun S h => ⟨S.image 𝒳.val, by simp [← h, IntermediateField.adjoin_map]⟩
  choose M hM using fun w => 𝒳.exists_localModel N w hg
  obtain ⟨w₀, hw₀⟩ := exists_mem_interior hg (M (Classical.arbitrary _))
  obtain ⟨T, fin, r₀, H⟩ := exists_sub_mem_generated (isLinearSystem_image 𝒳.val hX.isLinearSystem) fg
    (eventually_mem_interior hg hX hP hw₀) _ (fun w l => coordinate_ne_zero (M w) ((M w).node l)) c
  obtain ⟨m, hm⟩ := (fin.eventually_all.2 fun w _ =>
    eventually_all.2 fun l => eventually_gt_atTop ((M w).chart.index l * r₀)).exists
  obtain ⟨N₀, large⟩ := h𝒳.index m
  refine ⟨N ⊓ N₀, inf_le_left, fun N' hN char X' t' hX' => ?_⟩
  obtain ⟨hN, hN₀⟩ := le_inf_iff.1 hN
  have eq w : near ⊤ (𝒳.val '' t') w = near ⊤ (𝒳.val '' t) w := by rw [near, hX.stalk_top_eq hg hX' hN, near]
  refine H _ ⟨fun w => eq w ▸ cartier_mono le_top (ideal_mem_cartier hg hX' hP) w,
    ideal_mem_invariant hg hX hP hX' (.inr char)⟩ (fun _ => ideal_eq_one hg) fun w hw => ?_
  obtain ⟨M', r, h', hr⟩ := (M w).exists_isKummer hg hN (hM w)
  refine ⟨_, fun l => ⟨_, ?_, hr.pow_eq _⟩, ?_⟩
  · obtain ⟨l', hl⟩ := hr.index_eq l
    exact (Nat.lt_of_mul_lt_mul_left ((hm w hw l).trans_le (hl ▸ large N' hN₀ M' l'))).le
  · simpa [eq, hr.boundary_eq] using eventually_ideal_apply hg hX' hP h'

variable (hK : CanonicalIsAmple p) {A : PeriodMap p 𝒳.F} (hA : 𝒳.IsCompactLevel N A.X A.t)
  {C₀ : Coordinates 𝒳.F (3 * g - 3)} {C : Coordinates 𝒳.K (3 * g - 3)} (hC : ∀ i, 𝒳.val (C₀.x i) = C.x i)
  (hx : ∀ i, C₀.x i ∈ A.X)
include hK hA hC hx

theorem exists_canonical_sub_mem_generated : ∃ c : ℕ, 0 < c ∧ ∀ N' ≤ N, ∀ B : PeriodMap p 𝒳.F,
    𝒳.IsCompactLevel N' B.X B.t → A.X ≤ B.X →
      c • canonical N' C hg - of (isLinearSystem_image 𝒳.val A.isLinearSystem) ∈ generated ⊤ := by
  obtain ⟨c, hc, H⟩ := hK _ _ C₀ A hx
  refine ⟨c, hc, fun N' hN B hB le => ?_⟩
  obtain ⟨m, hm, e, he, H⟩ := H B le (hA.stalk_eq hg hP hB hN le)
  have ht := A.isLinearSystem.mono le
  refine mem_generated_of_nsmul hm.ne' ⟨_, isLinearSystem_image 𝒳.val he, ?_⟩
  rw [smul_sub, eq_sub_iff_add_eq, ← mul_nsmul]
  refine (of_image_mul_pow he ht m).symm.trans (BDivisor.ext fun w => le_antisymm ?_ ?_)
  · obtain ⟨s, hs⟩ := (he.mul (ht.pow m)).exists_inChart (w.comap 𝒳.val)
    rw [of_image_apply (he.mul (ht.pow m)) hs]
    refine valuation_le_of_mem_span ((H _).le (Submodule.subset_span hs.1)) (Set.forall_mem_image.2 fun y hy => ?_)
    simpa using pow_le_pow_left' (jacobian_le_canonical hg hP h𝒳 hB hC hy) (c * m)
  · obtain ⟨C', hC'⟩ := B.isSmoothLevel.exists_isEtaleAt C₀ (w.comap 𝒳.val)
    rw [BDivisor.nsmul_apply, canonical_of_isEtaleAt hg hP h𝒳 hB hC hC', ← map_pow, ← map_pow]
    exact valuation_le_of_mem_span ((H _).ge (Submodule.subset_span ⟨_, hC'.x_mem, rfl⟩)) fun s hs => le_of _ ⟨s, hs, rfl⟩

theorem eventually_add_logCanonical_mem_generated {D : BDivisor 𝒳.K} (hD : D ∈ cartier (A.X.map 𝒳.val) (𝒳.val '' A.t)) :
    ∀ᶠ k : ℕ in atTop, D + k • logCanonical C hg ∈ generated (A.X.map 𝒳.val) := by
  have := hA.isGalois_map hg
  have ht := isLinearSystem_image 𝒳.val A.isLinearSystem
  obtain ⟨c, hc, large⟩ := exists_canonical_sub_mem_generated hg hP h𝒳 hK hA hC hx
  obtain ⟨N₀, hN₀, small⟩ := exists_sub_ideal_mem_generated hg hP h𝒳 hA (2 * c)
  obtain ⟨N', hN, char, B, hB, le, -⟩ := exists_periodMap_ge h𝒳 A.fg N₀ 0
  obtain ⟨n, hn, h⟩ := exists_nsmul_mem_generated
      (sub_mem (nsmul_mem (logCanonical_mem_invariant hg hP h𝒳 hA hC hx) (2 * c)) (of_mem_invariant ht)) <| by
    convert add_mem (nsmul_mem (large N' (hN.trans hN₀) B hB le) 2) (small N' hN char _ _ hB) using 1
    rw [canonical]
    module
  rw [smul_sub, smul_smul] at h
  exact eventually_add_nsmul_mem_generated ht hD (logCanonical_mem_cartier hg hP h𝒳 hA hC hx A.isSmoothLevel)
    (by positivity) hn h

end MainClauses.AnabelianReciprocity.Forms.Moduli.Boundary
