import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.Families
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.Values

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli

variable {p g k : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {N N' : OpenNormalSubgroup P} {φ : Rule g P}

namespace Rules
open GenericCurve
variable {𝒳 : GenericCurve g P} (C : Transfer.Coordinates 𝒳.K (3 * g - 3)) {M : 𝒳.LocalModel N} {M' : 𝒳.LocalModel N'}
  {f f' : 𝒳.K}

variable (k φ M f) in
def RepresentsOn : Prop := ∀ w t X (r : 𝒳.Specialization w X) q, M.HasCentre w t → r.HasFrame M q →
  f / M.logForm C ^ k ∈ w.ring ∧ φ X q = w (f / M.logForm C ^ k)

theorem exists_mem_moduliField (hC : ∀ i, C.x i ∈ 𝒳.val.range) : ∃ N, ∀ i, C.x i ∈ 𝒳.moduliField N := by
  classical
  choose y hy using hC
  exact (𝒳.exists_subset_levelField (Finset.univ.image y)).imp fun N h i =>
    hy i ▸ h (Finset.mem_image_of_mem y (Finset.mem_univ i))

variable (hg : 2 ≤ g)
include hg

theorem representsOn_of_eq {a : M.A} {n : ℕ} (h : ∀ t X q, M.HasMarkedFibre t X q → φ X q * t M.boundary ^ n = t a) :
    RepresentsOn k φ C M (M.embed a / M.embed M.boundary ^ n * M.logForm C ^ k) := fun w t X r q ht hq => by
  have hq := hq.hasMarkedFibre hg ht
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (M.logForm_ne_zero C))]
  exact (IsCentre.value_mul_pow ht (div_mul_cancel₀ _ (pow_ne_zero n (embed_boundary_ne_zero M))) hq.1).imp_right
    fun e => mul_right_cancel₀ (pow_ne_zero n hq.1) ((h t X q hq).trans e.symm)

variable (hφ : HasWeight k φ)
include hφ

variable {C} in
theorem RepresentsOn.apply (h : RepresentsOn k φ C M' f) {w t X} {r : 𝒳.Specialization w X} {q} (ht : M'.HasCentre w t)
    (hq : r.HasFrame M q) : f / M.logForm C ^ k ∈ w.ring ∧ φ X q = w (f / M.logForm C ^ k) := by
  obtain ⟨q', hq', -⟩ := r.exists_frame hg ht
  obtain ⟨hm, e⟩ := h w t X r q' ht hq'
  exact (exists_frameRatio_of_hasFrame C hg hq hq' hm).imp_right fun ⟨d, hd, e'⟩ => by rw [hd.apply_eq hφ, e, e']

variable {C} in
theorem RepresentsOn.unique (h : RepresentsOn k φ C M f) (h' : RepresentsOn k φ C M' f') : f = f' := by
  refine (div_left_inj' (pow_ne_zero k (M.logForm_ne_zero C))).1
    (eq_of_frequently_value_eq (Filter.Eventually.frequently ?_))
  filter_upwards [eventually_isCentre M.embed, eventually_isCentre M'.embed,
    eventually_value_ne_zero (embed_boundary_ne_zero M)] with w ⟨t, ht⟩ ⟨t', ht'⟩ h0
  obtain ⟨X, r, q, hq, -⟩ := LocalModel.HasCentre.exists_hasMarkedFibre ht hg ((ht _).2 ▸ h0)
  exact (h w t X r q ht hq).2.symm.trans (h'.apply hg hφ ht' hq).2

theorem exists_representsOn (h : IsRegularAtLevel N φ) : ∃ f, (∀ N' (M : 𝒳.LocalModel N'), RepresentsOn k φ C M f) ∧
    ∀ N' ≤ N, (∀ i, C.x i ∈ 𝒳.moduliField N') → f ∈ 𝒳.moduliField N' := by
  choose a n ha using fun M : 𝒳.LocalModel N => isRegularRule_of_isRegularAtLevel h M.toSlice fun t h0 =>
    let ⟨X, _, q, _, hq⟩ := (M.exists_hasCentre t).choose_spec.exists_hasMarkedFibre hg h0; ⟨X, q, hq⟩
  have hr (M) := representsOn_of_eq (k := k) C hg (ha M)
  obtain ⟨M, -⟩ := 𝒳.exists_localModel N (Classical.arbitrary _) hg
  refine ⟨M.embed (a M) / M.embed M.boundary ^ n M * M.logForm C ^ k, fun _ _ w _ X r q _ hq => ?_, fun N' hN hC σ => ?_⟩
  · obtain ⟨M', hM'⟩ := 𝒳.exists_localModel N w hg
    rw [(hr M).unique hg hφ (hr M')]
    exact (hr M').apply hg hφ hM' hq
  · have hfix (y) (hy : y ∈ 𝒳.moduliField N') : σ.1 y = y := hy σ
    have hσ := (𝒳.mapsTo_iff_fixes N hg σ).2 fun y hy => hfix y (𝒳.moduliField_antitone hN hy)
    refine .trans ?_ ((representsOn_of_eq (M := conjugate M σ.1 hσ) C hg (ha M)).unique hg hφ (hr M))
    change σ.1 _ = _
    rw [map_mul, map_div₀, map_pow, map_pow, map_logForm M C fun i => hfix _ (hC i)]
    rfl

omit [Fact p.Prime] in
theorem isRegularAtLevel_of_localModels [Rigidity.RiemannExistence] (hP : IsProSurfaceGroup p g P)
    (H : ∀ (𝒳 : GenericCurve g P) (M : 𝒳.LocalModel N), M.IsRegularRule φ) : IsRegularAtLevel N φ :=
  isRegularAtLevel_of_slices hg hφ fun X => by
    obtain ⟨𝒳, w, ⟨r⟩⟩ := exists_specialization X hg hP
    obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
    obtain ⟨q, hq, -⟩ := r.exists_frame hg hM
    exact ⟨_, _, q, hq.hasMarkedFibre hg hM, H 𝒳 M⟩

end Rules
open Rules

variable [Rigidity.RiemannExistence] (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P)
include hg hP

theorem isRegularAtLevel_mono (hφ : HasWeight k φ) (h : IsRegularAtLevel N φ) (hN : N' ≤ N) :
    IsRegularAtLevel N' φ := isRegularAtLevel_of_localModels hg hφ hP fun 𝒳 M => by
  obtain ⟨-, C, -⟩ := 𝒳.exists_coordinates N hg hP
  obtain ⟨f, hf, -⟩ := exists_representsOn C hg hφ h
  refine isRegularRule_of_value hg (f / M.logForm C ^ k) fun w t Y _ ht hY => ?_
  obtain ⟨X, r, q, hq, hX⟩ := ht.exists_hasMarkedFibre hg hY.1
  obtain ⟨e, he, rfl⟩ := hX.exists_keepsLevel hY
  rw [(he.mono hN).apply_map h]
  exact (hf N' M w t X r q ht hq).imp_right Eq.symm

omit [Fact p.Prime] [Rigidity.RiemannExistence] hg hP in
theorem apply_eq_of_isRegularAtLevel (h : IsRegularAtLevel N φ) {X Y : MarkedCurve g P}
    {e α} (he : X.Induces Y e α (.refl Qbar)) (hα : ∀ γ, γ⁻¹ * α γ ∈ N) (q : X.Frame) :
    φ Y (q.map e) = φ X q := h.apply_map he hα q

namespace GenericCurve
variable {𝒳 : GenericCurve g P} (h𝒳 : 𝒳.HasPrymLevels p) (C : Transfer.Coordinates 𝒳.K (3 * g - 3))
  (hC : ∀ i, C.x i ∈ 𝒳.val.range)
include h𝒳 hC

theorem exists_represents (hφ : HasWeight k φ) (h : IsRegularAtLevel N φ) : ∃! f, Represents C k f φ := by
  obtain ⟨N', hN'⟩ := exists_mem_moduliField C hC
  obtain ⟨f, hf, hm⟩ := exists_representsOn C hg hφ h
  obtain ⟨f, rfl⟩ : ∃ f', 𝒳.val f' = f := 𝒳.fieldRange_val.ge <| le_iSup 𝒳.moduliField _ <|
    hm (N ⊓ N') inf_le_left fun i => 𝒳.moduliField_antitone inf_le_right (hN' i)
  refine ⟨f, ⟨fun N M w t ht h0 => ?_, fun N M w t X r q ht hq => (hf N M w t X r q ht hq).2⟩, fun f' hf' => ?_⟩
  · obtain ⟨X, r, q, hq, -⟩ := ht.exists_hasMarkedFibre hg h0
    exact (hf N M w t X r q ht hq).1
  · obtain ⟨M, -⟩ := 𝒳.exists_localModel N (Classical.arbitrary _) hg
    exact 𝒳.val.injective ((hf N M).unique hg hφ (M' := M) fun w t X r q ht hq =>
      ⟨hf'.1 N M w t ht (hq.hasMarkedFibre hg ht).1, hf'.2 N M w t X r q ht hq⟩).symm

theorem IsRegular.exists_rule {f : 𝒳.F} (hf : IsRegular C k f) : ∃ N₀, ∀ N ≤ N₀, ∃ φ : Rule g P,
    HasWeight k φ ∧ IsRegularAtLevel N φ ∧ Represents C k f φ ∧ ∀ Y, φ Y ≠ 0 →
      ∃ w X e α, Nonempty (𝒳.Specialization w X) ∧ X.Induces Y e α (.refl Qbar) ∧ ∀ γ, γ⁻¹ * α γ ∈ N := by
  obtain ⟨N₁, h₁⟩ := exists_isRigid hg hP
  obtain ⟨N₂, h₂⟩ := 𝒳.exists_subset_levelField {f}
  obtain ⟨N₃, h₃⟩ := exists_mem_moduliField C hC
  refine ⟨N₁ ⊓ (N₂ ⊓ N₃), fun N hN => ?_⟩
  simp only [le_inf_iff] at hN
  have key (Y : MarkedCurve g P) : ∃ ψ : Y.Frame → Qbar, (∀ q q' d, FrameRatio q q' d → ψ q = d ^ k * ψ q') ∧
      (∀ (M : 𝒳.LocalModel N) w t q, M.HasCentre w t → M.HasMarkedFibre t Y q → ψ q = w (𝒳.val f / M.logForm C ^ k)) ∧
      (ψ ≠ 0 → ∃ (M : 𝒳.LocalModel N) (w t q : _), M.HasCentre w t ∧ M.HasMarkedFibre t Y q) := by
    by_cases H : ∃ (M : 𝒳.LocalModel N) (w t q : _), M.HasCentre w t ∧ M.HasMarkedFibre t Y q
    · obtain ⟨M₀, w₀, t₀, q₀, ht₀, hq₀⟩ := id H
      choose δ hδ using fun q => exists_frameRatio q q₀
      refine ⟨fun q => δ q ^ k * w₀ (𝒳.val f / M₀.logForm C ^ k), fun q q' d hd => ?_, fun M w t q ht hq => ?_, fun _ => H⟩
      · simp only [(hδ q).unique (hd.trans (hδ q')), mul_pow, mul_assoc]
      · obtain ⟨d, hd, e⟩ := exists_frameRatio_of_hasMarkedFibre hg (h₁.mono hN.1) hf
          (𝒳.moduliField_antitone hN.2.1 (h₂ (Finset.mem_singleton_self f)))
          (fun i => 𝒳.moduliField_antitone hN.2.2 (h₃ i)) ht ht₀ hq hq₀
        rw [e, hd.unique (hδ q)]
    · exact ⟨0, by simp, fun M w t q ht hq => (H ⟨M, w, t, q, ht, hq⟩).elim, fun h => (h rfl).elim⟩
  choose φ hk hv h0 using key
  have hφ : HasWeight k φ := fun Y q q' m h => hk Y q q' _ ⟨m, rfl, h⟩
  refine ⟨φ, hφ, isRegularAtLevel_of_localModels hg hφ hP fun 𝒴 M' => ?_, ⟨hf, fun _ _ w _ X r q _ hq => ?_⟩, fun Y hY => ?_⟩
  · by_cases! H : ∀ t Y q, M'.HasMarkedFibre t Y q → φ Y = 0
    · exact ⟨0, 0, fun t Y q h => by simp [H t Y q h]⟩
    obtain ⟨t', Y, q', hq', hY⟩ := H
    obtain ⟨M, w, t, q, ht, hq⟩ := h0 Y hY
    obtain ⟨σ, hσ, -⟩ := exists_conjugate_hasCentre hg ht hq hq'
    exact isRegularRule_of_value (M := conjugate M' σ hσ) hg _ fun w t X q ht hq =>
      ⟨hf N _ w t ht hq.1, (hv X _ w t q ht hq).symm⟩
  · obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
    exact (RepresentsOn.apply hg hφ (fun w t X r q ht hq =>
      have := hq.hasMarkedFibre hg ht; ⟨hf N M w t ht this.1, hv X M w t q ht this⟩) hM hq).2
  · obtain ⟨M, w, t, q, ht, hq⟩ := h0 Y hY
    obtain ⟨X, r, _, -, hX⟩ := ht.exists_hasMarkedFibre hg hq.1
    obtain ⟨_, he, -⟩ := hX.exists_keepsLevel hq
    obtain ⟨α, hα, hN⟩ := (ProCurve.mapsTo_iff hP (σ := .refl _)).1 he.mapsTo
    obtain ⟨e, he⟩ := MarkedCurve.toProCurve_induces.1 hα
    exact ⟨w, X, e, α, ⟨r⟩, he, hN⟩

end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
