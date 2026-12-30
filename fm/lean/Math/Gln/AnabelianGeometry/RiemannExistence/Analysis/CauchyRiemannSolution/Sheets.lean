import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Set Filter Topology
open scoped Classical

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem locSec_eventuallyEq (hc : Cov S Y p) {V V' : Set ℂ} {s s' : ℂ → Y}
    (hs : IsLocSec p V s) (hs' : IsLocSec p V' s') {z : ℂ} (hz : z ∈ V) (hz' : z ∈ V')
    (he : s z = s' z) : s =ᶠ[𝓝 z] s' := by
  obtain ⟨e, hye, hpe⟩ := hc.cov.isLocalHomeomorph (s z)
  have h1 : ContinuousAt s z := hs.2.2.1.continuousAt (hs.1.mem_nhds hz)
  have h2 : ContinuousAt s' z := hs'.2.2.1.continuousAt (hs'.1.mem_nhds hz')
  have hye' : s' z ∈ e.source := he ▸ hye
  filter_upwards [h1.preimage_mem_nhds (e.open_source.mem_nhds hye),
    h2.preimage_mem_nhds (e.open_source.mem_nhds hye'), hs.1.mem_nhds hz,
    hs'.1.mem_nhds hz'] with w hw1 hw2 hw3 hw4
  apply e.injOn hw1 hw2
  have : p (s w) = p (s' w) := Subtype.ext (by rw [hs.2.2.2 w hw3, hs'.2.2.2 w hw4])
  rw [hpe] at this
  exact this

theorem dbarOnCover_apply_section (hc : Cov S Y p) {V : Set ℂ} {s : ℂ → Y} (hs : IsLocSec p V s)
    (b : Y → ℂ) {z : ℂ} (hz : z ∈ V) : dbarOnCover p b (s z) = dbar (b ∘ s) z := by
  have hpz : ((p (s z) : Base S) : ℂ) = z := hs.2.2.2 z hz
  have hex : ∃ V s', IsLocSec p V s' ∧ ((p (s z) : Base S) : ℂ) ∈ V ∧ s' (p (s z)) = s z :=
    ⟨V, s, hs, by rw [hpz]; exact hz, by rw [hpz]⟩
  rw [dbarOnCover, dif_pos hex]
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  generalize Classical.choose (Classical.choose_spec hex) = s' at hspec ⊢
  generalize Classical.choose hex = V' at hspec
  obtain ⟨hs', hm, he⟩ := hspec
  rw [hpz] at hm he ⊢
  have h := locSec_eventuallyEq hc hs' hs hm hz he
  have h' : (b ∘ s') =ᶠ[𝓝 z] (b ∘ s) := h.fun_comp b
  unfold dbar
  rw [h'.fderiv_eq]

theorem smoothY_diffAt {b : Y → ℂ} (hb : SmoothY p b) {V : Set ℂ} {s : ℂ → Y}
    (hs : IsLocSec p V s) {z : ℂ} (hz : z ∈ V) : DifferentiableAt ℝ (b ∘ s) z :=
  ((hb V s hs).differentiableOn (by simp)).differentiableAt (hs.1.mem_nhds hz)

theorem dbarOnCover_add {b c : Y → ℂ} (hb : SmoothY p b) (hc' : SmoothY p c) (y : Y) :
    dbarOnCover p (b + c) y = dbarOnCover p b y + dbarOnCover p c y := by
  unfold dbarOnCover
  split_ifs with h
  · have hspec := Classical.choose_spec (Classical.choose_spec h)
    generalize Classical.choose (Classical.choose_spec h) = s' at hspec ⊢
    generalize Classical.choose h = V' at hspec
    obtain ⟨hs', hm, -⟩ := hspec
    have e : (b + c) ∘ s' = b ∘ s' + c ∘ s' := rfl
    unfold dbar
    rw [e, fderiv_add (smoothY_diffAt hb hs' hm) (smoothY_diffAt hc' hs' hm)]
    simp only [ContinuousLinearMap.add_apply]
    ring
  · simp

theorem dbarOnCover_smul {b : Y → ℂ} (hb : SmoothY p b) (a : ℂ) (y : Y) :
    dbarOnCover p (a • b) y = a * dbarOnCover p b y := by
  unfold dbarOnCover
  split_ifs with h
  · have hspec := Classical.choose_spec (Classical.choose_spec h)
    generalize Classical.choose (Classical.choose_spec h) = s' at hspec ⊢
    generalize Classical.choose h = V' at hspec
    obtain ⟨hs', hm, -⟩ := hspec
    have e : (a • b) ∘ s' = a • (b ∘ s') := rfl
    unfold dbar
    rw [e, fderiv_const_smul (smoothY_diffAt hb hs' hm) a]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · simp

theorem dbar_contOn {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f V) : ContinuousOn (dbar f) V := by
  have h := hf.continuousOn_fderiv_of_isOpen hV (by simp)
  unfold dbar
  exact continuousOn_const.mul ((h.clm_apply continuousOn_const).add
    (continuousOn_const.mul (h.clm_apply continuousOn_const)))

structure Sheets (S : Set ℂ) (Y : Type) [TopologicalSpace Y] (p : Y → Base S) where
  d : ℕ → ℕ
  O : ℕ → Set ℂ
  s : ℕ → ℕ → ℂ → Y
  isOpen : ∀ n, IsOpen (O n)
  sub : ∀ n, O n ⊆ Sᶜ
  cover : ∀ z, z ∉ S → ∃ n, z ∈ O n
  sec : ∀ n j, j < d n → IsLocSec p (O n) (s n j)
  surj : ∀ n z, z ∈ O n → ∀ y : Y, ((p y : Base S) : ℂ) = z → ∃ j < d n, s n j z = y
  inj : ∀ n z, z ∈ O n → ∀ j j', j < d n → j' < d n → s n j z = s n j' z → j = j'

theorem exists_sheets (hc : Cov S Y p) (y0 : Y) : Nonempty (Sheets S Y p) := by
  have hSo : IsOpen (Sᶜ : Set ℂ) := hc.fin.isClosed.isOpen_compl
  choose U hxU hUo hUp H hH using fun x : Base S => (hc.cov x).2
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hne : T.Nonempty := by
    obtain ⟨z, hz⟩ := hc.fin.infinite_compl.nonempty
    have h1 : (⟨z, hz⟩ : Base S) ∈ ⋃ x, U x := mem_iUnion.2 ⟨_, hxU _⟩
    rw [← hT] at h1
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 h1
    exact ⟨x, hx⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hne
  have hcov : ∀ x : Base S, ∃ n, x ∈ U (f n) := by
    intro x
    have h1 : x ∈ ⋃ x, U x := mem_iUnion.2 ⟨_, hxU _⟩
    rw [← hT, hf] at h1
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := mem_iUnion₂.1 h1
    exact ⟨n, h⟩
  have : ∀ n, Finite (p ⁻¹' {f n}) := fun n => (hc.fib (f n)).to_subtype
  let d : ℕ → ℕ := fun n => Nat.card (p ⁻¹' {f n})
  let e : ∀ n, Fin (d n) ≃ (p ⁻¹' {f n}) := fun n => (Finite.equivFin _).symm
  let b : ℂ → Base S := fun z => if hz : z ∈ S then f 0 else ⟨z, hz⟩
  have hb : ∀ (x : Base S), b x = x := fun x => by simp [b, x.2]
  have hO : ∀ n z, z ∈ Subtype.val '' U (f n) → b z ∈ U (f n) := by
    rintro n _ ⟨x, hx, rfl⟩; rw [hb]; exact hx
  let s : ℕ → ℕ → ℂ → Y := fun n j z =>
    if h : b z ∈ U (f n) ∧ j < d n then ((H (f n)).symm (⟨b z, h.1⟩, e n ⟨j, h.2⟩) : Y) else y0
  have hs : ∀ n j z (h1 : b z ∈ U (f n)) (h2 : j < d n),
      s n j z = ((H (f n)).symm (⟨b z, h1⟩, e n ⟨j, h2⟩) : Y) := fun n j z h1 h2 => by
    simp only [s, dif_pos (And.intro h1 h2)]
  have hp : ∀ n (w : U (f n)) i, p ((H (f n)).symm (w, i) : Y) = w := fun n w i => by
    rw [← hH (f n) ((H (f n)).symm (w, i)), Homeomorph.apply_symm_apply]
  have hbz : ∀ n z, z ∈ Subtype.val '' U (f n) → ((b z : Base S) : ℂ) = z := by
    rintro n _ ⟨x, -, rfl⟩; rw [hb]
  have fsub : ∀ n, Subtype.val '' U (f n) ⊆ Sᶜ := by
    rintro n _ ⟨x, -, rfl⟩; exact x.2
  have fcover : ∀ z, z ∉ S → ∃ n, z ∈ Subtype.val '' U (f n) := by
    intro z hz
    obtain ⟨n, h⟩ := hcov ⟨z, hz⟩
    exact ⟨n, ⟨_, h, rfl⟩⟩
  have fsec : ∀ n j, j < d n → IsLocSec p (Subtype.val '' U (f n)) (s n j) := by
    intro n j hj
    refine ⟨hSo.isOpenMap_subtype_val _ (hUo _), ?_, ?_, ?_⟩
    · ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨x, -, rfl⟩; exact x.2
    · rw [continuousOn_iff_continuous_restrict]
      show Continuous (fun w : (Subtype.val '' U (f n)) => s n j w.1)
      have he : (fun w : (Subtype.val '' U (f n)) => s n j w.1) = fun w =>
          ((H (f n)).symm (⟨b w.1, hO n w.1 w.2⟩, e n ⟨j, hj⟩) : Y) := by
        funext w; exact hs n j w.1 _ hj
      rw [he]
      have hbc : Continuous fun w : (Subtype.val '' U (f n)) => (⟨b w.1, hO n w.1 w.2⟩ : U (f n)) := by
        have : (fun w : (Subtype.val '' U (f n)) => (⟨b w.1, hO n w.1 w.2⟩ : U (f n))) =
            fun w => ⟨⟨w.1, by obtain ⟨x, -, hx⟩ := w.2; rw [← hx]; exact x.2⟩, by
              have h := hO n w.1 w.2
              have h2 : b w.1 = ⟨w.1, by obtain ⟨x, -, hx⟩ := w.2; rw [← hx]; exact x.2⟩ := by
                simp only [b, dif_neg (show w.1 ∉ S by obtain ⟨x, -, hx⟩ := w.2; rw [← hx]; exact x.2)]
              rw [h2] at h; exact h⟩ := by
          funext w; apply Subtype.ext
          simp only [b, dif_neg (show w.1 ∉ S by obtain ⟨x, -, hx⟩ := w.2; rw [← hx]; exact x.2)]
        rw [this]
        exact (continuous_subtype_val.subtype_mk _).subtype_mk _
      exact continuous_subtype_val.comp ((H (f n)).symm.continuous.comp (hbc.prodMk continuous_const))
    · intro z hz
      rw [hs n j z (hO n z hz) hj, hp]; exact hbz n z hz
  have fsurj : ∀ n z, z ∈ Subtype.val '' U (f n) → ∀ y : Y, ((p y : Base S) : ℂ) = z →
      ∃ j < d n, s n j z = y := by
    intro n z hz y hy
    have hpy : p y = b z := Subtype.ext (by rw [hy, hbz n z hz])
    have hyU : y ∈ p ⁻¹' U (f n) := by simp only [mem_preimage, hpy]; exact hO n z hz
    refine ⟨((e n).symm (H (f n) ⟨y, hyU⟩).2).1, ((e n).symm _).2, ?_⟩
    rw [hs n _ z (hO n z hz) ((e n).symm _).2]
    have h1 : (⟨b z, hO n z hz⟩ : U (f n)) = (H (f n) ⟨y, hyU⟩).1 :=
      Subtype.ext (by rw [hH]; exact hpy.symm)
    simp only [Fin.eta, Equiv.apply_symm_apply, h1, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have finj : ∀ n z, z ∈ Subtype.val '' U (f n) → ∀ j j', j < d n → j' < d n →
      s n j z = s n j' z → j = j' := by
    intro n z hz j j' hj hj' hjj
    rw [hs n j z (hO n z hz) hj, hs n j' z (hO n z hz) hj'] at hjj
    have := congrArg (fun w => (H (f n) w).2) (Subtype.ext hjj)
    simp only [Homeomorph.apply_symm_apply] at this
    exact congrArg Fin.val ((e n).injective this)
  exact ⟨⟨d, fun n => Subtype.val '' U (f n), s, fun n => hSo.isOpenMap_subtype_val _ (hUo _),
    fsub, fcover, fsec, fsurj, finj⟩⟩

end NonPolarizableAndCovers

end
