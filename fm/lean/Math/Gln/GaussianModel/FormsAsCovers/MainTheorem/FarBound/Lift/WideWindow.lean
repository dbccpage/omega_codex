import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.CentredCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.RegularityPropagation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Ranks

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp coneObj)
open Rate.Roof (Rows Row toRows isIso_toRows serreQuotientRank serreQuotientRank_eq serreQuotientRank_map serreQuotientRank_le_tgt serreQuotientRank_comp_mono free exists_desc ofCycles homologyMap_ofCycles good_free exists_kill)
open scoped ENNReal
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open FormsAsCovers.Shear (twAdd twZero)
open Real

noncomputable def margin (r : ℕ) [NeZero r] : ℕ := ((Products.First.exists_spread r (2 * r + 12)).and (Filter.eventually_ge_atTop (r + 8))).exists.choose

set_option maxHeartbeats 800000 in
theorem exists_wide_key (r K : ℕ) [NeZero r] {a : ℕ} (big : r < a) : ∃ b ≥ a + K, ∃ ℓ ≥ b, ∃ C : ℝ, ∀ (i : Frame.Case r) {h}, IsAmple i.A h →
    ∀ {X Q : i.𝔸.Mod i.c.R} {Z η} (φ : Z ⟶ coh 0 X) (f : X ⟶ Q), (∀ n ∈ Icc 1 ℓ, irreg Q (n • h) ≤ η) →
    len ((coh 0 Q).obj (a • h)) ≤ rank (φ.app (a • h) ≫ (cohMap f).app _) + η → len ((coh 0 Q).obj (b • h)) ≤ len (Z.obj (b • h)) + C * η ∧
      (Clean i.A (ℓ • h) 0 X.obj → Clean i.A (ℓ • h) 0 Q.obj → len (Z.obj (b • h)) ≤ len ((coh 0 Q).obj (b • h)) + η → ∃ (O : _) (j : O ⟶ X),
        φ.app (a • h) ≫ (cohMap (toCone j)).app _ = 0 ∧ (∀ c, c - ℓ • h ∈ i.A.nef → ∀ n > 0, O.obj.hl c n = 0) ∧ size h (cone (j ≫ f)) ≤ C * η) := by
  obtain ⟨p, ap, C, C1, range⟩ := exists_range r a
  obtain ⟨b, wide, hull⟩ := exists_hull r (ap.trans (p.le_add_right K))
  have pb : p ≤ b := by omega
  obtain ⟨c, c1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ 2 ^ (r + 1) * (r + 2) ≤ c := ⟨_, le_max_left .., le_max_right ..⟩
  have bb : b ≤ (r + 2) * b := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨b, by omega, (r + 2) * b + r + 2, by omega, max ((r + 2) ^ b * c) (C * C * ((r + 2) * ((r + 2) ^ b * c + 1))), fun i h ample X Q Z η φ f reg onto => ?_⟩
  have pos := (Frame.irreg_nonneg ..).trans (reg 1 (mem_Icc.2 (by omega)))
  have later {Y} (ψ : Y ⟶ coh 0 Q) (l : len ((coh 0 Q).obj (a • h)) ≤ rank (ψ.app (a • h)) + η) {n} (u : a ≤ n) (v : n ≤ b) :
      len ((coh 0 Q).obj (n • h)) - rank (ψ.app (n • h)) ≤ (r + 2) ^ b * (c * η) := (rank_cokernel ψ _).ge.trans <|
    rank_up (𝔸 := ample.axes) (cokernel.π ψ) big (fun k m => (defect_coh_le_of_irreg_le (η := η) fun n l => by
      rw [← add_smul]; exact reg _ (by rw [mem_Icc] at m ⊢; omega)).trans (mul_le_mul_of_nonneg_right hc pos))
      ((rank_cokernel ψ (a • h)).trans_le (by nlinarith only [l, c1, pos])) u v
  refine ⟨by grw [← le_max_left]; linarith [later (φ ≫ cohMap f) onto (ap.trans pb) le_rfl, rank_le_src ((φ ≫ cohMap f).app (b • h))], fun x q small => ?_⟩
  obtain ⟨τ, k⟩ := range i ample
  have x' : Clean i.A ((r + 2) • b • h) 0 X.obj := x.mono (by rw [smul_smul]; exact nef_sub ample.nef)
  obtain ⟨O, j, clean, mono, first, last⟩ := hull i ample φ x'
  replace mono n (l : n ≤ p) := mono n (by omega)
  replace later {n} := @later _ (cohMap (j ≫ f)) (by
    have := mono a ap
    obtain ⟨w, e⟩ := (exact_tri (tri_cone j) _).lift' _ first
    grw [onto, ← e, Category.assoc, rank_comp_le_right w]; simp) n
  obtain ⟨t, m, near⟩ := k.near (η := (r + 1) * η + (r + 2) * ((r + 2) ^ b * (c * η))) (j ≫ f) fun n m => by
    rw [mem_Icc] at m
    refine ⟨?_, fun j l => ⟨clean (nef_sub ample.nef) j l, q (nef_sub ample.nef) j l⟩⟩
    obtain ⟨K, z, t⟩ := IsTri.cocone (j ≫ f)
    have := mono n m.2
    have h₁ := x'.rank_le (nsmul_mem ample.nef n) (nef_sub ample.nef) (z ≫ j)
    have h₂ := rank_frobenius ((cohMap z).app (b • h)) ((cohMap j).app _) ((cohMap f).app _)
    have h₃ := later (ap.trans pb) le_rfl
    have h₄ := app_comp_app t (b • h)
    simp only [cohMap_comp, GrMod.comp_app] at h₁ h₃ h₄
    rw [rank_comp_mono] at h₁; rw [h₄, RamanujanBound.rank_zero] at h₂
    grw [show rank ((cohMap z).app (b • h) ≫ (cohMap j).app _) ≤ η + (r + 2) ^ b * (c * η) by linarith [rank_le_of_zero last, rank_le_src (φ.app (b • h))]] at h₁
    linarith [isoError_eq ((cohMap (j ≫ f)).app (n • h)), len_tri t (n • h), later m.1 (m.2.trans pb)]
  have : Epi ((cohMap (τ.loι t O)).app (a • h)) := (exact_tri (τ.isTri t O) _).epi_f <|
    (len_eq_zero_iff.1 (len_eq_zero (k.left ((τ.above_hi t O).mono (by linarith [m.1])) (nef_sub ample.nef) 0 one_pos))).eq_of_tgt ..
  refine ⟨_, τ.loι t O ≫ j, zero_of_onto _ first, fun c l n => k.no_pos ((τ.below_lo ..).mono (by linarith [m.2])) (nef_trans l (nef_sub ample.nef)), ?_⟩
  grw [k.le_mass, Category.assoc, near, k.hi_le fun n m => pos_le_irreg.trans (reg n (by rw [mem_Icc] at m ⊢; omega)), ← le_max_right]
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
theorem exists_wide_window (r K : ℕ) [NeZero r] {a : ℕ} (big : r < a) : ∃ b o N : ℕ, (2 ≤ o ∧ o + r ≤ N) ∧ (a + K ≤ b ∧ b + K < o ∧ o + K ≤ N) ∧
    ∀ C₀ : ℝ, ∀ᶠ C in atTop, ∀ (i : Frame.Case r) {h z} {σ : Stability (i.𝔸.Mod i.c.R)},
    Rate.Moves i.𝒜 .univ → IsSharp i.A h C₀ z σ → IsWindow i.A h a b N C (σ.comap (tw _ _ (o • h))) := by
  obtain ⟨b, ab, ℓ, bl, C₁, key⟩ := exists_wide_key r K big
  obtain ⟨q, lq, C₂, one₂, first⟩ := exists_range r ((r + 2) * b + ℓ + K)
  obtain ⟨N, qN, C₃, one₃, second⟩ := exists_range r (q + 2)
  refine ⟨b, q + 1, N + r + K, by omega, by omega, fun C₀ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, cost r (q + 1 : ℕ) = c := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ cost_twist_constant_pos ..
  filter_upwards [(eventually_all_finset {C₀, C₀ * c, C₀ * c * C₁, C₁, c * Frame.cutCostErrorConstant r C₀ * c, 4000 * C₀ * c * C₂ * C₂, 4000 * C₀ * c * C₃ * C₃}).2
    fun x _ => eventually_ge_atTop x] with C hC
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at hC
  obtain ⟨l₀, l₁, l₂, l₃, l₄, l₅, l₆⟩ := hC
  intro i h z σ moves f
  have nef := f.ample.nef; have one := f.one_le; have := pi_gt_three
  obtain ⟨⟨τ, k⟩, τ', k'⟩ := And.intro (first i f.ample) (second i f.ample)
  have dom : Dom i.A (((q + 1 : ℕ) : ℝ) • h) ((q + 1) • h) := (Dom.refl (nsmul_mem nef (q + 1))).congr
  have back (X : i.𝔸.Mod i.c.R) := twAdd (add_neg_cancel ((q + 1) • h)) X ≪≫ twZero rfl X
  have swap g (X : i.𝔸.Mod i.c.R) := twAdd (add_comm ((q + 1) • h) g) X ≪≫ (twAdd rfl X).symm
  have size₁ (X : i.𝔸.Mod i.c.R) := hc ▸ size_tw nef dom X
  have size₂ X := hc ▸ ((isSize_size h).iso (back X)).ge.trans (size_tw nef dom.neg _)
  set ρ := σ.comap (tw i.𝔸 i.c.R ((q + 1) • h))
  have mass X : ρ.mass X ≤ C₀ * c * size h X := by grw [Stability.mass_comap, f.mass_le, size₁, mul_assoc]
  have below {X : i.𝔸.Mod i.c.R} (x : ∀ c, c - q • h ∈ i.A.nef → ∀ j > 0, X.obj.hl c j = 0) : ρ.below (1 / 10) X :=
    f.of_no_pos fun g d j p => (cohomologyLength_twist₂ ..).trans (x _ (by convert d.1 using 1; module) j p)
  have low X := below (X := τ.lo (1 / 10) X) fun _ m _ => k.no_pos (τ.below_lo ..).mono m
  have high X : ρ.above (-(1 / 10)) (τ'.hi (-(1 / 10)) X) :=
    f.of_no_neg fun g d j p => (cohomologyLength_twist₂ ..).trans (k'.clean (τ'.above_hi ..).mono (by convert d.2 using 1; module) j p)
  have left {X} (x : ρ.above (1 / 5) X) := k.left (X := X) <| Slicing.isZero_lo.1 <| (IsZero.iff_id_eq_zero _).2 <|
    (τ.below_lo ..).hom_ext (((low X).perp x (by norm_num) _).trans zero_comp.symm)
  have clean {X} (x : ρ.above (-2) X) : Clean i.A (ℓ • h) 0 X.obj := fun c m j l => by
    simpa [Frame.homologyLength_shift] using left (x.shift (-1)) (nef_trans (nef_sub nef) m) (j + 1) (by omega)
  have mem : 1 ∈ Icc 1 (N + r + K) := mem_Icc.2 (by omega)
  refine ⟨f.ample, by omega, one.trans l₀, Shear.isComplete_comap _ f.complete, fun X => (mass X).trans (mul_le_mul_of_nonneg_right l₁ (size_nonneg ..)), fun X => ?_,
    fun m x => (f.up m x).of_iso (swap ..), fun {δ g} p d => ?_, fun {X Y Z θ} t x y => ?_, fun x => (left x).mono (by rw [smul_smul]; exact nef_sub nef),
    fun {X η} l => ?_, fun {X η} l => ?_, fun {X Q Z η} φ u reg onto => ?_⟩
  · have := ρ.mass_nonneg X
    grw [← l₁, size₂, f.le_mass, Stability.mass_comap]; linarith only
  · have t := (f.turns p d).mono (mul_le_mul_of_nonneg_right l₀ p)
    exact ⟨fun _ _ x => (t.below x).of_iso (swap ..), fun _ _ x => (t.above x).of_iso (swap ..)⟩
  · have b := f.cut moves (t.map (tw _ _ ((q + 1) • h))) (Slicing.below.mono (σ := σ.toSlicing) x) y
    have := b.nonneg; have := size_nonneg h Y
    refine ⟨one_pos, by linarith, ?_, fun {δ g} s p l d => ?_⟩
    · grw [size₂ X, (one_mul _).ge.trans b.size, size₁, ← l₄]; linarith only
    have := loss_nonneg h g s Y
    grw [← (isSize_loss h g s).iso (back X), loss_tw nef dom.neg, hc, (one_mul _).ge.trans (b.loss s p l d), size₁, loss_tw nef dom, hc, ← l₄]; linarith only
  · have := side_nonneg.trans (l 1 mem)
    grw [hi_ext ρ (τ.isExt (1 / 10) X) (1 / 10) (1 / 5), ρ.mass_hi_eq_zero.2 (low X), ρ.mass_hi_le, mass, k.le_mass,
      k.hi_le fun n m => l n (by rw [mem_Icc] at m ⊢; omega), ← l₅]
    linarith only
  · have := side_nonneg.trans (l 1 mem)
    grw [lo_ext ρ (τ'.isExt (-(1 / 10)) X) (-(1 / 10)) (-(1 / 5)), ρ.mass_lo_eq_zero.2 (high X), ρ.mass_lo_le, mass, k'.le_mass,
      k'.lo_le fun n m => l n (by rw [mem_Icc] at m ⊢; omega), ← l₆]
    linarith only
  have := (Frame.irreg_nonneg ..).trans (reg 1 mem)
  obtain ⟨later, key⟩ := key i f.ample φ u (fun n m => reg n (by rw [mem_Icc] at m ⊢; omega)) onto
  refine ⟨by grw [later, l₃], fun x y small => ?_⟩
  obtain ⟨O, j, z, pos, near⟩ := key (clean x) (clean y) small
  exact ⟨O, j, z, below fun c m => pos c (nef_trans m (nef_sub nef)), by grw [mass, near, ← l₂]; linarith only⟩

end FormsAsCovers.Summit.Robustness.Ranks
