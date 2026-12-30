import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.ParametricGroups
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma cross_cons_ev {Z : Type} (G : ParametricGroup B Z) (L : List (ParametricGroup B Z)) (z : Z) :
    cross W ((G :: L).map (·.ev z)) =
      (L.map fun G' => ∏ a, ∏ b, W.pf (G.α z + G'.α z) (G.π a, G.s z a) (G'.π b, G'.s z b)).prod *
        cross W (L.map (·.ev z)) := by
  simp [cross, ParametricGroup.ev, List.map_map, List.map_ofFn, List.prod_ofFn, Function.comp_def]

lemma groupRank_map_ev {Z : Type} (L : List (ParametricGroup B Z)) (z : Z) :
    rkG (L.map (·.ev z)) = (L.map fun G => ∑ a, B.rank (G.π a)).sum := by
  simp [rkG, rkL, ParametricGroup.ev, List.map_map, List.map_ofFn, List.sum_ofFn, Function.comp_def]

lemma isOpen_setOf_abs_re_add_abs_re_lt : IsOpen {v : ℂ × ℂ × ℂ | |v.2.1.re| + |v.2.2.re| < v.1.re} :=
  isOpen_lt (by fun_prop) (by fun_prop)

section good
variable {Z : Type} {Gd : (Z → ℂ) → Prop} (hC : IsClosedUnderEntireCalculus Gd) (hB : B.toPlaces.HasBoundedNormMultiplicity) (S' : Set Z)
  (hcomp3 : ∀ (F : ℂ × ℂ × ℂ → ℂ) (D : Set (ℂ × ℂ × ℂ)), IsOpen D → DifferentiableOn ℂ F D →
    ∀ f g h, Gd f → Gd g → Gd h → (∀ z ∈ S', (f z, g z, h z) ∈ D) → Gd fun z => F (f z, g z, h z))
  (hpf : ∀ π π', W.Pool c i π → W.Pool c i π' →
    DifferentiableOn ℂ (fun v : ℂ × ℂ × ℂ => W.pf v.1 (π, v.2.1) (π', v.2.2)) {v | |v.2.1.re| + |v.2.2.re| < v.1.re})
include hC hcomp3 hpf

lemma cross_good (x : ℝ) (L : List (ParametricGroup B Z)) (hL : ∀ G ∈ L, Gd G.α ∧ ∀ a, Gd fun z => G.s z a)
    (hx : ∀ G ∈ L, (∀ a, W.Pool c i (G.π a)) ∧ ∀ z ∈ S', 0 ≤ (G.α z).re ∧ ∀ a, |(G.s z a).re| ≤ x)
    (ht : ∀ G ∈ L.tail, ∀ z ∈ S', 2 * x < (G.α z).re) :
    Gd fun z => cross W (L.map (·.ev z)) := by
  induction L with
  | nil => simpa [cross] using hC.const 1
  | cons G L ih =>
    have e := fun z => cross_cons_ev (W := W) G L z
    simp only [e]
    refine hC.mul _ _ ?_ (ih (fun G' h => hL G' (List.mem_cons_of_mem _ h))
      (fun G' h => hx G' (List.mem_cons_of_mem _ h))
      (fun G' h => ht G' (by simp only [List.tail_cons]; exact List.mem_of_mem_tail h)))
    refine hC.list_prod L _ fun G' hG' => hC.fin_prod _ fun a => hC.fin_prod _ fun b => ?_
    have hG := hL G (List.mem_cons_self ..)
    have hG'' := hL G' (List.mem_cons_of_mem _ hG')
    have hxG := hx G (List.mem_cons_self ..)
    have hxG' := hx G' (List.mem_cons_of_mem _ hG')
    refine hcomp3 (fun v => W.pf v.1 (G.π a, v.2.1) (G'.π b, v.2.2)) _ isOpen_setOf_abs_re_add_abs_re_lt
      (hpf _ _ (hxG.1 a) (hxG'.1 b)) _ _ _ (hC.add _ _ hG.1 hG''.1) (hG.2 a) (hG''.2 b) ?_
    intro z hz
    have h1 := (hxG.2 z hz).1
    have h2 := (hxG.2 z hz).2 a
    have h3 := (hxG'.2 z hz).2 b
    have h4 := ht G' (by simpa using hG') z hz
    show |(G.s z a).re| + |(G'.s z b).re| < (G.α z + G'.α z).re
    rw [Complex.add_re]; linarith

include hB in
theorem integrand_regular
    (hmean : ∀ a : Z → B.P → ℂ, (∀ p, Gd fun z => a z p) →
      (∃ M, ∀ z ∈ S', ∀ p, ‖a z p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → Gd fun z => W.placewiseMean i 1 (a z))
    (hΓ : ∀ gs : List (Grp B), ∫ o, (gs.map fun g => W.Γs i g.1 g.2 o).prod ∂W.μΩ i = 1)
    {F : Finset B.P} {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)}
    (hF : ∀ p ∉ F, a₀ p = 0 ∧ (∀ l ∈ la, l p = 0) ∧ ∀ l ∈ lo, l p = 0)
    (x : ℝ) (u : Z → ℂ) (hu : Gd u) (L : List (ParametricGroup B Z)) (hL : ∀ G ∈ L, Gd G.α ∧ ∀ a, Gd fun z => G.s z a)
    (hx : ∀ G ∈ L, (∀ a, W.Pool c i (G.π a)) ∧ ∀ z ∈ S', 0 ≤ (G.α z).re ∧ ∀ a, |(G.s z a).re| ≤ x)
    (ht : ∀ G ∈ L.tail, ∀ z ∈ S', 2 * x < (G.α z).re)
    (hball : ∃ M, ∀ z ∈ S', ∀ p, ‖(sh a₀ (u z) + TotalGroupData W (L.map (·.ev z))) p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    Gd fun z => HighRankIntegrand W c i a₀ la lo (u z) (L.map (·.ev z)) := by
  by_cases hR : c.R < (L.map fun G => ∑ a, B.rank (G.π a)).sum
  · simp only [HighRankIntegrand, groupRank_map_ev, hR, if_true, integrand]
    have hJ := good_TotalGroupData (W := W) hC hB L hL
    refine hC.mul _ _ (hC.mul _ _ (hC.mul _ _ (hC.mul _ _ (hC.mul _ _ ?_ ?_) ?_) ?_) ?_) ?_
    · exact cross_good hC S' hcomp3 hpf x L hL hx ht
    · simp only [D]
      exact hC.ent Complex.exp Complex.differentiable_exp _
        (good_pairing_shift_left hC hB (fun p hp => (hF p hp).1) _ hJ u hu)
    · refine hmean _ (fun p => ?_) hball
      simp only [Pi.add_apply, sh]
      exact hC.add _ _ (hC.mul _ _ (hC.const _)
        (hC.cpow _ (by exact_mod_cast cast_nm_ne_zero_of_ax hB p) _ (hC.neg _ hu))) (hJ p)
    · simp only [hΓ]; exact hC.const 1
    · have e : ∀ z, ((List.map (sh · (u z)) la).zip (L.map (·.ev z)).tail).map
          (fun x => pr x.1 (W.J x.2.2)) = (la.zip L.tail).map fun y => pr (sh y.1 (u z)) (W.J (y.2.ev z).2) := by
        intro z
        rw [← List.map_tail, List.zip_map, List.map_map]; rfl
      simp only [e]
      refine hC.list_prod _ _ fun y hy => ?_
      have hyl : y.1 ∈ la := (List.of_mem_zip hy).1
      have hyG : y.2 ∈ L := List.mem_of_mem_tail (List.of_mem_zip hy).2
      exact good_pairing_shift_left hC hB (fun p hp => (hF p hp).2.1 _ hyl) _
        (fun q => good_J hC hB y.2.π y.2.s (hL y.2 hyG).2 q) u hu
    · have e : ∀ z, (List.map (sh · (u z)) lo).map (fun a => pr a (TotalGroupData W (L.map (·.ev z)))) =
          lo.map fun l => pr (sh l (u z)) (TotalGroupData W (L.map (·.ev z))) := by
        intro z; rw [List.map_map]; rfl
      simp only [e]
      exact hC.list_prod _ _ fun l hl => good_pairing_shift_left hC hB (fun p hp => (hF p hp).2.2 _ hl) _ hJ u hu
  · simp only [HighRankIntegrand, groupRank_map_ev, hR, if_false]; exact hC.const 0

end good

end ArtinGaloisProofs.A6High
