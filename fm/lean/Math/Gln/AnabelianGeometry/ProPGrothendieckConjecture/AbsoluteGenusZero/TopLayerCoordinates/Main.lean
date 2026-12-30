import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.NormalisedCoordinate.DivisorCharacter

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open scoped Classical
theorem crossRatio_mem_of_base_points {F : Type} [Field F] (L : Subfield F) {a b c : F} (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) {x y z w : F}
    (hx : xr a b c x ∈ L) (hy : xr a b c y ∈ L) (hz : xr a b c z ∈ L) (hw : xr a b c w ∈ L) : xr x y z w ∈ L := by
  have ab' := sub_ne_zero.2 ab
  have ca' := sub_ne_zero.2 ca
  have cb' := sub_ne_zero.2 cb
  obtain ⟨q, hq⟩ : ∃ q, q = (a - b) * (c - b) / (c - a) := ⟨_, rfl⟩
  have q0 : q ≠ 0 := hq ▸ div_ne_zero (mul_ne_zero ab' cb') ca'
  obtain ⟨t, ht⟩ : ∃ t : F → F, t = fun x => if x = b then q else x - b := ⟨_, rfl⟩
  have t0 : ∀ x, t x ≠ 0 := fun x => by
    subst ht
    dsimp only
    split_ifs with e
    exacts [q0, sub_ne_zero.2 e]
  have m : ∀ {x y}, xr a b c x ∈ L → xr a b c y ∈ L → (x - y) * q / (t x * t y) ∈ L := fun {x y} hx hy => by
    subst ht
    dsimp only
    split_ifs with e f f
    · simp [e, f]
    · have := sub_ne_zero.2 f
      rw [show (x - y) * q / (q * (y - b)) = -1 by rw [e]; field_simp; ring]
      exact neg_mem L.one_mem
    · have := sub_ne_zero.2 e
      rw [show (x - y) * q / ((x - b) * q) = 1 by rw [f]; field_simp]
      exact L.one_mem
    · have := sub_ne_zero.2 e
      have := sub_ne_zero.2 f
      rw [show (x - y) * q / ((x - b) * (y - b)) = xr a b c x - xr a b c y by rw [hq, xr, xr]; field_simp; ring]
      exact sub_mem hx hy
  have := div_mem (mul_mem (m hw hx) (m hz hy)) (mul_mem (m hw hy) (m hz hx))
  have e : ∀ A B x y, A * q / (t w * t x) * (B * q / (t z * t y)) = A * B * (q * q / (t w * t z * (t x * t y))) := fun _ _ _ _ => by ring
  rwa [e, e, mul_comm (t y), mul_div_mul_right _ _ (div_ne_zero (mul_ne_zero q0 q0) (mul_ne_zero (mul_ne_zero (t0 _) (t0 _)) (mul_ne_zero (t0 _) (t0 _))))] at this
theorem eq_of_crossRatio_eq_third {F : Type} [Field F] {a b c d w : F} (ab : a ≠ b) (ca : c ≠ a) (da : d ≠ a) (wa : w ≠ a) (wb : w ≠ b) (h : xr a b c w = xr a b d w) : c = d := by
  have n := fun {x y : F} (h : x ≠ y) => sub_ne_zero.2 h
  rw [xr, xr, div_eq_div_iff (mul_ne_zero (n wb) (n ca)) (mul_ne_zero (n wb) (n da))] at h
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (n ab) (n wa)) (n wb)) (by linear_combination -h)
theorem ringHom_map_crossRatio₂ {k F : Type} [Field k] [Field F] (f : k →+* F) (a b c d : k) : f (xr a b c d) = xr (f a) (f b) (f c) (f d) := by simp [xr]
theorem surfaceZariskiDensity_of_layersGenusZero (ly : LayersGenusZero) (xa : FieldMapsMoveCrossRatios) (xe : CoordinateAutomorphismExtension) : FixedCoordinateCriterion := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc u w ζ γ g fm og
  have H : AllLayersGenusZero S := ly p n P S
  replace xa := xa p n P S F M C h p2 mc u w ζ γ g fm og
  replace xe := xe p n P S F M C h p2 mc u w ζ γ g fm og
  have inj := (algebraMap (PadicAlgCl p) F).injective
  have ne : ∀ {O a b}, IsLayer₂ S O → ¬ SameCuspClass O a b → algebraMap _ F (u O a) ≠ algebraMap _ F (u O b) := fun l t e => t ((fm.1.sep _ _ _ l).1 (inj e))
  have tr : ∀ {O}, IsLayer₂ S O → ∀ x, w O ≠ algebraMap (PadicAlgCl p) F x := fun {O} l x e =>
    transcendental_of_trdeg_one_le_adjoin mc.1.2.1 (fm.2 O l).1.1 (e ▸ isAlgebraic_algebraMap x)
  have all : ∀ {O a b c}, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → γ (wn u w O a b c) = wn u w O a b c → (∀ d, g (cr u O a b c d) = cr u O a b c d) →
      ∀ x y z, γ (wn u w O x y z) = wn u w O x y z ∧ ∀ d, g (cr u O x y z d) = cr u O x y z d := fun {O a b c} l t i j x y z => by
    have s := fun {a b} (t : ¬ SameCuspClass O a b) => mt (fm.1.sep O a b l).1 t
    have j' : ∀ d, xr (algebraMap _ F (u O a)) (algebraMap _ F (u O b)) (algebraMap _ F (u O c)) (algebraMap _ F (u O d)) ∈ γ.toRingHom.eqLocusField (.id F) := fun d => by
      rw [← ringHom_map_crossRatio₂]
      exact (og _).trans (congrArg _ (j d))
    exact ⟨crossRatio_mem_of_base_points (γ.toRingHom.eqLocusField (.id F)) (ne l t.1) (ne l t.2.1) (ne l t.2.2) (j' x) (j' y) (j' z) i,
      fun d => crossRatio_mem_of_base_points (g.toRingHom.eqLocusField (.id _)) (s t.1) (s t.2.1) (s t.2.2) (j x) (j y) (j z) (j d)⟩
  have kp : ∀ {O a b} {κ : CuspidalAut S}, IsLayer₂ S O → ¬ SameCuspClass O a b → ActsByCuspidalAut h γ κ → CuspidalAut.mp κ O = O → SameCuspClass O (κ.1.2.2 a) a → SameCuspClass O (κ.1.2.2 b) b →
      (∀ z, γ (wn u w O a b z) = wn u w O a b z) → CuspidalAut.PreservesLayerAndCuspClasses κ O := fun {O a b κ} l t x m ka kb i => ⟨m, fun d => by
    have v := fun a b => (((H O l).2.2.2 κ).2 a b).1
    rw [m] at v
    by_cases da : SameCuspClass O d a
    · exact (((v _ _).2 da).trans ka).trans da.symm
    by_cases db : SameCuspClass O d b
    · exact (((v _ _).2 db).trans kb).trans db.symm
    have := (xa κ x).2 O a b d l ⟨t, da, db⟩
    rw [i, m, wn, wn, (fm.1.sep _ _ _ l).2 ka, (fm.1.sep _ _ _ l).2 kb] at this
    exact (fm.1.sep _ _ _ l).1 (inj (eq_of_crossRatio_eq_third (ne l t) (ne l fun f => da ((v _ _).1 (f.trans ka.symm))) (ne l da) (tr l _) (tr l _) this.symm))⟩
  intro O a b c l
  induction l generalizing a b c with
  | top =>
    intro t i j
    obtain ⟨κ, x, e, ka, kb, -⟩ := xe a b c a b c t t i (by rw [← Set.range_comp]; exact congrArg _ (funext j))
    exact ⟨κ, x, e, kp .top t.1 x CuspidalAut.mp_top ka kb fun z => (all .top t i j a b z).1⟩
  | @step N a' b' m l s ih =>
    intro t i j
    have q := all (l.step m s) t i j a' b'
    obtain ⟨c', t'⟩ := (H N l).1.third a' b'
    obtain ⟨κ, x, e, k⟩ := ih a' b' c' ⟨s, t'⟩ (by rw [← (fm.2 N l).2.2 a' b' c' m ⟨s, t'⟩, map_pow, (q c').1]) fun d => by
      by_cases da : SameCuspClass N d a'
      · simp [cr, xr, (fm.1.sep _ _ _ l).2 da]
      by_cases db : SameCuspClass N d b'
      · simp [cr, xr, (fm.1.sep _ _ _ l).2 db]
      rw [← fm.1.root N a' b' c' d m l ⟨s, t'⟩ ⟨s, da, db⟩, map_pow, (q c').2]
    exact ⟨κ, x, e, kp (l.step m s) (mt (.mono (coveringSubgroup_le m)) s) x (H.keepsLayer_sb l k _ _ _) ((H N l).2.1.fst s m (k.2 _)) ((H N l).2.1.snd s m (k.2 _)) fun z => (q z).1⟩
theorem crossRatio_zero_one_two_three : (0 : ℚ) ≠ 1 ∧ (2 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 1 ∧ xr (0 : ℚ) 1 2 3 ∈ (⊤ : Subfield ℚ) ∧ xr (0 : ℚ) 1 2 3 = 3 / 4 :=
  ⟨by norm_num, by norm_num, by norm_num, trivial, by norm_num [xr]⟩
theorem identity_preserves_top_layer_crossRatio (ly : LayersGenusZero) : ForAllGenusZeroCurves fun p _ _ _ F _ _ _ _ _ S _ => ∀ (u : _ → Cusp₂ S → PadicAlgCl p) (w : _ → F), ∃ (γ : RingAut F) (g : RingAut (PadicAlgCl p)) (O : _) (a b c : Cusp₂ S), Og γ g ∧ IsLayer₂ S O ∧ ThreeDistinctCuspClasses O a b c ∧
    γ (wn u w O a b c) = wn u w O a b c ∧ ∀ d, g (cr u O a b c d) = cr u O a b c d := by
  intro p _ n P _ _ _ S F _ _ _ M C h _ _ u w
  have z := (ly p n P S ⊤ .top).1
  obtain ⟨-, b, -⟩ := z.2
  obtain ⟨a, t, -⟩ := z.third b b
  obtain ⟨c, s⟩ := z.third a b
  exact ⟨1, 1, ⊤, a, b, c, fun _ => rfl, .top, ⟨t, s⟩, rfl, fun _ => rfl⟩
end ProPGrothendieck.AbsoluteGenusZero
