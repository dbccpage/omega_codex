import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.Basic
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Gln.GaussianModel.Ramanujan.LengthCategory.Product

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Bound.Flat.Mod
open CategoryTheory RamanujanBound
open scoped ModuleCat.Algebra

variable {Λ : Type} [Ring Λ] {V V' : Values}

theorem exists_of_action {C : LenCat ℚ} {X : C} (ρ : Λ →+* End X) :
    ∃ (V : Values) (W : Mod Λ V), (∀ a, W.corank a = RamanujanBound.len X - rank (ρ a).asHom) ∧ ∀ a, ρ a = 0 → W.act a = 0 := by
  let E := C.enlarge
  refine ⟨⟨E.R⟩, ⟨E.F.obj X, (E.elen_obj X).trans_ne ENNReal.ofReal_ne_top,
    (ModuleCat.endRingEquiv _).toRingHom.comp ((RingHom.mk' (E.F.mapEnd X) fun _ _ => E.F.map_add).comp ρ)⟩, fun a => ?_, fun a z => ?_⟩
  · change (elen (E.F.obj X)).toReal - (erank (E.F.map (ρ a).asHom)).toReal = _
    rw [E.elen_obj, E.erank_map, ENNReal.toReal_ofReal (RamanujanBound.len_nonneg _), ENNReal.toReal_ofReal (rank_nonneg _)]
  · simp only [RingHom.comp_apply, z, map_zero]

theorem exists_action (W : Mod Λ V) {s : ℝ} (pos : 0 < s) :
    ∃ (C : LenCat ℚ) (X : C) (ρ : Λ →+* End X), ∀ a, rank (ρ a).asHom = s * W.dim (W.im a) := by
  let M : (BigLength.finite V.R).FullSubcategory := ⟨.of _ W.M, W.finite.lt_top⟩
  obtain ⟨D, G, _, _, same⟩ := exists_shrink ℚ (inducedFunctor fun _ : Unit => M)
  let σ : Λ →+* End (C := InducedCategory _ fun _ : Unit => M) () :=
    { toFun a := InducedCategory.homMk (ObjectProperty.homMk (ModuleCat.ofHom (W.act a)))
      map_one' := by rw [map_one]; rfl
      map_mul' _ _ := by rw [map_mul]; rfl
      map_zero' := by rw [map_zero]; rfl
      map_add' _ _ := by rw [map_add]; rfl }
  refine ⟨D.rescale s pos, G.obj (), (RingHom.mk' (G.mapEnd (C := InducedCategory _ fun _ : Unit => M) ()) fun _ _ => G.map_add).comp σ, fun a => ?_⟩
  exact congrArg (s * ·) ((same (σ a)).trans (BigLength.rank_eq _))

theorem exists_sum {I : Type} [Fintype I] {V : I → Values} (W : ∀ i, Mod Λ (V i)) {s : I → ℝ} (pos : ∀ i, 0 < s i) :
    ∃ (U : Values) (X : Mod Λ U), (∀ a, X.corank a = ∑ i, s i * (W i).corank a) ∧ ∀ a, (∀ i, (W i).act a = 0) → X.act a = 0 := by
  choose C X ρ h using fun i => (W i).exists_action (pos i)
  let σ : Λ →+* End (C := ∀ i, C i) X :=
    { toFun a i := ρ i a
      map_one' := funext fun i => map_one (ρ i)
      map_mul' _ _ := funext fun i => map_mul (ρ i) ..
      map_zero' := funext fun i => map_zero (ρ i)
      map_add' _ _ := funext fun i => map_add (ρ i) .. }
  obtain ⟨U, Y, e, z⟩ := exists_of_action (C := .of (∀ i, C i)) σ
  have r (a) : rank (σ a).asHom = ∑ i, s i * (W i).dim ((W i).im a) := (PiCat.rank_eq _).trans (Finset.sum_congr rfl fun i _ => h i a)
  have l : RamanujanBound.len X = ∑ i, s i * (W i).len := by
    have := r 1
    simp only [im_one, dim_top] at this
    rw [← this, map_one]; exact (rank_id X).symm
  refine ⟨U, Y, fun a => (e a).trans ?_, fun a k => z a (rank_eq_zero_iff.1 ((r a).trans (by simp [im, k])))⟩
  simp only [corank, mul_sub, Finset.sum_sub_distrib, ← l, ← r]

theorem top_of_dvd {W : Mod Λ V} {a t : Λ} (h : a ∣ t) : W.top t a = W.corank a := congrArg (W.len - W.dim ·) (sup_of_le_right (W.im_le h))

theorem exists_rescale (W : Mod Λ V) {s : ℝ} (pos : 0 < s) :
    ∃ (U : Values) (X : Mod Λ U), (∀ t a, X.top t a = s * W.top t a) ∧ ∀ a, W.act a = 0 → X.act a = 0 := by
  let U : Values := @Values.mk V.R _ _
    { elen M := .ofReal s * elen M
      elength_zero h := by simp [elength_zero h]
      elength_add S h := by rw [elength_add S h, mul_add]
      elength_le_iSup_fg M := by simp only [← ENNReal.mul_iSup]; gcongr; exact elength_le_iSup_fg M
      elength_pi_le M := by rw [ENNReal.tsum_mul_left]; gcongr; exact elength_pi_le M
      elength_le_iSup_quot M N a b := by rw [← ENNReal.mul_iSup]; gcongr; exact elength_le_iSup_quot M N a b
      elength_limOne_le M f := by rw [ENNReal.tsum_mul_left]; gcongr; exact elength_limOne_le M f }
  refine ⟨U, @Mod.mk Λ _ U W.M _ W.module (ENNReal.mul_ne_top ENNReal.ofReal_ne_top W.finite) W.act, fun t a => ?_, fun _ => id⟩
  exact (congrArg₂ (· - ·) (ENNReal.toReal_ofReal_mul s _ pos.le) (ENNReal.toReal_ofReal_mul s _ pos.le)).trans (mul_sub ..).symm

theorem exists_smul (W : Mod Λ V) {s : ℝ} (pos : 0 < s) :
    ∃ (U : Values) (X : Mod Λ U), (∀ a, X.corank a = s * W.corank a) ∧ ∀ a, W.act a = 0 → X.act a = 0 :=
  let ⟨U, X, e, z⟩ := W.exists_rescale pos
  ⟨U, X, fun a => by simpa only [top_of_dvd (dvd_zero a)] using e 0 a, z⟩

theorem exists_mix (W : Mod Λ V) (W' : Mod Λ V') {s t : ℝ} (p : 0 < s) (q : 0 < t) : ∃ (U : Values) (X : Mod Λ U),
    (∀ a, X.corank a = s * W.corank a + t * W'.corank a) ∧ ∀ a, W.act a = 0 → W'.act a = 0 → X.act a = 0 :=
  let ⟨U, X, e, z⟩ := exists_sum (V := fun i : Bool => i.rec V' V) (fun i => i.rec W' W) (s := fun i => i.rec t s) fun i => i.rec q p
  ⟨U, X, fun a => (e a).trans (Fintype.sum_bool _), fun a h k => z a fun i => i.rec k h⟩

end FormsAsCovers.Bound.Flat.Mod
