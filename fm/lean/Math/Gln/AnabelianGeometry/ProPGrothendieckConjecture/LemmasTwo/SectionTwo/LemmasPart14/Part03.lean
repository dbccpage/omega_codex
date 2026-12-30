import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Function PadicInt
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [Pf V] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 V)
abbrev nmA (k : Fin 3) : AbsoluteGenusZero.Cusp₂ T := AbsoluteGenusZero.standardCusp T k
def degreePBranchedCover : Subgroup V := AbsoluteGenusZero.sb ⊤ (nmA T 0) (nmA T 2) 1
abbrev nmL : V → ℤ_[p] := AbsoluteGenusZero.ps ⊤ (nmA T 0) (nmA T 2)
theorem lz_holds₂ : AbsoluteGenusZero.AllLayersGenusZero T := AbsoluteGenusZero.layersGenusZero_holds p 0 V T
omit [Pf V] in
theorem tripod_place_same_class_iff (i j : Fin 3) : AbsoluteGenusZero.SameCuspClass ⊤ (nmA T i) (nmA T j) ↔ i = j := ⟨AbsoluteGenusZero.l0_sep (r := 0) T i j, fun e => by rw [e]; exact AbsoluteGenusZero.SameCuspClass.rfl⟩
theorem lk_top₂ : AbsoluteGenusZero.LayerProperties T ⊤ := (lz_holds₂ T ⊤ .top).2.1
omit [Pf V] in
theorem not_cl_top_nmA_zero_two : ¬ AbsoluteGenusZero.SameCuspClass ⊤ (nmA T 0) (nmA T 2) := by rw [tripod_place_same_class_iff]; decide
omit [Pf V] in
theorem ly_degreePBranchedCover : AbsoluteGenusZero.IsLayer₂ T (degreePBranchedCover T) := .step 1 .top (not_cl_top_nmA_zero_two T)
theorem lk_degreePBranchedCover : AbsoluteGenusZero.LayerProperties T (degreePBranchedCover T) := (lz_holds₂ T _ (ly_degreePBranchedCover T)).2.1
omit [Pf V] in
theorem exists_eq_smul_standard_place (a : AbsoluteGenusZero.Cusp₂ T) : ∃ (i : Fin 3) (q : V), a = q • nmA T i := by
  obtain ⟨i, q, h⟩ := a.2
  exact ⟨i, q, Subtype.ext (funext h)⟩
omit [Pf V] in
theorem not_cl_smul_nmA_of_ne {i j : Fin 3} (n : i ≠ j) (q : V) (O : Subgroup V) : ¬ AbsoluteGenusZero.SameCuspClass O (q • nmA T i) (nmA T j) := fun c =>
  n ((tripod_place_same_class_iff T i j).1 ((AbsoluteGenusZero.SameCuspClass.symm ⟨q, Subgroup.mem_top q, rfl⟩).trans (c.mono le_top)))
theorem nm_add (y z : V) : nmL T (y * z) = nmL T y + nmL T z := ((lk_top₂ T).ps _ _).2.1 y (Subgroup.mem_top y) z (Subgroup.mem_top z)
theorem nmL_one : nmL T 1 = 0 := ((lk_top₂ T).ps (nmA T 0) (nmA T 2)).one
theorem tripod_character_pow (y : V) (n : ℕ) : nmL T (y ^ n) = n * nmL T y := by
  induction n with
  | zero => simpa using nmL_one T
  | succ n ih => rw [pow_succ, nm_add, ih]; push_cast; ring
theorem nmL_c_ofAdd_one (k : Fin 3) : nmL T (T.c k (ofAdd 1)) = (if k = 0 then 1 else 0) - if k = 2 then 1 else 0 := by
  have := ((lk_top₂ T).ps (nmA T 0) (nmA T 2)).2.2 (nmA T k)
  rw [AbsoluteGenusZero.generator_top_standardCusp] at this
  refine this.trans ?_
  simp only [AbsoluteGenusZero.dv, tripod_place_same_class_iff]
theorem continuous_tripod_character : Continuous (nmL T) := continuousOn_univ.1 (by simpa using ((lk_top₂ T).ps (nmA T 0) (nmA T 2)).1)
theorem toZModPow_one_eq_zero_iff {x : ℤ_[p]} : toZModPow 1 x = 0 ↔ (p : ℤ_[p]) ^ 1 ∣ x := by rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
theorem mem_degreePBranchedCover_iff {y : V} : y ∈ degreePBranchedCover T ↔ toZModPow 1 (nmL T y) = 0 := by rw [degreePBranchedCover, (lk_top₂ T).mem, toZModPow_one_eq_zero_iff]; simp
omit [Pf V] in
theorem gn_top_eq_apply_one (a : AbsoluteGenusZero.Cusp₂ T) : AbsoluteGenusZero.gn ⊤ a = a.1 1 := by rw [AbsoluteGenusZero.gn, Subgroup.relIndex_top_left, pow_one]
def ShiftedCocycle (Φ : V → ZMod (p ^ 1) → ℤ_[p]) : Prop := (∀ i, Continuous (Φ · i)) ∧ (∀ y z i, Φ (y * z) i = Φ y i + Φ z (i - toZModPow 1 (nmL T y))) ∧ (∀ i, Φ (T.c 0 (ofAdd 1)) i = 0) ∧
  ∀ i, Φ (T.c 1 (ofAdd 1)) i = if i = 0 then 1 else 0
theorem exists_shiftedCocycle : ∃ Φ, ShiftedCocycle T Φ := by
  have im : ∀ k, nmA T k ∈ Finset.univ.image (AbsoluteGenusZero.standardCusp T) := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have ne : ∀ {i j : Fin 3}, i ≠ j → nmA T i ≠ nmA T j := fun n e => n (AbsoluteGenusZero.l0_inj (r := 0) T e)
  obtain ⟨Φ, a, b, c⟩ := AbsoluteGenusZero.exists_shift_cocycle_with_values ((lk_top₂ T).free _ (AbsoluteGenusZero.isCuspTransversal_standardCusp (r := 0) T) (nmA T 2) (im 2)) ((lk_top₂ T).ps (nmA T 0) (nmA T 2)).1 ((lk_top₂ T).ps (nmA T 0) (nmA T 2)).2.1 1 fun b => if b.1 = nmA T 1 then 1 else 0
  refine ⟨Φ, fun i => continuousOn_univ.1 (by simpa using a i), fun y z i => b y (Subgroup.mem_top y) z (Subgroup.mem_top z) i, fun i => ?_, fun i => ?_⟩
  · have := c ⟨nmA T 0, Finset.mem_erase.2 ⟨ne (by decide), im 0⟩⟩ i
    rw [AbsoluteGenusZero.generator_top_standardCusp] at this
    rw [this, if_neg (ne (by decide)), ite_self]
  · have := c ⟨nmA T 1, Finset.mem_erase.2 ⟨ne (by decide), im 1⟩⟩ i
    rw [AbsoluteGenusZero.generator_top_standardCusp] at this
    rw [this, if_pos rfl]
section
variable {T} {Φ : V → ZMod (p ^ 1) → ℤ_[p]} (h : ShiftedCocycle T Φ)
include h
theorem ShiftedCocycle.one (i) : Φ 1 i = 0 := by
  have := h.2.1 1 1 i
  rw [mul_one, nmL_one, map_zero, sub_zero] at this
  exact left_eq_add.1 this
theorem ShiftedCocycle.inv (y i) : Φ y⁻¹ i = -Φ y (i + toZModPow 1 (nmL T y)) := by
  have := h.2.1 y y⁻¹ (i + toZModPow 1 (nmL T y))
  rw [mul_inv_cancel, h.one, add_sub_cancel_right] at this
  exact eq_neg_of_add_eq_zero_right this.symm
theorem ShiftedCocycle.cj {g : V} (g0 : toZModPow 1 (nmL T g) = 0) (q i) : Φ (q * g * q⁻¹) i = Φ g (i - toZModPow 1 (nmL T q)) := by
  rw [h.2.1, h.2.1, h.inv, nm_add, map_add, g0, add_zero, sub_add_cancel]; ring
theorem ShiftedCocycle.c0 (n : ℕ) (i) : Φ (T.c 0 (ofAdd 1) ^ n) i = 0 := by
  induction n with
  | zero => rw [pow_zero, h.one]
  | succ n ih => rw [pow_succ, h.2.1, ih, h.2.2.1, add_zero]
theorem ShiftedCocycle.cc (n : ℕ) (i) : Φ ((T.c 0 (ofAdd 1) * T.c 1 (ofAdd 1)) ^ n) i = ∑ k ∈ Finset.range n, if i = (k : ZMod (p ^ 1)) + 1 then 1 else 0 := by
  induction n with
  | zero => rw [pow_zero, h.one, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    rw [pow_succ, h.2.1, ih, Finset.sum_range_succ, h.2.1, h.2.2.1, h.2.2.2, tripod_character_pow, nm_add, nmL_c_ofAdd_one, nmL_c_ofAdd_one, zero_add]
    simp only [sub_eq_zero, map_mul, map_natCast, map_add, map_sub]
    simp [sub_eq_iff_eq_add, add_comm]
omit h in
theorem sum_range_ite_eq_add_one (i : ZMod (p ^ 1)) : ∑ k ∈ Finset.range (p ^ 1), (if i = (k : ZMod (p ^ 1)) + 1 then (1 : ℤ_[p]) else 0) = 1 := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [Finset.sum_eq_single_of_mem (i - 1).val (Finset.mem_range.2 (ZMod.val_lt _)) fun k hk ne => if_neg fun e => ne (by
    rw [e, add_sub_cancel_right, ZMod.val_cast_of_lt (Finset.mem_range.1 hk)]), if_pos (by rw [ZMod.natCast_zmod_val, sub_add_cancel])]
theorem ShiftedCocycle.ps1 {z : V} (m : z ∈ degreePBranchedCover T) : Φ z 0 = AbsoluteGenusZero.ps (degreePBranchedCover T) (nmA T 1) (nmA T 2) z := by
  refine (lk_degreePBranchedCover T).un _ (Φ · 0) _ ⟨(h.1 0).continuousOn, fun x mx y _ => by
    change Φ (x * y) 0 = Φ x 0 + Φ y 0
    rw [h.2.1, (mem_degreePBranchedCover_iff T).1 mx, sub_zero], fun a => ?_⟩ ((lk_degreePBranchedCover T).ps _ _) z m
  obtain ⟨i, q, rfl⟩ := exists_eq_smul_standard_place T a
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have R := (lk_top₂ T).ram (nmA T 0) (nmA T 2) 1 (not_cl_top_nmA_zero_two T) (q • nmA T i)
  have cq : ∀ j, AbsoluteGenusZero.SameCuspClass ⊤ (q • nmA T j) (nmA T j) := fun j => ⟨q, Subgroup.mem_top q, rfl⟩
  have g1 : ∀ j, AbsoluteGenusZero.gn ⊤ (q • nmA T j) = q * T.c j (ofAdd 1) * q⁻¹ := fun j => gn_top_eq_apply_one T _
  have pz : ∀ y : V, toZModPow 1 (nmL T (y ^ p ^ 1)) = 0 := fun y => by rw [tripod_character_pow, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  change Φ (AbsoluteGenusZero.gn (degreePBranchedCover T) (q • nmA T i)) 0 = AbsoluteGenusZero.dv (degreePBranchedCover T) (nmA T 1) (nmA T 2) (q • nmA T i)
  obtain rfl | rfl | rfl := hi i
  · have e : AbsoluteGenusZero.gn (degreePBranchedCover T) (q • nmA T 0) = _ := (R.2 fun t => t.2.1 (cq 0)).1
    rw [e, g1, conj_pow, h.cj (pz _), h.c0, AbsoluteGenusZero.dv, if_neg (not_cl_smul_nmA_of_ne T (by decide) q _), if_neg (not_cl_smul_nmA_of_ne T (by decide) q _), sub_zero]
  · have e : AbsoluteGenusZero.gn (degreePBranchedCover T) (q • nmA T 1) = _ := R.1 ⟨not_cl_top_nmA_zero_two T, not_cl_smul_nmA_of_ne T (by decide) q _, not_cl_smul_nmA_of_ne T (by decide) q _⟩
    rw [e, g1, h.cj (by rw [nmL_c_ofAdd_one]; simp), h.2.2.2, AbsoluteGenusZero.dv, if_neg (not_cl_smul_nmA_of_ne T (i := 1) (j := 2) (by decide) q _), sub_zero, zero_sub]
    exact if_congr ((neg_eq_zero.trans toZModPow_one_eq_zero_iff).trans ((lk_top₂ T).sameCuspClass_smul_iff_pow_dvd ⟨not_cl_top_nmA_zero_two T, by rw [tripod_place_same_class_iff]; decide, by rw [tripod_place_same_class_iff]; decide⟩ 1 (Subgroup.mem_top q)).symm) rfl rfl
  · have e : AbsoluteGenusZero.gn (degreePBranchedCover T) (q • nmA T 2) = _ := (R.2 fun t => t.2.2 (cq 2)).1
    have c2 : T.c 2 (ofAdd 1) = (T.c 0 (ofAdd 1) * T.c 1 (ofAdd 1))⁻¹ := third_mark_eq_inv_mul T
    rw [e, g1, conj_pow, h.cj (pz _), c2, inv_pow, h.inv, h.cc, sum_range_ite_eq_add_one, AbsoluteGenusZero.dv, if_neg (not_cl_smul_nmA_of_ne T (by decide) q _), if_pos (show AbsoluteGenusZero.SameCuspClass (degreePBranchedCover T) _ _ from (lk_top₂ T).snd (not_cl_top_nmA_zero_two T) 1 (cq 2)), zero_sub]
theorem ShiftedCocycle.y0 {q : V} (m : q ∈ degreePBranchedCover T) (z : ∀ i ≠ 0, Φ q i = 0) : Φ (T.c 0 (ofAdd 1) * q * (T.c 0 (ofAdd 1))⁻¹) 0 = 0 := by
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  rw [h.cj ((mem_degreePBranchedCover_iff T).1 m), nmL_c_ofAdd_one]
  exact z _ (by simp)
end
end ProPGrothendieck.MotivicMarkedExtensions.G
