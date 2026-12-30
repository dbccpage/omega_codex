import Gln.GaussianModel.AllRanks.Weight.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory

variable {E E' : Type} [VField E] [VField E'] {a b c d e p q : E} {X Y : (lin E).Sub Unit} {s r : ℝ} {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem lin_sup_apart (h : X ⫫ z) (k : Y ⫫ z) : X ⊔ Y ⫫ z := h.of₂ k (by simp +contextual [← Converse.perm_eq])

theorem lin_inf_apart (h : X ⫫ z) (k : Y ⫫ z) : X ⊓ Y ⫫ z := h.of₂ k (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply lin_sup_apart | apply lin_inf_apart)

structure ProjAlong (X : (lin E).Sub Unit) (p : E) : Prop where
  int : 0 ≤ v p
  idem : p * p = p
  ker : ran (1 - p) = X

theorem projAlong_one_sub (h : 0 ≤ v e) (i : e * e = e) : ProjAlong (ran e) (1 - e) :=
  ⟨Valued.Basic.int_one_sub h, IsIdempotentElem.one_sub i, by simp⟩

theorem exists_int_idem (X : (lin E).Sub Unit) : ∃ e : E, 0 ≤ v e ∧ e * e = e ∧ ran e = X := by
  obtain ⟨a, rfl⟩ := ran_surjective X
  obtain ⟨e, h, i, l, d, -⟩ := exists_idem_image a
  exact ⟨e, h, i, (ran_le_ran.2 d).antisymm ((ran_le_idem i).2 l)⟩

theorem exists_int_idem_apart (h : X ⫫ z) : ∃ e : E, (0 ≤ v e ∧ e * e = e ∧ ran e = X) ∧ e ⫫ z :=
  h.exists_fresh (exists_int_idem X) fun g f e ⟨a, b, c⟩ => ⟨by simpa, by rw [← smul_mul', b], by rw [← smul_ran, c, f]⟩

theorem exists_projAlong (X : (lin E).Sub Unit) : ∃ p, ProjAlong X p :=
  let ⟨_, h, i, e⟩ := exists_int_idem X; ⟨_, e ▸ projAlong_one_sub h i⟩

theorem exists_projAlong_apart [Nominal γ] (h : X ⫫ z) : ∃ p, ProjAlong X p ∧ p ⫫ z :=
  let ⟨_, ⟨h, i, e⟩, _⟩ := exists_int_idem_apart h; ⟨_, e ▸ projAlong_one_sub h i, by apart⟩

namespace ProjAlong

variable (h : ProjAlong X p)
include h

theorem ran_le : ran a ≤ X ↔ p * a = 0 := by
  rw [← h.ker, ran_le_idem (IsIdempotentElem.one_sub h.idem)]; simp [sub_mul]

theorem rank : ‖p‖ = 1 - rk X := by simp [← h.ker, rank_one_sub h.idem]

theorem smul (g : 𝔖) : ProjAlong (g • X) (g • p) := ⟨by simpa using h.int, by rw [← smul_mul', h.idem], by simp [← h.ker, smul_sub]⟩

theorem map (φ : E →ᵥ E') : ProjAlong (linEmb φ.toOpHom X) (φ p) := ⟨by simpa using h.int, by rw [← map_mul, h.idem], by simp [← h.ker]⟩

theorem mul_of_le (k : ProjAlong Y q) (l : X ≤ Y) : q * p = q := by
  have := k.ran_le.1 (h.ker.trans_le l)
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at this

theorem mul (k : ProjAlong Y q) (c : Commute p q) : ProjAlong (X ⊔ Y) (p * q) := by
  have i : p * q * (p * q) = p * q := IsIdempotentElem.mul_of_commute c h.idem k.idem
  have m : ProjAlong _ (p * q) := ⟨v_mul_nonneg h.int k.int, i, rfl⟩
  refine ⟨m.int, i, le_antisymm ?_ (sup_le ?_ ?_)⟩
  · rw [← h.ker, ← k.ker]; exact ran_le_sup.2 ⟨q, 1, by noncomm_ring⟩
  · rw [← h.ker, m.ran_le, c.eq]; simp [mul_sub, mul_assoc, h.idem]
  · rw [← k.ker, m.ran_le]; simp [mul_sub, mul_assoc, k.idem]

theorem rank_mul (a : E) : ‖p * a‖ = exc (ran a) X := by
  have e : ran a ⊔ X = ran (p * a) ⊔ X := by
    rw [← h.ker]
    exact le_antisymm (sup_le (ran_le_sup.2 ⟨1, a, by noncomm_ring⟩) le_sup_right) (sup_le (ran_le_sup.2 ⟨1, -a, by noncomm_ring⟩) le_sup_right)
  obtain ⟨b, k⟩ := ran_surjective (ran (p * a) ⊓ X)
  have : b = 0 := ((ran_le_idem h.idem).1 (k.trans_le (inf_le_left.trans (ran_mul_le ..)))).symm.trans (h.ran_le.1 (k.trans_le inf_le_right))
  rw [exc, e, ← exc, excess_eq_rank_sub_rank_inf₂, ← k, this]; simp

theorem rksQuot (s : ℝ) (a : E) : rksQuot s X a = rks s (p * a) := by
  have : Nonempty {b : E // ran b ≤ X} := ⟨0, by simp⟩
  refine le_antisymm (ciInf_le_of_le ⟨0, by simp [mem_lowerBounds]⟩ ⟨a - p * a, h.ran_le.2 (by simp [mul_sub, ← mul_assoc, h.idem])⟩ (by simp))
    (le_ciInf fun b => ?_)
  simpa [mul_sub, h.ran_le.1 b.2] using rks_int_mul_le h.int s (a - b)

theorem lenQuot (l : 0 ≤ s) (a : E) : lenQuot s X a = s - lenTo s (p * a) := by
  simp [Grand.lenQuot, h.rksQuot, Valued.LengthLaw.lenTo_eq l, Valued.LengthLaw.area, intervalIntegral.integral_of_le l]

end ProjAlong

@[simp] theorem rksQuot_nonneg (s : ℝ) (X) (a : E) : 0 ≤ rksQuot s X a := Real.iInf_nonneg fun _ => rks_nonneg ..

@[gcongr] theorem rksQuot_mono (X) (a : E) (l : s ≤ r) : rksQuot s X a ≤ rksQuot r X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot] using rks_mono _ l

theorem monotone_rksQuot (X) (a : E) : Monotone (rksQuot · X a) := fun _ _ => rksQuot_mono X a

@[simp] theorem rksQuot_bot : rksQuot s ⊥ a = rks s a := by
  simpa using (projAlong_one_sub (e := (0 : E)) (by simp) (by simp)).rksQuot s a

theorem rksQuot_le_exc_ran (s : ℝ) (X) (a : E) : rksQuot s X a ≤ exc (ran a) X := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot, h.rank_mul] using rks_le_rank s (p * a)

theorem rksQuot_le (s : ℝ) (X) (a : E) : rksQuot s X a ≤ 1 - rk X := (rksQuot_le_exc_ran ..).trans (sub_le_sub_right (rk_le_one _) _)

theorem rksQuot_le_rks (s : ℝ) (X) (a : E) : rksQuot s X a ≤ rks s a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot] using rks_int_mul_le h.int s a

theorem rksQuot_eq_zero (h : r ≤ v a) (l : s < r) (X) : rksQuot s X a = 0 :=
  ((rksQuot_le_rks ..).trans_eq (rks_eq_zero_of_le h l)).antisymm (rksQuot_nonneg ..)

theorem rksQuot_of_le (h : ran a ≤ X) : rksQuot s X a = 0 := ((rksQuot_le_exc_ran ..).trans_eq (excess_eq_zero₂.2 h)).antisymm (rksQuot_nonneg ..)

@[simp] theorem rksQuot_zero : rksQuot s X 0 = 0 := rksQuot_of_le (by simp)

theorem tendsto_rksQuot (X) (a : E) : Tendsto (rksQuot · X a) atTop (𝓝 (exc (ran a) X)) := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot, h.rank_mul] using tendsto_rks_atTop (p * a)

theorem tendsto_rksQuot_right (s : ℝ) (X) (a : E) : Tendsto (rksQuot · X a) (𝓝[≥] s) (𝓝 (rksQuot s X a)) := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot] using tendsto_rks_right s (p * a)

@[simp] theorem rksQuot_smul (g : 𝔖) : rksQuot s (g • X) (g • a) = rksQuot s X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  rw [h.rksQuot, (h.smul g).rksQuot, ← smul_mul', rks_smul]

@[simp] theorem rksQuot_perm (g : 𝔖) : rksQuot s (perm g X) (g • a) = rksQuot s X a := rksQuot_smul g

@[simp] theorem rksQuot_map (φ : E →ᵥ E') : rksQuot s (linEmb φ.toOpHom X) (φ a) = rksQuot s X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  rw [h.rksQuot, (h.map φ).rksQuot, ← map_mul, φ.rks_map]

theorem rksQuot_add_le (s : ℝ) (X) (a b : E) : rksQuot s X (a + b) ≤ rksQuot s X a + rksQuot s X b := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot, mul_add] using rks_add_le ..

theorem rksQuot_le_of_divides (d : a ∣ᵥ b) (s : ℝ) (X) : rksQuot s X b ≤ rksQuot s X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot] using (d.mul_left p).rks_le s

theorem rksQuot_le_of_isRow (k : IsRow a b d) (s : ℝ) (X) : rksQuot s X d ≤ rksQuot s X a + rksQuot s X b := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simpa [h.rksQuot] using (k.mul_left p).rks_le_add s

theorem rksQuot_add_of_le (l : ran b ≤ X) (s : ℝ) (a : E) : rksQuot s X (a + b) = rksQuot s X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  simp [h.rksQuot, mul_add, h.ran_le.1 l]

theorem rksQuot_of_within {t : ℝ} (w : Within t r a) (l : r ≤ s) (X) : rksQuot s X a = 1 - rk X := by
  obtain ⟨p, h⟩ := exists_projAlong X
  refine (rksQuot_le ..).antisymm ?_
  rw [h.rksQuot, ← h.rank, ← rks_idem h.idem (sub_nonneg.2 l)]
  exact w.le_rks_mul_right ..

theorem rksQuot_anti (l : X ≤ Y) (s : ℝ) (a : E) : rksQuot s Y a ≤ rksQuot s X a := by
  obtain ⟨p, h⟩ := exists_projAlong X
  obtain ⟨q, k⟩ := exists_projAlong Y
  simpa [h.rksQuot, k.rksQuot, ← mul_assoc, h.mul_of_le k l] using rks_int_mul_le k.int s (p * a)

theorem rksQuot_le_rksQuot_add_exc (s : ℝ) (X Y) (a : E) : rksQuot s X a ≤ rksQuot s Y a + exc Y X := by
  obtain ⟨p, h⟩ := exists_projAlong X
  obtain ⟨q, k⟩ := exists_projAlong Y
  refine le_trans (by simp [sub_mul]) ((rksQuot_add_le s X (q * a) ((1 - q) * a)).trans (add_le_add ?_ ?_))
  · exact k.rksQuot s a ▸ rksQuot_le_rks ..
  · exact (rksQuot_le_exc_ran ..).trans (excess_mono₃ (k.ker ▸ ran_mul_le ..) le_rfl)

theorem integrableOn_rksQuot (X) (a : E) (s r : ℝ) : IntegrableOn (rksQuot · X a) (Ioc s r) :=
  ((monotone_rksQuot X a).intervalIntegrable (a := s) (b := r)).1

@[simp] theorem lenQuot_nonneg (s : ℝ) (X) (a : E) : 0 ≤ lenQuot s X a := integral_nonneg fun _ => rksQuot_nonneg ..

theorem lenQuot_of_nonpos (l : s ≤ 0) (X) (a : E) : lenQuot s X a = 0 := by simp [lenQuot, l]

@[simp] theorem lenQuot_smul (g : 𝔖) : lenQuot s (g • X) (g • a) = lenQuot s X a := by simp [lenQuot]

@[simp] theorem lenQuot_perm (g : 𝔖) : lenQuot s (perm g X) (g • a) = lenQuot s X a := lenQuot_smul g

@[simp] theorem lenQuot_map (φ : E →ᵥ E') : lenQuot s (linEmb φ.toOpHom X) (φ a) = lenQuot s X a := by simp [lenQuot]

theorem lenQuot_le_add {Y : (lin E').Sub Unit} {b : E'} {ε : ℝ} (l : 0 ≤ s) (h : ∀ r ∈ Ioc 0 s, rksQuot r X a ≤ rksQuot r Y b + ε) :
    lenQuot s X a ≤ lenQuot s Y b + s * ε := by
  have i : IntegrableOn (fun _ => ε) (Ioc 0 s) := integrableOn_const (by simp)
  refine (setIntegral_mono_on (integrableOn_rksQuot ..) ((integrableOn_rksQuot Y b ..).add i) measurableSet_Ioc h).trans_eq ?_
  simp [integral_add (integrableOn_rksQuot Y b ..) i, lenQuot, l]

theorem lenQuot_le (l : 0 ≤ s) (X) (a : E) : lenQuot s X a ≤ s * exc (ran a) X := by
  simpa [lenQuot] using lenQuot_le_add (X := X) (a := a) (Y := X) (b := 0) l fun r _ => by simpa using rksQuot_le_exc_ran r X a

theorem lenQuot_le_lenQuot_add_mul_exc (l : 0 ≤ s) (X Y) (a : E) : lenQuot s X a ≤ lenQuot s Y a + s * exc Y X :=
  lenQuot_le_add l fun _ _ => rksQuot_le_rksQuot_add_exc ..

theorem rksQuot_eq_of_lenQuot {Y : (lin E').Sub Unit} {b : E'} (h : 0 ≤ v a) (k : 0 ≤ v b) (e : ∀ s, lenQuot s X a = lenQuot s Y b) (s : ℝ) :
    rksQuot s X a = rksQuot s Y b := by
  obtain ⟨p, x⟩ := exists_projAlong X
  obtain ⟨q, y⟩ := exists_projAlong Y
  rw [x.rksQuot, y.rksQuot]
  exact rks_eq_of_lenTo (v_mul_nonneg x.int h) (v_mul_nonneg y.int k) (fun s l => by simpa [x.lenQuot l.le, y.lenQuot l.le] using e s) s

end Grand
