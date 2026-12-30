import Gln.GaussianModel.AbcAndZeta.Foundations.Place.Basic

open Filter Topology Set ValuedModule MetricLattice

variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PlaceModule

variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}

noncomputable def shift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))

theorem shift_shift (q q') : shift q (shift q' X) = shift (q' + q) X := funext fun n => by
  simp only [shift, layer_layer _ le_self_add, Prod.fst_add, Prod.snd_add]
  ring_nf

theorem shift_mono (q) : Monotone (shift (P := P) (ι := ι) q) :=
  fun _ _ le _ => (isLax_layer ..).monotone (le _)

theorem continuous_shift (q) : Continuous (shift (P := P) (ι := ι) q) := by
  unfold shift
  fun_prop

def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, shift q A = A

theorem isRay_ball : IsRay (P.ball · ι) := fun q => funext fun n => sup_of_le_right <|
  inf_le_of_right_le ((twist_ball ..).trans_le (ball_antitone (by simp [add_assoc])))

theorem isRay_const : IsRay fun _ => P.ball 0 ι := fun q => funext fun n => by
  simp [shift, layer, twist_ball, ball_antitone (show (-q.1 : ℝ) ≤ 0 by simp),
    ball_antitone n.cast_nonneg]

theorem exists_tendsto_of_mem_Icc {α : Type} [SemilatticeSup α] [Nonempty α] {u : α → ℕ → P.Sub ι}
    (mono : Monotone u ∨ Antitone u) (mem : ∀ i (n : ℕ), u i n ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∃ Y, Tendsto u atTop (𝓝 Y) := by
  suffices ∀ n, ∃ Y, Tendsto (u · n) atTop (𝓝 Y) by simpa [tendsto_pi_nhds, Classical.skolem]
  obtain mono | anti := mono
  · exact fun n => exists_tendsto_of_monotone (mono.apply₂ n) fun i => val_mono (mem i n).2
  · exact fun n => exists_tendsto_of_antitone (anti.apply₂ n) fun i => val_mono (mem i n).1

variable (X) in
noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (shift · X)

section Limit

variable (h : (∀ q, X ≤ shift q X) ∨ ∀ q, shift q X ≤ X)
include h

theorem tendsto_limitRay : Tendsto (shift · X) atTop (𝓝 (limitRay X)) := by
  have later {q q'} (le : q ≤ q') : shift q' X = shift q (shift (q' - q) X) := by
    rw [shift_shift, tsub_add_cancel_of_le le]
  refine tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc ?_ fun _ _ => layer_mem_Icc ..)
  obtain rises | falls := h
  · exact .inl fun q _ le => (shift_mono q (rises _)).trans_eq (later le).symm
  · exact .inr fun q _ le => (later le).trans_le (shift_mono q (falls _))

theorem isRay_limitRay : IsRay (limitRay X) := fun q => by
  have limit := tendsto_limitRay h
  have shifted : Tendsto (fun q' => shift (q' + q) X) atTop (𝓝 (shift q (limitRay X))) :=
    (((continuous_shift q).tendsto _).comp limit).congr (shift_shift q)
  exact tendsto_nhds_unique shifted
    (limit.comp (tendsto_atTop_mono (fun _ => le_self_add) tendsto_id))

theorem tendsto_val_div_val_limitRay
    (layers : ∀ k, val (layer k 1 (X (k + 1 + k))) = val (X (k + 1)) - val (X k)) :
    Tendsto (fun m : ℕ => val (X m) / m) atTop (𝓝 (val (limitRay X 1))) := by
  have shifts : Tendsto (fun k => layer k 1 (X (k + 1 + k))) atTop (𝓝 (limitRay X 1)) :=
    ((tendsto_pi_nhds.1 (tendsto_limitRay h) 1).comp tendsto_atTop_diagonal :)
  have increments :
      Tendsto (fun k => val (X (k + 1)) - val (X k)) atTop (𝓝 (val (limitRay X 1))) :=
    ((continuous_val.tendsto _).comp shifts).congr layers
  simpa [Finset.sum_range_sub (val <| X ·), inv_mul_eq_div, sub_div] using
    increments.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (val (X 0)))

end Limit

theorem mem_hom_limitRay_iff (rises : ∀ q, X ≤ shift q X) (falls : ∀ q, shift q X' ≤ X') :
    (∀ n, t ∈ (limitRay X n).hom (limitRay X' n)) ↔ ∀ n, t ∈ (X n).hom (X' n) := by
  have limit := tendsto_pi_nhds.1 (tendsto_limitRay (.inl rises))
  have limit' := tendsto_pi_nhds.1 (tendsto_limitRay (.inr falls))
  refine ⟨fun maps n => ?_, fun maps n => ?_⟩
  ·
    exact Sub.hom_mono (ge_of_tendsto' (limit n) (rises · n))
      (le_of_tendsto' (limit' n) (falls · n)) (maps n)
  ·
    have closed : IsClosed {Z : P.Sub ι × P.Sub κ | t ∈ Z.1.hom Z.2} := by
      simpa [Sub.mapSup_le_iff] using
        isClosed_le (continuous_mapSup (M := P.toValuedModule) t) continuous_snd
    exact closed.mem_of_tendsto ((limit n).prodMk_nhds (limit' n))
      (.of_forall fun q => (isLax_layer ..).mem_hom t (maps _))

namespace IsRay

variable (h : IsRay A)
include h

theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  exact congrFun (h (s, l)) n

theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := h 0 ▸ layer_mem_Icc ..

theorem sup_ball (le : n ≤ m) : A m ⊔ P.ball n ι = A n := by
  simpa [layer, (h.mem_Icc m).2] using h.layer_eq ((zero_add n).trans_le le)

theorem ball_inf_twist (s n : ℕ) : P.ball 0 ι ⊓ twist (-s) (A (s + n)) = A n := by
  rw [← h.layer_eq (le_refl (s + n)), PlaceModule.layer_eq, h.sup_ball le_rfl]

theorem val_eq (n : ℕ) : val (A n) = n * val (A 1) := by
  have additive (s n : ℕ) : val (A (s + n)) = val (A s) + val (A n) := by
    rw [← h.ball_inf_twist s n, val_ball_inf_twist, h.sup_ball le_self_add, add_sub_cancel]
  simpa using (AddMonoidHom.mk' (val <| A ·) additive).apply_nat n

theorem limitRay_eq : limitRay A = A := (tendsto_const_nhds.congr (h · |>.symm)).limUnder_eq

variable (hB : IsRay B) (t)
include hB

local notation "image" => fun n => Sub.mapSup (A n) t (B n)
local notation "preimage" => fun n => Sub.infComap (A n) t (B n)

theorem mapSup_le_shift (q) : image ≤ shift q image := fun n =>
  calc image n = (shift q A n).mapSup t (shift q B n) := by rw [h, hB]
    _ ≤ shift q image n := (isLax_layer ..).mapSup_le ..

theorem shift_le_infComap (q) : shift q preimage ≤ preimage := fun n =>
  calc shift q preimage n
    _ ≤ (shift q A n).infComap t (shift q B n) := (isLax_layer ..).le_infComap ..
    _ = preimage n := by rw [h, hB]

theorem mapSup_sup_ball (le : n ≤ m) : image m ⊔ P.ball n κ = image n := by
  simp only [Sub.mapSup_sup, ← hB.sup_ball le, ← h.sup_ball le, sup_ball_mapSup _ _ le_sup_right]

theorem tendsto_val_mapSup_div :
    Tendsto (fun m : ℕ => val (image m) / m) atTop (𝓝 (val (limitRay image 1))) :=
  tendsto_val_div_val_limitRay (.inl (h.mapSup_le_shift t hB)) fun k => by
    rw [val_layer, h.mapSup_sup_ball t hB le_self_add, h.mapSup_sup_ball t hB le_add_self]

theorem tendsto_val_infComap_div :
    Tendsto (fun m : ℕ => val (preimage m) / m) atTop (𝓝 (val (limitRay preimage 1))) := by
  have divided (s m : ℕ) : P.ball 0 ι ⊓ twist (-s) (preimage (s + m)) = preimage m := by
    rw [twist_infComap, ← ball_inf_infComap, h.ball_inf_twist, hB.ball_inf_twist]
  have reduced (s m : ℕ) {r} (sum : s + m = r) :
      val (preimage r ⊔ P.ball s ι) = val (preimage r) - val (preimage m) := by
    rw [← sum, ← divided s m, val_ball_inf_twist, sub_sub_cancel]
  refine tendsto_val_div_val_limitRay (.inr (h.shift_le_infComap t hB)) fun k => ?_
  rw [val_layer, reduced (k + 1) k rfl, reduced k (k + 1) (add_comm ..), sub_sub_sub_cancel_left]

end IsRay

end PlaceModule
