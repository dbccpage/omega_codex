import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.NilpotentSections

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
set_option backward.isDefEq.respectTransparency false
namespace Li
open PP HarderNarasimhan PeriodBoundJetGap.Gap.Crv ValLat
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {k ν : ℕ} {B : Type} [Fintype B] [DecidableEq B]
section
variable (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0)
include hK
theorem sub_ne {i j : Fin (ν + 1)} (l : i < j) : ((j : ℕ) : K) - (i : ℕ) ≠ 0 := by
  rw [← Nat.cast_sub l.le]; exact hK _ (Nat.sub_pos_of_lt l) (by omega)
open Polynomial in
theorem evN_unit (s : ℤ) (N : Matrix B B K) : IsUnit (evN ν s N) := by
  have : evN ν s N = ((compRingEquiv _ _ _).toRingHom.comp (aeval N).toRingHom.mapMatrix)
      (vandermonde fun c : Fin (ν + 1) => C ((s + c : ℤ) : K) + X) := by
    ext x y
    change _ = aeval N (vandermonde (fun c : Fin (ν + 1) => C ((s + c : ℤ) : K) + X) x.1 y.1) x.2 y.2
    rw [vandermonde_apply, map_pow, map_add, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]; rfl
  rw [this]
  refine IsUnit.map _ ((isUnit_iff_isUnit_det _).2 ?_)
  rw [det_vandermonde]
  refine IsUnit.prod_iff.2 fun i _ => IsUnit.prod_iff.2 fun j l => ?_
  rw [add_sub_add_right_eq_sub, ← C_sub]
  exact isUnit_C.2 (Ne.isUnit (by simpa using sub_ne hK (Finset.mem_Ioi.1 l)))
theorem th_bij (s : ℤ) (N : Matrix B B K) : Bij (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) :=
  have h := (evN_unit hK s N).mul (isUnit_nonsing_inv_iff.2 (evN_unit hK 0 0))
  ⟨mulVec_injective_iff_isUnit.2 h, mulVec_surjective_iff_isUnit.2 h⟩
variable (T : OneLevelFiltrationLaws W) {z z' : ℤ → W.M.F} {i : ℕ} {ε ε' : ℝ}
include T
theorem line_const₂ (y : W.M.F) : LineIntervalCondition (fun _ => y) ν i 0 := fun B _ _ _ N s _ => by
  rw [T.operator_directSum _ _ (fun _ => y) (th_bij hK s N) fun _ _ _ => rfl, dist_self]
theorem line_boxAdd (h : LineIntervalCondition z ν i ε) (h' : LineIntervalCondition z' ν i ε') : LineIntervalCondition (fun s => z s ⊞₂ z' s) ν i (ε + ε') := fun B _ _ _ N s n => by
  rw [T.ds_box, T.ds_box, (T.op_iso _ (th_bij hK s N)).2.2]
  exact (dist_box _ _ _ _).trans (add_le_add (h B N s n) (h' B N s n))
theorem line_of_dist_smul_le {c : ℝ≥0} (c0 : 0 < c) (h : LineIntervalCondition z ν i (c * ε)) (h' : ∀ s, dist (z s) (c • z' s) ≤ c * ε') : LineIntervalCondition z' ν i (ε + 2 * ε') :=
  fun B _ _ _ N s n => by
  have o := T.op_iso _ (th_bij hK s N)
  have a := T.ds_le _ _ _ fun x : Fin (ν + 1) × B => h' x.1
  have b := T.ds_le _ _ _ fun x : Fin (ν + 1) × B => h' (s + x.1)
  rw [← o.1.dist_eq, dist_comm] at a
  have := (dist_triangle4 _ _ _ _).trans (add_le_add_three a (h B N s n) b)
  rw [T.directSum_smul_comm, T.directSum_smul_comm, o.2.1, HCone.dist_smul] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (NNReal.coe_pos.2 c0)
end
theorem cut (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) {D : Data W.M k} (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) (Γ : W.M.Sub (Fin (ν + 1))) (s : ℤ)
    (N : Matrix B B K) (U : Fin (ν + 1) → W.M.Sub Unit) (h : ∀ c : Fin (ν + 1), D.Off (((s + c : ℤ) : K), 1) → ∀ x y,
      Γ.map (fun (_ : Unit) (m : Fin (ν + 1)) => ((((s + c : ℤ) : K) • (1 : Matrix B B K) + N) ^ (m : ℕ)) x y) ≤ U c) :
    rel ((Sub.pi fun _ : B => Γ).map (evN ν s N) : W.M.Sub _) (directSumSub fun x => U x.1) ≤ k * card B := by
  let bad := Finset.univ.filter fun c : Fin (ν + 1) => ¬D.Off (((s + c : ℤ) : K), 1)
  have hb : bad.card ≤ k := by
    have ex : ∀ c : bad, ∃ v : Fin k, ((s + c.1 : ℤ) : K) + (v + 1) = 0 := fun c => by
      simpa [Data.Off, lin_eq hg] using (Finset.mem_filter.1 c.2).2
    choose f hf using ex
    simpa using card_le_of_injective f fun c c' e => Subtype.ext (by
      have : ((c.1 : ℕ) : K) = (c'.1 : ℕ) := by
        have a := hf c
        have a' := hf c'
        rw [e] at a
        push_cast at a a'
        linear_combination a - a'
      exact le_antisymm (not_lt.1 fun l => sub_ne hK l (sub_eq_zero.2 this)) (not_lt.1 fun l => sub_ne hK l (sub_eq_zero.2 this.symm)))
  have le : ((Sub.pi fun _ : B => Γ).map (evN ν s N) : W.M.Sub _) ≤ directSumSub fun x => if x.1 ∈ bad then ⊤ else U x.1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine (mem_directSumSub _ _).2 fun x => ?_
    split_ifs with a
    · trivial
    have := Submodule.sum_mem _ fun y (_ : y ∈ Finset.univ) => h x.1 (by simpa [bad] using a) x.2 y ⟨_, Sub.mem_pi.1 hv y, rfl⟩
    convert this using 1
    funext _
    rw [act_apply, Fintype.sum_prod_type_right, Finset.sum_apply]
    rfl
  refine (rel_mono_left le _).trans ?_
  rw [rel, inf_eq_right.2 (HarderNarasimhan.directSumSub_mono fun x => by split_ifs; exacts [le_top, le_rfl]), val_eq_length, val_eq_length, HarderNarasimhan.length_directSumSub, HarderNarasimhan.length_directSumSub, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (g := fun x => if x.1 ∈ bad then (1 : ℝ) else 0) fun x _ => ?_).trans ?_
  · split_ifs
    · have : 0 ≤ lg (U x.1) := RkLat.val_nonneg (U x.1)
      have : lg (⊤ : W.M.Sub Unit) = 1 := W.mass
      linarith
    · exact (sub_self _).le
  · rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [mul_comm]; gcongr

variable [Infinite K]
theorem exact (T : OneLevelFiltrationLaws W) (hK : ∀ c : ℕ, 0 < c → c ≤ ν → (c : K) ≠ 0) {D : Data W.M k} (hg : ∀ v, D.g v = intCastMatrix₂ K (gz v)) {i : ℕ}
    (hi : ∀ r < i, (r.factorial : K) ≠ 0) (hn : 2 * D.RR ≤ ν)
    (law : ∀ (s : ℤ) c, val ((D.hn.fib (s, 1)).step c) = val ((D.hn.fib (1, 0)).step c)) :
    LineIntervalCondition (fun s => D.hn.fib (s, 1)) ν i √(4 * D.RR * (2 * D.RR * (2 * ((2 * D.RR + 1 + 2 * k) / (ν + 1))) + 2 * (k * i))) := by
  intro B _ _ _ N s hN
  obtain _ | i := i
  · exact absurd hN (by rw [pow_zero]; exact one_ne_zero)
  have b := th_bij hK s N
  have lb := length_map_of_isUnit (W := W) ((evN_unit hK s N).mul (isUnit_nonsing_inv_iff.2 (evN_unit hK 0 0)))
  have os : ∀ (x : IndexedFiltrationSpace W _) c, (op (evN ν s N * (evN ν 0 0)⁻¹) x).step c () = (x.step c ()).map (evN ν s N * (evN ν 0 0)⁻¹) :=
    let ⟨_, _, a, e⟩ := T.exists_map_inducing_operator _ b; fun x c => by rw [e]; exact a _
  have c0 : (0 : ℝ) < card B := Nat.cast_pos.2 card_pos
  have lv : ∀ (f : Fin (ν + 1) × B → ℤ) c, lg (directSumSub fun x => (D.hn.fib (f x, 1)).step c) = (ν + 1) * card B * val ((D.hn.fib (1, 0)).step c) :=
    fun f c => by rw [HarderNarasimhan.length_directSumSub]; simp only [← val_eq_length, law]; simp
  have cl : ∀ s : ℤ, (D.hn.fib (s, 1)).clip D.RR = D.hn.fib (s, 1) := fun s => (inR (D.intLab_fib (by simp))).clip_eq_self
  have := PeriodBoundJetGap.Gap.Gd.lev (op (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) (ds fun x => D.hn.fib (((x.1 : ℤ) : K), 1)))
    (ds fun x => D.hn.fib (((s + x.1 : ℤ) : K), 1)) (D.hn.fib (1, 0)) W.mass
    (fun c => by rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, os, lb, T.ds_step, T.ds_step, lv, lv])
    (α := 2 * ((2 * D.RR + 1 + 2 * k) / (ν + 1))) (h := k * i) D.RR zero_le_two (by positivity) fun c => by
      obtain ⟨Γ, g₁, g₂⟩ := sec hg hi (c + k * i) (n := ν + 1) (Nat.succ_le_succ hn)
      have a₀ := cut hK hg Γ 0 (0 : Matrix B B K) _ fun x => g₂ B 0 _ 0 i.succ_pos (pow_one _)
      have a₁ := cut hK hg Γ s N _ fun x => g₂ B N _ i i.lt_succ_self hN
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, add_sub_cancel_right] at a₀ a₁
      have a₂ := rel_map_le (L := W.M.Sub _) (L' := W.M.Sub _) (fun _ _ => Sub.map_mono (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹)) lb
        (directSumSub fun x => (D.hn.fib (((x.1 : ℤ) : K), 1)).step c) ((Sub.pi fun _ : B => Γ).map (evN ν 0 0))
      rw [Sub.map_map, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (evN_unit hK 0 0))] at a₂
      replace a₀ := (rel_anti_right _ (HarderNarasimhan.directSumSub_mono fun x => (D.hn.fib _).anti (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ k * i)))).trans a₀
      have a₃ := val_sub_val (directSumSub fun x => (D.hn.fib (((x.1 : ℤ) : K), 1)).step c) ((Sub.pi fun _ : B => Γ).map (evN ν 0 0) : W.M.Sub _)
      rw [val_eq_length, val_eq_length, lv, length_map_of_isUnit (evN_unit hK 0 0), length_pi₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a₃
      have a₄ := (rel_triangle _ _ _).trans (add_le_add a₂ a₁)
      have e : ∀ x y : Tm W (Fin (ν + 1) × B), d1 x y = (card (Fin (ν + 1) × B) : ℝ)⁻¹ * d1 (x ()) (y ()) := fun x y => by
        rw [d1, val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, ← mul_sub]; rfl
      rw [e, inv_mul_le_iff₀ (Nat.cast_pos.2 card_pos), os, T.ds_step, T.ds_step, d1_eq]
      have a₅ := val_sub_val ((directSumSub fun x => (D.hn.fib (((x.1 : ℤ) : K), 1)).step c).map (evN ν s N * (evN ν 0 (0 : Matrix B B K))⁻¹) : W.M.Sub _)
        (directSumSub fun x => (D.hn.fib (((s + x.1 : ℤ) : K), 1)).step c)
      rw [val_eq_length, val_eq_length, lb, lv, lv, sub_self] at a₅
      have v1 : val ((D.hn.fib (1, 0)).step (c + k * i)) ≤ 1 := (RkLat.val_le_mass _).trans_eq W.mass
      have a₆ := mul_le_mul_of_nonneg_left g₁ c0.le
      have a₇ := mul_le_mul_of_nonneg_left v1 (by positivity : (0 : ℝ) ≤ card B * (2 * D.RR + 1))
      rw [card_prod, Fintype.card_fin, Nat.cast_mul]
      rw [Nat.cast_succ] at a₆ ⊢
      rw [mul_add, show ((ν : ℝ) + 1) * card B * (2 * ((2 * D.RR + 1 + 2 * k) / (ν + 1))) = card B * (2 * (2 * D.RR + 1 + 2 * k)) by field_simp]
      linarith
  rw [← T.operator_clip _ b, ← T.directSum_clip, ← T.directSum_clip] at this
  simp only [cl] at this
  refine Real.le_sqrt_of_sq_le (this.trans ?_)
  push_cast
  gcongr
  linarith
end Li

end JetModuleSystems.U
