import Gln.GaussianModel.AllRanks.CuspForms.Whittaker
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.Bump
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.NearIdentity
import Gln.GaussianModel.AllRanks.Zeta.ParabolicHaarMeasure

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Topology Grand.Cusp
open Filter hiding join
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Edge (join block parabolic face)
open RamanujanBound.Cusp.Volume (corner)
open Module (finrank)

variable {n a b : ℕ} {E : Type} [Field E] [NumberField E] {S : Finset (Place E)}

theorem join_one_mul {R : Type} [CommRing R] (X : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j) : (join (1 : Matrix (Fin n) (Fin n) R) 0 * X) i j = X i.castSucc j := by
  simp [mul_apply, Fin.sum_univ_castSucc, join, one_apply]

theorem exists_eq_parabolic_mul {R : Type} [CommRing R] {h k : GL (Fin (n + 1)) R}
    (e : join (1 : Matrix (Fin n) (Fin n) R) 0 * (dual k).1 = join (1 : Matrix (Fin n) (Fin n) R) 0 * (dual h).1) : ∃ d x, h = para d 1 x * k := by
  obtain ⟨p, rfl⟩ := mul_right_surjective k h
  replace e := congr($e * (dual (p * k))⁻¹.1)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, ← Units.val_mul, map_mul, _root_.mul_inv_rev, mul_inv_cancel_left] at e
  replace e (i : Fin n) (j) : p.1 j i.castSucc = (1 : Matrix _ _ R) i.castSucc j := by simpa only [join_one_mul] using! congrFun₂ e i j
  obtain ⟨d, A, x, rfl⟩ := exists_parabolic_eq (p := p) fun j => by simp [e]
  obtain rfl : A = 1 := by ext i j; simpa [one_apply, eq_comm] using e j i.castSucc
  exact ⟨d, x, rfl⟩

theorem eventually_subset {C : Set (GA n E)} (c : IsCompact C) : ∀ᶠ S : Finset (Place E) in atTop, C ⊆ unitsOff n S := by
  have m : Monotone fun S : Finset (Place E) => (unitsOff n S : Set (GA n E)) := fun _ _ l _ h => mem_unitsOff.2 fun v o => mem_unitsOff.1 h v (mt (@l v) o)
  obtain ⟨S, h⟩ := c.elim_directed_cover _ (fun _ => isOpen_unitsOff) (fun g _ => Set.mem_iUnion.2 (eventually_unitsOff g).exists) m.directed_le
  exact (eventually_ge_atTop S).mono fun _ l => h.trans (m l)

theorem whole_of_mem {g : GA n E} (m : g ∈ unitsOff n S) : Whole S g.1 := fun v o => (mem_compact_iff.1 (mem_unitsOff.1 m v o)).1

theorem whole_mul_iff {g : GA b E} (m : g ∈ unitsOff b S) {X : Mat a b E} : Whole S (X * g.1) ↔ Whole S X := by
  have {g : GA b E} (m : g ∈ unitsOff b S) {X : Mat a b E} (w : Whole S X) : Whole S (X * g.1) := fun v o i j => by
    simp only [mul_apply, map_sum, map_mul]
    exact mem_integers.1 (sum_mem fun k _ => mul_mem (mem_integers.2 (w v o i k)) (mem_integers.2 (whole_of_mem m v o k j)))
  exact ⟨fun w => by simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using this (inv_mem m) w, this m⟩

theorem usual_right {Φ : Mat a b E → ℂ} (u : IsUsual S Φ) {g : GA b E} (m : g ∈ unitsOff b S) : IsUsual S fun X : Mat a b E => Φ (X * g.1) where
  whole z := (whole_mul_iff m).1 (u.whole z)
  congr p q r e := u.congr ((whole_mul_iff m).2 p) ((whole_mul_iff m).2 q) (by simp only [Matrix.map_mul, r]) fun v o => by simp only [Matrix.map_mul, e v o]

theorem usual_face {Φ : Mat n (n + 1) E → ℂ} (u : IsUsual S Φ) : IsUsual S fun X : Mat n n E => Φ (join Xᵀ 0) := by
  have w (X : Mat n n E) : Whole S (join Xᵀ 0) ↔ Whole S X := forall₂_congr fun v _ => .trans (by simp [Fin.forall_fin_succ', join]) forall_comm
  have e {R : Type} (ρ : Adele E → R) {X Y : Mat n n E} (e : X.map ρ = Y.map ρ) : (join Xᵀ 0).map ρ = (join Yᵀ 0).map ρ := by
    ext i j; cases j using Fin.lastCases
    · simp [join]
    · simpa [join] using congrFun₂ e _ i
  exact ⟨fun z => (w _).1 (u.whole z), fun p q r k => u.congr ((w _).2 p) ((w _).2 q) (e _ r) fun v o => e _ (k v o)⟩

theorem unramified_thetaSum {Φ : Mat a b E → ℂ} (u : IsUsual S Φ) {v} (o : v ∉ S) : IsUnramified v (thetaSum Φ) := fun k m g => tsum_congr fun t => by
  have c : matrixAt v k ∈ unitsOff b S := mem_unitsOff.2 fun w _ => by obtain rfl | ne := eq_or_ne w v <;> simp [*]
  rw [Units.val_mul, ← Matrix.mul_assoc]
  generalize rationalMatrix t * g.1 = X
  by_cases w : Whole S X
  · refine u.congr ((whole_mul_iff c).2 w) w ?_ fun w s => ?_ <;> refine Matrix.map_mul.trans (.trans (congrArg _ ?_) (Matrix.mul_one _))
    exacts [congr($(compArch_matrixAt k).1), congr($(comp_matrixAt_ne (ne_of_mem_of_not_mem s o) k).1)]
  · rw [not_imp_comm.1 u.whole w, not_imp_comm.1 u.whole ((whole_mul_iff c).not.2 w)]

variable (S) in
theorem exists_splice (x y : Adele E) : ∃ w, arch w = arch x ∧ ∀ v, ev v w = if v ∈ S then ev v x else ev v y := by
  refine ⟨withArch (arch x) (y + ∑ v ∈ S, adeleAt v (ev v (x - y))), by simp, fun v => ?_⟩
  have (w : Place E) : ev v (adeleAt w (ev w (x - y))) = if v = w then ev v (x - y) else 0 := by split_ifs with e; exacts [e ▸ ev_adeleAt _, ev_adeleAt_ne e _]
  simp only [ev_withArch, map_add, map_sum, this, Finset.sum_ite_eq]; split_ifs <;> simp

theorem exists_row_bump {P : GA (n + 1) E → Prop} (near : ∀ᶠ g in 𝓝 1, P g) (step : ∀ v ∉ S, ∀ g, ∀ k ∈ maximalCompact (n + 1) v, P g → P (g * matrixAt v k)) :
    ∃ Φ : Mat n (n + 1) E → ℝ, IsBruhat (fun X => (Φ X : ℂ)) ∧ IsUsual S (fun X => (Φ X : ℂ)) ∧ (∀ X, 0 ≤ Φ X) ∧ Φ (join 1 0) = 1 ∧
      ∀ h ∈ unitsOff (n + 1) S, Φ (join (1 : Mat n n E) 0 * (dual h).1) ≠ 0 → ∃ k, P k ∧ ∃ d x, h = para d 1 x * k := by
  obtain ⟨δ, p, narrow⟩ := exists_narrow (S := S) (P := (P <| dual ·)) ((continuous_dual.tendsto' 1 1 (map_one _)).eventually near) fun v o g k m h => by
    rw [map_mul, dual_matrixAt]; exact step v o _ _ (dual_mem_maximalCompact m) h
  have e (i j) : join (1 : Mat n n E) 0 i j = (1 : Mat _ _ E) i.castSucc j := by simpa only [Matrix.mul_one] using join_one_mul (1 : Mat _ _ E) i j
  obtain ⟨Φ, b, u, pos, one, close⟩ := exists_bump (S := S) (A := join (1 : Mat n n E) 0) (fun v o i j => e i j ▸ whole_one v o _ _) p
  refine ⟨Φ, b, u, pos, one, fun h m z => ?_⟩
  replace m := dual_mem_unitsOff m
  choose y r s using fun j => exists_splice S ((1 : Mat _ _ E) (.last n) j) ((dual h).1 (.last n) j)
  let X := (dual h).1.updateRow (.last n) y
  have same (v) (o : v ∉ S) : X.map (ev v) = (dual h).1.map (ev v) := by ext i j; cases i using Fin.lastCases <;> simp [X, s, o]
  obtain ⟨g, k, q⟩ := narrow X (fun v o i j => congr(‖$(same v o) i j‖).trans_le (whole_of_mem m v o i j))
    (fun v o => by simpa only [RingHom.map_det, RingHom.mapMatrix_apply, same v o] using (mem_compact_iff.1 (mem_unitsOff.1 m v o)).2) fun i j => by
      cases i using Fin.lastCases
      · simp +contextual [X, r, s, p.le]
      · simpa [X, join_one_mul, e] using close _ z _ j
  exact ⟨_, q, exists_eq_parabolic_mul (by ext i j; simp [join_one_mul, k, X])⟩

variable (n E) in
theorem exists_stable : ∃ V ∈ 𝓝 (1 : GA n E), (∃ C, IsCompact C ∧ V ⊆ C) ∧ ∀ v g, ∀ k ∈ maximalCompact n v, g ∈ V → g * matrixAt v k ∈ V := by
  let Q (g : GL (Fin n) (mixedEmbedding.mixedSpace E)) := ∀ i j, ‖g.1 i j‖ ≤ 2
  have q : ∀ᶠ g : GA n E in 𝓝 1, Q (compArch g) := eventually_all.2 fun i => eventually_all.2 fun j =>
    ((continuous_arch.comp (Units.continuous_val.matrix_elem i j)).norm.tendsto (1 : GA n E)).eventually_le_const (by by_cases e : i = j <;> simp [e])
  refine ⟨{g | g ∈ unitsOff n ∅ ∧ Q (compArch g) ∧ Q (compArch g⁻¹)}, inter_mem (isOpen_unitsOff.mem_nhds (one_mem _)) (q.and ((continuous_inv.tendsto' 1 1 inv_one).eventually q)),
    ⟨_, Bessel.isCompact_units (isCompact_cube (K := E) (r := 2)).matrix, fun g m =>
      ⟨fun i j => ⟨m.2.1 i j, (mem_unitsOff_empty.1 m.1 i j).1⟩, fun i j => ⟨m.2.2 i j, (mem_unitsOff_empty.1 m.1 i j).2⟩⟩⟩,
    fun v g k c m => ⟨mul_mem m.1 (mem_unitsOff.2 fun w _ => ?_), by simpa only [map_inv, map_mul, compArch_matrixAt, mul_one] using m.2⟩⟩
  obtain rfl | ne := eq_or_ne w v
  · simpa
  · simp [ne]

end Grand.Jacquet
