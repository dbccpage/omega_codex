import Gln.GaussianModel.AllRanks.Zeta.EulerProductHypotheses
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.Iwasawa

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open RamanujanBound.Cusp.Spectrum (archGL principal Near)
open scoped Classical
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ} {S : Finset (Place E)} {v : Place E}

open scoped Matrix.Norms.Operator in
theorem eventually_entries {R : Type} [NormedCommRing R] [CompleteSpace R] {P : GL (Fin n) R → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ X : Matrix (Fin n) (Fin n) R, (∀ i j, ‖(X - 1) i j‖ ≤ δ) → ∃ g, P g ∧ g.1 = X := by
  have : CompleteSpace (Matrix (Fin n) (Fin n) R) := inferInstanceAs (CompleteSpace (Fin n → Fin n → R))
  have := (Units.isOpenMap_val (R := Matrix (Fin n) (Fin n) R)).image_mem_nhds (x := 1) h
  filter_upwards [eventually_closedBall_subset (α := Fin n → Fin n → R) this] with δ s X l
  obtain _ | _ := isEmpty_or_nonempty (Fin n)
  · exact ⟨1, h.self_of_nhds, Subsingleton.elim ..⟩
  · exact s (a := X) (dist_pi_le_iff'.2 fun i => dist_pi_le_iff'.2 fun j => (dist_eq_norm ..).trans_le (l i j))

theorem exists_compact_iff {A : Matrix (Fin n) (Fin n) (v.adicCompletion E)} :
    (∃ k ∈ maximalCompact n v, k.1 = A) ↔ (∀ i j, ‖A i j‖ ≤ 1) ∧ ‖A.det‖ = 1 := by
  have (B : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers E)) : IsUnit B ↔ ‖(B.map (algebraMap _ (v.adicCompletion E))).det‖ = 1 := by
    rw [isUnit_iff_isUnit_det, ← not_iff_not, RamanujanBound.Cusp.isUnit_iff_norm, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (mem_integers.1 B.det.2).lt_iff_ne
  refine ⟨?_, fun ⟨w, d⟩ => ?_⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨fun i j => mem_integers.1 (k i j).2, (this _).1 k.isUnit⟩
  · exact ⟨_, ⟨((this (of fun i j => ⟨_, mem_integers.2 (w i j)⟩)).2 d).unit, rfl⟩, rfl⟩

theorem mem_compact_iff {g : GA n E} : comp v g ∈ maximalCompact n v ↔ (∀ i j, ‖ev v (g i j)‖ ≤ 1) ∧ ‖ev v g.1.det‖ = 1 := by
  rw [RingHom.map_det]
  exact .trans (by simp only [Units.val_inj, exists_eq_right]) (exists_compact_iff (A := (comp v g).1))

theorem whole_one : Whole S (1 : Mat n n E) := fun v _ i j => by rw [Matrix.one_apply]; split_ifs <;> simp

theorem of_principal {P : GA n E → Prop} {N : ℕ} (ne : N ≠ 0) {y} (h : ∀ k ∈ principal n N E, P (archGL y * k))
    (step : ∀ v ∉ S, ∀ g, ∀ k ∈ maximalCompact n v, P g → P (g * matrixAt v k)) {g} (c : g ∈ unitsOff n S) (a : compArch g = y)
    (b : ∀ v ∈ S, matrixAt v (comp v g) ∈ principal n N E) : P g := by
  obtain ⟨T, t⟩ := (eventually_cofinite.1 (eventually_norm_nat E ne)).exists_finset
  replace b (v : Place E) (i : v ∈ T → v ∈ S) : matrixAt v (comp v g) ∈ principal n N E :=
    if s : v ∈ S then b v s else Spectrum.matrixAt_mem_of_norm (not_not.1 ((t v).not.1 (mt i s))) (mem_unitsOff.1 c v s)
  clear t
  induction T using Finset.induction generalizing g with
  | empty =>
    rw [← mul_inv_cancel_left (archGL y) g]
    exact h _ (Spectrum.mem_principal.2 ⟨by simp [a], fun v => by simpa using (Spectrum.mem_principal.1 (b v (by simp))).2 v⟩)
  | insert v T _ ih =>
    by_cases s : v ∈ S
    · exact ih c a fun w k => b w (by simp only [Finset.mem_insert]; rintro (rfl | m); exacts [s, k m])
    have k := mem_unitsOff.1 c v s
    rw [← inv_mul_cancel_right g (matrixAt v (comp v g))]
    refine step v s _ _ k (ih (mem_unitsOff.2 fun w o => ?_) (by simpa) fun w t => ?_) <;> obtain rfl | ne := eq_or_ne w v
    exacts [by simp, by simpa [ne] using mem_unitsOff.1 c w o, by simp, by simpa [ne] using b w (by simpa [ne])]

theorem map_sub_one {R : Type} [CommRing R] (f : Adele E →+* R) (X : Mat n n E) (i j) : (X.map f - 1) i j = f (X i j - (1 : Mat n n E) i j) := by
  simp [Matrix.one_apply]

theorem eventually_local {N : ℕ} (ne : N ≠ 0) (v : Place E) :
    ∀ᶠ k in 𝓝 1, k ∈ maximalCompact n v ∧ matrixAt v k ∈ principal n N E := by
  filter_upwards [((continuous_matrixAt (n := n) (v := v)).tendsto' 1 1 (matrixAt v).map_one).eventually (Spectrum.eventually_principal ne)] with k m
  rw [compArch_matrixAt, map_one, inv_one, one_mul] at m
  exact ⟨by simpa using Spectrum.comp_mem m v, m⟩

theorem coe_eq_of_components {g : GA n E} {X : Mat n n E} (a : (compArch g).1 = X.map arch) (b : ∀ v, (comp v g).1 = X.map (ev v)) : g.1 = X :=
  Matrix.ext fun i j => Adele.ext (by rw [← compArch_apply, a, map_apply]) fun v => by rw [← RamanujanBound.Cusp.comp_apply, b, map_apply]

theorem exists_narrow {P : GA n E → Prop} (h : ∀ᶠ g in 𝓝 1, P g) (step : ∀ v ∉ S, ∀ g, ∀ k ∈ maximalCompact n v, P g → P (g * matrixAt v k)) :
    ∃ δ > 0, ∀ X : Mat n n E, Whole S X → (∀ v ∉ S, ‖ev v X.det‖ = 1) → Close S δ X 1 → ∃ g : GA n E, g.1 = X ∧ P g := by
  obtain ⟨V, near, mul⟩ := exists_nhds_one_split h
  obtain ⟨N, ne, sub⟩ := Spectrum.exists_principal_subset near
  have first := eventually_entries (((Spectrum.continuous_archGL (n := n) (E := E)).tendsto' 1 1 archGL.map_one).eventually_mem near)
  have second (v : Place E) (_ : v ∈ S) := eventually_entries (eventually_local (n := n) ne v)
  obtain ⟨δ, p, a, b⟩ := (first.and (S.eventually_all.2 second)).exists_gt
  refine ⟨δ, p, fun X w d c => ?_⟩
  obtain ⟨y, o, e⟩ := a (X.map arch) fun i j => by rw [map_sub_one]; exact (c i j).1
  have (v : Place E) : ∃ k ∈ maximalCompact n v, k.1 = X.map (ev v) ∧ (v ∈ S → matrixAt v k ∈ principal n N E) := by
    by_cases s : v ∈ S
    · obtain ⟨k, m, e⟩ := b v s (X.map (ev v)) fun i j => by rw [map_sub_one]; exact (c i j).2 v s
      exact ⟨k, m.1, e, fun _ => m.2⟩
    · obtain ⟨k, m, e⟩ := (exists_compact_iff (A := X.map (ev v))).2 ⟨w v s, by rw [← d v s, RingHom.map_det, RingHom.mapMatrix_apply]⟩
      exact ⟨k, m, e, (s · |>.elim)⟩
  choose k m same small using this
  obtain ⟨g, a, h⟩ := Bessel.exists_matrix y m
  simp only [← h] at m same small
  exact ⟨g, coe_eq_of_components (by rw [a, e]) same, of_principal ne (fun k i => mul _ o _ (sub i)) step (mem_unitsOff.2 fun v _ => m v) a small⟩

theorem eventually_narrow {P : GA n E → Prop} (h : ∀ᶠ g in 𝓝 1, P g) (step : ∀ v ∉ S, ∀ g, ∀ k ∈ maximalCompact n v, P g → P (g * matrixAt v k)) :
    ∀ᶠ δ in 𝓝 0, ∀ g ∈ unitsOff n S, Close S δ g.1 1 → P g := by
  obtain ⟨ε, p, h⟩ := exists_narrow h step
  filter_upwards [eventually_le_nhds p] with δ l g m c
  replace m (v o) := mem_compact_iff.1 (mem_unitsOff.1 m v o)
  obtain ⟨_, e, h⟩ := h g (fun v o => (m v o).1) (fun v o => (m v o).2) fun i j => ⟨(c i j).1.trans l, fun v o => ((c i j).2 v o).trans l⟩
  rwa [← Units.ext e]

theorem detNorm_matrixAt (k : GL (Fin n) _) : detNorm (matrixAt v k) = ‖k.1.det‖ := by
  refine (congrArg inorm (Units.ext (Adele.ext ?_ fun w => ?_))).trans (inorm_atFin k.det)
  · exact ((arch.map_det _).trans (congr(($(compArch_matrixAt k)).1.det).trans det_one)).trans (arch_eq_one_iff.2 fun _ => inf_atFin _).symm
  · refine ((ev w).map_det _).trans (show (comp w (matrixAt v k)).1.det = _ from ?_)
    obtain rfl | ne := eq_or_ne w v
    · rw [ev_atFin_self]; simp
    · rw [ev_atFin_other ne]; simp [ne]

theorem power_matrixAt {k} (m : k ∈ maximalCompact n v) (z) : power z (matrixAt v k) = 1 := by
  simp [power_eq, detNorm_matrixAt, (exists_compact_iff.1 ⟨k, m, rfl⟩).2]

end Grand.Jacquet
