import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.Convergence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.RankBaseChange

namespace AbsoluteGrothendieck.W72.Step
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72.Eta
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem st_card {R : ℕ} (P : Fin R → Prop) (i0 : Fin R) : (Finset.univ.filter P).card =
    (Finset.univ.filter fun i => i ≠ i0 ∧ P i).card + if P i0 then 1 else 0 := by
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (a := i0) (by simp)]
    congr 1
    ext i
    by_cases hi : i = i0 <;> simp [hi, h]
  · rw [add_zero]
    congr 1
    ext i
    by_cases hi : i = i0 <;> simp [hi, h]

theorem st_sup {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (s : Finset ι)
    (f : ι → Submodule K V) : Module.finrank K (s.sup f : Submodule K V) ≤ ∑ i ∈ s, Module.finrank K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

open Classical in
theorem st_rk_le {K : Type*} [Field K] {R n : ℕ} (P : Fin n → Prop) (i0 : Fin n) (u : Fin n → Fin R → K) :
    Module.finrank K (Submodule.span K {v | ∃ i, P i ∧ v = u i}) ≤
      Module.finrank K (Submodule.span K {v | ∃ i, (i ≠ i0 ∧ P i) ∧ v = u i}) + if P i0 then 1 else 0 := by
  split_ifs with h
  · refine le_trans (Submodule.finrank_mono (t := Submodule.span K {v | ∃ i, (i ≠ i0 ∧ P i) ∧ v = u i} ⊔
      Submodule.span K {u i0}) (Submodule.span_le.mpr ?_))
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _))
    · rintro v ⟨i, hi, rfl⟩
      by_cases hi0 : i = i0
      · exact Submodule.mem_sup_right (Submodule.subset_span (by simp [hi0]))
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, ⟨hi0, hi⟩, rfl⟩)
    · simpa using finrank_span_le_card (R := K) ({u i0} : Set (Fin R → K))
  · refine Submodule.finrank_mono (Submodule.span_mono ?_)
    rintro v ⟨i, hi, rfl⟩
    exact ⟨i, ⟨fun e => h (e ▸ hi), hi⟩, rfl⟩

open Classical in
theorem st_rk_ge {K : Type*} [Field K] {R n : ℕ} (P : Fin n → Prop) (i0 : Fin n) (u : Fin n → Fin R → K)
    (hu : u i0 ∉ Submodule.span K {v | ∃ i, (i ≠ i0 ∧ P i) ∧ v = u i}) :
    (Module.finrank K (Submodule.span K {v | ∃ i, (i ≠ i0 ∧ P i) ∧ v = u i}) + if P i0 then 1 else 0) ≤
      Module.finrank K (Submodule.span K {v | ∃ i, P i ∧ v = u i}) := by
  have hle : Submodule.span K {v | ∃ i, (i ≠ i0 ∧ P i) ∧ v = u i} ≤ Submodule.span K {v | ∃ i, P i ∧ v = u i} :=
    Submodule.span_mono fun v ⟨i, hi, e⟩ => ⟨i, hi.2, e⟩
  split_ifs with h
  · exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e =>
      hu (e ▸ Submodule.subset_span ⟨i0, h, rfl⟩))
  · exact Submodule.finrank_mono hle

variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z') {μ : ℝ}

theorem st_nr (hμ : 0 ≤ μ) (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) {y x x2 : z'.G.CC}
    (h : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x) (h' : Eqv z'.β x x2) : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x2 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, rfl⟩ := h'
  refine ⟨a + b, ?_⟩
  have e : x + z'.β b - y - s.φ (z.β (s.π (a + b))) =
      (x - y - s.φ (z.β (s.π a))) + (z'.β b - s.φ (z.β (s.π b))) := by
    rw [map_add, et_add, map_add]; ring
  show ‖x + z'.β b - y - s.φ (z.β (s.π (a + b)))‖ ≤ μ
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (et_diff s hμ hl b))

theorem range_comp_iff_exists_pow_smul (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) (y : z.G.CC) :
    (∃ a', y = z.β (s.π a')) ↔ ∃ a : M.B, y = z.β ((p : ℤ_[p]) ^ s.k • a) := by
  rw [hr]
  constructor
  · rintro ⟨a, ha, rfl⟩
    choose t ht using ha
    exact ⟨t, congrArg z.β (funext fun i => by simpa using ht i)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, fun i => ⟨a i, by simp⟩, rfl⟩

theorem cluster_iff_near₃ (hC : ClassesOfPoint p) (hs : z.Sep s.k μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {x' : z'.G.CC}
    (hx' : ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) {κ : z.G.CC} (hκ : z.Cl κ) :
    s.Clu x' κ ↔ IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) x' := by
  obtain ⟨κ1, h1, h1'⟩ := hx'
  constructor
  · rintro ⟨κ0, a, h0, rfl⟩
    obtain ⟨a', ha'⟩ := (range_comp_iff_exists_pow_smul s hr _).mpr ⟨a, rfl⟩
    refine ⟨-a', le_trans (le_of_eq (congrArg norm ?_)) ((h0.2 κ1 h1.1).trans h1')⟩
    simp only [map_neg, et_neg, map_add, ha']
    ring
  · rintro ⟨a', ha'⟩
    have h2 : ‖κ1 - (κ + z.β (s.π a'))‖ ≤ μ := by
      have e : s.φ (κ1 - (κ + z.β (s.π a'))) = (x' - s.φ κ - s.φ (z.β (s.π a'))) + -(x' - s.φ κ1) := by
        rw [map_sub, map_add]; ring
      rw [← s.φ_norm, e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' (by rwa [norm_neg]))
    obtain ⟨b, hb⟩ := hs κ1 _ h1.1 (st_cl hC z ⟨_, rfl⟩ hκ) h2
    obtain ⟨a, ha⟩ := (range_comp_iff_exists_pow_smul s hr _).mp ⟨a', rfl⟩
    refine ⟨κ1, b - a, h1, ?_⟩
    rw [smul_sub, et_sub, ← ha, ← add_sub_assoc, ← hb]
    ring

theorem near_iff_eqv_of_class (hC : ClassesOfPoint p) (hμ : 0 ≤ μ) (hs : z.Sep s.k μ)
    (hr : ∀ y, (∃ a', y = z.β (s.π a')) ↔ ∃ a, Cong s.k a 0 ∧ y = z.β a) {x κ : z.G.CC} (hx : z.Cl x)
    (hκ : z.Cl κ) : IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ κ) (s.φ x) ↔ Eqv (fun a => z.β (s.π a)) x κ := by
  constructor
  · rintro ⟨a, ha⟩
    have h2 : ‖x + z.β (s.π (-a)) - κ‖ ≤ μ := by
      rw [← s.φ_norm]
      refine le_trans (le_of_eq (congrArg norm ?_)) ha
      simp only [map_neg, et_neg, map_add, map_sub]
      ring
    obtain ⟨b, hb⟩ := hs _ κ (st_cl hC z ⟨_, rfl⟩ hx) hκ h2
    obtain ⟨a', ha'⟩ := (range_comp_iff_exists_pow_smul s hr _).mpr ⟨b, rfl⟩
    exact ⟨-a + a', by rw [hb, ha']; simp only [map_add, et_add]; ring⟩
  · rintro ⟨a, rfl⟩
    refine ⟨-a, le_trans (le_of_eq ?_) hμ⟩
    simp [et_neg]
end
end AbsoluteGrothendieck.W72.Step
