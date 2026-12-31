import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.PeriodSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Points
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Limit

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open Filter Topology MvPowerSeries

variable {σ : Type} {p g : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} {ε : ℕ → ℂ_[p]}
  (P : PeriodRing K ε)

theorem norm_ofInt_le (c : ℤ_[p]) : ‖ofInt K c‖ ≤ 1 :=
  (norm_algebraMap' K (c : ℚ_[p])).trans_le c.2

theorem integers_le_range : integers K ≤ (algebraMap K ℂ_[p]).range := fun x h => ⟨⟨x, h.1⟩, rfl⟩

theorem continuous_θ : Continuous P.θ :=
  AddMonoidHomClass.continuous_of_bound P.θ 1 fun b => by simpa using P.norm_θ b

theorem continuous_gal {τ : ℂ_[p] ≃+* ℂ_[p]} (hτ : FixesResidues K τ) : Continuous (P.gal τ) :=
  AddMonoidHomClass.continuous_of_bound (P.gal τ) 1 fun b => by simpa using P.norm_gal τ hτ b

variable (K) in
abbrev normedAlgebra : NormedAlgebra K ℂ_[p] where
  norm_smul_le c x := norm_mul_le (c : ℂ_[p]) x

def IsLift (a : σ → P.B) (x : σ → ℂ_[p]) : Prop := ∀ i, a i ∈ P.A ∧ P.θ (a i) = x i

theorem exists_isLift [Fintype σ] (x : σ → ℂ_[p]) (hx : ‖x‖ < 1) : ∃ a, IsLift P a x := by
  choose a ha using fun i => P.exists_lift (x i) ((norm_le_pi_norm x i).trans hx.le)
  exact ⟨a, ha⟩

namespace IsLift
variable {P} {a b : σ → P.B} {x y : σ → ℂ_[p]}

theorem sumElim (ha : IsLift P a x) (hb : IsLift P b y) : IsLift P (Sum.elim a b) (Sum.elim x y) :=
  Sum.rec ha hb

theorem sub (ha : IsLift P a x) (hb : IsLift P b y) : IsLift P (a - b) (x - y) := fun i =>
  ⟨P.A.sub_mem (ha i).1 (hb i).1, by simp [(ha i).2, (hb i).2]⟩

variable [Fintype σ]

theorem norm_le (ha : IsLift P a x) {r : ℝ} (hx : ∀ i, ‖x i‖ ≤ r) : ‖a‖ ≤ max P.radius r :=
  (pi_norm_le_iff_of_nonneg (le_max_of_le_left P.radius_mem.1.le)).2 fun i =>
    (P.norm_le _ (ha i).1).trans (max_le_max_left _ ((ha i).2 ▸ hx i))

theorem norm_lt (ha : IsLift P a x) (hx : ‖x‖ < 1) : ‖a‖ < 1 :=
  (ha.norm_le (norm_le_pi_norm x)).trans_lt (max_lt P.radius_mem.2 hx)

theorem norm_le_radius (ha : IsLift P a x) (hx : x = 0) : ‖a‖ ≤ P.radius :=
  (ha.norm_le fun i => by simpa [hx] using P.radius_mem.1.le).trans_eq (max_self _)

theorem eval (ha : IsLift P a x) (hx : ‖x‖ < 1) {f : MvPowerSeries σ K} (hf : BoundedBy 1 f) :
    evalAt a f ∈ P.A ∧ P.θ (evalAt a f) = evalAt x (map (algebraMap K ℂ_[p]) f) :=
  let := normedAlgebra K
  ⟨evalAt_mem _ P.isClosed (fun d => P.algebraMap_mem _ (hf d)) fun i => (ha i).1,
    (map_evalAt P.θ (continuous_θ P) hf.isConvergent (ha.norm_lt hx)).trans
      (congrArg (fun x : σ → ℂ_[p] => evalAt x f) (funext fun i => (ha i).2))⟩

end IsLift

variable {G : ThetaLaw K g} (D : Torsion ε (mapLaw (algebraMap K ℂ_[p]) G))

def IsLimit (period : D.T → Fin (g + g) → P.B) : Prop :=
  ∀ t i (a : ℕ → Fin g → P.B), (∀ n, IsLift P (a n) (D.point n t)) →
    Tendsto (fun n => p ^ n • evalAt (a n) (G.quasiLog i)) atTop (𝓝 (period t i))

variable (hG : IsIntegralLaw G)
include hG

variable {P D} in
theorem isLift_addAt {a b : Fin g → P.B} {n : ℕ} {s t : D.T} (ha : IsLift P a (D.point n s))
    (hb : IsLift P b (D.point n t)) : IsLift P (addAt G a b) (D.point n (s + t)) := fun i => by
  rw [D.point_add]
  exact (ha.sumElim hb).eval (norm_sumElim_lt (D.norm_lt ..) (D.norm_lt ..)) (hG.add_mem i)

theorem exists_isLimit : ∃ period, IsLimit P D period ∧ (∀ s t, period (s + t) = period s + period t) ∧
    ∀ (c : ℤ_[p]) t, period (c • t) = ofInt K c • period t := by
  choose! l hl using exists_isLift (σ := Fin g) P
  replace hl n t := hl _ (D.norm_lt n t)
  choose M hM using fun i => exists_norm_evalAt_sub_le (B := P.B) (f := G.quasiLog i) p
    (fun j => ⟨1, hG.pderiv_mem i j⟩) P.radius_mem.2
  replace hM (i) {n t a b} (ha : IsLift P a (D.point n t)) (hb : IsLift P b (D.point n t)) :=
    hM i a b (ha.norm_lt (D.norm_lt ..)) ((ha.sub hb).norm_le_radius (sub_self _))
  choose Φ hb hΦ using fun i => exists_additive_limit (p := p) K (M := M i + 1)
    (fun n t => evalAt (l (D.point n t)) (G.quasiLog i)) (by simp [D.point_zero])
    (by simp [D.point_succ]) fun n s t => by
      convert norm_add_le_of_le (hM i (hl n (s + t)) (isLift_addAt hG (hl n s) (hl n t)))
        (norm_quasiLog_addAt_sub_le hG p ((hl n s).norm_lt (D.norm_lt ..))
          ((hl n t).norm_lt (D.norm_lt ..)) i) using 2
      abel
  refine ⟨fun t i => Φ i t, fun t i a ha => ?_, fun s t => funext fun i => map_add (Φ i) s t,
    fun c t => funext fun i => ?_⟩
  · exact tendsto_of_norm_sub_le K (hΦ i t) fun n => hM i (ha n) (hl n t)
  · exact map_smul_of_norm_le K _ norm_ofInt_le (Φ i) (hb i).choose_spec c t

namespace IsLimit
variable {P D} {period : D.T → Fin (g + g) → P.B} (h : IsLimit P D period) {τ : ℂ_[p] ≃+* ℂ_[p]}
include h

theorem tendsto_map {B : Type} [NormedCommRing B] [NormedAlgebra K B] (φ : P.B →ₐ[K] B)
    (hφ : Continuous φ) {t : D.T} (i : Fin (g + g)) {a : ℕ → Fin g → P.B}
    (ha : ∀ n, IsLift P (a n) (D.point n t)) :
    Tendsto (fun n => p ^ n • evalAt (φ ∘ a n) (G.quasiLog i)) atTop (𝓝 (φ (period t i))) :=
  ((hφ.tendsto _).comp (h t i a ha)).congr fun n => by
    rw [Function.comp_apply, map_nsmul,
      map_evalAt φ hφ (isConvergent_quasiLog hG p i) ((ha n).norm_lt (D.norm_lt ..))]

theorem gal (hτ : Fixes K τ) {s t : D.T} (hst : ∀ n, τ ∘ D.point n s = D.point n t) :
    P.gal τ ∘ period s = period t := by
  have hr : FixesResidues K τ := ⟨hτ.1, fun x hx => by simp [hτ.2 x hx.1]⟩
  choose a ha using fun n => exists_isLift P _ (D.norm_lt n s)
  funext i
  refine tendsto_nhds_unique (h.tendsto_map hG _ (continuous_gal P hr) i ha) (h t i _ fun n j =>
    ⟨(P.gal_mem τ hr _ (ha n j).1).1, ?_⟩)
  simp [P.θ_gal τ hτ, (ha n j).2, ← hst]

theorem tendsto (hτ : FixesResidues K τ) (t : D.T) (i : Fin (g + g)) :
    Tendsto (fun n => p ^ n • evalAt (τ ∘ D.point n t) (map (algebraMap K ℂ_[p]) (G.quasiLog i)))
      atTop (𝓝 (P.θ (P.gal τ (period t i)))) := by
  let := normedAlgebra K
  change Tendsto (fun n => p ^ n • evalAt (τ ∘ D.point n t) (G.quasiLog i)) _ _
  choose a ha using fun n => exists_isLift P _ (D.norm_lt n t)
  obtain ⟨M, hM⟩ := exists_norm_evalAt_sub_le (B := ℂ_[p]) (f := G.quasiLog i) p
    (fun j => ⟨1, hG.pderiv_mem i j⟩) P.radius_mem.2
  refine tendsto_of_norm_sub_le K (h.tendsto_map hG (P.θ.comp (P.gal τ))
    ((continuous_θ P).comp (continuous_gal P hτ)) i ha) fun n => hM _ _ ?_ ?_
  · simpa only [pi_norm_lt_iff one_pos, Function.comp_apply, hτ.1] using D.norm_lt n t
  · rw [norm_sub_rev, pi_norm_le_iff_of_nonneg P.radius_mem.1.le]
    exact fun j => by simpa [(ha n j).2] using (P.gal_mem τ hτ _ (ha n j).1).2

theorem natural {φ : Fin g → MvPowerSeries (Fin g) K} (hφ : IsFormalPoint φ) {i : Fin (g + g)}
    {c : Fin (g + g) → K} (hc : IsBounded (subst φ (G.quasiLog i) - ∑ j, c j • G.quasiLog j))
    {r : ℝ} (hr : r < 1) {s t : D.T}
    (hst : ∀ n j, ‖evalAt (D.point n s) (map (algebraMap K ℂ_[p]) (φ j)) - D.point n t j‖ ≤ r) :
    period t i = ∑ j, c j • period s j := by
  choose a ha using fun t n => exists_isLift P _ (D.norm_lt n t)
  have hlt t n := (ha t n).norm_lt (D.norm_lt ..)
  have hL := isConvergent_quasiLog hG p
  obtain ⟨N, hN⟩ := hc
  obtain ⟨M, hM⟩ := exists_norm_evalAt_sub_le (B := P.B) (f := G.quasiLog i) p
    (fun j => ⟨1, hG.pderiv_mem i j⟩) (max_lt P.radius_mem.2 hr)
  have hb n : IsLift P (fun j => evalAt (a s n) (φ j)) _ := fun j =>
    (ha s n).eval (D.norm_lt ..) (hφ.integral j)
  refine tendsto_nhds_unique (tendsto_of_norm_sub_le K (h t i _ (ha t)) fun n =>
    hM _ _ (hφ.norm_lt (hlt s n)) (((hb n).sub (ha t n)).norm_le (hst n))) ?_
  refine tendsto_of_norm_sub_le K (u := fun n => ∑ j, c j • evalAt (a s n) (G.quasiLog j)) (M := N)
    ?_ fun n => ?_
  · refine (tendsto_finsetSum _ fun j _ => (h s j _ (ha s)).const_smul (c j)).congr fun n => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm ..
  · have := hN.norm_evalAt_le (hlt s n)
    rw [evalAt_sub (hφ.isConvergent (hL i)) (.sum _ fun j => (hL j).smul _) (hlt s n),
      hφ.eval (hL i) (hlt s n), evalAt_sum _ (fun j => (hL j).smul _) (hlt s n)] at this
    simpa only [evalAt_smul] using this

end IsLimit

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
