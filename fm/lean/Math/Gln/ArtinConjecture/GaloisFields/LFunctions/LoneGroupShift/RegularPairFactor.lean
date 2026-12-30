import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ContourContinuity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneResidue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

structure Ctx (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₁ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    {n r : ℕ} (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) : Prop where
  api : MeanValueSeriesProperties.MeanValueBasicProperties
  ax : W.Ax c
  sm : Sm W c i
  pfB : ∃ K, ∀ α, Shift W i α → ∀ ξ, OnC W c i M ξ → ∀ ξ₁, OnC W c i M ξ₁ → ‖pfG W α ξ ξ₁‖ ≤ K
  srcB : ∃ K, ∀ α, Shift W i α → ∀ ξ, OnC W c i M ξ → ‖src W a₀ α ξ‖ ≤ K
  regB : ∃ K, ∀ (α : ℂ) ξ, |α.re| ≤ 1 → Bdd W c i ξ →
    (∀ ξ₁, Bdd W c i ξ₁ → ‖regularPairFactor W (W.T i ^ e₁) α ξ ξ₁‖ ≤ K) ∧ ‖srcReg W (W.T i ^ e₁) a₀ α ξ‖ ≤ K
  wtB : ∃ K, ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ K / rho W ξ.1
  a0B : ∃ K, 0 ≤ K ∧ ∀ p, ‖a₀ p‖ ≤ K * (nm p : ℝ) ^ (-c.ϑ / 2)
  fin : ∃ F : Finset B.P, ∀ p ∉ F, a₀ p = 0 ∧ (∀ k, med k p = 0) ∧ ∀ k, lg k p = 0
  admissibleKindsFinite : {κ : Kind B | IsAdmissibleKind W c i M κ}.Finite
  T1 : 0 < W.T i

variable {m r n : ℕ}

abbrev Pt' (d : Dg m r n) : Type := (d.s → ℝ) × (Fin m → ℝ)

def av (W : TowerWithFamilies B) (i : W.Fam) (d : Dg m r n) (l : Fin r) (w : ℂ) (θ : d.s → ℝ) (a : Fin m) : ℂ :=
  match (d.flip l).g a with
  | none => 0
  | some j => if h : j ∈ d.s then ((4 * W.ι i : ℝ) : ℂ) + θ ⟨j, h⟩ * I else w

def U (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Set ℂ := {w | -(2 * c.y) < w.re ∧ w.re < 8 * W.ι i}

structure Good (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (d : Dg m r n) (κ : Fin m → Kind B)
    (f : ℂ → Pt' d → ℂ) : Prop where
  meas : ∀ ρ : ℝ, -c.y ≤ ρ → ρ ≤ 4 * W.ι i → Measurable fun q : ℝ × Pt' d => f ((ρ : ℂ) + q.1 * I) q.2
  bd : ∃ C, ∀ w : ℂ, -c.y ≤ w.re → w.re ≤ 4 * W.ι i → ∀ z : Pt' d,
    (∀ a, z.2 a ∈ rng W c i (κ a)) → ‖f w z‖ ≤ C
  dif : ∀ z : Pt' d, DifferentiableOn ℂ (fun w => f w z) (U W c i)

variable {d : Dg m r n} {κ : Fin m → Kind B}

theorem Good.mul {f g : ℂ → Pt' d → ℂ} (hf : Good W c i d κ f) (hg : Good W c i d κ g) :
    Good W c i d κ fun w z => f w z * g w z := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hg.bd
  refine ⟨fun ρ h h' => (hf.meas ρ h h').mul (hg.meas ρ h h'), ⟨C * C', fun w h h' z hz => ?_⟩,
    fun z => (hf.dif z).mul (hg.dif z)⟩
  rw [norm_mul]
  exact mul_le_mul (hC w h h' z hz) (hC' w h h' z hz) (norm_nonneg _)
    (le_trans (norm_nonneg _) (hC w h h' z hz))

theorem Good.const (C : ℂ) : Good W c i d κ fun _ _ => C :=
  ⟨fun _ _ _ => measurable_const, ⟨‖C‖, fun _ _ _ _ _ => le_rfl⟩, fun _ => differentiableOn_const _⟩

theorem Good.prod {J : Type} (s : Finset J) {f : J → ℂ → Pt' d → ℂ}
    (h : ∀ j ∈ s, Good W c i d κ (f j)) : Good W c i d κ fun w z => ∏ j ∈ s, f j w z := by
  induction s using Finset.induction with
  | empty => simpa using Good.const 1
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable {e₁ : ℝ} {M : Set B.Form} {a₀ : B.P → ℂ} {med : Fin n → B.P → ℂ} {lg : Fin r → B.P → ℂ}
variable (X : Ctx W c i e₁ M a₀ med lg) (l : Fin r)

theorem continuous_shiftParameter (a : Fin m) (ρ : ℝ) :
    Continuous fun q : ℝ × Pt' d => av W i d l ((ρ : ℂ) + q.1 * I) q.2.1 a := by
  unfold av
  rcases (d.flip l).g a with _ | j
  · exact continuous_const
  · by_cases h : j ∈ d.s <;> simp only [h, dite_true, dite_false] <;> fun_prop

theorem differentiable_av (θ : d.s → ℝ) (a : Fin m) : Differentiable ℂ fun w => av W i d l w θ a := by
  unfold av
  rcases (d.flip l).g a with _ | j
  · exact differentiable_const _
  · by_cases h : j ∈ d.s <;> simp only [h, dite_true, dite_false] <;> fun_prop

theorem re_av_cases (w : ℂ) (θ : d.s → ℝ) (a : Fin m) :
    (av W i d l w θ a).re = 0 ∨ (av W i d l w θ a).re = 4 * W.ι i ∨ (av W i d l w θ a).re = w.re := by
  unfold av
  rcases (d.flip l).g a with _ | j
  · exact Or.inl Complex.zero_re
  · by_cases h : j ∈ d.s <;> simp [h]

theorem av_eq_zero_or_on_fixed_line (a : Fin m) (hv : d.Valid) (ha : a ∉ d.comp (d.cL l)) (w : ℂ) (θ : d.s → ℝ) :
    (d.g a = none ∧ av W i d l w θ a = 0) ∨
    ∃ j, d.g a = some j ∧ ∃ x : ℝ, av W i d l w θ a = ((4 * W.ι i : ℝ) : ℂ) + x * I ∧
      ∀ w', av W i d l w' θ a = av W i d l w θ a := by
  simp only [av, Dg.flip, ha, if_false]
  rcases hg : d.g a with _ | j
  · simp
  · right
    refine ⟨j, rfl, θ ⟨j, hv.1 a j hg⟩, ?_⟩
    simp [hv.1 a j hg]

def gam (W : TowerWithFamilies B) (i : W.Fam) (d : Dg m r n) (l : Fin r) (w : ℂ) (θ : d.s → ℝ) (a b : Fin m) : ℂ :=
  if (d.flip l).g a = (d.flip l).g b then 0 else av W i d l w θ a + av W i d l w θ b

theorem gam_cont (a b : Fin m) (ρ : ℝ) :
    Continuous fun q : ℝ × Pt' d => gam W i d l ((ρ : ℂ) + q.1 * I) q.2.1 a b := by
  by_cases h : (d.flip l).g a = (d.flip l).g b <;> simp only [gam, h, if_true, if_false]
  · exact continuous_const
  · exact (continuous_shiftParameter l a ρ).add (continuous_shiftParameter l b ρ)

theorem gam_diff (θ : d.s → ℝ) (a b : Fin m) : Differentiable ℂ fun w => gam W i d l w θ a b := by
  by_cases h : (d.flip l).g a = (d.flip l).g b <;> simp only [gam, h, if_true, if_false]
  · exact differentiable_const _
  · exact (differentiable_av l θ a).add (differentiable_av l θ b)

include X in
theorem gam_re {w : ℂ} (hw : -c.y ≤ w.re) (hw' : w.re ≤ 4 * W.ι i) (θ : d.s → ℝ) (a b : Fin m) :
    |(gam W i d l w θ a b).re| ≤ 1 ∧ |(av W i d l w θ a).re| ≤ 1 := by
  have := X.sm.ιy; have := X.sm.ι0; have := th_le c
  have hy : c.y = c.ϑ / 20 := rfl
  have hb : ∀ x, |(av W i d l w θ x).re| ≤ 1 / 2 := fun x => by
    rcases re_av_cases l w θ x with h | h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  refine ⟨?_, (hb a).trans (by norm_num)⟩
  unfold gam
  split_ifs
  · simp
  · rw [Complex.add_re]
    exact (abs_add_le _ _).trans (by linarith [hb a, hb b])

theorem edge_comp {a b : Fin m} (h : (a, b) ∈ d.Edges₂) (hne : a ≠ b) (x : Fin m) :
    a ∈ d.comp x ↔ b ∈ d.comp x := by
  have hadj : (SimpleGraph.fromRel fun x y => (x, y) ∈ d.Edges₂).Adj a b := ⟨hne, Or.inl h⟩
  exact ⟨fun ha => ha.trans hadj.reachable, fun hb => hb.trans hadj.reachable.symm⟩

theorem gam_edge (hv : d.Valid) {a b : Fin m} (h : (a, b) ∈ d.Edges₂) (hne : a ≠ b) (w : ℂ)
    (θ : d.s → ℝ) : gam W i d l w θ a b = gam W i d l 0 θ a b ∧
      (gam W i d l 0 θ a b = 0 ∨ (gam W i d l 0 θ a b).re = 4 * W.ι i ∨
        (gam W i d l 0 θ a b).re = 8 * W.ι i) := by
  by_cases he : (d.flip l).g a = (d.flip l).g b
  · simp [gam, he]
  · simp only [gam, he, if_false]
    by_cases ha : a ∈ d.comp (d.cL l)
    · exact absurd (by simp [Dg.flip, ha, (edge_comp h hne _).1 ha]) he
    have hb : b ∉ d.comp (d.cL l) := fun hb => ha ((edge_comp h hne _).2 hb)
    simp only [Dg.flip, ha, hb, if_false] at he
    rcases av_eq_zero_or_on_fixed_line (W := W) (i := i) l a hv ha 0 θ with ⟨g1, e1⟩ | ⟨j, g1, x, e1, c1⟩ <;>
      rcases av_eq_zero_or_on_fixed_line (W := W) (i := i) l b hv hb 0 θ with ⟨g2, e2⟩ | ⟨j', g2, x', e2, c2⟩
    · exact absurd (g1.trans g2.symm) he
    · have e1' : av W i d l w θ a = 0 := by
        simp [av, Dg.flip, ha, g1]
      rw [e1', e1, c2 w, e2]
      exact ⟨rfl, Or.inr (Or.inl (by simp))⟩
    · have e2' : av W i d l w θ b = 0 := by
        simp [av, Dg.flip, hb, g2]
      rw [e2', e2, c1 w, e1]
      exact ⟨rfl, Or.inr (Or.inl (by simp))⟩
    · rw [c1 w, c2 w, e1, e2]
      exact ⟨rfl, Or.inr (Or.inr (by simp; ring))⟩

def xv (W : TowerWithFamilies B) (i : W.Fam) (M : Set B.Form) (κ : Fin m → Kind B) (z : Pt' d) (a : Fin m) : KindPoint B :=
  pt W i M (κ a) (z.2 a)

variable (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))

include hκ in
theorem onC (z : Pt' d) (hz : ∀ a, z.2 a ∈ rng W c i (κ a)) (a : Fin m) :
    OnC W c i M (xv W i M κ z a) := ⟨hκ a, z.2 a, hz a, rfl⟩

include X hκ in
theorem good_generalPairFactor (hv : d.Valid) {a b : Fin m} (h : (a, b) ∈ d.Edges₂) (hne : a ≠ b) :
    Good W c i d κ fun w z => pfG W (gam W i d l w z.1 a b) (xv W i M κ z a) (xv W i M κ z b) := by
  have heq := fun w θ => gam_edge (W := W) (i := i) l hv h hne w θ
  have := X.sm.ι0
  simp only [fun w (z : Pt' d) => (heq w z.1).1]
  obtain ⟨K, hK⟩ := X.pfB
  refine ⟨fun ρ _ _ => ?_, ⟨K, fun w _ _ z hz => ?_⟩, fun z => differentiableOn_const _⟩
  · have hc : Continuous fun q : ℝ × Pt' d => gam W i d l 0 q.2.1 a b := by
      have h0 := (gam_cont (W := W) (i := i) (d := d) l a b 0).comp
        (continuous_const.prodMk continuous_snd : Continuous fun q : ℝ × Pt' d => ((0 : ℝ), q.2))
      simpa [Function.comp_def] using h0
    refine measurable_generalPairFactor X.ax X.sm (hκ a) (hκ b) hc (by fun_prop) (by fun_prop) fun q => ?_
    rcases (heq 0 q.2.1).2 with e | e | e <;> rw [e] <;> simp <;> linarith
  · refine hK _ ?_ _ (onC hκ z hz a) _ (onC hκ z hz b)
    rcases (heq w z.1).2 with e | e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; constructor <;> linarith)
    · exact Or.inr (by rw [e]; constructor <;> linarith)

include X in
theorem continuous_hv_chG_xv (a : Fin m) (p : B.P) :
    (Continuous fun q : ℝ × Pt' d => hv W (kindPointMembers (xv W i M κ q.2 a)) p) ∧
    (Continuous fun q : ℝ × Pt' d => hv W (hmL (xv W i M κ q.2 a)) p) ∧
    Continuous fun q : ℝ × Pt' d => chG W (xv W i M κ q.2 a) p :=
  continuous_members_half_pointDatum X.ax M (κ a) (t := fun q : ℝ × Pt' d => q.2.2 a) (by fun_prop) p

include X in
theorem mono' : MeanValueSeriesProperties.Mono := X.api.1

include X hκ in
theorem good_regularPairFactor (a b : Fin m) :
    Good W c i d κ fun w z =>
      regularPairFactor W (W.T i ^ e₁) (gam W i d l w z.1 a b) (xv W i M κ z a) (xv W i M κ z b) := by
  have hY : 0 < W.T i ^ e₁ := Real.rpow_pos_of_pos X.T1 _
  obtain ⟨K, hK⟩ := X.regB
  refine ⟨fun ρ _ _ => Continuous.measurable ?_, ⟨K, fun w h h' z hz => ?_⟩,
    fun z => Differentiable.differentiableOn ?_⟩
  · have ca := continuous_hv_chG_xv (κ := κ) (d := d) X a
    have cb := continuous_hv_chG_xv (κ := κ) (d := d) X b
    have cg := gam_cont (W := W) (i := i) (d := d) l a b ρ
    have cut := fun {f : ℝ × Pt' d → B.P → ℂ} (hf : ∀ p, Continuous fun q => f q p) =>
      continuous_cutExp (mono' X) X.ax.pl _ hY hf
    have s1 := fun p => cont_sh X.ax.pl (fun p => (ca p).1) cg p
    have s2 := fun p => cont_sh X.ax.pl (fun p => (ca p).2.1) cg p
    simp only [regularPairFactor, numReg, denReg]
    exact (((cut fun p => (s2 p).mul (cb (bar p)).2.1).mul (cut fun p => (s1 p).mul (cb (bar p)).1)).mul
      ((cut fun p => ((s1 p).mul (cb (bar p)).2.1).neg).mul (continuous_const.sub
        ((cut fun p => ((s1 p).mul (cb (bar p)).2.1).neg).mul (cut fun p => (s1 p).mul (cb (bar p)).2.1))))).mul
      ((cut fun p => ((s2 p).mul (cb (bar p)).1).neg).mul (continuous_const.sub
        ((cut fun p => ((s2 p).mul (cb (bar p)).1).neg).mul (cut fun p => (s2 p).mul (cb (bar p)).1))))
  · exact (hK _ _ (gam_re X l h h' z.1 a b).1 (bdd_pt X.ax X.sm (hκ a) _)).1 _
      (bdd_pt X.ax X.sm (hκ b) _)
  · have cut := fun {f : ℂ → B.P → ℂ} (hf : ∀ p, Differentiable ℂ fun q => f q p) =>
      differentiable_cutExp (mono' X) X.ax.pl _ hY hf
    have sd := fun (v : B.P → ℂ) (p : B.P) (x : ℂ) =>
      (diff_sh X.ax.pl v (gam_diff (W := W) (i := i) (d := d) l z.1 a b) p).mul_const x
    simp only [regularPairFactor, numReg, denReg]
    exact (((cut fun p => sd _ p _).mul (cut fun p => sd _ p _)).mul
      ((cut fun p => (sd _ p _).neg).mul ((differentiable_const _).sub
        ((cut fun p => (sd _ p _).neg).mul (cut fun p => sd _ p _))))).mul
      ((cut fun p => (sd _ p _).neg).mul ((differentiable_const _).sub
        ((cut fun p => (sd _ p _).neg).mul (cut fun p => sd _ p _))))

end ArtinGaloisProofs.LoneResidue
