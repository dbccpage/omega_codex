import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ContourShift
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.IdleVariableShift
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (Ctx Sm cont_sh diff_sh sReg_cont sReg_diff continuous_cutExp differentiable_cutExp tsum_fin continuous_members_half_pointDatum bdd_pt measurable_generalPairFactor wt_meas norm_shift_pointDatum_le_rpow zre mem_re th_pos th_le)
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ}

def V (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : Set ℂ := {w | 7 / 2 * W.ι i < w.re ∧ w.re < 4 * c.y}

theorem V_open : IsOpen (V W c i) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

def al (d : Dg m r n) (z : d.s → ℂ) (a : Fin m) : ℂ :=
  match d.g a with
  | none => 0
  | some j => if h : j ∈ d.s then z ⟨j, h⟩ else 0

def ga (d : Dg m r n) (z : d.s → ℂ) (a b : Fin m) : ℂ :=
  if d.g a = d.g b then 0 else al d z a + al d z b

variable {d : Dg m r n}

theorem continuous_al {Q : Type} [TopologicalSpace Q] {z : Q → d.s → ℂ} (hz : Continuous z) (a : Fin m) :
    Continuous fun q => al d (z q) a := by
  unfold al
  rcases d.g a with _ | j
  · exact continuous_const
  · by_cases h : j ∈ d.s <;> simp only [h, dite_true, dite_false]
    · exact (continuous_apply _).comp hz
    · exact continuous_const

theorem continuous_ga₂ {Q : Type} [TopologicalSpace Q] {z : Q → d.s → ℂ} (hz : Continuous z) (a b : Fin m) :
    Continuous fun q => ga d (z q) a b := by
  unfold ga
  split_ifs
  · exact continuous_const
  · exact (continuous_al hz a).add (continuous_al hz b)

theorem differentiable_al_update (z : d.s → ℂ) (j₀ : d.s) (a : Fin m) :
    Differentiable ℂ fun w => al d (Function.update z j₀ w) a := by
  unfold al
  rcases d.g a with _ | j
  · exact differentiable_const _
  · by_cases h : j ∈ d.s <;> simp only [h, dite_true, dite_false]
    · by_cases e : (⟨j, h⟩ : d.s) = j₀
      · subst e; simp
      · simp [Function.update_of_ne e]
    · exact differentiable_const _

theorem differentiable_ga_update (z : d.s → ℂ) (j₀ : d.s) (a b : Fin m) :
    Differentiable ℂ fun w => ga d (Function.update z j₀ w) a b := by
  unfold ga
  split_ifs
  · exact differentiable_const _
  · exact (differentiable_al_update z j₀ a).add (differentiable_al_update z j₀ b)

def zl (ρ θ : d.s → ℝ) : d.s → ℂ := fun j => (ρ j : ℂ) + θ j * I

theorem continuous_zl (ρ : d.s → ℝ) : Continuous fun q : (d.s → ℝ) × (Fin m → ℝ) => zl ρ q.1 := by
  unfold zl; fun_prop

theorem zl_mem_V {ρ : d.s → ℝ} (h : ∀ j, (ρ j : ℂ) ∈ V W c i) (θ : d.s → ℝ) (j : d.s) :
    zl ρ θ j ∈ V W c i := by
  simpa [V, zl] using h j

theorem al_re_nonneg_and_le {z : d.s → ℂ} (hz : ∀ j, z j ∈ V W c i) (hs : Sm W c i) (a : Fin m) :
    0 ≤ (al d z a).re ∧ (al d z a).re ≤ 4 * c.y := by
  have := hs.ι0; have := hs.ιy
  unfold al
  rcases d.g a with _ | j
  · simp; linarith
  · by_cases h : j ∈ d.s <;> simp only [h, dite_true, dite_false]
    · exact ⟨by linarith [(hz ⟨j, h⟩).1], by linarith [(hz ⟨j, h⟩).2]⟩
    · simp; linarith

theorem ga_re_nonneg_and_abs_le_one {z : d.s → ℂ} (hz : ∀ j, z j ∈ V W c i) (hs : Sm W c i) (a b : Fin m) :
    0 ≤ (ga d z a b).re ∧ |(ga d z a b).re| ≤ 1 ∧ |(al d z a).re| ≤ 1 := by
  have h1 := al_re_nonneg_and_le hz hs a
  have h2 := al_re_nonneg_and_le hz hs b
  have := th_le c
  have hy : c.y = c.ϑ / 20 := rfl
  unfold ga
  refine ⟨?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩ <;> split_ifs
  · simp
  · rw [Complex.add_re]; linarith
  · simp
  · rw [Complex.add_re, abs_le]; constructor <;> linarith

theorem le_re_ga_of_ne {z : d.s → ℂ} (hv : d.Valid) (hz : ∀ j, z j ∈ V W c i) (hs : Sm W c i) {a b : Fin m}
    (h : d.g a ≠ d.g b) : 7 / 2 * W.ι i ≤ (ga d z a b).re := by
  have h1 := al_re_nonneg_and_le hz hs a
  have h2 := al_re_nonneg_and_le hz hs b
  have key : ∀ x l, d.g x = some l → 7 / 2 * W.ι i ≤ (al d z x).re := by
    intro x l hx
    simp only [al, hx, hv.1 x l hx, dite_true]
    exact (hz _).1.le
  rw [ga, if_neg h, Complex.add_re]
  rcases hga : d.g a with _ | l
  · rcases hgb : d.g b with _ | l'
    · exact absurd (hga.trans hgb.symm) h
    · linarith [key b l' hgb]
  · linarith [key a l hga]

theorem mem_tight (hAx : W.Ax c) (hs : Sm W c i) {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ) (t : ℝ) :
    ∀ a ∈ kindPointMembers (pt W i M κ t), W.Pool c i a.1 ∧ |a.2.re| ≤ 5 / 4 * W.ι i := by
  have h0 := hs.ι0
  have hL := hs.L2
  have small : ∀ r : ℝ, r ≤ -3 → W.𝓛 i ^ r ≤ W.ι i / 4 := by
    intro r hr
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hr).trans ?_
    rw [TowerWithFamilies.ι, show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast]
    field_simp
    nlinarith
  intro a ha
  obtain ⟨h1, h2, -⟩ := mem_re hAx hs hκ t a ha
  refine ⟨h1, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  rcases κ with π | ⟨π, π', z⟩
  · simp only [kindPointMembers, pt, List.mem_singleton] at ha
    subst ha
    have := small (-4) (by norm_num)
    by_cases hM : π ∈ M <;>
      simp only [hM, if_true, if_false, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, add_zero] <;> linarith
  · obtain ⟨⟨-, -, -, -, hlo, -⟩, -⟩ := hκ
    have := small (-5) (by norm_num)
    simp only [kindPointMembers, pt, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · simp; linarith
    · simp; linarith

structure Good (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (d : Dg m r n) (κ : Fin m → Kind B)
    (f : (d.s → ℂ) → (Fin m → ℝ) → ℂ) : Prop where
  meas : ∀ ρ : d.s → ℝ, (∀ j, (ρ j : ℂ) ∈ V W c i) →
    Measurable fun q : (d.s → ℝ) × (Fin m → ℝ) => f (zl ρ q.1) q.2
  bd : ∃ C, ∀ z, (∀ j, z j ∈ V W c i) → ∀ t : Fin m → ℝ, (∀ a, t a ∈ rng W c i (κ a)) → ‖f z t‖ ≤ C
  dif : ∀ z, (∀ j, z j ∈ V W c i) → ∀ (j₀ : d.s) (t : Fin m → ℝ),
    DifferentiableOn ℂ (fun w => f (Function.update z j₀ w) t) (V W c i)

variable {κ : Fin m → Kind B}

theorem update_mem_domain {z : d.s → ℂ} (hz : ∀ j, z j ∈ V W c i) (j₀ : d.s) {w : ℂ} (hw : w ∈ V W c i) :
    ∀ j, Function.update z j₀ w j ∈ V W c i := by
  intro j
  by_cases e : j = j₀
  · subst e; simpa using hw
  · simpa [Function.update_of_ne e] using hz j

theorem Good.mul {f g : (d.s → ℂ) → (Fin m → ℝ) → ℂ} (hf : Good W c i d κ f) (hg : Good W c i d κ g) :
    Good W c i d κ fun z t => f z t * g z t := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hg.bd
  refine ⟨fun ρ h => (hf.meas ρ h).mul (hg.meas ρ h), ⟨C * C', fun z h t ht => ?_⟩,
    fun z h j₀ t => (hf.dif z h j₀ t).mul (hg.dif z h j₀ t)⟩
  rw [norm_mul]
  exact mul_le_mul (hC z h t ht) (hC' z h t ht) (norm_nonneg _) (le_trans (norm_nonneg _) (hC z h t ht))

theorem Good.sub {f g : (d.s → ℂ) → (Fin m → ℝ) → ℂ} (hf : Good W c i d κ f) (hg : Good W c i d κ g) :
    Good W c i d κ fun z t => f z t - g z t := by
  obtain ⟨C, hC⟩ := hf.bd
  obtain ⟨C', hC'⟩ := hg.bd
  exact ⟨fun ρ h => (hf.meas ρ h).sub (hg.meas ρ h),
    ⟨C + C', fun z h t ht => (norm_sub_le _ _).trans (add_le_add (hC z h t ht) (hC' z h t ht))⟩,
    fun z h j₀ t => (hf.dif z h j₀ t).sub (hg.dif z h j₀ t)⟩

theorem Good.const (C : ℂ) : Good W c i d κ fun _ _ => C :=
  ⟨fun _ _ => measurable_const, ⟨‖C‖, fun _ _ _ _ => le_rfl⟩, fun _ _ _ _ => differentiableOn_const _⟩

theorem Good.prod {J : Type} (s : Finset J) {f : J → (d.s → ℂ) → (Fin m → ℝ) → ℂ}
    (h : ∀ j ∈ s, Good W c i d κ (f j)) : Good W c i d κ fun z t => ∏ j ∈ s, f j z t := by
  induction s using Finset.induction with
  | empty => simpa using Good.const 1
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end ArtinGaloisProofs.IdleVariableShift
