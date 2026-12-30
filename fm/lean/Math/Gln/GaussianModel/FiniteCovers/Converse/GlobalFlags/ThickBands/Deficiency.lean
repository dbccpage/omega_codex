import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.PolynomialFlag
import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Rescaling

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Scene L Z) {w : ℕ} {φ ψ : Z → ℝ} {θ θ' H H' ρ h a b c : ℝ}
  {X Y N : L.Sub Unit} {U : Set Z}

abbrev bar (Z : Flow) (h a b : ℝ) : Z → ℝ := constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)

theorem isOpenProfile_slab₂ (p : 0 ≤ h) (o : IsOpen U) (l : U ⊆ Z.pos ⁻¹' Ioo a b) : IsOpenProfile (constIndicatorProfile h U) :=
  Motives.Local.isOpenProfile_constIndicatorProfile_Icc p o (l.trans (preimage_mono Ioo_subset_Icc_self))

theorem isOpen_bar (p : 0 ≤ h) (a b) : IsOpenProfile (bar Z h a b) := isOpenProfile_slab₂ p (isOpen_Ioo.preimage Z.continuous_pos) le_rfl

theorem mass_slab_eq_mul_volume (m : MeasurableSet U) : mass (constIndicatorProfile h U) = h * volume.real U := by
  rw [mass, constIndicatorProfile, integral_indicator_const _ m, smul_eq_mul, mul_comm]

theorem mass_bar (l : a ≤ b) : mass (bar Z h a b) = h * (b - a) := by simp [Values.mass_constIndicatorProfile_preimage, l, mul_comm]

theorem indicator_bar (l : U ⊆ Z.pos ⁻¹' Ioo a b) : U.indicator (bar Z h a b) = constIndicatorProfile h U := by
  rw [bar, constIndicatorProfile, indicator_indicator, inter_eq_left.2 l, constIndicatorProfile]

theorem rk_kernel (n : 0 < w) (p : IsProfile φ) : w * rk (S.c.kernel w φ) = max (w - mass φ) 0 := by
  simpa only [S.c.width_factor n] using (S.c.factor w).rk_K p

theorem mul_corank_kernel_eq_mass (n : 0 < w) (p : IsProfile φ) (m : mass φ ≤ w) : w * cork (S.c.kernel w φ) = mass φ := by
  simp [cork, mul_sub, rk_kernel S n p, m]

theorem kernel_eq_bot (n : 0 < w) (p : IsProfile φ) (m : w ≤ mass φ) : S.c.kernel w φ = ⊥ := by simpa [m, n.ne'] using rk_kernel S n p

theorem on_kernel (w φ) : On (⋃ w, (S.c.factor w).sites) (S.c.kernel w φ) := (S.c.factor w).on_K' (subset_iUnion (fun w => (S.c.factor w).sites) w)

theorem indep_kernel (o : S.InGaussianSubspaces N) (w φ) : Indep N (S.c.kernel w φ) := On.indep o (on_kernel S w φ) S.off

theorem isLat_inW : IsLat S.InGaussianSubspaces := isLat_class _

theorem isLat_constW : IsLat S.ConstW := (isLat_class S.c.C.toClass).and (isLat_inW S)

theorem fibred (o : IsOpenProfile ψ) (m : mass ψ < w) : Fibred (S.c.kernel w) ψ w S.InGaussianSubspaces := by
  have p : (0 : ℝ) < w := (Rules.mass_nonneg o.profile).trans_lt m
  have n : 0 < w := by exact_mod_cast p
  have le {φ} (l : φ ≤ ψ) (z : 0 ≤ φ) : mass φ ≤ w := (integral_mono_of_nonneg (.of_forall z) o.profile.integrable (.of_forall l)).trans m.le
  have l (U : Set Z) : U.indicator ψ ≤ ψ := indicator_le_self' fun z _ => o.nonneg z
  refine ⟨o, p, by simp, fun u => ?_,
    fun u v s => (S.c.factor w).K_anti (o.onOpen u).profile (o.onOpen v).profile (indicator_le_indicator_of_subset s o.nonneg), fun {U V} u v d => ?_,
    isLat_inW S, fun φ x => (indep_kernel S x w φ).rk_inf⟩
  · rw [← mul_corank_kernel_eq_mass S n (o.onOpen u).profile (le (l _) (o.onOpen u).nonneg), mul_div_cancel_left₀ _ p.ne']; simp [cork]
  · unfold GaussianFoundations.Curve.kernel
    rw [← (S.c.factor w).K_inf (o.onOpen u).profile (o.onOpen v).profile
      (by rw [S.c.width_factor n]; exact le (sup_le (l _) (l _)) (le_sup_of_le_left (o.onOpen u).nonneg)), ← (S.c.factor w).K_zero]
    congr 1; ext z
    have : 0 ≤ ψ z := o.nonneg z
    by_cases a : z ∈ U
    · simp [a, d.notMem_of_mem_left a, this]
    · by_cases b : z ∈ V <;> simp [a, b, this]

def lack (w : ℕ) (ρ : ℝ) (X : L.Sub Unit) (φ : Z → ℝ) : ℝ := ρ * mass φ - w * exc X (S.c.kernel w φ)

theorem lack_split (p : IsProfile ψ) (m : MeasurableSet U) : lack S w ρ X (U.indicator ψ) + lack S w ρ X (Uᶜ.indicator ψ) ≤ lack S w ρ X ψ := by
  have a := Rules.mass_add (p.indicator m) (p.indicator m.compl)
  have b := (S.c.factor w).K_sup (p.indicator m) (p.indicator m.compl)
  rw [indicator_self_add_compl] at a
  rw [show U.indicator ψ ⊔ Uᶜ.indicator ψ = ψ by ext z; by_cases c : z ∈ U <;> simp [c, p.nonneg z]] at b
  unfold lack GaussianFoundations.Curve.kernel; rw [a, b]; grw [excess_inf_le₂]; linarith

variable {S}

theorem sum_lack_le {I : Type*} {s : Finset I} {U : I → Set Z} (t : ∀ φ, IsProfile φ → 0 ≤ lack S w ρ X φ) (p : IsProfile ψ)
    (m : ∀ i ∈ s, MeasurableSet (U i)) (d : (s : Set I).PairwiseDisjoint U) : ∑ i ∈ s, lack S w ρ X ((U i).indicator ψ) ≤ lack S w ρ X ψ := by
  induction s using Finset.cons_induction generalizing ψ with
  | empty => exact t ψ p
  | cons i s n ih =>
    have u := m i (by simp)
    grw [Finset.sum_cons, ← lack_split S p u, ← ih (p.indicator u.compl) (fun k l => m k (by simp [l])) (d.subset (by simp))]
    refine add_le_add le_rfl (Finset.sum_congr rfl fun k l => ?_).le
    rw [indicator_indicator, inter_eq_left.2]
    exact (d (by simp [l]) (by simp) (ne_of_mem_of_not_mem l n)).subset_compl_right

theorem lack_anti (l : Y ≤ X) : lack S w ρ X φ ≤ lack S w ρ Y φ := by unfold lack; gcongr

theorem _root_.FiniteCoverTheory.Converse.Scene.IsThinBoundedSubbundle.mono (s : S.IsThinBoundedSubbundle w θ H X) (l : θ ≤ θ') (k : H ≤ H') : S.IsThinBoundedSubbundle w θ' H' X :=
  ⟨s.isBundle₂, s.ht_le.trans k, fun _ o m => (s.thin o m).trans (mul_le_mul_of_nonneg_right (by linarith) (Rules.mass_nonneg o.profile))⟩

theorem slim_zero_of_const (c : S.ConstW N) (w) : S.IsThinBoundedSubbundle w 0 0 N := by
  refine ⟨(S.c.C.neutral c.1).1, (S.c.C.neutral c.1).2.le, fun φ o m => ?_⟩
  have f := fibred S o m
  have e := f.hasShare c.2 isOpen_univ
  rw [indicator_univ] at e
  rw [e, f.jetCorank_eq_mass_div₂]; have := f.pos; apply le_of_eq; field_simp; ring

variable (n : 0 < w) (p : 0 ≤ θ) (s : S.IsThinBoundedSubbundle w θ H X)
include n p s

theorem lack_nonneg (φ) (q : IsProfile φ) : 0 ≤ lack S w (rk X + θ) X φ := by
  have r := rk_nonneg X
  have k {φ} (o : IsOpenProfile φ) : w * exc X (S.c.kernel w φ) ≤ (rk X + θ) * mass φ := by
    obtain m | m := lt_or_ge (mass φ) w
    · exact s.thin o m
    · grw [excess_le_rk₂, ← m, ← p]; linarith
  rw [lack, sub_nonneg]
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨g, a, b, -, d⟩ := q.exists_continuous isOpen_univ (subset_univ _) (ε := ε / (rk X + θ + 1)) (by positivity)
  have x := (S.c.factor w).dist_K_le a q
  rw [S.c.width_factor n, Flow.dist₁_comm] at x
  have y : mass g ≤ mass φ + Z.dist₁ φ g := by linarith! [(abs_le.1 (Flow.abs_integral_sub_le q.integrable a.integrable)).1]
  rw [lt_div_iff₀ (by positivity)] at d
  grw [excess_triangle₄ X (S.c.kernel w g), mul_add, k (.of_continuous a b), excess_le_dist₂, y]; linarith

theorem lack_le_of_mass (q : IsProfile φ) (m : mass φ ≤ w) (z : ∀ z, 1 < Z.pos z → φ z = 0) : lack S w (rk X + θ) X φ ≤ θ * w := by
  have o := (isOpen_bar (Z := Z) (sub_nonneg.2 m) 1 2).profile
  have e : mass (φ + bar Z (w - mass φ) 1 2) = w := by rw [Rules.mass_add q o, mass_bar one_le_two]; ring
  have u : MeasurableSet (Z.pos ⁻¹' Iic 1) := Z.measurable_pos measurableSet_Iic
  have a := lack_split S (w := w) (ρ := rk X + θ) (X := X) (q.add o) u
  grw [← lack_nonneg n p s _ ((q.add o).indicator u.compl), add_zero] at a
  convert a using 1
  · congr 1; ext x
    by_cases c : Z.pos x ≤ 1
    · simp [c, constIndicatorProfile, c.not_gt]
    · simp [c, z x (not_le.1 c)]
  · rw [lack, kernel_eq_bot S n (q.add o) e.ge, e, excess_bot₂]; ring

end FiniteCoverTheory.Converse.Thick
