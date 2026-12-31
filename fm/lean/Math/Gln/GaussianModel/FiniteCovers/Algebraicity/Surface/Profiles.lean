import Gln.GaussianModel.Foundations.Motives.Crossings.Strips
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Jets
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Rules MeasureTheory Set Filter Topology

variable {Z : Flow} {h h' a b a' b' m : ℝ} {U V : Set Z.ker} {z : Z}

def colour : Z →* Z.ker := Z.phase.codRestrict _ fun z => Z.mem_ker.2 (Z.pos_phase z)

@[simp] theorem colour_real (t) : colour (Z.real t) = 1 := Subtype.ext (by simp [colour, Flow.phase_apply, ← Z.real_add])
@[simp] theorem colour_coe (σ : Z.ker) : colour σ.1 = σ := Subtype.ext (by simp [colour, Flow.phase_apply, Z.mem_ker.1 σ.2])

def bar (h a b : ℝ) (U : Set Z.ker) : Z → ℝ := constIndicatorProfile h (Z.pos ⁻¹' Ioo a b ∩ colour ⁻¹' U)

open Classical in
theorem bar_apply : bar h a b U z = if (a < Z.pos z ∧ Z.pos z < b) ∧ colour z ∈ U then h else 0 := by simp [bar, constIndicatorProfile, indicator]

theorem mem_bar (p : bar h a b U z ≠ 0) : (a < Z.pos z ∧ Z.pos z < b) ∧ colour z ∈ U := by
  by_contra n; exact p (by rw [bar_apply]; simp only [n, ite_false])

theorem stripOf_eq (σ : Z.ker) : stripOf h a b σ = bar h a (a + b) {σ} := by
  unfold stripOf bar; congr 1; ext z; exact and_congr_right' (Subtype.ext_iff (a1 := colour z)).symm

@[simp] theorem bar_zero : bar 0 a b U = 0 := by ext; simp [bar_apply]
theorem bar_add : bar h a b U + bar h' a b U = bar (h + h') a b U := by ext; simp only [Pi.add_apply, bar_apply]; split <;> simp
theorem smul_bar (t : ℝ) : t • bar h a b U = bar (t * h) a b U := by ext; simp [bar_apply]
theorem bar_compl : bar h a b Uᶜ + bar h a b U = bar h a b univ := by ext z; by_cases colour z ∈ U <;> simp [bar_apply, *]

theorem bar_mono (p : 0 ≤ h') (l : h ≤ h') (la : a' ≤ a) (lb : b ≤ b') (s : U ⊆ V) : bar h a b U ≤ bar h' a' b' V := fun z => by
  simp only [bar_apply]; split_ifs with k n <;> try linarith
  exact (n ⟨⟨la.trans_lt k.1.1, k.1.2.trans_le lb⟩, s k.2⟩).elim

theorem shift_bar (u : Z) (σ : Z.ker) : Z.shift u (bar h a b {σ}) = bar h (a + Z.pos u) (b + Z.pos u) {σ * colour u} := by
  ext; simp only [Flow.shift, bar_apply]; congr 1; simp [mul_inv_eq_iff_eq_mul]

variable [Finite Z.ker]

theorem isClopen_colour (U : Set Z.ker) : IsClopen (colour ⁻¹' U) := (isClopen_discrete U).preimage (Z.continuous_phase.subtype_mk _)

theorem isOpen_bar (p : 0 ≤ h) : IsOpenProfile (bar h a b U) :=
  Local.isOpenProfile_constIndicatorProfile_Icc p ((isOpen_Ioo.preimage Z.continuous_pos).inter (isClopen_colour U).2) fun _ m => Ioo_subset_Icc_self m.1

theorem mass_strip (p : 0 ≤ h) (l : a ≤ b) (σ : Z.ker) : mass (bar h a b {σ}) = h * (b - a) / Nat.card Z.ker := by
  have := Fintype.ofFinite Z.ker
  have e (τ : Z.ker) : mass (bar h a b {τ}) = mass (bar h a b {(1 : Z.ker)}) := by
    rw [← mass_shift (φ := bar h a b {1}) τ.1, shift_bar]; simp [Z.mem_ker.1 τ.2]
  rw [← FullCurveStrips.sum_mass (Z := Z) (ξ := a) p (sub_nonneg.2 l), eq_div_iff (Nat.cast_ne_zero.2 Nat.card_pos.ne'), e]
  simp only [stripOf_eq, add_sub_cancel, Finset.sum_congr rfl fun τ _ => e τ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card, mul_comm]

theorem mass_bar (p : 0 ≤ h) (l : a ≤ b) : mass (bar h a b U) = h * (b - a) * (U.ncard / Nat.card Z.ker) := by
  classical
  lift U to Finset Z.ker using toFinite U
  have : bar h a b (U : Set Z.ker) = fun z => ∑ σ ∈ U, bar h a b {σ} z := by ext; simp [bar_apply, ite_and]
  rw [this, mass, integral_finsetSum _ fun _ _ => (isOpen_bar p).profile.integrable]
  exact (Finset.sum_congr rfl fun σ _ => mass_strip p l σ).trans (by rw [Finset.sum_const, ncard_coe_finset, nsmul_eq_mul]; ring)

theorem mass_bar_univ (p : 0 ≤ h) (l : a ≤ b) : mass (bar h a b (univ : Set Z.ker)) = h * (b - a) := by
  rw [mass_bar p l, ncard_univ, div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne'), mul_one]

theorem mass_bar_le (p : 0 ≤ h) (l : a ≤ b) : mass (bar h a b U) ≤ h * (b - a) :=
  (mass_mono (isOpen_bar p).profile (isOpen_bar p).profile (bar_mono p le_rfl le_rfl le_rfl (subset_univ U))).trans (mass_bar_univ p l).le

theorem mass_split (p : 0 ≤ h) (l : a ≤ m) (l' : m ≤ b) : mass (bar h a m U) + mass (bar h m b U) = mass (bar h a b U) := by
  rw [mass_bar p l, mass_bar p l', mass_bar p (l.trans l')]; ring

omit [Finite Z.ker] in
theorem mass_sup_le {φ ψ : Z → ℝ} (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) : mass (φ ⊔ ψ) ≤ mass φ + mass ψ := by
  linarith [mass_sup_add_inf o.profile o'.profile, mass_nonneg (o.inf o').profile]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : FullCurve D Z)

theorem bdl_K_bar_of_mass_lt_one (p : 0 ≤ h) (l : mass (bar h a b U) < 1) : Bdl (C.K 1 (bar h a b U)) := by
  obtain rfl | q := p.eq_or_lt
  · rw [bar_zero, C.K_zero one_pos]; exact Class.top _
  · exact (C.bdl_K (isOpen_bar p) (by simpa)).2 (C.energy_clopen a b q (isClopen_colour U))

theorem K_split (p : 0 ≤ h) (l : a ≤ m) (l' : m ≤ b) (s : mass (bar h a b U) < 1) :
    C.K 1 (bar h a b U) = C.K 1 (bar h a m U) ⊓ C.K 1 (bar h m b U) := by
  have e := mass_split (U := U) p l l'
  have k := mass_nonneg (isOpen_bar (a := a) (b := m) (U := U) p).profile
  have k' := mass_nonneg (isOpen_bar (a := m) (b := b) (U := U) p).profile
  refine eq_of_le_of_rk_le (le_inf (C.K_anti (isOpen_bar p) (isOpen_bar p) (by simpa) (bar_mono p le_rfl le_rfl l' subset_rfl))
    (C.K_anti (isOpen_bar p) (isOpen_bar p) (by simpa) (bar_mono p le_rfl l le_rfl subset_rfl))) ?_
  have t := (mass_add (isOpen_bar p).profile (isOpen_bar p).profile).trans e
  rw [← (C.K_add (isOpen_bar p) (isOpen_bar p) (fun z x y => (mem_bar x.ne').1.2.not_gt (mem_bar y.ne').1.1) (by simpa [e])).1,
    C.rk_K ((isOpen_bar p).add (isOpen_bar p)) (by simpa [t]), C.rk_K (isOpen_bar p) (by simpa), t]

end FiniteCoverTheory.DivisibilityMarkings.Surf
