import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart02

noncomputable section
open Classical Matrix
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem lattice_neg_iff {n : ℤ} {v : V} : Lat n (-v) ↔ Lat n v := by
  have h : ∀ v : V, Lat n v → Lat n (-v) := fun v h k => by
    obtain ⟨m, e⟩ := h k
    exact ⟨-m, by simp [e]⟩
  exact ⟨fun c => by simpa using h _ c, h v⟩

theorem lattice_two_add_two_smul_iff (v : V) (t : Fin 2 → ℤ) : Lat 2 (v + (2 : ℝ) • rv t) ↔ Lat 2 v :=
  forall_congr' fun k => ⟨fun ⟨m, e⟩ => ⟨m - t k, by
    simp [rv] at e; push_cast; linarith⟩, fun ⟨m, e⟩ => ⟨m + t k, by simp [rv, e]; ring⟩⟩

theorem lattice_one_add_two_smul_iff (v : V) (t : Fin 2 → ℤ) : Lat 1 (v + (2 : ℝ) • rv t) ↔ Lat 1 v :=
  forall_congr' fun k => ⟨fun ⟨m, e⟩ => ⟨m - 2 * t k, by
    simp [rv] at e; push_cast; linarith⟩, fun ⟨m, e⟩ => ⟨m + 2 * t k, by simp [rv, e]⟩⟩

theorem lattice_sign_smul_iff {n : ℤ} (s : ℤˣ) (v : V) : Lat n (((s : ℤ) : ℝ) • v) ↔ Lat n v := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [lattice_neg_iff]

def separatedFromOthers {K : Type} (j : K) (s : ℤˣ) (A : K → V) (w : V) : Prop :=
  ¬ Lat 1 w ∧ ∀ i, ¬ Lat 2 (w + ((s : ℤ) : ℝ) • A i) ∧ (i ≠ j → ¬ Lat 2 (w - ((s : ℤ) : ℝ) • A i))

theorem isOpen_separatedFromOthers {K Z : Type} [Finite K] [TopologicalSpace Z] (j : K) (s : ℤˣ) (A : Z → K → V)
    (w : Z → V) (hA : Continuous A) (hw : Continuous w) :
    IsOpen {z | separatedFromOthers j s (A z) (w z)} := by
  have o : ∀ n (f : Z → V), Continuous f → IsOpen {z | ¬ Lat n (f z)} := fun n f hf =>
    (isClosed_setOf_lat n).isOpen_compl.preimage hf
  refine (o 1 w hw).inter ?_
  show IsOpen {z | ∀ i, _}
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => (o 2 _ (by fun_prop)).inter ?_
  show IsOpen {z | i ≠ j → _}
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => o 2 _ (by fun_prop)

theorem separatedFromOthers_signedTranslate {K : Type} (j : K) (s : ℤˣ) (t) {A : K → V} (h : IsAdmissibleTuple A) :
    separatedFromOthers j s A (((s : ℤ) : ℝ) • A j + (2 : ℝ) • rv t) := by
  refine ⟨by rw [lattice_one_add_two_smul_iff, lattice_sign_smul_iff]; exact h.1 j, fun i => ⟨?_, fun n => ?_⟩⟩
  · rw [add_right_comm, lattice_two_add_two_smul_iff, ← smul_add, lattice_sign_smul_iff]
    by_cases n : j = i
    · subst n
      refine fun c => h.1 j fun k => ?_
      obtain ⟨m, e⟩ := c k
      exact ⟨m, by simp at e; push_cast; linarith⟩
    · exact (h.2 j i n).2
  · rw [add_sub_right_comm, lattice_two_add_two_smul_iff, ← smul_sub, lattice_sign_smul_iff]
    exact (h.2 j i n.symm).1

theorem ok_iff_ok_comp_and_good_and_not_lat_two {K K' : Type} (k : K' ↪ K) (u : K) (hk : Set.range k = {u}ᶜ) (j : K') (s : ℤˣ)
    (T : K → V) : IsAdmissibleTuple T ↔ IsAdmissibleTuple (fun i => T (k i)) ∧ separatedFromOthers j s (fun i => T (k i)) (T u) ∧
      ¬ Lat 2 (T u - ((s : ℤ) : ℝ) • T (k j)) := by
  have ku : ∀ i, u ≠ k i := fun i c => (hk.subset ⟨i, rfl⟩) c.symm
  have cs : ∀ i, i = u ∨ ∃ i', k i' = i := fun i => (Classical.em _).imp id fun c => hk.superset c
  have e : ∀ a b : V, (¬ Lat 2 (a - b) ∧ ¬ Lat 2 (a + b)) ↔
      (¬ Lat 2 (a - ((s : ℤ) : ℝ) • b) ∧ ¬ Lat 2 (a + ((s : ℤ) : ℝ) • b)) := fun a b => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sub_eq_add_neg, and_comm]
  constructor
  · intro h
    have g := fun i => (e _ _).1 (h.2 u (k i) (ku i))
    exact ⟨⟨fun _ => h.1 _, fun _ _ n => h.2 _ _ (k.injective.ne n)⟩,
      ⟨h.1 u, fun i => ⟨(g i).2, fun _ => (g i).1⟩⟩, (g j).1⟩
  · rintro ⟨h1, h2, h3⟩
    have g : ∀ i, ¬ Lat 2 (T u - T (k i)) ∧ ¬ Lat 2 (T u + T (k i)) := fun i =>
      (e _ _).2 ⟨if c : i = j then c ▸ h3 else (h2.2 i).2 c, (h2.2 i).1⟩
    refine ⟨fun i => ?_, fun a b n => ?_⟩
    · rcases cs i with rfl | ⟨i, rfl⟩
      exacts [h2.1, h1.1 i]
    · rcases cs a with rfl | ⟨a, rfl⟩ <;> rcases cs b with rfl | ⟨b, rfl⟩
      · exact (n rfl).elim
      · exact g b
      · rw [← lattice_neg_iff, neg_sub, add_comm]; exact g a
      · exact h1.2 a b fun c => n (by rw [c])

theorem norm_periodCoord_rot (θ : ℝ) (v : V) : ‖zz Complex.I (rot θ v)‖ = ‖zz Complex.I v‖ := by
  have : zz Complex.I (rot θ v) = Complex.exp (θ * Complex.I) * zz Complex.I v := by
    rw [Complex.exp_mul_I]
    simp only [zz, rot, cons_val_zero, cons_val_one]
    push_cast
    linear_combination (-(Complex.sin θ * v 0)) * Complex.I_mul_I
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem norm_zz_I_smul (a : ℝ) (v : V) : ‖zz Complex.I (a • v)‖ = |a| * ‖zz Complex.I v‖ := by
  have : zz Complex.I (a • v) = a * zz Complex.I v := by simp [zz]; ring
  rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_periodCoord_eq_zero_iff {v : V} : ‖zz Complex.I v‖ = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, zz]⟩
  rw [norm_eq_zero] at h
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  simp [zz] at a b
  ext i; fin_cases i <;> simp [a, b]

theorem rot_zero_eq_self (v : V) : rot 0 v = v := by ext i; fin_cases i <;> simp [rot]
theorem rot_two_pi₂ (v : V) : rot (2 * Real.pi) v = v := by ext i; fin_cases i <;> simp [rot]
theorem exists_rot_eq_sign_smul (s : ℤˣ) : ∃ θ, ∀ v, rot θ v = ((s : ℤ) : ℝ) • v := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨0, by simp [rot_zero_eq_self]⟩
  · exact ⟨Real.pi, fun v => by ext i; fin_cases i <;> simp [rot]⟩

theorem continuous_rot₂ {Z : Type} [TopologicalSpace Z] {θ : Z → ℝ} {v : Z → V}
    (h : Continuous θ) (g : Continuous v) : Continuous fun z => rot (θ z) (v z) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [rot] <;> fun_prop

theorem exists_radius_function (W : Set (unitInterval × unitInterval × unitInterval)) (o : IsOpen W)
    (h : ∀ r a θ, r = 0 ∨ r = 1 ∨ a = 0 → (r, a, θ) ∈ W) :
    ∃ ρ : C(unitInterval, unitInterval), ρ 0 = 1 ∧ ρ 1 = 1 ∧ (∀ r, ρ r ≠ 0) ∧
      ∀ r θ, (r, ρ r, θ) ∈ W := by
  have nn : ∀ r : unitInterval, 0 ≤ (r : ℝ) * (1 - r) := fun r =>
    mul_nonneg r.2.1 (sub_nonneg.2 r.2.2)
  obtain ⟨ε, e0, he⟩ := o.isClosed_compl.isCompact.exists_forall_le'
    (f := fun z => (z.1 : ℝ) * (1 - z.1) * z.2.1) (by fun_prop) (a := 0) (fun z hz => by
      refine (mul_nonneg (nn _) z.2.1.2.1).lt_of_ne fun c => hz (h z.1 z.2.1 z.2.2 ?_)
      rcases mul_eq_zero.1 c.symm with c | c
      · rcases mul_eq_zero.1 c with c | c
        · exact .inl (Subtype.ext c)
        · exact .inr (.inl (Subtype.ext (sub_eq_zero.1 c).symm))
      · exact .inr (.inr (Subtype.ext c)))
  have p : ∀ r : unitInterval, 0 < ε + (r : ℝ) * (1 - r) := fun r => by linarith [nn r]
  refine ⟨⟨fun r => ⟨ε / (ε + r * (1 - r)), (div_pos e0 (p r)).le,
    (div_le_one (p r)).2 (by linarith [nn r])⟩, Continuous.subtype_mk
      (continuous_const.div (by fun_prop) fun r => (p r).ne') _⟩, ?_, ?_, fun r c => ?_, fun r θ => ?_⟩
  · ext; simp [e0.ne']
  · ext; simp [e0.ne']
  · exact (div_pos e0 (p r)).ne' (congrArg Subtype.val c)
  · by_contra c
    have := he _ c
    simp only [ContinuousMap.coe_mk] at this
    rw [← mul_div_assoc, le_div_iff₀ (p r)] at this
    nlinarith [mul_pos e0 e0]

theorem affine_mul_signedTranslation_eq (s s' : ℤˣ) (t t' : Fin 2 → ℤ) :
    oo s (zv t) * aff ((s' : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)
      (fun k => ((2 * ((s : ℤ) • t' + t - (s' : ℤ) • t) k : ℤ) : ProfiniteIntegerRing₂)) =
    aff ((s' : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)
      (fun k => ((2 * t' k : ℤ) : ProfiniteIntegerRing₂)) * oo s (zv t) := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one]
  simp only [oo, aff, fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, smul_comm (s : ℤ) (s' : ℤ)]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, zv, smul_eq_mul]
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring
end PadicSections.GrothendieckTeichmullerTheory.R
