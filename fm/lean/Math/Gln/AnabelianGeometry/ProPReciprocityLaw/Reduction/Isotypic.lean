import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Fock
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Flat

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction.Fock
open Matrix Family Rosati
open Forms.Siegel (e e_add e_zero)
open Forms.Siegel.Theta (e_ne_zero e_eq_one_iff)

variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {d g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem apply_cast_add {X : Type} {N : ℕ} (F : (Fin d → ℤ) → X) (h : ∀ n m, F (n + N • m) = F n)
    (m : Fin d → ℤ) (r : Fin d → ZMod N) : F (m + ZMod.cast ∘ r) = F (ZMod.cast ∘ (Int.cast ∘ m + r)) := by
  choose k hk using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (m i + r i : ZMod N).cast (m i + (r i).cast) N).1
    (by simp)
  exact .trans (congrArg F (funext fun i => by simp [← hk])) (h _ k)

theorem exists_norm_coeff_le {κ : Type} {ψ : κ → AddChar (Fin d → ℤ) ℂ} (hψ : ψ.Injective) {s : Finset κ}
    (u : κ → ℂ) {N : ℕ} [NeZero N] (hN : ‖(N : ℂ_[p])‖ = 1)
    (h : ∀ n m, ∑ j ∈ s, u j * ψ j (N • m) * ψ j n = ∑ j ∈ s, u j * ψ j n) {k : κ} (hk : k ∈ s) (hu : u k ≠ 0) :
    (∀ m, ψ k (N • m) = 1) ∧ ∃ n, ‖ι (u k)‖ ≤ ‖ι (∑ j ∈ s, u j * ψ j n)‖ := by
  have order (j) (hj : j ∈ s) (hu : u j ≠ 0) (m) : ψ j (N • m) = 1 :=
    (mul_eq_left₀ hu).1 <| linearIndependent_iff'ₛ.1 ((linearIndependent_monoidHom _ ℂ).comp _
      (AddChar.toMonoidHomEquiv.injective.comp hψ)) s (fun j => u j * ψ j (N • m)) u
      (funext fun n => by rw [Finset.sum_apply, Finset.sum_apply]; exact h n.toAdd m) j hj
  have unit (n) : ‖ι (ψ k n)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N), ← norm_pow, ← map_pow,
      ← AddChar.map_nsmul_eq_pow, order k hk hu, map_one, norm_one]
  have mean : ∑ r : Fin d → ZMod N, (∑ j ∈ s, u j * ψ j (ZMod.cast ∘ r)) / ψ k (ZMod.cast ∘ r) = N ^ d * u k := by
    simp only [Finset.sum_div, mul_div_assoc, ← AddChar.div_apply']
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k hk fun j hj hjk => ?_]
    · simp
    obtain h₀ | h₀ := eq_or_ne (u j) 0
    · simp [h₀]
    obtain ⟨m, hm⟩ := AddChar.ne_one_iff.1 (div_ne_one.2 (hψ.ne hjk))
    rw [← Finset.mul_sum]
    refine mul_eq_zero_of_right _ (eq_zero_of_mul_eq_self_left hm ?_)
    simp only [Finset.mul_sum, ← AddChar.map_add_eq_mul]
    refine Fintype.sum_equiv (.addLeft (Int.cast ∘ m)) _ _ (apply_cast_add _ (fun n m => ?_) m)
    simp only [AddChar.map_add_eq_mul, AddChar.div_apply', order j hj h₀, order k hk hu, div_one, mul_one]
  obtain ⟨r, -, hr⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    fun r : Fin d → ZMod N => ι ((∑ j ∈ s, u j * ψ j (ZMod.cast ∘ r)) / ψ k (ZMod.cast ∘ r))
  rw [← map_sum, mean] at hr
  exact ⟨order k hk hu, ZMod.cast ∘ r, by simpa [hN, unit] using hr⟩

def character (a : Fin d → ℚ) : AddChar (Fin d → ℤ) ℂ where
  toFun n := e (a ⬝ᵥ Int.cast ∘ n : ℚ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' m n := by simp [dotProduct, mul_add, Finset.sum_add_distrib, e_add]

theorem character_single (a : Fin d → ℚ) (i : Fin d) (k : ℤ) : character a (Pi.single i k) = e (a i * k) := by
  simp [character, dotProduct, Pi.single_apply]

theorem injOn_character : Set.InjOn character {a : Fin d → ℚ | ∀ i, Int.fract (a i) = a i} := by
  refine fun a ha b hb h => funext fun i => ?_
  have : e (a i) = e (b i) := by simpa [character_single] using DFunLike.congr_fun h (Pi.single i 1)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (a i - b i : ℂ) = k := by
    rw [← e_eq_one_iff, sub_eq_add_neg, e_add, this, ← e_add, add_neg_cancel, e_zero]
  rw [← ha i, ← hb i]
  exact Int.fract_eq_fract.2 ⟨k, mod_cast hk⟩

theorem norm_map_e (q : ℚ) : ‖ι (e q)‖ = 1 := by
  rw [← norm_map_exp_ratCast ι (2 * q), e]
  push_cast
  ring_nf

theorem norm_map_weyl (B : Matrix (Fin d) (Fin d) ℚ) (a x : Fin d → ℚ) (f : (Fin d → ℝ) → ℂ) :
    ‖ι (weyl B (toReal a) f (toReal x))‖ = ‖ι (f (toReal (x + a)))‖ := by
  rw [weyl_apply, phase_toReal, map_mul, norm_mul, norm_map_e, one_mul, map_add]

theorem riemannForm_swap {R : Type} [CommRing R] (x y : Fin (g + g) → R) :
    y ⬝ᵥ riemannForm R g *ᵥ x = -(x ⬝ᵥ riemannForm R g *ᵥ y) := by
  simp [dotProduct_riemannForm_mulVec, mul_comm]

theorem riemannForm_intCast (m n : Fin (g + g) → ℤ) :
    (Int.cast ∘ m) ⬝ᵥ riemannForm ℚ g *ᵥ (Int.cast ∘ n) = (m ⬝ᵥ riemannForm ℤ g *ᵥ n : ℤ) := by
  simp [dotProduct_riemannForm_mulVec]

def semicharacter (n : Fin (g + g) → ℤ) : ℂ :=
  e (-(∑ i, n (Fin.castAdd g i) * n (Fin.natAdd g i) : ℤ) / 2 : ℚ)

theorem semicharacter_two_nsmul (n : Fin (g + g) → ℤ) : semicharacter (2 • n) = 1 := by
  refine e_eq_one_iff.2 ⟨-2 * ∑ i, n (Fin.castAdd g i) * n (Fin.natAdd g i), ?_⟩
  simp only [Pi.smul_apply, smul_mul_smul_comm, ← Finset.smul_sum]
  simp
  ring

theorem intCast_comp_nsmul (N : ℕ) (n : Fin d → ℤ) : (Int.cast ∘ (N • n) : _ → ℚ) = N • Int.cast ∘ n := by
  ext; simp

theorem weyl_intCast_theta (n : Fin (g + g) → ℤ) :
    weyl (riemannForm ℚ g) (toReal (Int.cast ∘ n)) (theta Ω) = semicharacter n • theta Ω := by
  ext x
  rw [show toReal (Int.cast ∘ n) = Int.cast ∘ n from funext fun _ => Rat.cast_intCast _, weyl_apply,
    theta_add_intCast, phase, map_riemannForm, riemannForm_swap x, ← mul_assoc, e, ← Complex.exp_add]
  refine congrArg (Complex.exp · * _) ?_
  push_cast
  ring

theorem weyl_intCast_weyl_theta (n : Fin (g + g) → ℤ) (a : Fin (g + g) → ℚ) :
    weyl (riemannForm ℚ g) (toReal (Int.cast ∘ n)) (weyl (riemannForm ℚ g) (toReal a) (theta Ω)) =
      semicharacter n • e (a ⬝ᵥ riemannForm ℚ g *ᵥ (Int.cast ∘ n) : ℚ) •
        weyl (riemannForm ℚ g) (toReal a) (theta Ω) := by
  rw [smul_comm, ← map_smul _ (semicharacter n), ← weyl_intCast_theta, weyl_weyl, weyl_weyl, smul_smul,
    add_comm (toReal a), phase_toReal, phase_toReal, riemannForm_swap a, ← e_add]
  congr 2
  push_cast
  ring

theorem weyl_theta_mem_span (a : Fin (g + g) → ℚ) : weyl (riemannForm ℚ g) (toReal a) (theta Ω) ∈
    ℂ ∙ weyl (riemannForm ℚ g) (toReal (Int.fract ∘ a)) (theta Ω) := by
  have := weyl_weyl (riemannForm ℚ g) (toReal (Int.fract ∘ a)) (toReal (Int.cast ∘ Int.floor ∘ a)) (theta Ω)
  rw [← map_add toReal, show Int.fract ∘ a + Int.cast ∘ Int.floor ∘ a = a by ext; simp, weyl_intCast_theta,
    map_smul, phase, ← inv_smul_eq_iff₀ (e_ne_zero _), smul_smul] at this
  exact Submodule.mem_span_singleton.2 ⟨_, this⟩

def shift (n : Fin (g + g) → ℤ) : Module.End ℂ ((Fin (g + g) → ℝ) → ℂ) :=
  letI m := (riemannForm ℤ g)ᵀ *ᵥ n
  (semicharacter m)⁻¹ • weyl (riemannForm ℚ g) (toReal (Int.cast ∘ m))

theorem shift_weyl_theta (n : Fin (g + g) → ℤ) (a : Fin (g + g) → ℚ) :
    shift n (weyl (riemannForm ℚ g) (toReal a) (theta Ω)) =
      character a n • weyl (riemannForm ℚ g) (toReal a) (theta Ω) := by
  have : riemannForm ℚ g *ᵥ (Int.cast ∘ ((riemannForm ℤ g)ᵀ *ᵥ n)) = Int.cast ∘ n := funext fun i => by
    rw [← map_riemannForm (Int.castRingHom ℚ)]
    exact ((Int.castRingHom ℚ).map_mulVec ..).symm.trans
      (by simp [transpose_riemannForm, riemannForm_mul_riemannForm])
  rw [shift, LinearMap.smul_apply, weyl_intCast_weyl_theta, this]
  exact inv_smul_smul₀ (e_ne_zero _) _

theorem IsInvariant.shift_eq {q : ℕ} {f : (Fin (g + g) → ℝ) → ℂ} (h : IsInvariant (riemannForm ℚ g) (2 * q) f)
    (n : Fin (g + g) → ℤ) : shift ((2 * q) • n) f = f := by
  rw [shift, LinearMap.smul_apply, mulVec_smul, intCast_comp_nsmul, h, mul_smul, semicharacter_two_nsmul,
    inv_one, one_smul]

theorem halfNorms_eq_range (x : Fin (g + g) → ℚ) : halfNorms ι Ω x =
    Set.range fun n : Fin (g + g) → ℤ => ‖ι (theta Ω (toReal ((2⁻¹ : ℚ) • (x + Int.cast ∘ n))))‖ := by
  have (n : Fin (g + g) → ℤ) : toReal ((2⁻¹ : ℚ) • (x + Int.cast ∘ n)) = fun i => (x i + n i : ℝ) / 2 := by
    ext i
    rw [toReal_apply]
    simp
    ring
  simp only [this, halfNorms]

theorem exists_norm_map_shift (n : Fin (g + g) → ℤ) (f : (Fin (g + g) → ℝ) → ℂ) (x : Fin (g + g) → ℚ) :
    ∃ m : Fin (g + g) → ℤ, ‖ι (shift n f (toReal x))‖ = ‖ι (f (toReal (x + Int.cast ∘ m)))‖ :=
  ⟨(riemannForm ℤ g)ᵀ *ᵥ n, by
    rw [shift, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ι.map_mul, norm_mul, map_inv₀, norm_inv,
      semicharacter, norm_map_e, norm_map_weyl, inv_one, one_mul]⟩

theorem exists_sum_eq (hΩ : IsPeriodMatrix Ω) {N : ℕ} [NeZero N] {f : (Fin (g + g) → ℝ) → ℂ}
    (hf : f ∈ sections Ω (riemannForm ℚ g)) (hi : IsInvariant (riemannForm ℚ g) N f) :
    ∃ (κ : Type) (a : κ → Fin (g + g) → ℚ) (s : Finset κ) (c : κ → ℂ), (fun j => character (a j)).Injective ∧
      ∑ j ∈ s, c j • weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω) = f := by
  let κ := {a : Fin (g + g) → ℚ // ∀ i, Int.fract (a i) = a i}
  have : f ∈ Submodule.span ℂ (Set.range fun a : κ => weyl (riemannForm ℚ g) (toReal a.1) (theta Ω)) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_) (mem_span_weyl_theta hΩ hf hi)
    refine Submodule.span_mono (Set.singleton_subset_iff.2 ?_) (weyl_theta_mem_span a)
    exact ⟨⟨Int.fract ∘ a, fun _ => Int.fract_fract _⟩, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact ⟨κ, Subtype.val, c.support, c, fun a b h => Subtype.ext (injOn_character a.2 b.2 h), hc⟩

theorem exists_norm_component_le (hp : p ≠ 2) {q : ℕ} [NeZero q] (hq : ‖(q : ℂ_[p])‖ = 1)
    {f : (Fin (g + g) → ℝ) → ℂ} (hi : IsInvariant (riemannForm ℚ g) (2 * q) f) {κ : Type}
    {a : κ → Fin (g + g) → ℚ} {s : Finset κ} {c : κ → ℂ} (ha : (fun j => character (a j)).Injective)
    (hc : ∑ j ∈ s, c j • weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω) = f) {k : κ} (hk : k ∈ s)
    (x : Fin (g + g) → ℚ) : ∃ n : Fin (g + g) → ℤ,
      ‖ι (c k)‖ * ‖ι (theta Ω (toReal x))‖ ≤ ‖ι (f (toReal (x + (2 * q : ℚ)⁻¹ • Int.cast ∘ n)))‖ := by
  let u (j) := c j * weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω) (toReal (x - a k))
  have : ‖ι (u k)‖ = ‖ι (c k)‖ * ‖ι (theta Ω (toReal x))‖ := by
    rw [ι.map_mul, norm_mul, norm_map_weyl, sub_add_cancel]
  rw [← this]
  obtain h₀ | h₀ := eq_or_ne (u k) 0
  · exact ⟨0, by rw [h₀, ι.map_zero, norm_zero]; exact norm_nonneg _⟩
  have expand (n m) : ∑ j ∈ s, u j * character (a j) ((2 * q) • m) * character (a j) n =
      shift n f (toReal (x - a k)) := by
    rw [← hi.shift_eq m, ← hc, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.map_smul, shift_weyl_theta, Pi.smul_apply, smul_eq_mul, u]
    ring
  have expand₀ (n) := expand n 0
  simp only [smul_zero, AddChar.map_zero_eq_one, mul_one] at expand₀
  obtain ⟨order, n, hn⟩ := exists_norm_coeff_le ι ha u (N := 2 * q) (by simp [hq, norm_two_eq_one hp])
    (fun n m => (expand n m).trans (expand₀ n).symm) hk h₀
  have integral (i) : ∃ l : ℤ, a k i * (2 * q) = l := by
    have := order (Pi.single i 1)
    rw [← Pi.single_smul, character_single, e_eq_one_iff, nsmul_one] at this
    exact mod_cast this
  choose l hl using integral
  obtain ⟨m, hm⟩ := exists_norm_map_shift ι n f (x - a k)
  have : x - a k + Int.cast ∘ m = x + (2 * q : ℚ)⁻¹ • Int.cast ∘ fun i => 2 * q * m i - l i := by
    ext i
    have := NeZero.ne (q : ℚ)
    simp [← hl]
    field_simp
    ring
  rw [expand₀, hm, this] at hn
  exact ⟨_, hn⟩

theorem exists_exp_le_norm (hP : Parallelogram) (hp : p ≠ 2) (hΩ : IsPeriodMatrix Ω) {q : ℕ} [NeZero q]
    (hq : ‖(q : ℂ_[p])‖ = 1) {f : (Fin (g + g) → ℝ) → ℂ} (hf : f ∈ sections Ω (riemannForm ℚ g))
    (hi : IsInvariant (riemannForm ℚ g) (2 * q) f) (h₀ : ‖ι (f 0)‖ = 1) (x : Fin (g + g) → ℚ) :
    ∃ n : Fin (g + g) → ℤ,
      Real.exp (-tropicalTheta ι Ω x) ≤ ‖ι (f (toReal ((2 * q : ℚ)⁻¹ • (q • x + Int.cast ∘ n))))‖ := by
  obtain ⟨flat, M, hM, H⟩ := hP p g ι Ω hp hΩ
  simp only [halfNorms_eq_range] at H
  have bound (a) : ‖ι (theta Ω (toReal a))‖ ≤ M :=
    ((H ((2 : ℚ) • a)).2 ⟨0, by simp⟩).trans (mul_le_of_le_one_right hM.le (by simpa using flat.nonneg _))
  obtain ⟨κ, a, s, c, ha, hc⟩ := exists_sum_eq hΩ hf hi
  replace h₀ : ‖∑ j ∈ s, ι (c j) * ι (theta Ω (toReal (a j)))‖ = 1 := by simpa [← hc] using h₀
  obtain ⟨k, hk, large⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (s.nonempty_iff_ne_empty.2 fun h => by simp [h] at h₀) fun j => ι (c j) * ι (theta Ω (toReal (a j)))
  rw [h₀, norm_mul] at large
  obtain ⟨m, hm⟩ := (H x).1
  obtain ⟨n, hn⟩ := exists_norm_component_le ι hp hq hi ha hc hk ((2⁻¹ : ℚ) • (x + Int.cast ∘ m))
  have : (2⁻¹ : ℚ) • (x + Int.cast ∘ m) + (2 * q : ℚ)⁻¹ • Int.cast ∘ n =
      (2 * q : ℚ)⁻¹ • (q • x + Int.cast ∘ (q • m + n)) := by
    ext i
    have := NeZero.ne (q : ℚ)
    simp
    field_simp
    ring
  simp only [hm, this, ← mul_assoc] at hn
  exact ⟨q • m + n, (le_mul_of_one_le_left (Real.exp_nonneg _)
    (large.trans (mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)))).trans hn⟩

end MainClauses.AnabelianReciprocity.ProP.Reduction.Fock
