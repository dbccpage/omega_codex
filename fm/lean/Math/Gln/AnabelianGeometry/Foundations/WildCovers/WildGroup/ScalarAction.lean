import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.LowLevels
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.MatrixLogarithm

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

section S7PSS
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem padicIntToAlgCl_injective : Function.Injective (L9_toΩ (p := p)) := by
  intro a b h
  unfold L9_toΩ at h
  simp only [RingHom.coe_comp, Function.comp_apply] at h
  exact Subtype.ext ((algebraMap ℚ_[p] (PadicAlgCl p)).injective h)

theorem vectorScalarExt_injective : Function.Injective (L9_ext (p := p) (g := g)) := by
  intro u v h
  funext i
  exact padicIntToAlgCl_injective (congrFun h i)

theorem vectorScalarExt_mulVec (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (u : Fin g × Bool → ℤ_[p]) : L9_ext (M *ᵥ u) = PadicAlgClMatrix M *ᵥ L9_ext u := by
  funext i
  simp [L9_ext, PadicAlgClMatrix, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem vectorScalarExt_smul (t : ℤ_[p]) (u : Fin g × Bool → ℤ_[p]) :
    L9_ext (t • u) = L9_toΩ t • L9_ext u := by
  funext i
  simp [L9_ext]

theorem padicInt_eq_zero_of_forall_pow_dvd₈ (x : ℤ_[p]) (h : ∀ n : ℕ, 1 ≤ n → (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  by_contra hx
  have hf := FiniteMultiplicity.of_not_isUnit (PadicInt.prime_p (p := p)).not_isUnit hx
  unfold FiniteMultiplicity at hf
  obtain ⟨n, hn⟩ := hf
  exact hn (h (n + 1) (by omega))

theorem padicInt_dvd_of_norm_le₃ {a b : ℤ_[p]} (ha : a ≠ 0) (h : ‖b‖ ≤ ‖a‖) : a ∣ b := by
  have ha' : (a : ℚ_[p]) ≠ 0 := by
    intro h0; exact ha (Subtype.ext h0)
  have hc : ‖(b : ℚ_[p]) / (a : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  let c : ℤ_[p] := ⟨(b : ℚ_[p]) / (a : ℚ_[p]), hc⟩
  have hcv : (c : ℚ_[p]) = (b : ℚ_[p]) / (a : ℚ_[p]) := rfl
  refine ⟨c, ?_⟩
  apply PadicInt.ext
  rw [PadicInt.coe_mul, hcv]
  field_simp

theorem exists_coord_dvd_forall_padicInt {ι : Type} [Fintype ι] (u : ι → ℤ_[p]) (hu : u ≠ 0) :
    ∃ i, u i ≠ 0 ∧ ∀ j, u i ∣ u j := by
  obtain ⟨j0, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨j0, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖u j‖) hne
  have hi0 : u i ≠ 0 := by
    intro h0
    have := hi j0 (Finset.mem_univ _)
    rw [h0, norm_zero] at this
    exact hj0 (norm_le_zero_iff.mp this)
  exact ⟨i, hi0, fun j => padicInt_dvd_of_norm_le₃ hi0 (hi j (Finset.mem_univ _))⟩

theorem dvd_mulVec_apply_of_forall_dvd {ι : Type} [Fintype ι] (u : ι → ℤ_[p]) (a : ℤ_[p])
    (h : ∀ j, a ∣ u j) (N : Matrix ι ι ℤ_[p]) (i : ι) : a ∣ (N *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

end S7PSS

section ScalarLogarithmEigenvalue
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem mulVec_eq_smul_of_baseChange_mem (R : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (V : Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p)) (t : ℤ_[p])
    (hV : ∀ v ∈ V, PadicAlgClMatrix R *ᵥ v = L9_toΩ t • v) (u : Fin g × Bool → ℤ_[p])
    (hu : L9_ext u ∈ V) : R *ᵥ u = t • u := by
  apply vectorScalarExt_injective
  rw [vectorScalarExt_mulVec, vectorScalarExt_smul, hV _ hu]

theorem pow_mulVec_eq_pow_smul_of_scalar (R : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (V : Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p)) (t : ℤ_[p])
    (hV : ∀ v ∈ V, PadicAlgClMatrix R *ᵥ v = L9_toΩ t • v) (N : ℕ) (u : Fin g × Bool → ℤ_[p])
    (hu : L9_ext u ∈ V) : (R ^ N) *ᵥ u = t ^ N • u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_eq_smul_of_baseChange_mem R V t hV u hu, Matrix.mulVec_smul, ih,
      smul_smul, ← pow_succ']

theorem coord_eq_of_mulVec_eq_smul (A M' : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (n : ℕ) (T : ℤ_[p])
    (u : Fin g × Bool → ℤ_[p])
    (h : (1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M') *ᵥ u = T • u)
    (i : Fin g × Bool) :
    u i + (p : ℤ_[p]) ^ n * (A *ᵥ u) i + (p : ℤ_[p]) ^ (2 * n) * (M' *ᵥ u) i = T * u i := by
  have := congrFun h i
  simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using this

theorem mulVec_cross_eq_of_eigen_congruence (A : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (T : ℕ → ℤ_[p])
    (u w : Fin g × Bool → ℤ_[p])
    (h : ∀ n, 1 ≤ n → ∃ M' : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p],
      (1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M') *ᵥ u = T n • u ∧
      (1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M') *ᵥ w = T n • w)
    (i j : Fin g × Bool) : (A *ᵥ u) i * w j = (A *ᵥ w) j * u i := by
  rw [← sub_eq_zero]
  apply padicInt_eq_zero_of_forall_pow_dvd₈
  intro n hn
  obtain ⟨M', hu, hw⟩ := h n hn
  have eu := coord_eq_of_mulVec_eq_smul A M' n (T n) u hu i
  have ew := coord_eq_of_mulVec_eq_smul A M' n (T n) w hw j
  have hp0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (PadicInt.prime_p (p := p)).ne_zero
  refine ⟨(M' *ᵥ w) j * u i - (M' *ᵥ u) i * w j, ?_⟩
  apply mul_left_cancel₀ hp0
  have h2 : (p : ℤ_[p]) ^ (2 * n) = (p : ℤ_[p]) ^ n * (p : ℤ_[p]) ^ n := by
    rw [two_mul, pow_add]
  rw [h2] at eu ew
  linear_combination w j * eu - u i * ew

theorem not_forall_pow_dvd_pow_sub_one (hp2 : p ≠ 2) (t d : ℤ_[p]) (ht : t = 1 + (p : ℤ_[p]) * d) (ht1 : t ≠ 1)
    (h : ∀ n, 1 ≤ n → (p : ℤ_[p]) ^ (2 * n) ∣ t ^ (p ^ n) - 1) : False := by
  have hpr : Prime ((p : ℕ) : ℤ_[p]) := PadicInt.prime_p
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hxy : (p : ℤ_[p]) ∣ t - 1 := ⟨d, by rw [ht]; ring⟩
  have hx : ¬ (p : ℤ_[p]) ∣ t := by
    intro hd
    have h1 : (p : ℤ_[p]) ∣ 1 := by
      have := dvd_sub hd hxy
      simpa using this
    exact hpr.not_isUnit (isUnit_of_dvd_one h1)
  have hfin : FiniteMultiplicity (p : ℤ_[p]) (t - 1) :=
    FiniteMultiplicity.of_not_isUnit hpr.not_isUnit (sub_ne_zero.mpr ht1)
  have hlte := emultiplicity_pow_prime_pow_sub_pow_prime_pow hpr hodd hxy hx
    (multiplicity (p : ℤ_[p]) (t - 1) + 1)
  rw [one_pow, hfin.emultiplicity_eq_multiplicity] at hlte
  have hd := h (multiplicity (p : ℤ_[p]) (t - 1) + 1) (by omega)
  rw [pow_dvd_iff_le_emultiplicity, hlte] at hd
  norm_cast at hd
  omega

end ScalarLogarithmEigenvalue

section ScalarLogarithmAction
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem exists_scalar_eq_one_add_prime_mul (R M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (hR : R = 1 + (p : ℤ_[p]) • M)
    (V : Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p)) (al : PadicAlgCl p)
    (hV : ∀ v ∈ V, PadicAlgClMatrix R *ᵥ v = al • v)
    (u0 : Fin g × Bool → ℤ_[p]) (hu0 : L9_ext u0 ∈ V) (i0 : Fin g × Bool) (hi0 : u0 i0 ≠ 0)
    (hdiv : ∀ j, u0 i0 ∣ u0 j) :
    ∃ d : ℤ_[p], al = L9_toΩ (1 + (p : ℤ_[p]) * d) := by
  obtain ⟨d, hd⟩ := dvd_mulVec_apply_of_forall_dvd u0 (u0 i0) hdiv M i0
  refine ⟨d, ?_⟩
  have e := congrFun (hV _ hu0) i0
  rw [← vectorScalarExt_mulVec] at e
  have hRu : (R *ᵥ u0) i0 = u0 i0 * (1 + (p : ℤ_[p]) * d) := by
    rw [hR, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, hd, smul_eq_mul]
    ring
  simp only [L9_ext, Pi.smul_apply, smul_eq_mul] at e
  rw [hRu, map_mul] at e
  have hne : L9_toΩ (u0 i0) ≠ 0 := (map_ne_zero_iff _ padicIntToAlgCl_injective).mpr hi0
  exact (mul_left_cancel₀ hne (e.trans (mul_comm _ _))).symm

theorem exists_log_scalar_of_sq_eq (hp2 : p ≠ 2) (R M A : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (hR : R = 1 + (p : ℤ_[p]) • M)
    (hA : ∀ n, 1 ≤ n → ∃ M' : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p],
      R ^ (p ^ n) = 1 + (p : ℤ_[p]) ^ n • A + (p : ℤ_[p]) ^ (2 * n) • M')
    (s : ℤ_[p]) (hs : s ≠ 1) (V : Submodule (PadicAlgCl p) (Fin g × Bool → PadicAlgCl p))
    (al : PadicAlgCl p) (hal : al ^ 2 = L9_toΩ s)
    (hV : ∀ v ∈ V, PadicAlgClMatrix R *ᵥ v = al • v) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∀ u, L9_ext u ∈ V → A *ᵥ u = c • u := by
  by_cases hW : ∃ u, L9_ext u ∈ V ∧ u ≠ 0
  swap
  · push Not at hW
    refine ⟨1, one_ne_zero, fun u hu => ?_⟩
    rw [hW u hu, Matrix.mulVec_zero, smul_zero]
  obtain ⟨u0, hu0V, hu0⟩ := hW
  obtain ⟨i0, hi0, hdiv⟩ := exists_coord_dvd_forall_padicInt u0 hu0
  obtain ⟨d, rfl⟩ := exists_scalar_eq_one_add_prime_mul R M hR V al hV u0 hu0V i0 hi0 hdiv
  set t : ℤ_[p] := 1 + (p : ℤ_[p]) * d with ht
  have hpow : ∀ (N : ℕ) u, L9_ext u ∈ V → (R ^ N) *ᵥ u = t ^ N • u :=
    fun N u hu => pow_mulVec_eq_pow_smul_of_scalar R V t hV N u hu
  have hK : ∀ u, L9_ext u ∈ V → ∀ w, L9_ext w ∈ V → ∀ i j,
      (A *ᵥ u) i * w j = (A *ᵥ w) j * u i := by
    intro u hu w hw i j
    refine mulVec_cross_eq_of_eigen_congruence A (fun n => t ^ (p ^ n)) u w (fun n hn => ?_) i j
    obtain ⟨M', hM'⟩ := hA n hn
    exact ⟨M', by rw [← hM']; exact hpow _ u hu, by rw [← hM']; exact hpow _ w hw⟩
  obtain ⟨c, hc⟩ := dvd_mulVec_apply_of_forall_dvd u0 (u0 i0) hdiv A i0
  refine ⟨c, ?_, fun w hw => ?_⟩
  · rintro rfl
    refine not_forall_pow_dvd_pow_sub_one hp2 t d ht ?_ ?_
    · intro h1
      apply hs
      apply padicIntToAlgCl_injective
      rw [← hal, h1]
      simp
    · intro n hn
      obtain ⟨M', hM'⟩ := hA n hn
      have hu := hpow (p ^ n) u0 hu0V
      rw [hM'] at hu
      have e := coord_eq_of_mulVec_eq_smul A M' n _ u0 hu i0
      obtain ⟨e', he'⟩ := dvd_mulVec_apply_of_forall_dvd u0 (u0 i0) hdiv M' i0
      rw [hc, he'] at e
      refine ⟨e', ?_⟩
      apply mul_left_cancel₀ hi0
      linear_combination -e
  · funext j
    have := hK w hw u0 hu0V j i0
    rw [hc] at this
    rw [Pi.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hi0
    linear_combination this

end ScalarLogarithmAction

theorem primitiveScalarLogarithm_holds : PrimitiveScalarLogarithm := by
  intro p _ g k _ ρ χ q m Dt ζ hp2 hSS
  obtain ⟨h, ⟨M, hM⟩, -, hχ1, al, hal, hV⟩ := hSS
  obtain ⟨A, hA⟩ := padicMatrixLogarithm_holds p (Fin g × Bool) M
  refine ⟨h, A, ⟨⟨M, hM⟩, fun n hn => ?_⟩, ?_⟩
  · obtain ⟨M', hM'⟩ := hA n hn
    exact ⟨M', by rw [map_pow, hM, hM']⟩
  · exact exists_log_scalar_of_sq_eq hp2 (ρ h) M A hM (fun n hn => by rw [hM]; exact hA n hn) (χ h : ℤ_[p])
      (fun e => hχ1 (Units.val_eq_one.mp e)) _ al hal hV

end Y
end PadicSections
