import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalSupport.LocalPowerSeries
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N : B.HDiv ka K}
  {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem uniformizer_ne_zero₂ {V : P ka K} {t : K} (ht : B.IsUnif V t) : t ≠ 0 := fun e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])

theorem exists_units_isUnif (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (V : P ka K) : ∃ t : Kˣ, B.IsUnif V (t : K) := by
  obtain ⟨p, hp⟩ := fr.2.2.2.2.1.2.2.1 V
  exact ⟨Units.mk0 p (uniformizer_ne_zero₂ hp), hp⟩

theorem one_le_deg_place_of_frame (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (V : P ka K) : 1 ≤ V.deg := by
  obtain ⟨t, ht⟩ := exists_units_isUnif fr V
  obtain ⟨a, ψ', b, -⟩ := (g1 ka K Om gen K0 om ψ 0 fr).1 V t ht
  have := b.1
  exact Nat.pos_of_ne_zero fun e => (Finite.one_lt_card (α := Lo.κ V.1)).ne' (by rw [a, e, pow_zero])

theorem exists_finset_zg_eq_sum (zm : Lo.ZMu) (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {V : P ka K} {t : Kˣ} (ht : B.IsUnif V (t : K)) (k n : ℕ) :
    ∃ F : Finset (GL (Fin k) K ⧸ Kx k V), ∀ (φ : Fam ka K k → Om) g, IntegralCosetSum V t n φ g = ∑ c ∈ F, φ (g * PlaceInclusionGL k V c.out) := by
  obtain ⟨-, ψ', b, -⟩ := (g1 ka K Om gen K0 om ψ 0 fr).1 V t ht
  have hf := (zm K V.1 t Om ψ' k b 0 n 1 fun _ _ _ => rfl).1
  exact ⟨hf.toFinset, fun φ g => finsum_mem_eq_finite_toFinset_sum _ hf⟩

theorem zg_eq_mul_zg_of_eq_mul {V : P ka K} {t : K} {n : ℕ} {φ φ' : Fam ka K k → Om} {c : Om} (e : ∀ g, IsAdelicFamily g → φ g = c * φ' g) {g} (hg : IsAdelicFamily g) :
    IntegralCosetSum V t n φ g = c * IntegralCosetSum V t n φ' g := by
  simp only [IntegralCosetSum, mul_finsum]
  refine finsum_congr fun x => ?_
  simp only [finsum_eq_if]
  split_ifs
  exacts [e _ (adelic_mul hg (isAdelicFamily_placeInclusionGL _)), (mul_zero c).symm]

def HeckeConvolutionRelation (S : Finset (P ka K)) (N : B.HDiv ka K) (A₁ A : Sat ka K Om) (G : ℤ → Fam ka K k → Om) : Prop := (∀ d, IsLeftRightInvariantOfLevel ⊤ N (G d)) ∧
  ∀ V, V ∉ S → ∀ t : Kˣ, B.IsUnif V (t : K) → ∀ (n : ℕ) (d : ℤ) y, IsAdelicFamily y →
    ∑ m ∈ Finset.range (n + 1), FunctionFieldLFunctionRoots.hC (A₁ V) m * IntegralCosetSum V t (n - m) (G (d + m * V.deg)) y = FunctionFieldLFunctionRoots.hC (A V) n * G d y

theorem exists_polynomial_mul_completeHomogeneous_series (zm : Lo.ZMu) (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {S : Finset (P ka K)} {A₁ A : Sat ka K Om} {G : ℤ → Fam ka K k → Om}
    (h : HeckeConvolutionRelation S N A₁ A G) {V} (hV : V ∉ S) (hN : N V = 0) (d) {y} (hy : IsAdelicFamily y) : ∃ T : PowerSeries Om, (∀ j, k < j → PowerSeries.coeff j T = 0) ∧
    (PowerSeries.mk fun n => FunctionFieldLFunctionRoots.hC (A₁ V) n * G (d + n * V.deg) y) = T * PowerSeries.mk (FunctionFieldLFunctionRoots.hC (A V)) := by
  obtain ⟨t, ht⟩ := exists_units_isUnif fr V
  obtain ⟨-, ψ', b, -⟩ := (g1 ka K Om gen K0 om ψ 0 fr).1 V t ht
  have := exists_polynomial_mul_local_series zm b (fun m x => G (d + m * V.deg) (y * PlaceInclusionGL k V x)) (fun m => rightInvariant_comp_placeInclusionGL (h.1 _) hN hy) (FunctionFieldLFunctionRoots.hC (A₁ V)) (FunctionFieldLFunctionRoots.hC (A V)) fun n g => by
    simp only [zn_eq_zg_placeInclusionGL, Nat.cast_zero, zero_mul, add_zero]
    exact h.2 V hV t ht n d _ (adelic_mul hy (isAdelicFamily_placeInclusionGL _))
  simpa only [map_one, mul_one] using this

theorem satake_splitting_integralCosetSum_eq (zm : Lo.ZMu) (g1 : G1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {S : Finset (P ka K)} {A₁ A : Sat ka K Om} {G : ℤ → Fam ka K k → Om}
    (h : HeckeConvolutionRelation S N A₁ A G) (h0 : ∃ d y, IsAdelicFamily y ∧ G d y ≠ 0) {V₀} (hV : V₀ ∉ S) (hA : ∀ V, V ∉ S → N V = 0 ∧ 0 ∉ A V ∧ 0 ∉ A₁ V ∧ A₁ V ≠ 0) :
    ∃ (r : Om) (φ : Fam ka K k → Om) (A₂ : Sat ka K Om), IsLeftRightInvariantOfLevel ⊤ N φ ∧ (∃ y, IsAdelicFamily y ∧ φ y ≠ 0) ∧ ∀ V, V ∉ S → A V = A₁.tw r V + A₂ V ∧
      ∀ t : Kˣ, B.IsUnif V (t : K) → ∀ (n : ℕ) y, IsAdelicFamily y → IntegralCosetSum V t n φ y = FunctionFieldLFunctionRoots.hC (A₂ V) n * φ y := by
  have := fr.2.2.2.1
  let s : Module.End Om (ℤ → Fam ka K k → Om) := LinearMap.funLeft Om _ (· + 1)
  have sp : ∀ (n : ℕ) G d, (s ^ n) G d = G (d + n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro G d; rw [pow_succ, Module.End.mul_apply, ih, Nat.cast_succ, ← add_assoc]; rfl
  let Z : Submodule Om (ℤ → Fam ka K k → Om) := ⟨⟨⟨{G | ∀ d y, IsAdelicFamily y → G d y = 0}, fun a b d y hy => by simp [a d y hy, b d y hy]⟩, fun _ _ _ => rfl⟩,
    fun c _ a d y hy => by simp [a d y hy]⟩
  obtain ⟨n, hn, hn0⟩ := exists_gt_completeHomogeneous_ne_zero (hA _ hV).2.2.1 (hA _ hV).2.2.2 k
  have dp := one_le_deg_place_of_frame g1 fr V₀
  obtain ⟨G, r, h, h0, e⟩ := exists_eigenvector_mod_of_aeval_mem s (HeckeConvolutionRelation S N A₁ A) Z (fun G r h => ⟨fun d => ⟨(h.1 0).1, fun g a γ b x c => by
      show G (d + 1) _ - r * G d _ = G (d + 1) _ - r * G d _
      rw [(h.1 _).2 g a γ b x c, (h.1 _).2 g a γ b x c]⟩, fun V hV t ht n d y hy => by
      show _ = _ * (G (d + 1) y - r * G d y)
      rw [mul_sub, mul_left_comm, ← h.2 V hV t ht n d y hy, ← h.2 V hV t ht n (d + 1) y hy, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨F, hF⟩ := exists_finset_zg_eq_sum zm g1 fr ht k (n - m)
      simp only [hF, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      show _ * (G (_ + 1) _ - r * G _ _) = _
      rw [add_right_comm d 1]; ring⟩) _
    (∑ m ∈ Finset.range (n + 1), C (FunctionFieldLFunctionRoots.hC (A₁ V₀) m * (InverseEulerPolynomial (A V₀)).coeff (n - m)) * X ^ (m * V₀.deg)) rfl (fun e => by
      have := congrArg (coeff · (n * V₀.deg)) e
      have p := congrArg PowerSeries.constantCoeff (inverseEulerPolynomial_mul_mk_hC_eq_one (A V₀))
      rw [map_mul, map_one] at p
      simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => if_neg (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 hm) dp).ne'] at this
      exact left_ne_zero_of_mul_eq_one p (by simpa [hn0] using this)) G h (by
      obtain ⟨d, y, a, b⟩ := h0
      exact fun c => b (c d y a)) fun d y hy => by
      obtain ⟨T, hT, e⟩ := exists_polynomial_mul_completeHomogeneous_series zm g1 fr h hV (hA _ hV).1 d hy
      have := congrArg (fun x => PowerSeries.coeff n (x * (InverseEulerPolynomial (A V₀) : PowerSeries Om))) e
      simp only [mul_assoc T, mul_comm (PowerSeries.mk (FunctionFieldLFunctionRoots.hC (A V₀))), inverseEulerPolynomial_mul_mk_hC_eq_one, mul_one, hT n hn] at this
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
      rw [← this]
      simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply, map_mul (aeval s), aeval_C, map_pow, aeval_X, Module.End.mul_apply,
        Module.algebraMap_end_apply, Pi.smul_apply, sp, PowerSeries.coeff_mk, coeff_coe, smul_eq_mul, Nat.cast_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
  have e1 : ∀ d y, IsAdelicFamily y → G (d + 1) y = r * G d y := fun d y hy => sub_eq_zero.1 (e d y hy)
  have e2 : ∀ (n : ℕ) d y, IsAdelicFamily y → G (d + n) y = r ^ n * G d y := fun n d y hy => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, e1 _ _ hy, ih]; ring
  obtain ⟨d, y, hy, h0⟩ : ∃ d y, IsAdelicFamily y ∧ G d y ≠ 0 := by by_contra! c; exact h0 c
  have r0 : r ≠ 0 := fun c => h0 (by simpa [c] using e1 (d - 1) y hy)
  refine ⟨r, G d, fun V => A V - A₁.tw r V, h.1 d, ⟨y, hy, h0⟩, fun V hV => ?_⟩
  obtain ⟨T, hT, e⟩ := exists_polynomial_mul_completeHomogeneous_series zm g1 fr h hV (hA _ hV).1 d hy
  have le : A₁.tw r V ≤ A V := le_of_completeHomogeneous_series_eq_mul (hA V hV).2.1 (by simpa [Sat.tw, r0] using (hA V hV).2.2.1) (T := PowerSeries.C (G d y)⁻¹ * T) (b := k)
    (fun j hj => by simp [hT j hj]) (by
      rw [mul_assoc, ← e]
      ext n
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, Sat.tw, hC_map_mul, ← Nat.cast_mul, e2 _ _ _ hy]
      field_simp; ring)
  have q := (add_tsub_cancel_of_le le).symm
  refine ⟨q, fun t ht n y hy => eq_completeHomogeneous_mul_of_convolution (A := A₁.tw r V) (fun n => IntegralCosetSum V t n (G d) y) _ (fun n => ?_) n⟩
  rw [← q, ← h.2 V hV t ht n d y hy]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Nat.cast_mul, zg_eq_mul_zg_of_eq_mul (e2 _ d) hy, Sat.tw, hC_map_mul]; ring
end PadicSections.G.FunctionFieldLanglands.B2
