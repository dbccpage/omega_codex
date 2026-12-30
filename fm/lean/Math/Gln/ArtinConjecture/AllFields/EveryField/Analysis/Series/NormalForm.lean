import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.AffinoidPoints
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology CritCl
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {g : Fn K N}

theorem clear_zero (y : Mats K N) (σ) : clear S y σ 0 0 = y σ 0 0 := by unfold clear; split_ifs; exacts [clr_apply_zero_row 0, rfl]

theorem clear_clear (ω : AffinoidPoint K N) : clear S (clear S ω.y) = clear S ω.y := funext fun σ => by
  unfold clear; split_ifs; exacts [clr_idempotent (y_spec ω σ).1, rfl]

def ev (w : ℂ_[p]) (c : SeriesCoordinateIndex N S → ℂ_[p]) : MvPolynomial (SeriesCoordinateIndex N S) (NormalClosureIntegers K)[X] →+* ℂ_[p] := MvPolynomial.eval₂Hom (Polynomial.aeval w).toRingHom c

theorem ev_X (w) (c : SeriesCoordinateIndex N S → ℂ_[p]) (i) : ev w c (.X i) = c i := MvPolynomial.eval₂Hom_X' ..
theorem ev_C (w) (c : SeriesCoordinateIndex N S → ℂ_[p]) (Q) : ev w c (.C Q) = Q.aeval w := MvPolynomial.eval₂Hom_C ..

open MvPolynomial in
theorem exists_dil {R ι : Type} [CommRing R] (A : Type) [CommRing A] (c : ℕ) (F : MvPolynomial ι R) :
    ∃ G, ∀ (f : R →+* A) (t : ι → A), eval₂Hom f t G = c * eval₂Hom f (fun i => c * t i) F :=
  ⟨(c : MvPolynomial ι R) * bind₁ (fun i => (c : MvPolynomial ι R) * MvPolynomial.X i) F, fun f t => by simp only [map_mul, map_natCast, eval₂Hom_bind₁, eval₂Hom_X']⟩

theorem exists_form {R : Type} [CommRing R] (e : AffinoidPoint K N → R →+* ℂ_[p]) (hX : ∀ i, ∃ x, ∀ ω, e ω x = rat S ω.y i)
    (hC : ∀ Q : (NormalClosureIntegers K)[X], ∃ x, ∀ ω, e ω x = Q.aeval ω.w) (hg : g ∈ polys s 𝒱 S) :
    ∃ (n : ℕ) (Q : (Emb p K → 𝒱.d) → R), ∀ (ω : AffinoidPoint K N) y, clear S y = clear S ω.y → (p : ℂ_[p]) ^ n * g ω = ∑ u, e ω (Q u) * gen s 𝒱 u 0 ω.w y := by
  have (σ : Emb p K) (h : σ ∈ S) (i) : ∃ x, ∀ ω, e ω x = cc σ i ω := by
    obtain rfl | i0 := eq_or_ne i 0
    exacts [⟨1, fun ω => (map_one _).trans (div_self (y_spec ω σ).1).symm⟩, hX ⟨(σ, i), h, i0⟩]
  choose! x hx using this
  have (σ : Emb p K) : ∃ M : Matrix 𝒱.d 𝒱.d R, ∀ (ω : AffinoidPoint K N) y, clear S y = clear S ω.y → hv 𝒱 (ω.y σ) = M.map (e ω) *ᵥ hv 𝒱 (y σ) := by
    by_cases h : σ ∈ S
    · refine ⟨𝒱.ρ (sh (fun i => if i = 0 then 0 else x σ i) 1) * (proj 𝒱).map (Int.cast : ℤ → R), fun ω y k => ?_⟩
      have y0 := (y_spec ω σ).1
      have c : clr (y σ) = clr (ω.y σ) := by simpa only [clear, if_pos h] using congrFun k σ
      rw [Matrix.map_mul, Weight.map_ρ, Matrix.map_map, show e ω ∘ Int.cast = Int.cast from funext (map_intCast _), ← Matrix.mulVec_mulVec,
        ← hv_clr_eq_proj_mulVec 𝒱 (by rwa [← clr_apply_zero_row (y := y σ), c, clr_apply_zero_row]), ← highestVector_mul, c,
        show (sh (fun i => if i = 0 then 0 else x σ i) 1).map (e ω) = sh (fun i => if i = 0 then 0 else cc σ i ω) 1 by
          ext i j; simp only [sh, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply, map_add, map_mul, apply_ite (e ω), map_zero, map_one, hx σ h], ← sh_eq]
      congr 1
      ext i j; by_cases i0 : i = 0 <;> simp [sh, clr, i0, cc]
    · refine ⟨1, fun ω y k => ?_⟩
      have c : y σ = ω.y σ := by simpa only [clear, if_neg h] using congrFun k σ
      simp [c]
  choose M hM using this
  refine ind (P := fun g => ∃ (n : ℕ) (Q : (Emb p K → 𝒱.d) → R), ∀ (ω : AffinoidPoint K N) y, clear S y = clear S ω.y →
    (p : ℂ_[p]) ^ n * g ω = ∑ u, e ω (Q u) * gen s 𝒱 u 0 ω.w y) hg (fun n u m hm => ?_) ⟨0, 0, by simp⟩ ?_ ?_
  · obtain ⟨z, hz⟩ : ∃ z, ∀ ω, e ω z = ∏ σ, ∏ i, cc σ i ω ^ m σ i := ⟨∏ σ, ∏ i, x σ i ^ m σ i, fun ω => by
      simp only [map_prod, map_pow]
      refine Finset.prod_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ S
      exacts [by simp only [hx σ h], by simp [hm σ h]]⟩
    refine ⟨n, fun v => z * ∏ σ, M σ (u σ) (v σ), fun ω y k => ?_⟩
    have y0 (σ) : y σ 0 0 = ω.y σ 0 0 := by rw [← clear_zero (S := S) y, k, clear_zero]
    beta_reduce
    rw [mul_div_cancel₀ _ (prime_pow_ne_zero₅ n), gen_eq, ← hz]
    simp only [gen_zero_eq_weightPow_mul, tensorHighestVector_eq_mulVec 𝒱 _ (hM · ω y k), Matrix.mulVec, dotProduct, Finset.mul_sum, y0, map_mul, map_prod, Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, Matrix.map_apply]
    exact Finset.sum_congr rfl fun v _ => by ring
  · rintro a b ⟨n, Q, h⟩ ⟨n', Q', h'⟩
    refine ⟨n + n', fun u => (p : R) ^ n' * Q u + (p : R) ^ n * Q' u, fun ω y k => ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← h ω y k, ← h' ω y k]
    ring
  · rintro F a ⟨n, Q, h⟩
    obtain ⟨z, hz⟩ := hC F
    refine ⟨n, fun u => z * Q u, fun ω y k => ?_⟩
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, ← h ω y k, hz]
    ring

def col (ω : AffinoidPoint K N) (σ : Emb p K) (i : Fin N) : ℂ_[p] := cc σ i ω - if i = 0 then 1 else 0

theorem col_zero (ω : AffinoidPoint K N) (σ) : col ω σ 0 = 0 := by simp [col, cc, (y_spec ω σ).1]
theorem col_le (ω : AffinoidPoint K N) (σ i) : ‖col ω σ i‖ ≤ 1 := norm_sub_le_of_le₅ (cc_le σ i ω) (none_le i 0)

variable (K N) in
theorem exists_pt : ∃ h : ℕ, ∀ (S) (ω₀ : AffinoidPoint K N) (t : SeriesCoordinateIndex N S → ℂ_[p]) (y : Mats K N), (∀ i, ‖t i‖ ≤ (p : ℝ)⁻¹ ^ (h + 1)) → (∀ σ i j, ‖(y σ - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ (h + 1)) →
    ∃ ω : AffinoidPoint K N, ω.w = ω₀.w ∧ rat S ω.y = rat S ω₀.y + t ∧ clear S (fun σ => sh (col ω₀ σ) (y σ)) = clear S ω.y := by
  obtain ⟨h, sm⟩ := exists_small K
  refine ⟨h, fun S ω₀ t y ht hy => ?_⟩
  simp only [Matrix.sub_apply] at hy
  have y1 (σ) : ‖y σ 0 0‖ = 1 := eq_one (by simpa using (hy σ 0 0).trans_lt (inv_prime_pow_succ_lt_one p h))
  have y0 (σ) : y σ 0 0 ≠ 0 := norm_ne_zero_iff.1 ((y1 σ).trans_ne one_ne_zero)
  obtain ⟨d, hd⟩ : ∃ d : Emb p K → Fin N → ℂ_[p], ∀ σ i, d σ i = if k : σ ∈ S ∧ i ≠ 0 then t ⟨(σ, i), k⟩ - y σ i 0 / y σ 0 0 else 0 := ⟨_, fun _ _ => rfl⟩
  have dl (σ i) : ‖d σ i‖ ≤ (p : ℝ)⁻¹ ^ (h + 1) := by
    rw [hd]; split_ifs with k
    · exact norm_sub_le_of_le₅ (ht _) (by simpa [y1, k.2] using hy σ i 0)
    · simp
  let E : Mats K N := fun σ => .of fun i j => (y σ - 1) i j + col ω₀ σ i * (y σ - 1) 0 j + d σ i * y σ 0 j
  have El (σ i j) : ‖E σ i j‖ ≤ (p : ℝ)⁻¹ ^ h := (norm_add_le_of_le₉ (norm_add_le_of_le₉ (hy σ i j) (WeightCharacter.mul_le (col_le ω₀ σ i) (hy σ 0 j)))
    (nmul (dl σ i) (norm_le_of_norm_sub_le (none_le 0 j) (norm_sub_le_symm ((hy σ 0 j).trans (inv_prime_pow_le_one₂ p _)))))).trans (inv_prime_pow_anti p h.le_succ)
  have A : Lam E := ⟨fun σ i j => (El σ i j).trans (inv_prime_pow_le_one₂ p _), fun i => sm _ fun σ => El σ i 0⟩
  have B : Lam fun σ => .of fun i j => col ω₀ σ i * (1 : Matrix (Fin N) (Fin N) ℂ_[p]) 0 j :=
    ⟨fun σ i j => nmul (col_le ω₀ σ i) (none_le 0 j), fun i => by simp only [Matrix.of_apply, Matrix.one_apply_eq, mul_one]; exact cc_small ω₀ i⟩
  have e : ((A.add B).pt ω₀.le).y = fun σ => sh (col ω₀ σ + d σ) (y σ) := by
    ext σ i j
    simp only [Lam.pt, E, sh, Pi.add_apply, Pi.one_apply, Matrix.add_apply, Matrix.of_apply, Matrix.sub_apply]
    ring
  have z (σ) : (col ω₀ σ + d σ) 0 = 0 := by simp [col_zero, hd]
  refine ⟨(A.add B).pt ω₀.le, rfl, funext fun ⟨(σ, i), k⟩ => ?_, funext fun σ => ?_⟩
  · have := y0 σ
    simp only [e, rat, sh, Matrix.of_apply, z, zero_mul, add_zero]
    rw [Pi.add_apply, Pi.add_apply, hd, dif_pos k, col, if_neg k.2]
    change _ = cc σ i ω₀ + _
    field_simp; ring
  · simp only [e, clear]
    split_ifs with k
    · rw [clr_sh_eq_clr (z σ) (y0 σ), clr_sh_eq_clr (col_zero ω₀ σ) (y0 σ)]
    · rw [show d σ = 0 from funext fun i => by simp [hd, k], add_zero]

variable [HasQuad K] (K s 𝒱) (hp : 2 < p)
include hp

theorem form : ∃ k : ℕ, ∀ S, ∀ g ∈ polys (K := K) s 𝒱 S, ∃ (n : ℕ) (Q : (Emb p K → 𝒱.d) → MvPolynomial (SeriesCoordinateIndex N S) (NormalClosureIntegers K)[X]),
    (∀ (ω : AffinoidPoint K N) y, clear S y = clear S ω.y → (p : ℂ_[p]) ^ n * g ω = ∑ u, ev ω.w (rat S ω.y) (Q u) * gen s 𝒱 u 0 ω.w y) ∧
    ∀ ω₀ : AffinoidPoint K N, (∀ ω : AffinoidPoint K N, ω.w = ω₀.w → ‖g ω‖ ≤ 1) → ∀ t : SeriesCoordinateIndex N S → ℂ_[p], (∀ i, ‖t i‖ ≤ 1) →
      ∀ u, ‖(p : ℂ_[p]) ^ k * ev ω₀.w (fun i => rat S ω₀.y i + (p : ℂ_[p]) ^ k * t i) (Q u)‖ ≤ (p : ℝ)⁻¹ ^ n := by
  obtain ⟨h, pt⟩ := exists_pt (K := K) (N := N)
  obtain ⟨k, row, le⟩ := ((row_le K 𝒱 h).and (eventually_ge_atTop (h + 1))).exists
  refine ⟨k, fun S g hg => ?_⟩
  obtain ⟨n, Q, e⟩ := exists_form (fun ω => ev ω.w (rat S ω.y)) (fun i => ⟨_, fun _ => ev_X _ _ i⟩) (fun Q => ⟨_, fun _ => ev_C _ _ Q⟩) hg
  refine ⟨n, Q, e, fun ω₀ b t ht u => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : (Emb p K → 𝒱.d) → ℂ_[p], ∀ u, ev ω₀.w (fun i => rat S ω₀.y i + (p : ℂ_[p]) ^ k * t i) (Q u) = r u := ⟨_, fun _ => rfl⟩
  have inv : (𝒱.tens fun σ => 𝒱.ρ (sh (col ω₀ σ) 1)) * (𝒱.tens fun σ => 𝒱.ρ (sh (-col ω₀ σ) 1)) = 1 := by
    simp only [← map_mul, Pi.mul_def, sh_neg (col_zero ω₀ _), map_one, ← Pi.one_def]
  have key (v) := row v (r ᵥ* 𝒱.tens fun σ => 𝒱.ρ (sh (col ω₀ σ) 1)) ((p : ℝ)⁻¹ ^ n) fun x hx => by
    obtain ⟨ω, e1, e2, e3⟩ := pt S ω₀ (fun i => (p : ℂ_[p]) ^ k * t i) (mats x.val) (fun i => nmul ((norm_prime_pow_padicComplex₂ k).trans_le (inv_prime_pow_anti p le)) (ht i)) (mats_near hx)
    rw [← Matrix.dotProduct_mulVec, ← tensorHighestVector_eq_mulVec 𝒱 (y := mats x.val) (y' := fun σ => sh (col ω₀ σ) (mats x.val σ)) (fun σ => 𝒱.ρ (sh (col ω₀ σ) 1))
      fun σ => by rw [← highestVector_mul, ← sh_eq]]
    generalize (fun σ => sh (col ω₀ σ) (mats x.val σ)) = y at e3 ⊢
    have y0 (σ) : y σ 0 0 = ω.y σ 0 0 := by rw [← clear_zero (S := S) y, e3, clear_zero]
    have := nmul (norm_prime_pow_padicComplex₂ n).le (b ω e1)
    simp only [e ω y e3, e1, e2, Pi.add_def, hr, gen_zero_eq_weightPow_mul, y0, mul_left_comm (r _), ← Finset.mul_sum] at this
    rwa [norm_mul, norm_weightPow_prod_eq_one hp ω₀.le, one_mul] at this
  rw [hr, ← Matrix.vecMul_one r, ← inv, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct, Finset.mul_sum]
  refine norm_sum_le_of_forall_le₇ (by positivity) fun v _ => ?_
  rw [← mul_assoc]
  refine nmul (key v) (show ∏ σ, 𝒱.ρ (sh (-col ω₀ σ) 1) (v σ) (u σ) ∈ C.Rec.padicComplexIntegers₄ p from Subring.prod_mem _ fun σ _ => ρ_mem _ (fun i j => ?_) _ _)
  exact norm_add_le_of_le₉ (none_le i j) (nmul ((norm_neg _).trans_le (col_le ω₀ σ i)) (none_le 0 j))
end ArtinAllFields.EF.An.RatioSeries
