import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.ContractingDiagonal
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.LeastWeight
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.LocalModules
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.OrdinaryResolution
open ArtinSoluble.L ArtinSoluble.L.Loc Function Filter Matrix
variable {p N q : ℕ} [P : Fact p.Prime] [NeZero N] {L : PField p} [FiniteDimensional ℚ_[p] L] {n : Fin N → ℕ} {ϖ : Lˣ} (𝒱 : Weight N)
  {R W S : Type} [CommRing R] [AddCommGroup W] [Module R W] [Fintype S] {x y : GL (Fin N) L}

def tv (u : S → 𝒱.d) : R := ∏ σ, (𝒱.vec (u σ) : R)

theorem tens_mulVec_highestVector_of_blockTriangular [DecidableEq S] (g : S → Matrix _ _ R) (h : ∀ σ, (g σ).BlockTriangular id) :
    (𝒱.tens fun σ => 𝒱.ρ (g σ)) *ᵥ tv 𝒱 = (∏ i, (∏ σ, g σ i i) ^ 𝒱.hw i) • tv 𝒱 := funext fun u => by
  trans ∏ σ, hv 𝒱 (g σ) (u σ)
  · simp [hv, tv, Weight.tens, mulVec, dotProduct, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  · simp [fun σ => show hv 𝒱 (g σ) = _ from 𝒱.poly_vec R _ (h σ), tv, Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_comm (γ := S)]

theorem rho_mul (a : x ∈ intg L N) (b : y ∈ intg L N) : rho 𝒱 (x * y) = rho 𝒱 x * rho 𝒱 y := ext_iff_vecMul.2 fun v => by simpa using (isAct_rho 𝒱).mul x a y b v

theorem eps_tri (k : ℤ) (u : x.val.BlockTriangular id) : ∏ i, normUnitPart (x i i ^ (k + 𝒱.hw i)) = normUnitPart (x.val.det ^ k) * ∏ i, normUnitPart (x i i) ^ 𝒱.hw i := by
  obtain ⟨e, h⟩ : ∃ e : L →* NormalClosureIntegers L, normUnitPart = e := ⟨⟨⟨normUnitPart, normUnitPart_one⟩, normUnitPart_mul⟩, rfl⟩
  have ne (i) : x i i ≠ 0 := fun z => x.det_ne_zero ((det_of_upperTriangular u).trans (Finset.prod_eq_zero (Finset.mem_univ i) z))
  simp only [h, det_of_upperTriangular u, ← Finset.prod_zpow, zpow_add₀ (ne _), _root_.zpow_natCast, e.map_mul, e.map_pow, map_prod, Finset.prod_mul_distrib]

variable (q ϖ) in
structure NormalisedRowAction (γ : Geo (GL (Fin N) L) (Fin N)) (k : ℤ) (j : NormalClosureIntegers L →+* R) (a : Fin N → Rˣ) (m : ℤ) (A₀ : GL (Fin N) L → Module.End R W)
    (A : (Fin N → ℕ) → GL (Fin N) L → Module.End R W) (lam : W →ₗ[R] R) : Prop where
  mul : ∀ {n m x y}, x ∈ γ.D n → y ∈ γ.D m → A (n + m) (x * y) = A m y * A n x
  eq : ∀ {n x}, x ∈ γ.D n → A₀ x = (∏ i, (q ^ 𝒱.hw i * a i : R) ^ ord n i) • A n x
  hw : ∀ {n b}, b ∈ γ.D n → b.val.BlockTriangular id → (∀ i, ‖b i i‖ = ‖ϖ.val‖ ^ ord n i) →
    ∀ r, lam (A n b r) = (∏ i, j (normUnitPart (b i i ^ (k + 𝒱.hw i))) * ↑(a i ^ (-(ord n i : ℤ)))) * lam r
  onto : ∃ e, lam e = m
  inj : ∃ n e, ∀ r, (m : R) • A n (γ.t n) r = lam r • e

variable (h : IsUnif ϖ q)
include h

theorem q_eq : ∃ f, q = p ^ (f + 1) := (isUnif_of h.lt).imp fun _ k =>
  Nat.cast_injective ((eq_inv_of_mul_eq_one_left h.card).trans (eq_inv_of_mul_eq_one_left k.card).symm)

theorem q_ne : q ≠ 0 := Nat.cast_ne_zero.1 (left_ne_zero_of_mul_eq_one h.card)

theorem pow_le (n : ℕ) : ‖ϖ.val‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) ((h.lt _).2 le_rfl).le

theorem prod_integralEmbedding_eq {z : L} {n : ℕ} (e : ‖z‖ = ‖ϖ.val‖ ^ n) : ∏ σ, integralEmbedding σ z = q ^ n * normUnitPart z := by
  have a := Algebra.norm_eq_prod_embeddings ℚ_[p] (PadicAlgCl p) z
  have b : q ^ n * ‖Algebra.norm ℚ_[p] z‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), a, norm_prod, Finset.prod_eq_pow_card fun σ _ => (LocalCharacterWeights.norm_emb σ z).trans e, Finset.card_univ, AlgHom.card, pow_right_comm, ← mul_pow, h.card, one_pow]
  rw [Padic.norm_eq_zpow_neg_valuation (norm_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one b)), _root_.zpow_neg, ← div_eq_mul_inv] at b
  refine Subtype.ext ?_
  push_cast
  simp only [coe_integralEmbedding _ (e.trans_le (pow_le h n)), coe_normUnitPart, ← a]
  generalize Algebra.norm ℚ_[p] z = w at b
  have c : (p : ℚ) ^ w.valuation = q ^ n := Rat.cast_injective (α := ℝ) (by push_cast; exact (eq_of_div_eq_one b).symm)
  rw [show (p : ℚ_[p]) ^ w.valuation = q ^ n by simpa using congrArg (Rat.cast (K := ℚ_[p])) c, map_div₀, _root_.map_pow, _root_.map_natCast, mul_div_cancel₀ _ (by simp [q_ne h])]

theorem rho_tt (n : Fin N → ℕ) (s : ℕ) : ∃ Y : Matrix _ _ (NormalClosureIntegers L), rho 𝒱 (tt (s • n) ϖ) = (q : NormalClosureIntegers L) ^ (∑ i, ord (s • n) i * 𝒱.hw i) • Y ∧
    (StrictMono (ord n) → ∀ (R : Type) [CommRing R] (j : NormalClosureIntegers L →+* R), (∀ σ, j (integralEmbedding σ ϖ.val ^ s) = 0) → ∀ a b c, tv 𝒱 a * j (Y b c) = tv 𝒱 b * j (Y a c)) := by
  obtain ⟨Q, e, k⟩ := exists_cochar 𝒱 (ord_mono (n := n))
  have o (i) : ord (s • n) i = s * ord n i := (Finset.mul_sum ..).symm
  have d (σ) : (tt (s • n) ϖ).val.map (integralEmbedding σ) = diagonal fun i => (integralEmbedding σ ϖ.val ^ s) ^ ord n i := by
    rw [tt_val, diagonal_map (by simp [integralEmbedding])]
    refine congrArg _ (funext fun i => Subtype.ext ?_)
    rw [coe_integralEmbedding σ ((norm_pow ..).trans_le (pow_le h _)), ← pow_mul, o, Subring.coe_pow, coe_integralEmbedding σ ((h.lt _).2 le_rfl).le, _root_.map_pow]
  simp only [o, mul_assoc, ← Finset.mul_sum]
  generalize ∑ i, ord n i * 𝒱.hw i = m at e
  refine ⟨.of fun a b => normUnitPart ϖ.val ^ (s * m) * ∏ σ, (Q (a σ) (b σ)).eval₂ (Int.castRingHom _) (integralEmbedding σ ϖ.val ^ s), Matrix.ext fun a b => ?_, fun st R _ j z a b c => ?_⟩
  · simp only [rho, d, Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, e, Finset.prod_mul_distrib, Finset.prod_pow, prod_integralEmbedding_eq h (pow_one _).symm, Matrix.smul_apply, smul_eq_mul,
      pow_one, pow_mul, mul_pow, mul_assoc]
  · simp only [of_apply, j.map_mul, map_prod, Polynomial.hom_eval₂, z, Polynomial.eval₂_at_zero, eq_intCast]
    rw [mul_left_comm, mul_left_comm (tv 𝒱 b), tv, tv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun σ _ => by rw [← Int.cast_mul, k st, Int.cast_mul])

set_option maxHeartbeats 800000 in
theorem exists_lAct {γ : Geo (GL (Fin N) L) (Fin N)} (hJ : γ.J = iwahoriSubgroup₈ L N) (ht : ∀ n, γ.t n = tt n ϖ) : ∃ m ≠ 0, ∀ {R : Type} [CommRing R], IsNilpotent (p : R) →
    ∀ k (j : NormalClosureIntegers L →+* R) a, ∃ A lam, NormalisedRowAction q ϖ 𝒱 γ k j a m (LocalMonoidModule.rows 𝒱 k j).A A lam := by
  have iJ {x} (m : x ∈ γ.J) : x ∈ intg L N := mon_le (iwahori_le_monoid (hJ.le m))
  have it (n) : γ.t n ∈ intg L N := mem_integral_iff_norm_le_one.2 fun i j => by
    rw [ht, tt_val, diagonal_apply]; split_ifs; exacts [(norm_pow ..).trans_le (pow_le h _), by simp]
  have iD {n x} : x ∈ γ.D n → x ∈ intg L N := fun ⟨_, a, _, b, e⟩ => e ▸ mul_mem (mul_mem (iJ a) (it n)) (iJ b)
  have this (n x) : x ∈ γ.D n → ∃ Y : Matrix _ _ (NormalClosureIntegers L), rho 𝒱 x = (q : NormalClosureIntegers L) ^ (∑ i, ord n i * 𝒱.hw i) • Y := by
    rintro ⟨x, a, y, b, rfl⟩
    obtain ⟨Y, e, -⟩ := rho_tt 𝒱 h n 1
    rw [one_smul] at e
    exact ⟨_, by rw [rho_mul 𝒱 (mul_mem (iJ a) (it n)) (iJ b), rho_mul 𝒱 (iJ a) (it n), ht, e, Matrix.mul_smul, Matrix.smul_mul]⟩
  choose! Y hY using this
  have ne (e : ℕ) : (q : NormalClosureIntegers L) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (q_ne h))
  have un {n x Z} (m : x ∈ γ.D n) (e : rho 𝒱 x = (q : NormalClosureIntegers L) ^ (∑ i, ord n i * 𝒱.hw i) • Z) : Y n x = Z :=
    Matrix.ext fun a b => mul_left_cancel₀ (ne _) (congrFun₂ ((hY n x m).symm.trans e) a b)
  obtain ⟨v, v0⟩ : ∃ v : Emb p L → 𝒱.d, (tv 𝒱 v : ℤ) ≠ 0 := let ⟨v, n⟩ := ne_iff.1 𝒱.vec_ne; ⟨fun _ => v, Finset.prod_ne_zero_iff.2 fun _ _ => n⟩
  refine ⟨_, v0, fun {R} _ nil k j a => ?_⟩
  change ∃ A lam, NormalisedRowAction (W := (Emb p L → 𝒱.d) → R) q ϖ 𝒱 γ k j a _ (fun x => j (normUnitPart (x.val.det ^ k)) • ((rho 𝒱 x).map j).vecMulLinear) A lam
  obtain ⟨A, hA⟩ : ∃ A : (Fin N → ℕ) → GL (Fin N) L → Module.End R ((Emb p L → 𝒱.d) → R),
      ∀ n x r, A n x r = (j (normUnitPart (x.val.det ^ k)) * ∏ i, (a i)⁻¹.val ^ ord n i) • r ᵥ* (Y n x).map j :=
    ⟨fun n x => (j (normUnitPart (x.val.det ^ k)) * ∏ i, (a i)⁻¹.val ^ ord n i) • ((Y n x).map j).vecMulLinear, fun _ _ _ => rfl⟩
  obtain ⟨lam, hl⟩ : ∃ lam : ((Emb p L → 𝒱.d) → R) →ₗ[R] R, ∀ r, lam r = r ⬝ᵥ tv 𝒱 := ⟨Fintype.linearCombination R (tv 𝒱), fun _ => rfl⟩
  have cs : ((tv 𝒱 v : ℤ) : R) = tv 𝒱 v := Int.cast_prod ..
  refine ⟨A, lam, fun {n m x y} hx hy => LinearMap.ext fun r => ?_, fun {n x} m => LinearMap.ext fun r => ?_, fun {n b} m u d r => ?_, ⟨Pi.single v 1, by rw [hl, cs, single_one_dotProduct]⟩, ?_⟩
  · have := un (Z := Y n x * Y m y) (γ.mul le_rfl hx hy) (by
      rw [rho_mul 𝒱 (iD hx) (iD hy), hY _ _ hx, hY _ _ hy, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp only [ord_add, add_mul, Finset.sum_add_distrib, pow_add])
    simp only [Module.End.mul_apply, hA, this, Matrix.map_mul, smul_vecMul, vecMul_vecMul, smul_smul, Units.val_mul, det_mul, mul_zpow, normUnitPart_mul, j.map_mul, ord_add, pow_add, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, mul_comm]
  · simp only [LinearMap.smul_apply, hA, vecMulLinear_apply, hY n x m]
    rw [Matrix.map_smul' _ _ _ j.map_mul, vecMul_smul, smul_smul, smul_smul, mul_left_comm, ← Finset.prod_mul_distrib, j.map_pow, _root_.map_natCast]
    simp only [← mul_pow, Units.mul_inv_cancel_right, ← pow_mul', Finset.prod_pow_eq_pow_sum]
  · have e : rho 𝒱 b *ᵥ tv 𝒱 = _ := tens_mulVec_highestVector_of_blockTriangular 𝒱 (fun σ => b.val.map (integralEmbedding σ)) fun σ i j l => by simp [u l, integralEmbedding]
    simp only [hY n b m, smul_mulVec, map_apply, prod_integralEmbedding_eq h (d _), mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← smul_smul] at e
    have t (u : Emb p L → 𝒱.d) : j (tv 𝒱 u) = tv 𝒱 u := by simp only [tv, map_prod, _root_.map_intCast]
    have f : (Y n b).map j *ᵥ tv 𝒱 = j (∏ i, normUnitPart (b i i) ^ 𝒱.hw i) • tv 𝒱 := funext fun u => by
      simpa only [RingHom.map_mulVec, comp_def, t, Pi.smul_apply, smul_eq_mul, j.map_mul] using congrArg j (mul_left_cancel₀ (ne _) (congrFun e u))
    rw [hA, lam.map_smul, hl, hl, ← dotProduct_mulVec, f, dotProduct_smul, Finset.prod_mul_distrib, ← map_prod j, eps_tri 𝒱 k u, j.map_mul, smul_smul, smul_eq_mul, mul_right_comm (j _)]
    simp only [_root_.zpow_neg, _root_.zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  obtain ⟨c, nil⟩ := nil
  obtain ⟨s, lt⟩ := exists_pow_lt_of_lt_one (x := (p : ℝ)⁻¹ ^ c) (by have := P.out.pos; positivity) ((h.lt _).2 le_rfl)
  obtain ⟨Z, e, z⟩ := rho_tt 𝒱 h (fun _ => 1) s
  replace z := z (fun i j l => by simpa [ord_const]) R j fun σ => by
    have : (p : NormalClosureIntegers L) ^ c ∣ integralEmbedding σ ϖ.val ^ s := by
      rw [WeightCharacter.dvd_iff, WeightCharacter.norm_p_pow, Subring.coe_pow, coe_integralEmbedding σ ((h.lt _).2 le_rfl).le, norm_pow, LocalCharacterWeights.norm_emb]; exact lt.le
    simpa only [j.map_pow, _root_.map_natCast, nil, zero_dvd_iff] using map_dvd j this
  generalize s • (fun _ : Fin N => 1) = n at e
  rw [← ht] at e
  refine ⟨n, (j (normUnitPart ((γ.t n).val.det ^ k)) * ∏ i, (a i)⁻¹.val ^ ord n i) • fun c => j (Z v c), fun r => ?_⟩
  rw [hA, un (γ.t_mem n) e, cs, smul_comm, smul_comm (lam r), hl]
  refine congrArg _ (funext fun c => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, map_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [mul_left_comm, z, mul_assoc]

end ArtinAllFields.EF.An.OrdinaryResolution
