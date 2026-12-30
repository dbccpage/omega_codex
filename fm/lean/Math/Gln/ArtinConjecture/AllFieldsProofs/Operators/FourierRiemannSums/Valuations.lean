import Mathlib
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.GridSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {K : Type} [Field K] [NumberField K] {j : ℕ}

theorem not_mem_of_coprime {w : HeightOneSpectrum (𝓞 K)} {n : ℕ} (hc : Nat.Coprime n j)
    (hw : (j : 𝓞 K) ∈ w.asIdeal) : (n : 𝓞 K) ∉ w.asIdeal := by
  intro hn
  obtain ⟨u, v, e⟩ := (Nat.isCoprime_iff_coprime.2 hc)
  have e' : (u : 𝓞 K) * (n : 𝓞 K) + (v : 𝓞 K) * (j : 𝓞 K) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) e
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e' ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hn) (w.asIdeal.mul_mem_left _ hw)))

theorem val_nat_eq_one (hj : j.Prime) {w : HeightOneSpectrum (𝓞 K)} (hw : (j : 𝓞 K) ∈ w.asIdeal) {n : ℕ}
    (hn : ¬ j ∣ n) : w.valuation K (n : K) = 1 := by
  have hc : Nat.Coprime n j := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hj).2 hn))
  have h1 := w.valuation_le_one (K := K) (n : 𝓞 K)
  have h2 := mt (w.valuation_lt_one_iff_mem (K := K) (n : 𝓞 K)).1 (not_mem_of_coprime hc hw)
  push_cast at h1 h2
  exact le_antisymm h1 (not_lt.1 h2)

theorem val_nat_pow (hj : j.Prime) {w : HeightOneSpectrum (𝓞 K)} (hw : (j : 𝓞 K) ∈ w.asIdeal) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, w.valuation K (n : K) = w.valuation K (j : K) ^ e := by
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn j hj.ne_one
  refine ⟨e, ?_⟩
  push_cast
  rw [map_mul, map_pow, val_nat_eq_one hj hw hu, mul_one]

theorem val_jInt_le (hj : j.Prime) {w : HeightOneSpectrum (𝓞 K)} (hw : (j : 𝓞 K) ∈ w.asIdeal) {m : ℕ} {y : ℚ}
    (h : JInt j m y) : w.valuation K (y : K) ≤ w.valuation K (j : K) ^ m := by
  obtain ⟨a, b, hb, e⟩ := h
  have e' : (y : K) * (b : K) = (j : K) ^ m * (a : K) := by exact_mod_cast congrArg (Rat.cast : ℚ → K) e
  have hvb := val_nat_eq_one (K := K) hj hw hb
  have hva : w.valuation K (a : K) ≤ 1 := by
    have := w.valuation_le_one (K := K) (a : 𝓞 K)
    simpa using this
  have := congrArg (w.valuation K) e'
  rw [map_mul, map_mul, hvb, mul_one, map_pow] at this
  rw [this]
  exact mul_le_of_le_one_right' hva

theorem exists_den (hj : j.Prime) {x : K} (hx : ∀ w : HeightOneSpectrum (𝓞 K), (j : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ D : ℕ, ¬ j ∣ D ∧ ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = D * x := by
  let I : Ideal (𝓞 K) :=
    { carrier := {r | ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K r * x}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {r s} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, ha, hb, add_mul]⟩
      smul_mem' := fun c {r} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, ha, mul_assoc]⟩ }
  have hj0 : (j : 𝓞 K) ≠ 0 := by exact_mod_cast hj.ne_zero
  have top : I ⊔ Ideal.span {(j : 𝓞 K)} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ hne
    have hjM : (j : 𝓞 K) ∈ M := le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    let w : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, fun h => hj0 (by rw [h] at hjM; exact hjM)⟩
    obtain ⟨r, hr, hm⟩ := ArtinSoluble.Z.K.Ad.away (k := K) (w := w) (x := fun _ : Unit => algebraMap K (ArtinSoluble.Z.K.Af K) x)
      (fun _ => by rw [ArtinSoluble.Z.K.Ad.val_alg]; exact hx w hjM)
    have := hm ()
    rw [← map_mul] at this
    obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem this
    exact hr (le (Ideal.mem_sup_left ⟨a, ha⟩))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (top ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ I ⊔ Ideal.span {(j : 𝓞 K)})
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  obtain ⟨a', ha'⟩ := ha
  have hmem : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : 𝓞 K) ∈ Ideal.span {a} := Ideal.absNorm_mem _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨Ideal.absNorm (Ideal.span {a}), ?_, d * a', ?_⟩
  · rw [Ideal.absNorm_span_singleton]
    intro hdv
    have h1 : a = (1 : ℤ) + (j : 𝓞 K) * (-c) := by push_cast; rw [← e]; ring
    refine norm_not_dvd hj (n := 1) (c := -c) (by exact_mod_cast hj.not_dvd_one) ?_
    rw [← h1]
    exact Int.natCast_dvd.2 hdv
  · rw [map_mul, ha', ← mul_assoc, ← map_mul, hd, map_natCast]
where
  norm_not_dvd (hj : j.Prime) {n : ℤ} {c : 𝓞 K} (hn : ¬ (j : ℤ) ∣ n) :
      ¬ (j : ℤ) ∣ Algebra.norm ℤ ((n : 𝓞 K) + (j : 𝓞 K) * c) := by
    haveI : Fact j.Prime := ⟨hj⟩
    intro h
    let b := RingOfIntegers.basis K
    let f := Int.castRingHom (ZMod j)
    have h0 : f (Algebra.norm ℤ ((n : 𝓞 K) + (j : 𝓞 K) * c)) = 0 := by
      simpa [f] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ j).2 h
    rw [Algebra.norm_eq_matrix_det b, RingHom.map_det] at h0
    have hM : f.mapMatrix (Algebra.leftMulMatrix b ((n : 𝓞 K) + (j : 𝓞 K) * c)) = Matrix.diagonal fun _ => (n : ZMod j) := by
      rw [map_add, map_mul, map_intCast, map_natCast]
      ext r s
      simp [f, Matrix.diagonal_apply, Matrix.intCast_apply, Matrix.natCast_apply, Matrix.mul_apply]
    rw [hM, Matrix.det_diagonal, Finset.prod_const] at h0
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ j).1 (pow_eq_zero_iff'.1 h0).1)

theorem coord_jInt (hj : j.Prime) {x : K} (hx : ∀ w : HeightOneSpectrum (𝓞 K), (j : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1)
    (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : JInt j 0 ((integralBasis K).repr x i) := by
  obtain ⟨D, hD, a, ha⟩ := exists_den hj hx
  refine ⟨(RingOfIntegers.basis K).repr a i, D, hD, ?_⟩
  have h1 := integralBasis_repr_apply K a i
  have h2 : algebraMap (𝓞 K) K a = (D : ℚ) • x := by rw [ha, Rat.smul_def]; simp
  have h3 : (integralBasis K).repr (algebraMap (𝓞 K) K a) i = (D : ℚ) * (integralBasis K).repr x i := by
    rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [pow_zero, one_mul]
  rw [mul_comm, ← h3]
  simpa using h1

theorem padicValRat_norm_eq (hj : j.Prime) {x x' : K} (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : ∀ w : HeightOneSpectrum (𝓞 K), (j : 𝓞 K) ∈ w.asIdeal → w.valuation K (x' - x) ≤ w.valuation K (j : K) * w.valuation K x) :
    padicValRat j (Algebra.norm ℚ x') = padicValRat j (Algebra.norm ℚ x) := by
  haveI : Fact j.Prime := ⟨hj⟩
  have hjK : (j : K) ≠ 0 := by exact_mod_cast hj.ne_zero
  set t := (x' - x) / x with ht
  have hxt : x' = x * (1 + t) := by rw [ht]; field_simp; ring
  have h1t : 1 + t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hxt; exact hx' hxt
  obtain ⟨D, hD, a, ha⟩ := exists_den (K := K) hj (x := t / j) fun w hw => by
    have hv := h w hw
    have hvx : w.valuation K x ≠ 0 := (map_ne_zero _).2 hx
    have hvj : w.valuation K (j : K) ≠ 0 := (map_ne_zero _).2 hjK
    rw [ht, map_div₀, map_div₀, div_div]
    rw [div_le_one₀ (zero_lt_iff.2 (mul_ne_zero hvx hvj))]
    rwa [mul_comm]
  have hy : algebraMap (𝓞 K) K (((D : ℤ) : 𝓞 K) + (j : 𝓞 K) * a) = (D : K) * (1 + t) := by
    rw [map_add, map_mul, ha, map_intCast, map_natCast]; push_cast; field_simp
  have hnd := exists_den.norm_not_dvd (K := K) hj (n := D) (c := a) (by exact_mod_cast hD)
  have hN : Algebra.norm ℚ ((D : K) * (1 + t)) = (D : ℚ) ^ Module.finrank ℚ K * Algebra.norm ℚ (1 + t) := by
    rw [map_mul, show (D : K) = algebraMap ℚ K (D : ℚ) by simp, Algebra.norm_algebraMap]
  have hN' : Algebra.norm ℚ ((D : K) * (1 + t)) = ((Algebra.norm ℤ (((D : ℤ) : 𝓞 K) + (j : 𝓞 K) * a) : ℤ) : ℚ) := by
    rw [← hy]; exact (Algebra.coe_norm_int _).symm
  have hD0 : (D : ℚ) ≠ 0 := by
    have : D ≠ 0 := by rintro rfl; exact hD (dvd_zero j)
    exact_mod_cast this
  have hn1 : Algebra.norm ℚ (1 + t) ≠ 0 := (Algebra.norm_ne_zero_iff).2 h1t
  have hnx : Algebra.norm ℚ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have v1 : padicValRat j (Algebra.norm ℚ (1 + t)) = 0 := by
    have e1 : padicValRat j ((D : ℚ) ^ Module.finrank ℚ K * Algebra.norm ℚ (1 + t)) = 0 := by
      rw [← hN, hN', padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnd]; rfl
    rw [padicValRat.mul (pow_ne_zero _ hD0) hn1, padicValRat.pow (q := (D : ℚ))] at e1
    have e2 : padicValRat j (D : ℚ) = 0 := by
      rw [padicValRat.of_nat]; exact_mod_cast padicValNat.eq_zero_of_not_dvd hD
    rw [e2, mul_zero, zero_add] at e1
    exact e1
  rw [hxt, map_mul, padicValRat.mul hnx hn1, v1, add_zero]

theorem exists_place_above (hj : j.Prime) : ∃ w : HeightOneSpectrum (𝓞 K), (j : 𝓞 K) ∈ w.asIdeal := by
  have hj0 : (j : 𝓞 K) ≠ 0 := by exact_mod_cast hj.ne_zero
  have hne : Ideal.span {(j : 𝓞 K)} ≠ ⊤ := by
    intro h
    have h1 := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton] at h1
    have h2 : Algebra.norm ℤ (j : 𝓞 K) = (j : ℤ) ^ Module.finrank ℤ (𝓞 K) := by
      rw [show (j : 𝓞 K) = algebraMap ℤ (𝓞 K) (j : ℤ) by simp, Algebra.norm_algebraMap]
    rw [h2, Int.natAbs_pow, Int.natAbs_natCast] at h1
    rcases Nat.pow_eq_one.1 h1 with h3 | h3
    · exact hj.ne_one h3
    · exact (Module.finrank_pos (R := ℤ) (M := 𝓞 K)).ne' h3
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ hne
  have hjM : (j : 𝓞 K) ∈ M := le (Ideal.mem_span_singleton_self _)
  exact ⟨⟨M, hM.isPrime, fun h => hj0 (by rw [h] at hjM; exact hjM)⟩, hjM⟩

end ArtinAllFieldsProofs.AdelicMatrixGridSums
