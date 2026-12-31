import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.BorelVector.Weights

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelVectorSpherical₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sum_left (hiwa : LocalIwasawaDecomposition₃) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ) (b : GL (Fin n) (kv v) ⧸ KO v n)
    (g x : GL (Fin n) (kv v)) (hx : x ∈ KO v n) :
    ∑ᶠ h ∈ MulAction.orbit (KO v n) b, om hiwa hϖ z (g * x * h.out) =
      ∑ᶠ h ∈ MulAction.orbit (KO v n) b, om hiwa hϖ z (g * h.out) := by
  let x' : KO v n := ⟨x, hx⟩
  refine finsum_mem_eq_of_bijOn (fun h => x' • h) ⟨?_, ?_, ?_⟩ fun h _ => ?_
  · rintro _ ⟨κ, rfl⟩
    exact ⟨x' * κ, mul_smul _ _ _⟩
  · intro h _ h' _ e
    exact MulAction.injective x' e
  · intro h hh
    refine ⟨x'⁻¹ • h, ?_, smul_inv_smul x' h⟩
    obtain ⟨κ, rfl⟩ := hh
    exact ⟨x'⁻¹ * κ, mul_smul _ _ _⟩
  · have e : x' • h = ((x * h.out : GL (Fin n) (kv v)) : GL (Fin n) (kv v) ⧸ KO v n) := by
      conv_lhs => rw [← QuotientGroup.out_eq' h]
      rfl
    show om hiwa hϖ z (g * x * h.out) = om hiwa hϖ z (g * (x' • h).out)
    rw [e, borelVector_mul_quotient_out, mul_assoc]

theorem sum_T (hq : 0 < q v) (hiwa : LocalIwasawaDecomposition₃) (hcos : St_cos) {ϖ : (kv v)ˣ} (hϖ : Unif v ϖ) (z : Fin n → ℂ)
    (hz : ∀ i, z i ≠ 0) {i : ℕ} (hi : i ≤ n) (y : GL (Fin n) (kv v)) (hy : Uni y) (l : Fin n → ℤ) :
    ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n),
        om hiwa hϖ z (y * dg (fun j => ϖ ^ l j) * h.out) =
      (√(q v) : ℂ) ^ (i * (n - i)) * (Finset.univ.val.map z).esymm i * wt v z l := by
  obtain ⟨U, hU, hbij⟩ := hcos k v n i ϖ hϖ hi
  set Q : ℂ := ((√(q v) : ℝ) : ℂ) with hQ
  have hQ0 : Q ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  have hQ2 : Q ^ 2 = ((q v : ℝ) : ℂ) := by rw [hQ, ← Complex.ofReal_pow, Real.sq_sqrt hq.le]
  let D : Finset (Fin n) → GL (Fin n) (kv v) := fun I => dg fun j => if j ∈ I then ϖ else 1
  let T : (Fin n → ℤ) → GL (Fin n) (kv v) := fun l => dg fun j => ϖ ^ l j
  have hTD : ∀ I, T l * D I = T (l + fun j => if j ∈ I then 1 else 0) := fun I => by
    simp only [T, D]
    rw [← ShintaniRecursionProof.diagonalUnits_mul₆]
    congr 1
    funext j
    simp only [Pi.mul_apply, Pi.add_apply]
    split_ifs
    · rw [_root_.zpow_add_one]
    · rw [add_zero, mul_one]
  let r : Finset (Finset (Fin n) × GL (Fin n) (kv v)) :=
    ((Finset.powersetCard i Finset.univ) ×ˢ (Finset.univ.biUnion U)).filter fun x => x.2 ∈ U x.1
  have hr : ∀ p : Finset (Fin n) × GL (Fin n) (kv v),
      p ∈ r ↔ p.1 ∈ Finset.powersetCard i Finset.univ ∧ p.2 ∈ U p.1 := fun p => by
    simp only [r, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p.1, h.2⟩, h.2⟩⟩
  have hS : {x : Finset (Fin n) × GL (Fin n) (kv v) | x.1.card = i ∧ x.2 ∈ U x.1} = ↑r := by
    ext p
    simp [hr, Finset.mem_powersetCard]
  have hu : ∀ I, ∀ u ∈ U I, om hiwa hϖ z (y * T l * (u * D I)) = wt v z (l + fun j => if j ∈ I then 1 else 0) :=
    fun I u hu => by
      have hyu : Uni (y * (T l * u * (T l)⁻¹)) := LocalIwasawaDecomposition.uni_mul hy (ShintaniRecursionProof.unipotent_diagonal_conj₄ _ ((hU I).2 u hu).2)
      have e : y * T l * (u * D I) = y * (T l * u * (T l)⁻¹) * T (l + fun j => if j ∈ I then 1 else 0) * 1 := by
        rw [← hTD]
        simp only [mul_assoc, inv_mul_cancel_left, mul_one]
      rw [e, borelVector_iwasawa_eq_weight hiwa hϖ z _ hyu (one_mem _)]
  have h1 : ∑ᶠ h ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n), om hiwa hϖ z (y * T l * h.out) =
      ∑ I ∈ Finset.powersetCard i Finset.univ,
        ((q v : ℝ) : ℂ) ^ (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card *
          wt v z (l + fun j => if j ∈ I then 1 else 0) := by
    rw [← finsum_mem_eq_of_bijOn _ hbij (f := fun x => om hiwa hϖ z (y * T l * (x.2 * D x.1))), hS,
      finsum_mem_coe_finset, Finset.sum_finset_product r _ _ hr]
    · refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_congr rfl (hu I), Finset.sum_const, nsmul_eq_mul]
      congr 1
      have := (hU I).1
      rw [← Complex.ofReal_pow, ← this]
      simp
    · intro x _
      exact (borelVector_mul_quotient_out hiwa hϖ z _ _).symm
  have hkey : ∀ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
      ((q v : ℝ) : ℂ) ^ (Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card *
        Q ^ (-twoRhoPairing (fun j : Fin n => if j ∈ I then (1 : ℤ) else 0)) = Q ^ (i * (n - i)) := fun I hI => by
    have hc : I.card = i := (Finset.mem_powersetCard.1 hI).2
    have e := ShintaniRecursionProof.comb I
    rw [hc] at e
    rw [← hQ2, ← pow_mul, ← zpow_natCast, ← zpow_natCast Q (i * (n - i)), ← zpow_add₀ hQ0]
    congr 1
    push_cast [Nat.cast_sub hi]
    linarith
  show _ = Q ^ (i * (n - i)) * _ * _
  rw [h1, Finset.esymm_map_val, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [wt_add hz hq, wt_one z hq I, ← hkey I hI]
  ring

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → LocalSphericalIntegrals.LocalHaarMeasureProperties → LocalSphericalIntegrals.BorelVectorSpherical := by
  intro hq1 _ _ hcos hiwa _ k _ _ v n ϖ z hϖ hz
  have hq : 0 < q v := lt_of_lt_of_le (by norm_num) ((hq1 k).1 v)
  refine ⟨om hiwa hϖ z, Bor_om hiwa hϖ z, borelVector_mul_integralGL hiwa hϖ z, fun i hi g => ?_⟩
  obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, -⟩ := hiwa k v n ϖ hϖ g
  rw [sum_left hiwa hϖ z _ _ _ hx, borelVector_iwasawa_eq_weight hiwa hϖ z l hy hx]
  exact sum_T hq hiwa hcos hϖ z hz hi y hy l

end GeneralLinearForms.Proofs₂.BorelVectorSpherical₂
