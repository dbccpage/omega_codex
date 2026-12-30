import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.MinorsModIdeal

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T

theorem rankDrop_det_le {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (x y : n → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ Real.exp (x i + y j)) :
    ‖M.det‖ ≤ ((card n).factorial : ℝ) * Real.exp (∑ i, x i + ∑ j, y j) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤
      Real.exp (∑ i, x i + ∑ j, y j) := by
    intro σ
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ∏ i, ‖M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, norm_prod]
    rw [h1]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, Real.exp (x (σ i) + y i) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => h _ _)
      _ = Real.exp (∑ i, x i + ∑ j, y j) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ x]
  calc ∑ σ : Equiv.Perm n, ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖
      ≤ ∑ _σ : Equiv.Perm n, Real.exp (∑ i, x i + ∑ j, y j) :=
        Finset.sum_le_sum (fun σ _ => key σ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem rank_add_rank_le_rank_mul_add_card {K m n o : Type} [Field K] [Fintype m] [Fintype n] [Fintype o]
    (A : Matrix m n K) (B : Matrix n o K) : A.rank + B.rank ≤ (A * B).rank + card n := by
  classical
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  have h1 := LinearMap.finrank_range_add_finrank_ker
    (A.mulVecLin.domRestrict (LinearMap.range B.mulVecLin))
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [LinearMap.range_domRestrict] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have h3 : Module.finrank K (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range B.mulVecLin)))
      ≤ Module.finrank K (LinearMap.ker A.mulVecLin) := by
    rw [(Submodule.equivMapOfInjective (LinearMap.range B.mulVecLin).subtype
      Subtype.val_injective _).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa [LinearMap.mem_ker] using hx
  omega

theorem three_mul_card_le_four_mul_rank_gram {G : Type} [Group G] [Fintype G] (V : Vals G) :
    3 * card G ≤ 4 * (V.Hᵀ * V.H).rank := by
  have h1 := rank_add_rank_le_rank_mul_add_card V.Hᵀ V.H
  rw [Matrix.rank_transpose] at h1
  have h2 := V.rank
  have h3 : V.H.rank ≤ card G := Matrix.rank_le_card_width V.H
  omega

theorem rank_le_rank_map_ringHom {k k' κ ι : Type} [Field k] [Field k'] [Fintype κ] [Fintype ι]
    (f : k →+* k') (A : Matrix κ ι k) : A.rank ≤ (A.map f).rank := by
  classical
  obtain ⟨a, b, hab⟩ := exists_minor A
  have e1 : ((A.map f).submatrix a b).det = f (A.submatrix a b).det := by
    rw [RingHom.map_det]; rfl
  have h1 : ((A.map f).submatrix a b).det ≠ 0 := by
    rw [e1]; exact (map_ne_zero f).mpr hab
  have h2 := Matrix.rank_of_det_ne_zero h1
  rw [Fintype.card_fin] at h2
  calc A.rank = ((A.map f).submatrix a b).rank := h2.symm
    _ ≤ (A.map f).rank := Matrix.rank_submatrix_le _ _ _

theorem rankModIdeal_submatrix_le {R κ ι μ ν : Type} [CommRing R] [Fintype ι] [Fintype ν] (I : Ideal R)
    (hI : I.IsMaximal) (A : Matrix κ ι R) (a : μ → κ) (b : ν → ι) :
    rkI I (A.submatrix a b) ≤ rkI I A := by
  haveI := hI
  letI := Ideal.Quotient.field I
  exact Matrix.rank_submatrix_le (A.map (Ideal.Quotient.mk I)) a b

theorem rankModIdeal_submatrix_le_rank_zmod {κ ι μ ν : Type} [Fintype κ] [Fintype ι] [Fintype μ] [Fintype ν]
    (p : ℕ) (hp : p.Prime) (A : Matrix κ ι ℤ) (a : μ → κ) (b : ν → ι) :
    rkI (Ideal.span {(p : ℤ)}) (A.submatrix a b) ≤ (A.map (Int.cast : ℤ → ZMod p)).rank := by
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  letI := Ideal.Quotient.field (Ideal.span {(p : ℤ)})
  haveI := Fact.mk hp
  have e1 : ((A.submatrix a b).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))).map
      (Int.quotientSpanNatEquivZMod p).toRingHom = (A.map (Int.cast : ℤ → ZMod p)).submatrix a b := by
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [eq_intCast (Ideal.Quotient.mk _), map_intCast]
  calc rkI (Ideal.span {(p : ℤ)}) (A.submatrix a b)
      ≤ (((A.submatrix a b).map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))).map
          (Int.quotientSpanNatEquivZMod p).toRingHom).rank :=
        rank_le_rank_map_ringHom (Int.quotientSpanNatEquivZMod p).toRingHom _
    _ = ((A.map (Int.cast : ℤ → ZMod p)).submatrix a b).rank := by rw [e1]
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _

theorem sum_embedding_le_sum_of_nonneg {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (f : β → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ i, f (e i) ≤ ∑ x, f x := by
  classical
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)

theorem drop {L ι κ : Type} [Field L] [NumberField L] [Fintype ι] [Fintype κ] (A : Matrix κ ι (𝓞 L)) (u : κ → ℝ) (w : ι → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hw : ∀ b, 0 ≤ w b) (h : ∀ a b (σ : L →+* ℂ), ‖σ (A a b)‖ ≤ Real.exp (u a + w b))
    (Q : Finset (Ideal (𝓞 L))) (hQ : ∀ I ∈ Q, I.IsMaximal) :
    ∑ I ∈ Q, Real.log (Nat.card (𝓞 L ⧸ I)) / Module.finrank ℚ L * (((A.map (algebraMap (𝓞 L) L)).rank : ℝ) - rkI I A) ≤
      ∑ a, u a + ∑ b, w b + card ι * Real.log (card ι) := by
  classical
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨a, b, hab⟩ := exists_minor (A.map (algebraMap (𝓞 L) L))
  have hδL : algebraMap (𝓞 L) L (A.submatrix a b).det
      = ((A.map (algebraMap (𝓞 L) L)).submatrix a b).det := by
    rw [RingHom.map_det]; rfl
  have hδ : (A.submatrix a b).det ≠ 0 := by
    intro h0; apply hab; rw [← hδL, h0, map_zero]
  have hmem : ∀ I ∈ Q, (A.submatrix a b).det ∈ I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A) := by
    intro I hI
    have h1 := det_mem I (hQ I hI) (A.submatrix a b)
    rw [Fintype.card_fin] at h1
    exact Ideal.pow_le_pow_right (Nat.sub_le_sub_left (rankModIdeal_submatrix_le I (hQ I hI) A a b) _) h1
  have hne : ∀ I ∈ Q, I ≠ ⊥ := fun I hI =>
    Ring.ne_bot_of_isMaximal_of_not_isField (hQ I hI) (NumberField.RingOfIntegers.not_isField (K := L))
  have hprod : (∏ I ∈ Q, I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A)) ∣
      Ideal.span {(A.submatrix a b).det} := by
    have e1 := IsDedekindDomain.inf_pow_eq_prod_of_prime Q (fun I => I)
      (fun I => (A.map (algebraMap (𝓞 L) L)).rank - rkI I A)
      (fun I hI => Ideal.prime_of_isPrime (hne I hI) (hQ I hI).isPrime)
      (fun _ _ _ _ hij => hij)
    rw [Ideal.dvd_iff_le, ← e1]
    exact Finset.le_inf (fun I hI => (Ideal.span_singleton_le_iff_mem _).mpr (hmem I hI))
  have hNpos : ∀ I ∈ Q, 0 < Ideal.absNorm I := fun I hI =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hne I hI)
  have hle : (∏ I ∈ Q, Ideal.absNorm I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A)) ≤
      Ideal.absNorm (Ideal.span {(A.submatrix a b).det}) := by
    apply Nat.le_of_dvd
    · apply Nat.pos_of_ne_zero
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hδ
    · have := map_dvd Ideal.absNorm hprod
      simpa only [map_prod, map_pow] using this
  have hspan : (Ideal.absNorm (Ideal.span {(A.submatrix a b).det}) : ℝ) =
      ∏ σ : L →ₐ[ℚ] ℂ, ‖σ ((A.submatrix a b).det : L)‖ := by
    rw [Ideal.absNorm_span_singleton, ← norm_prod, ← Algebra.norm_eq_prod_embeddings,
      ← Algebra.coe_norm_int, eq_ratCast, Rat.cast_intCast, Complex.norm_intCast, Nat.cast_natAbs,
      Int.cast_abs]
  have hσ : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ ((A.submatrix a b).det : L)‖ ≤
      (((A.map (algebraMap (𝓞 L) L)).rank).factorial : ℝ) * Real.exp (∑ a, u a + ∑ b, w b) := by
    intro σ
    let f : 𝓞 L →+* ℂ := (σ.toRingHom).comp (algebraMap (𝓞 L) L)
    have e1 : σ ((A.submatrix a b).det : L) = ((A.submatrix a b).map f).det := by
      exact RingHom.map_det f (A.submatrix a b)
    rw [e1]
    refine (rankDrop_det_le ((A.submatrix a b).map f) (fun i => u (a i)) (fun j => w (b j))
      (fun i j => h _ _ σ.toRingHom)).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add (sum_embedding_le_sum_of_nonneg a u hu) (sum_embedding_le_sum_of_nonneg b w hw))) (Nat.cast_nonneg _)
  have hd : Fintype.card (L →ₐ[ℚ] ℂ) = Module.finrank ℚ L := AlgHom.card ℚ L ℂ
  have hbound : (∏ I ∈ Q, (Ideal.absNorm I : ℝ) ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A)) ≤
      ((((A.map (algebraMap (𝓞 L) L)).rank).factorial : ℝ) * Real.exp (∑ a, u a + ∑ b, w b)) ^
        Module.finrank ℚ L := by
    have h1 : ((∏ I ∈ Q, Ideal.absNorm I ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A) : ℕ) : ℝ)
        ≤ (Ideal.absNorm (Ideal.span {(A.submatrix a b).det}) : ℝ) := by exact_mod_cast hle
    push_cast at h1
    rw [hspan] at h1
    refine h1.trans ?_
    rw [← hd, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hσ σ)
  have hdpos : (0:ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have hlog : ∑ I ∈ Q, (((A.map (algebraMap (𝓞 L) L)).rank - rkI I A : ℕ) : ℝ) *
      Real.log (Ideal.absNorm I) ≤ Module.finrank ℚ L *
        (Real.log (((A.map (algebraMap (𝓞 L) L)).rank).factorial) + (∑ a, u a + ∑ b, w b)) := by
    have hpos : 0 < ∏ I ∈ Q, (Ideal.absNorm I : ℝ) ^ ((A.map (algebraMap (𝓞 L) L)).rank - rkI I A) :=
      Finset.prod_pos (fun I hI => pow_pos (Nat.cast_pos.mpr (hNpos I hI)) _)
    have := Real.log_le_log hpos hbound
    rw [Real.log_prod (fun I hI => (pow_pos (Nat.cast_pos.mpr (hNpos I hI)) _).ne')] at this
    simp only [Real.log_pow] at this
    rw [Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (Real.exp_pos _).ne',
      Real.log_exp] at this
    exact this
  have hc : (A.map (algebraMap (𝓞 L) L)).rank ≤ card ι := Matrix.rank_le_card_width _
  have hfac : Real.log (((A.map (algebraMap (𝓞 L) L)).rank).factorial) ≤ card ι * Real.log (card ι) := by
    have h1 : (((A.map (algebraMap (𝓞 L) L)).rank).factorial : ℝ) ≤
        (card ι : ℝ) ^ (A.map (algebraMap (𝓞 L) L)).rank := by
      exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hc _)
    calc Real.log (((A.map (algebraMap (𝓞 L) L)).rank).factorial)
        ≤ Real.log ((card ι : ℝ) ^ (A.map (algebraMap (𝓞 L) L)).rank) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) h1
      _ = (A.map (algebraMap (𝓞 L) L)).rank * Real.log (card ι) := Real.log_pow _ _
      _ ≤ card ι * Real.log (card ι) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_natCast_nonneg _)
  have hsum : ∑ I ∈ Q, Real.log (Nat.card (𝓞 L ⧸ I)) / Module.finrank ℚ L *
      (((A.map (algebraMap (𝓞 L) L)).rank : ℝ) - rkI I A) =
      (∑ I ∈ Q, (((A.map (algebraMap (𝓞 L) L)).rank - rkI I A : ℕ) : ℝ) *
        Real.log (Ideal.absNorm I)) / Module.finrank ℚ L := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Nat.cast_sub (rankModIdeal_le_rank_map (algebraMap (𝓞 L) L) hinj I (hQ I hI) A), Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
    ring
  rw [hsum, div_le_iff₀ hdpos]
  nlinarith [hlog, hfac, mul_le_mul_of_nonneg_left hfac hdpos.le]

theorem Vals.sum_log_rankDropPrimes_le {G : Type} [Group G] [Fintype G] (V : Vals G) (Gx : Matrix G G ℤ) (e : Gx.map (↑) = V.Hᵀ * V.H) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 * (Gx.map (Int.cast : ℤ → ZMod p)).rank ≤ card G) :
    ∑ p ∈ Q, Real.log p ≤ 8 * (V.h + Real.log (card G)) := by
  classical
  have e' : Gx.map (Int.cast : ℤ → ℂ) = V.Hᵀ * V.H := e
  have hn : (0 : ℝ) < card G := Nat.cast_pos.mpr Fintype.card_pos
  have hρ : 3 * card G ≤ 4 * (Gx.map (Int.cast : ℤ → ℂ)).rank := by
    rw [e']; exact three_mul_card_le_four_mul_rank_gram V
  have hρn : (Gx.map (Int.cast : ℤ → ℂ)).rank ≤ card G := Matrix.rank_le_card_width _
  obtain ⟨a, b, hab⟩ := exists_minor (Gx.map (Int.cast : ℤ → ℂ))
  have hδC : (((Gx.submatrix a b).det : ℤ) : ℂ) = ((Gx.map (Int.cast : ℤ → ℂ)).submatrix a b).det := by
    rw [show (((Gx.submatrix a b).det : ℤ) : ℂ) = (Int.castRingHom ℂ) (Gx.submatrix a b).det from rfl,
      RingHom.map_det]
    rfl
  have hδ : (Gx.submatrix a b).det ≠ 0 := by
    intro h0; apply hab; rw [← hδC, h0, Int.cast_zero]
  have hdiv : ∀ p ∈ Q, ((p : ℤ) ^ ((Gx.map (Int.cast : ℤ → ℂ)).rank -
      rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b))) ∣ (Gx.submatrix a b).det := by
    intro p hp
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp (hQ p hp).1).irreducible
    have := det_mem _ hmax (Gx.submatrix a b)
    rwa [Fintype.card_fin, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  have hk : ∀ p ∈ Q, card G ≤ 4 * ((Gx.map (Int.cast : ℤ → ℂ)).rank -
      rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b)) := by
    intro p hp
    have h1 := rankModIdeal_submatrix_le_rank_zmod p (hQ p hp).1 Gx a b
    have h2 := (hQ p hp).2
    omega
  have hprod : (∏ p ∈ Q, (p : ℤ) ^ ((Gx.map (Int.cast : ℤ → ℂ)).rank -
      rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b))) ∣ (Gx.submatrix a b).det := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hQ p hp).1 (hQ q hq).1).mpr hpq)).pow
    · exact hdiv
  have hle : (∏ p ∈ Q, (p : ℝ) ^ ((Gx.map (Int.cast : ℤ → ℂ)).rank -
      rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b))) ≤ |((Gx.submatrix a b).det : ℝ)| := by
    have h1 := Int.le_of_dvd (abs_pos.mpr hδ) ((dvd_abs _ _).mpr hprod)
    have h2 : (((∏ p ∈ Q, (p : ℤ) ^ ((Gx.map (Int.cast : ℤ → ℂ)).rank -
        rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b)) : ℤ)) : ℝ) ≤
        ((|(Gx.submatrix a b).det| : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [Int.cast_prod, Int.cast_pow, Int.cast_natCast, Int.cast_abs] at h2
    exact h2
  have hentry : ∀ i j, ‖(Gx.map (Int.cast : ℤ → ℂ)) i j‖ ≤
      Real.exp ((Real.log (card G) + V.h) + V.h) := by
    intro i j
    rw [e', Matrix.mul_apply]
    calc ‖∑ g, V.Hᵀ i g * V.H g j‖ ≤ ∑ g, ‖V.Hᵀ i g * V.H g j‖ := norm_sum_le _ _
      _ ≤ ∑ _g : G, Real.exp V.h * Real.exp V.h := by
          apply Finset.sum_le_sum
          intro g _
          rw [norm_mul, Matrix.transpose_apply]
          exact mul_le_mul (V.le g i) (V.le g j) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add,
            Real.exp_log hn]
          ring
  have hdet : |((Gx.submatrix a b).det : ℝ)| ≤
      Real.exp (card G * (2 * Real.log (card G) + 2 * V.h)) := by
    have h1 := rankDrop_det_le ((Gx.map (Int.cast : ℤ → ℂ)).submatrix a b)
      (fun _ => Real.log (card G) + V.h) (fun _ => V.h) (fun i j => hentry _ _)
    rw [← hδC, Complex.norm_intCast] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hf : (((Gx.map (Int.cast : ℤ → ℂ)).rank).factorial : ℝ) ≤
        Real.exp ((Gx.map (Int.cast : ℤ → ℂ)).rank * Real.log (card G)) := by
      rw [Real.exp_nat_mul, Real.exp_log hn]
      exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hρn _)
    have hnn : 0 ≤ 2 * Real.log (card G) + 2 * V.h := by
      have := Real.log_natCast_nonneg (card G); linarith [V.h_ge]
    calc |((Gx.submatrix a b).det : ℝ)|
        ≤ (((Gx.map (Int.cast : ℤ → ℂ)).rank).factorial : ℝ) *
          Real.exp ((Gx.map (Int.cast : ℤ → ℂ)).rank * (Real.log (card G) + V.h) +
            (Gx.map (Int.cast : ℤ → ℂ)).rank * V.h) := h1
      _ ≤ Real.exp ((Gx.map (Int.cast : ℤ → ℂ)).rank * Real.log (card G)) *
          Real.exp ((Gx.map (Int.cast : ℤ → ℂ)).rank * (Real.log (card G) + V.h) +
            (Gx.map (Int.cast : ℤ → ℂ)).rank * V.h) :=
          mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
      _ = Real.exp ((Gx.map (Int.cast : ℤ → ℂ)).rank * (2 * Real.log (card G) + 2 * V.h)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hρn) hnn)
  have hlog : ∑ p ∈ Q, (((Gx.map (Int.cast : ℤ → ℂ)).rank -
      rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b) : ℕ) : ℝ) * Real.log p ≤
      card G * (2 * Real.log (card G) + 2 * V.h) := by
    have hpos : 0 < ∏ p ∈ Q, (p : ℝ) ^ ((Gx.map (Int.cast : ℤ → ℂ)).rank -
        rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b)) :=
      Finset.prod_pos (fun p hp => pow_pos (Nat.cast_pos.mpr (hQ p hp).1.pos) _)
    have := Real.log_le_log hpos (hle.trans hdet)
    rw [Real.log_exp, Real.log_prod (fun p hp => (pow_pos (Nat.cast_pos.mpr (hQ p hp).1.pos) _).ne')]
      at this
    simpa only [Real.log_pow] using this
  have hsum : (card G : ℝ) * ∑ p ∈ Q, Real.log p ≤ 4 * (card G * (2 * Real.log (card G) + 2 * V.h)) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ Q, (card G : ℝ) * Real.log p
        ≤ ∑ p ∈ Q, 4 * ((((Gx.map (Int.cast : ℤ → ℂ)).rank -
            rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b) : ℕ) : ℝ) * Real.log p) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 : (card G : ℝ) ≤ 4 * (((Gx.map (Int.cast : ℤ → ℂ)).rank -
              rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b) : ℕ) : ℝ) := by exact_mod_cast hk p hp
          have h2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          nlinarith
      _ = 4 * ∑ p ∈ Q, (((Gx.map (Int.cast : ℤ → ℂ)).rank -
            rkI (Ideal.span {(p : ℤ)}) (Gx.submatrix a b) : ℕ) : ℝ) * Real.log p := by
          rw [Finset.mul_sum]
      _ ≤ _ := by linarith [hlog]
  have h8 : (card G : ℝ) * ∑ p ∈ Q, Real.log p ≤ card G * (8 * (V.h + Real.log (card G))) := by
    linarith [hsum]
  exact le_of_mul_le_mul_left h8 hn

end MumfordTateTateForms.N
