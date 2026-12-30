import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.UnitaryProductFormula
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Lc

theorem sym_split {n : ℕ} (f : Fin n → Fin n → ℂ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
  have row : ∀ i, ∑ j, f i j = ∑ j ∈ Iio i, f i j + f i i + ∑ j ∈ Ioi i, f i j := by
    intro i
    have h1 : (Finset.univ : Finset (Fin n)) = Iio i ∪ Ici i := by
      ext j; simp
      omega
    have h2 : Disjoint (Iio i) (Ici i) := by
      rw [Finset.disjoint_left]; intro j hj hj'; simp at hj hj'; omega
    rw [h1, Finset.sum_union h2, ← Finset.Ioi_insert, Finset.sum_insert (by simp)]
    ring
  simp only [row, Finset.sum_add_distrib]
  have hc : ∑ i, ∑ j ∈ Iio i, f i j = ∑ j, ∑ i ∈ Ioi j, f i j :=
    Finset.sum_comm' fun i j => by simp
  rw [hc]
  simp only [fun i j => hf i j]
  ring

theorem exp_tri {n : ℕ} (w : Fin n → Fin n → ℂ) (hw : ∀ i j, ‖w i j‖ < 1) :
    exp (∑ i, ∑ j ∈ Ioi i, NegLogOneSub (w i j)) = (∏ i, ∏ j ∈ Ioi i, (1 - w i j))⁻¹ := by
  rw [exp_sum]
  simp only [exp_sum, fun i j => exp_logSeries_eq_inv_one_sub (hw i j), Finset.prod_inv_distrib]

theorem even_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ+ => z ^ (k : ℕ) * (1 - if Odd (k : ℕ) then 1 else 0) / (k : ℕ)) (NegLogOneSub (z ^ 2) / 2) := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  set g : ℕ+ → ℕ+ := fun m => 2 * m with hg
  have hgi : Function.Injective g := fun a b h => by
    have := congrArg PNat.val h; simp [hg] at this; exact this
  rw [← hgi.hasSum_iff]
  · have e : ∀ m : ℕ+, z ^ ((g m : ℕ+) : ℕ) * (1 - if Odd ((g m : ℕ+) : ℕ) then 1 else 0) / ((g m : ℕ+) : ℕ) =
        (z ^ 2) ^ (m : ℕ) / (m : ℕ) / 2 := by
      intro m
      have hev : ¬ Odd ((g m : ℕ+) : ℕ) := by simp [hg]
      rw [if_neg hev, sub_zero, mul_one]
      simp only [hg, PNat.mul_coe, PNat.val_ofNat]
      push_cast
      rw [← pow_mul]
      field_simp
    simp only [Function.comp_def, e]
    exact (L_hasSum hz2).div_const 2
  · intro k hk
    have hodd : Odd (k : ℕ) := by
      by_contra h
      apply hk
      obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp h
      have hm0 : 0 < m := by have := k.pos; omega
      refine ⟨Nat.toPNat m hm0, PNat.coe_injective ?_⟩
      have h2 : ((2 * Nat.toPNat m hm0 : ℕ+) : ℕ) = 2 * m := by rw [PNat.mul_coe]; rfl
      show ((2 * Nat.toPNat m hm0 : ℕ+) : ℕ) = (k : ℕ)
      rw [h2]; omega
    rw [if_pos hodd]; simp

theorem tSp_zero {n : ℕ} (x : Fin n → ℂ) : ArtinGalois.BaseChangeLemmaOfInputs.tSp x 0 = 1 := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.tSp; rw [dif_pos (by simp)]

theorem tSp_succ_lt {n : ℕ} (x : Fin n → ℂ) (j : Fin (2 * n)) (hj : j.val < n) :
    ArtinGalois.BaseChangeLemmaOfInputs.tSp x j.succ = x ⟨j.val, hj⟩ := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.tSp
  rw [dif_neg (by simp), dif_pos (by simp; omega)]
  congr 1

theorem tSp_succ_ge {n : ℕ} (x : Fin n → ℂ) (j : Fin (2 * n)) (hj : n ≤ j.val) :
    ArtinGalois.BaseChangeLemmaOfInputs.tSp x j.succ = (x ⟨2 * n - 1 - j.val, by have := j.isLt; omega⟩)⁻¹ := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.tSp
  rw [dif_neg (by simp), dif_neg (by simp; omega)]
  congr 2; ext; simp; omega

theorem trace_tSp {n : ℕ} (θ : Fin n → ℝ) (k : ℕ) :
    ∑ a, ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ) a ^ k = 1 + ∑ a, UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a ^ k := by
  rw [Fin.sum_univ_succ, tSp_zero, one_pow]
  congr 1
  set e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (two_mul n).symm) with he
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (e (Sum.inl i)).val = i.val := by simp [he]
    have hlt : (e (Sum.inl i)).val < n := by rw [h1]; exact i.isLt
    have hi1 : (⟨(e (Sum.inl i)).val, hlt⟩ : Fin n) = i := Fin.ext h1
    rw [tSp_succ_lt _ _ hlt, hi1, symplecticEigenvalues_zU]
    rfl
  · have h2 : ∀ i : Fin n, (e (Sum.inr i)).val = n + i.val := by intro i; simp [he]; omega
    have : ∀ i : Fin n, ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ) (e (Sum.inr i)).succ ^ k = ((ep θ (Fin.rev i))⁻¹) ^ k := by
      intro i
      have hge : n ≤ (e (Sum.inr i)).val := by rw [h2]; omega
      have hi : (⟨2 * n - 1 - (e (Sum.inr i)).val, by have := (e (Sum.inr i)).isLt; omega⟩ : Fin n) = Fin.rev i :=
        Fin.ext (by rw [Fin.val_rev]; show 2 * n - 1 - (e (Sum.inr i)).val = n - (i.val + 1); rw [h2 i]; omega)
      rw [tSp_succ_ge _ _ hge, hi]
    simp only [this]
    rw [show (∑ i : Fin n, (ep θ (Fin.rev i))⁻¹ ^ k) = ∑ i : Fin n, (ep θ i)⁻¹ ^ k from
      Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symplecticEigenvalues_zU]; rfl

theorem pow_sum_mul' (k : ℕ) {m : ℕ} {ι : Type} [Fintype ι] (y : Fin m → ℂ) (t : ι → ℂ) :
    (∑ i, y i ^ k) * (∑ a, t a ^ k) = ∑ a, ∑ i, (t a * y i) ^ k := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem hasSum_double' {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → ℂ) (hw : ∀ a i, ‖w a i‖ < 1) :
    HasSum (fun k : ℕ+ => (∑ a, ∑ i, w a i ^ (k : ℕ)) / (k : ℕ)) (∑ a, ∑ i, NegLogOneSub (w a i)) := by
  have e : (fun k : ℕ+ => (∑ a, ∑ i, w a i ^ (k : ℕ)) / (k : ℕ)) =
      fun k : ℕ+ => ∑ a, ∑ i, w a i ^ (k : ℕ) / (k : ℕ) := by
    funext k; simp only [Finset.sum_div]
  rw [e]
  exact hasSum_sum fun a _ => hasSum_sum (f := fun i (k : ℕ+) => w a i ^ (k : ℕ) / (k : ℕ)) fun i _ => L_hasSum (hw a i)

theorem exp_double' {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → ℂ) (hw : ∀ a i, ‖w a i‖ < 1) :
    exp (∑ a, ∑ i, NegLogOneSub (w a i)) = (∏ a, ∏ i, (1 - w a i))⁻¹ := by
  rw [exp_sum]
  simp only [exp_sum, fun a i => exp_logSeries_eq_inv_one_sub (hw a i), Finset.prod_inv_distrib]

theorem fin_eq2 (a d : ℂ) : a⁻¹ / d⁻¹ = d / a := by
  rw [div_inv_eq_mul, div_eq_mul_inv, mul_comm]

theorem symplectic_torus_product_formula {n : ℕ} {sp : Prop} (hsp : ¬ sp) (ζ : ℂ) (r : PlaceSide sp → Multiset ℂ) (y : Fin n → ℂ)
    (h0 : ∀ k : ℕ, 1 ≤ k → ((r sF).map (· ^ k)).sum = ∑ i, y i ^ k)
    (hy : ∀ i, ‖y i‖ < 1) (θ : Fin n → ℝ) :
    LocalFactorOnLocalGroup n sp ζ (cR r) (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ)))) =
      (∏ i, ∏ j ∈ Ioi i, (1 - y i * y j)) / (∏ a, ∏ i, (1 - UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i)) := by
  have hg := val_mk_diagonal_symplecticTorus (n := n) hsp θ
  set G := ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ))) with hG
  have htr : ∀ k : ℕ, (G.val.val ^ k).trace = 1 + ∑ a, UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a ^ k := by
    intro k
    rw [hg, diagonal_pow, trace_diagonal]
    exact trace_tSp θ k
  have hwA : ∀ a i, ‖UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i‖ < 1 := fun a i => by
    rw [norm_mul, norm_symplecticEigenvalues, one_mul]; exact hy i
  have hwQ : ∀ i j, ‖y i * y j‖ < 1 := fun i j => by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hy j).le) (hy i)
  have hsF : ∀ s : PlaceSide sp, s = sF := by
    rintro ⟨b, hb⟩
    cases b
    · rfl
    · exact absurd (hb rfl) hsp
  have S1 : ∑' sk : PlaceSide sp × ℕ+, cR r sk.1 sk.2 * LocalSideVariable n sp ζ sk.1 sk.2 G =
      ∑ a, ∑ i, NegLogOneSub (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) + ∑ i, NegLogOneSub (y i ^ 2) / 2 := by
    rw [tsum_sides' _ (fun _ => ∑ a, ∑ i, NegLogOneSub (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) + ∑ i, NegLogOneSub (y i ^ 2) / 2) fun s => ?_]
    · rw [sum_sides_false hsp]
    · rw [hsF s]
      have e : ∀ k : ℕ+, cR r sF k * LocalSideVariable n sp ζ sF k G =
          (∑ a, ∑ i, (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) ^ (k : ℕ)) / (k : ℕ) +
            ∑ i, y i ^ (k : ℕ) * (1 - if Odd (k : ℕ) then 1 else 0) / (k : ℕ) := by
        intro k
        unfold cR LocalSideVariable
        rw [if_neg hsp]
        have ho : (if ¬sp ∧ Odd (k : ℕ) then (1 : ℂ) else 0) = if Odd (k : ℕ) then 1 else 0 := by
          simp [hsp]
        rw [ho, htr, h0 k k.pos, div_mul_div_comm, sqrt_mul_sqrt_k]
        rw [show (∑ i, y i ^ (k : ℕ)) * (1 + ∑ a, UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a ^ (k : ℕ) - if Odd (k : ℕ) then 1 else 0) =
          (∑ i, y i ^ (k : ℕ)) * (∑ a, UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a ^ (k : ℕ)) +
            (∑ i, y i ^ (k : ℕ)) * (1 - if Odd (k : ℕ) then 1 else 0) by ring]
        rw [add_div, pow_sum_mul', Finset.sum_mul]
        simp only [Finset.sum_div]
      simp only [e]
      have hs2 : HasSum (fun k : ℕ+ => ∑ i, y i ^ (k : ℕ) * (1 - if Odd (k : ℕ) then 1 else 0) / (k : ℕ))
          (∑ i, NegLogOneSub (y i ^ 2) / 2) := by
        rw [← Finset.sum_div]
        have := hasSum_sum (s := Finset.univ)
          (f := fun i (k : ℕ+) => y i ^ (k : ℕ) * (1 - if Odd (k : ℕ) then 1 else 0) / (k : ℕ))
          fun i _ => even_hasSum (hy i)
        rw [Finset.sum_div]
        exact this
      exact (hasSum_double' (fun a i => UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) hwA).add hs2
  have S2 : ∑' sk : PlaceSide sp × ℕ+, cR r sk.1 sk.2 * cR r (ConjugateSide sk.1) sk.2 = ∑ i, ∑ j, NegLogOneSub (y i * y j) := by
    rw [tsum_sides' _ (fun _ => ∑ i, ∑ j, NegLogOneSub (y i * y j)) fun s => ?_]
    · rw [sum_sides_false hsp]
    · rw [hsF s]
      have hpb : ConjugateSide (sF : PlaceSide sp) = sF := by unfold ConjugateSide; rw [dif_neg hsp]
      have e : ∀ k : ℕ+, cR r sF k * cR r (ConjugateSide sF) k = (∑ i, ∑ j, (y i * y j) ^ (k : ℕ)) / (k : ℕ) := by
        intro k
        rw [hpb]; unfold cR
        rw [h0 k k.pos, div_mul_div_comm, sqrt_mul_sqrt_k, Finset.sum_mul_sum]
        simp only [mul_pow]
      simp only [e]
      exact hasSum_double (fun i j => y i * y j) hwQ
  have hsplit := sym_split (fun i j => NegLogOneSub (y i * y j)) fun i j => by rw [mul_comm]
  have hsq : ∀ i, y i ^ 2 = y i * y i := fun i => sq (y i)
  unfold LocalFactorOnLocalGroup
  rw [S1, S2, hsplit]
  simp only [hsq]
  have hexp : ∑ a, ∑ i, NegLogOneSub (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) + (∑ i, NegLogOneSub (y i * y i)) / 2 -
      (∑ i, NegLogOneSub (y i * y i) + 2 * ∑ i, ∑ j ∈ Ioi i, NegLogOneSub (y i * y j)) / 2 =
      ∑ a, ∑ i, NegLogOneSub (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) - ∑ i, ∑ j ∈ Ioi i, NegLogOneSub (y i * y j) := by ring
  rw [← Finset.sum_div, hexp, exp_sub, exp_double' (fun a i => UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ) a * y i) hwA, exp_tri _ hwQ]
  exact fin_eq2 _ _

end ArtinGaloisProofs.MatchedMeanOne
