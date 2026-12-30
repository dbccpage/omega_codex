import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.SatakeTransform
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem IsUpperUnitriangularMatrix₅.mul {g h : Matrix (Fin n) (Fin n) x.K} (hg : IsUpperUnitriangularMatrix₅ g) (hh : IsUpperUnitriangularMatrix₅ h) : IsUpperUnitriangularMatrix₅ (g * h) := by
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single a (fun c _ hc => ?_) (by simp), hg.1, hh.1, one_mul]
    rcases lt_or_gt_of_ne hc with h' | h'
    · rw [hg.2 a c h', zero_mul]
    · rw [hh.2 c a h', mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h' : c < a
    · rw [hg.2 a c h', zero_mul]
    · rw [hh.2 c b (hab.trans_le (not_lt.1 h')), mul_zero]

theorem ko2 {g : GL (Fin 2) x.K} (h : ∀ a b, Valued.v (g.val a b) ≤ 1) (hd : Valued.v g.val.det = 1) :
    g ∈ RamanujanSelberg.KO x.v 2 := by
  refine ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.2 ⟨h, fun a b => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀, hd,
    inv_one, one_mul, Matrix.adjugate_fin_two]
  fin_cases a <;> fin_cases b <;> simp [h]

theorem IsIwahoriMatrix₃.valuation_det_of_isIwahoriMatrix {g : Matrix (Fin 2) (Fin 2) x.K} (h : IsIwahoriMatrix₃ g) : Valued.v g.det = 1 := by
  rw [Matrix.det_fin_two]
  have h1 : Valued.v (g 0 0 * g 1 1) = 1 := by rw [map_mul, h.diagonalUnit₆, h.diagonalUnit₆, one_mul]
  rw [Valuation.map_sub_eq_of_lt_left] <;> rw [h1]
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (h.int 0 1)) (h.low 1 0 Fin.zero_lt_one)

variable (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ)

def Side (i : ℕ) (f : Fin m ↪ Fin n) : Prop := ∀ a b, ((f a).val < i ↔ (f b).val < i)

theorem side_lev {f : Fin m ↪ Fin n} (hS : Side i f) (g : GL (Fin m) x.K) : emb f g ∈ Lev x n i :=
  emb_one (P := fun a b z => (a.val < i ↔ ¬ b.val < i) → z = 0)
    (fun a b h => one_apply_ne fun hab => by subst hab; tauto)
    fun a b h => absurd h (by have := hS a b; tauto)

def pB {f : Fin m ↪ Fin n} (hS : Side i f) : GL (Fin m) x.K →* Module.End ℂ (JacquetModuleOfRep σ.π i) :=
  (twistedLeviActionOnJacquet σ.π i χ).comp ((emb f).codRestrict _ (side_lev i hS))

theorem pB_eq_tauG_emb {f : Fin m ↪ Fin n} (hS : Side i f) (g : GL (Fin m) x.K) :
    pB σ i χ hS g = twistedLeviActionOnJacquet σ.π i χ ⟨emb f g, side_lev i hS g⟩ := rfl

theorem smooth_pB_of_strictMono {f : Fin m ↪ Fin n} (hS : Side i f) (hf : StrictMono f) : IsUnipotentSmooth (pB σ i χ hS) := fun z => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨j, hj⟩ := (irreducible_smooth σ).embed hf a
  refine ⟨j, fun g hg hb => ?_⟩
  have e : σ.π (emb f g) a = a := hj g hg hb
  rw [pB_eq_tauG_emb, twistedLeviActionOnJacquet_apply, leviActionOnJacquetModule_mk, e]
  show (χ (secondBlockDet i (emb f g)))⁻¹ • _ = _
  rw [secondBlockDet_of_upperUnitriangular i (hg.embed hf), map_one, inv_one, one_smul]

variable (a b : Fin n)

def N2 : Submodule ℂ (JacquetModuleOfRep σ.π i) :=
  Submodule.span ℂ {z | ∃ (u : Lev x n i) (y : JacquetModuleOfRep σ.π i), IsUpperUnitriangularMatrix₅ u.1.val ∧ u.1.val a b = 0 ∧ twistedLeviActionOnJacquet σ.π i χ u y - y = z}

variable {a b}

def ff (hab : b.val = a.val + 1) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro c d h
    fin_cases c <;> fin_cases d <;> simp [Fin.ext_iff] at h ⊢ <;> omega⟩

theorem strictMono_adjacentPair (hab : b.val = a.val + 1) : StrictMono (ff hab) := by
  intro c d h
  fin_cases c <;> fin_cases d <;> first | exact absurd h (by decide) | exact (show a < b from Fin.lt_def.2 (by omega))

variable (hab : b.val = a.val + 1) (hS : Side i (ff hab))

theorem exists_ff_eq_iff (c : Fin n) : (∃ j, ff hab j = c) ↔ c = a ∨ c = b := by
  show (∃ j, ![a, b] j = c) ↔ _
  simp [Fin.exists_fin_two, eq_comm]

theorem N2_stable (g : GL (Fin 2) x.K) : N2 σ i χ a b ≤ (N2 σ i χ a b).comap (pB σ i χ hS g) :=
  Submodule.span_le.2 <| by
  rintro _ ⟨u, y, hu, hu0, rfl⟩
  let L : Lev x n i := ⟨emb (ff hab) g, side_lev i hS g⟩
  refine Submodule.subset_span ⟨L * u * L⁻¹, twistedLeviActionOnJacquet σ.π i χ L y, ?_⟩
  have hM : ∀ c d, (d ≤ c ∨ (c = a ∧ d = b)) → (u.1.val - 1) c d = 0 := by
    rintro c d (h | ⟨rfl, rfl⟩)
    · rcases eq_or_lt_of_le h with rfl | h
      · simp [hu.1]
      · simp [hu.2 c d h, h.ne']
    · rw [Matrix.sub_apply, hu0, one_apply_ne (by rw [Ne, Fin.ext_iff]; omega), sub_zero]
  have hl : ∀ (h : GL (Fin 2) x.K) (M : Matrix (Fin n) (Fin n) x.K),
      (∀ c d, (d ≤ c ∨ (c = a ∧ d = b)) → M c d = 0) →
      ∀ c d, (d ≤ c ∨ (c = a ∧ d = b)) → ((emb (ff hab) h).val * M) c d = 0 := fun h M hM c d hcd => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : (c = a ∨ c = b) ∧ (e = a ∨ e = b)
    · rw [hM e d (by simp only [Fin.le_def, Fin.ext_iff] at *; omega), mul_zero]
    · rw [emb_out _ _ _ _ (by rwa [exists_ff_eq_iff, exists_ff_eq_iff]), one_apply]
      split_ifs with h'
      · subst h'; rw [hM c d hcd, mul_zero]
      · rw [zero_mul]
  have hr : ∀ (h : GL (Fin 2) x.K) (M : Matrix (Fin n) (Fin n) x.K),
      (∀ c d, (d ≤ c ∨ (c = a ∧ d = b)) → M c d = 0) →
      ∀ c d, (d ≤ c ∨ (c = a ∧ d = b)) → (M * (emb (ff hab) h).val) c d = 0 := fun h M hM c d hcd => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : (e = a ∨ e = b) ∧ (d = a ∨ d = b)
    · rw [hM c e (by simp only [Fin.le_def, Fin.ext_iff] at *; omega), zero_mul]
    · rw [emb_out _ _ _ _ (by rwa [exists_ff_eq_iff, exists_ff_eq_iff]), one_apply]
      split_ifs with h'
      · subst h'; rw [hM c e hcd, zero_mul]
      · rw [mul_zero]
  have key := hr g⁻¹ _ (hl g _ hM)
  have e : (L * u * L⁻¹).1.val - 1 = (emb (ff hab) g).val * (u.1.val - 1) * (emb (ff hab) g⁻¹).val := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one,
      ← Units.val_mul (emb _ g) (emb _ g⁻¹), ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_inv]
  rw [← e] at key
  refine ⟨⟨fun c => ?_, fun c d h => ?_⟩, ?_, ?_⟩
  · simpa [sub_eq_zero] using key c c (Or.inl le_rfl)
  · simpa [h.ne'] using key c d (Or.inl h.le)
  · have hne : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
    simpa [hne] using key a b (Or.inr ⟨rfl, rfl⟩)
  · rw [pB_eq_tauG_emb, map_sub, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]

theorem NL_le_N2_sup_cvU : LeviUnipotentSpan σ i χ ≤ N2 σ i χ a b ⊔ cvU (pB σ i χ hS) := Submodule.span_le.2 <| by
  rintro _ ⟨u, y, hu, rfl⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hne : a ≠ b := by rw [Ne, Fin.ext_iff]; omega
  have hT : ∀ c : x.K, IsUpperUnitriangularMatrix₅ (tv (0 : Fin 2) 1 c).val := fun c => ⟨fun j => by
      fin_cases j <;> simp [transvectionGL_val₂ h01, Matrix.transvection], fun j l h => by
      fin_cases j <;> fin_cases l <;> simp [transvectionGL_val₂ h01, Matrix.transvection] at h ⊢⟩
  let T : GL (Fin 2) x.K := tv 0 1 (u.1.val a b)
  let X : Lev x n i := ⟨emb (ff hab) T, side_lev i hS T⟩
  let X' : Lev x n i := ⟨emb (ff hab) (tv 0 1 (-(u.1.val a b))), side_lev i hS _⟩
  have hX : X * X' = 1 := Subtype.ext <| by
    show emb _ _ * emb _ _ = 1
    rw [← map_mul, show T * tv 0 1 (-(u.1.val a b)) = 1 from Units.ext (by
      rw [Units.val_mul, transvectionGL_val₂ h01, transvectionGL_val₂ h01]
      refine (Matrix.transvection_mul_transvection_same 0 1 h01 _ _).trans ?_
      simp), map_one]
  have h1 : IsUpperUnitriangularMatrix₅ (X' * u).1.val := by
    rw [Subgroup.coe_mul, Units.val_mul]; exact ((hT _).embed (strictMono_adjacentPair hab)).mul hu
  have h2 : (X' * u).1.val a b = 0 := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add a b hne]
    · have ea : ff hab 0 = a := rfl
      have eb : ff hab 1 = b := rfl
      have e1 : X'.1.val a a = 1 := (emb_in (ff hab) _ 0 0).trans ((hT _).1 0)
      have e2 : X'.1.val a b = -(u.1.val a b) :=
        (emb_in (ff hab) _ 0 1).trans (by rw [transvectionGL_val₂ h01]; simp [Matrix.transvection])
      rw [e1, e2, hu.1, one_mul, mul_one, add_neg_cancel]
    · rintro c - ⟨hca, hcb⟩
      rw [emb_out _ _ _ _ (by rw [exists_ff_eq_iff, exists_ff_eq_iff]; tauto), one_apply_ne (Ne.symm hca), zero_mul]
    · simp
    · simp
  have e : twistedLeviActionOnJacquet σ.π i χ u y - y = (pB σ i χ hS T (twistedLeviActionOnJacquet σ.π i χ (X' * u) y) - twistedLeviActionOnJacquet σ.π i χ (X' * u) y) +
      (twistedLeviActionOnJacquet σ.π i χ (X' * u) y - y) := by
    rw [sub_add_sub_cancel, pB_eq_tauG_emb, ← Module.End.mul_apply, ← map_mul, ← mul_assoc, hX, one_mul]
  rw [e]
  exact add_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨T, _, hT _, rfl⟩))
    (Submodule.mem_sup_left (Submodule.subset_span ⟨_, _, h1, h2, rfl⟩))

theorem borelQuotient_pB_unipotent {g : GL (Fin 2) x.K} (hg : IsUpperUnitriangularMatrix₅ g.val) (z : JacquetModuleOfRep σ.π i) :
    jacquetToBorelCoinvariants σ i (pB σ i χ hS g z) = jacquetToBorelCoinvariants σ i z := borelQuotient_tauG_unipotent σ i χ _ (hg.embed (strictMono_adjacentPair hab)) z

theorem adj_eq {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {y : JacquetModuleOfRep σ.π i} (hy : ∀ g ∈ RamanujanSelberg.KO x.v 2, pB σ i χ hS g y = y)
    {c c' : ℂ} (h : jacquetToBorelCoinvariants σ i (pB σ i χ hS (dd ![ϖ, 1]) y) = c • jacquetToBorelCoinvariants σ i y)
    (h' : jacquetToBorelCoinvariants σ i (pB σ i χ hS (dd ![1, ϖ]) y) = c' • jacquetToBorelCoinvariants σ i y) (h0 : jacquetToBorelCoinvariants σ i y ≠ 0) : c' = c := by
  let N := N2 σ i χ a b
  let P := quoEnd (pB σ i χ hS) N (N2_stable σ i χ hab hS)
  have hP : ∀ g z, P g (N.mkQ z) = N.mkQ (pB σ i χ hS g z) := fun g z => rfl
  let qY : (JacquetModuleOfRep σ.π i ⧸ N) →ₗ[ℂ] BorelCoinvariantModule σ := N.liftQ (jacquetToBorelCoinvariants σ i) <| Submodule.span_le.2 <| by
    rintro _ ⟨u, z, hu, -, rfl⟩
    simp [borelQuotient_tauG_unipotent σ i χ u hu]
  have hsm : IsUnipotentSmooth P := fun z => by
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    obtain ⟨j, hj⟩ := smooth_pB_of_strictMono σ i χ hS (strictMono_adjacentPair hab) z
    exact ⟨j, fun g hg hb => by rw [hP, hj g hg hb]⟩
  have hker : ∀ z, qY z = 0 → z ∈ cvU P := fun z hz => by
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.1 (NL_le_N2_sup_cvU σ i χ hab hS (mem_NL_of_borelQuotient_eq_zero σ i χ hz))
    rw [map_add, show N.mkQ z1 = 0 from (Submodule.Quotient.mk_eq_zero N).2 hz1, zero_add]
    refine (Submodule.span_le (p := (cvU P).comap N.mkQ)).2 ?_ hz2
    rintro _ ⟨g, z, hg, rfl⟩
    exact Submodule.subset_span ⟨g, N.mkQ z, hg, by rw [hP, map_sub]⟩
  let w := N.mkQ y
  let d' : GL (Fin 2) x.K := dd ![1, ϖ]
  have hw : ∀ g ∈ RamanujanSelberg.KO x.v 2, P g w = w := fun g hg => by rw [hP, hy g hg]
  have hwF : Fix P w := fun g hg => hw g (ko2 hg.int hg.valuation_det_of_isIwahoriMatrix)
  let v := P d' w
  have hvF : Fix P v := fun g hg => by
    have hmem : d'⁻¹ * g * d' ∈ RamanujanSelberg.KO x.v 2 := by
      refine ko2 (fun p q => ?_) ?_
      · rw [show d'⁻¹ = dd (![1, ϖ])⁻¹ from (map_inv dd _).symm, Units.val_mul, Units.val_mul, diagonalGL_val₅, diagonalGL_val₅,
          mul_diagonal, diagonal_mul]
        fin_cases p <;> fin_cases q <;> simp
        · exact hg.int 0 0
        · exact mul_le_one' (hg.int 0 1) (unif_lt hϖ).le
        · simpa [div_eq_inv_mul, map_mul] using v_unif hϖ (hg.low 1 0 Fin.zero_lt_one)
        · rw [mul_right_comm, inv_mul_cancel₀ (by simp), one_mul]; exact hg.int 1 1
      · have hd : d'⁻¹.val.det * d'.val.det = 1 := by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
        rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, hd, one_mul, hg.valuation_det_of_isIwahoriMatrix]
    show P g (P d' w) = P d' w
    rw [← Module.End.mul_apply, ← map_mul, show g * d' = d' * (d'⁻¹ * g * d') by group, map_mul, Module.End.mul_apply,
      hw _ hmem]
  have hsw : simpleReflectionMatrix x (0 : Fin 1) ∈ RamanujanSelberg.KO x.v 2 := by
    refine ko2 (fun p q => ?_) ?_
    · fin_cases p <;> fin_cases q <;> simp [simpleReflectionMatrix, pm, Equiv.swap_apply_def]
    · rw [Matrix.det_fin_two]; simp [simpleReflectionMatrix, pm, Equiv.swap_apply_def]
  have hq : qY (Aop P 0 v) = ((Fintype.card (κ x) : ℂ) * c) • qY w := by
    rw [Aop_apply, map_sum]
    have : ∀ r : κ x, qY (P (xk (0 : Fin 1) (dig r) * simpleReflectionMatrix x 0) v) = c • qY w := fun r => by
      have e : simpleReflectionMatrix x (0 : Fin 1) * d' = dd ![ϖ, 1] * simpleReflectionMatrix x 0 := Units.ext <| Matrix.ext fun p q => by
        rw [Units.val_mul, Units.val_mul, diagonalGL_val₅, diagonalGL_val₅, mul_diagonal, diagonal_mul]
        fin_cases p <;> fin_cases q <;> simp [simpleReflectionMatrix, pm, Equiv.swap_apply_def]
      show qY (P (xk (0 : Fin 1) (dig r) * simpleReflectionMatrix x 0) (P d' w)) = _
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, e, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, hw _ hsw, hP, hP]
      show jacquetToBorelCoinvariants σ i (pB σ i χ hS (xk (0 : Fin 1) (dig r)) _) = c • jacquetToBorelCoinvariants σ i y
      rw [borelQuotient_pB_unipotent σ i χ hab hS, h]
      refine ⟨fun j => ?_, fun j l hjl => ?_⟩
      · fin_cases j <;> simp [xk_val_apply]
      · fin_cases j <;> fin_cases l <;> simp [xk_val_apply] at hjl ⊢
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hA : Aop P 0 v = ((Fintype.card (κ x) : ℂ) * c) • w := by
    refine sub_eq_zero.1 (eq_zero_of_iwahoriFixed_mem_coinvariantsKer hϖ hsm ?_ (hker _ (by rw [map_sub, map_smul, hq, sub_self])))
    intro g hg
    rw [map_sub, map_smul, Aop_fix hvF g hg, hwF g hg]
  have hAw : Aop P 0 w = (Fintype.card (κ x) : ℂ) • w := by
    rw [Aop_apply, Finset.sum_congr rfl fun r _ => ?_, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [map_mul, Module.End.mul_apply, hw _ hsw]
    exact hwF _ (iwahori_xk_of_valuation_le_one _ (valuation_digit_le_one r))
  have hq0 : (Fintype.card (κ x) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨mo 0⟩).ne'
  have hv : v = c • w := by
    have h2 := Aop_sq (k := (0 : Fin 1)) hvF
    rw [hA, map_smul, hAw, smul_smul, smul_smul] at h2
    refine smul_right_injective _ hq0 ?_
    show (Fintype.card (κ x) : ℂ) • v = (Fintype.card (κ x) : ℂ) • c • w
    rw [smul_smul, ← sub_eq_iff_eq_add'.2 h2, ← sub_smul]
    congr 1; ring
  have := congrArg qY hv
  rw [map_smul] at this
  change jacquetToBorelCoinvariants σ i (pB σ i χ hS d' y) = c • jacquetToBorelCoinvariants σ i y at this
  exact smul_left_injective ℂ h0 (h'.symm.trans this)

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
