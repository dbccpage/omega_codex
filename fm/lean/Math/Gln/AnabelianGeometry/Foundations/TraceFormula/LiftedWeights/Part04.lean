import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Value
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.ResidueClasses
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CongruenceGroup
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem irreducible_charpoly_aeval_linear {A : Matrix (Fin (k + 1)) (Fin (k + 1)) K} (h : Irreducible A.charpoly) {a : K} (b : K) (ha : a ≠ 0) :
    Irreducible (aeval A (C a * X + C b)).charpoly := by
  let _ := invertibleOfNonzero ha
  rw [← MulEquiv.irreducible_iff (algEquivCMulXAddC a b)]
  generalize hM : aeval A (C a * X + C b) = M
  have e : algEquivCMulXAddC a b M.charpoly = M.charpoly.comp (C a * X + C b) := (comp_eq_aeval).symm
  refine (associated_of_dvd_of_natDegree_le ?_ (by simpa only [Ne, map_eq_zero_iff _ (AlgEquiv.injective _)] using M.charpoly_monic.ne_zero) ?_).irreducible h
  · rw [minpoly.eq_of_irreducible_of_monic h A.aeval_self_charpoly A.charpoly_monic]
    exact minpoly.dvd _ _ (by rw [e, aeval_comp, hM, aeval_self_charpoly])
  · rw [e, natDegree_comp, natDegree_linear ha]; simp

theorem eisenstein_irreducible_charpoly_sub_one_of_proUnipotentIwahori {V : P ka K} {π : Kˣ} (ht : B.IsUnif V (π : K)) {h : GL (Fin (k + 1)) K} (hh : MemProUnipotentIwahori V π h) (hu : ∀ i, ResidueClassAtPlace V (AffineSimpleCoord π h i) ≠ 0) :
    Irreducible (h.val - 1).charpoly := by
  have z : ∀ a : V.1, IsLocalRing.residue V.1 a = 0 ↔ V.1.valuation a < 1 := fun a => by rw [← residueClass_coe, residueClass_eq_zero_iff a.2]
  have h1 : ∀ a b, (h.val - 1) a (b + 1) / AffineRootScale π b ∈ V.1 := fun a b => by
    rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (valuation_units_pos _ _)]
    have := hh a (b + 1)
    cases b using Fin.lastCases with
    | last => simpa [AffineRootScale] using this
    | cast i =>
      rw [AffineRootScale, if_neg (Fin.castSucc_lt_last i).ne, Units.val_one, map_one]
      refine this.trans ?_
      split_ifs; exacts [ht.1.le, le_rfl]
  let Z : Matrix (Fin (k + 1)) (Fin (k + 1)) V.1 := fun a b => ⟨_, h1 a b⟩
  have h2 : ¬ V.1.valuation Z.det < 1 := by
    rw [← z, RingHom.map_det, det_of_isUpperTriangular fun a b (e : b < a) => ?_]
    · exact Finset.prod_ne_zero_iff.2 fun i _ => (residueClass_coe (Z i i)).symm.trans_ne (hu i)
    · have := hh a (b + 1)
      rw [if_pos (Fin.add_one_le_of_lt e)] at this
      refine (z (Z a b)).2 ?_
      simpa [Z, AffineRootScale, (e.trans_le (Fin.le_last a)).ne] using this.trans_lt ht.1
  have h3 : V.1.valuation (h.val - 1).det = V.1.valuation (π : K) := by
    have e := det_permute' (Equiv.addRight (1 : Fin (k + 1))) (h.val - 1)
    have e' : (h.val - 1).submatrix id (Equiv.addRight (1 : Fin (k + 1))) = of fun a b => (AffineRootScale π b : K) * V.1.subtype.mapMatrix Z a b := by
      ext a b; exact (mul_div_cancel₀ _ (Units.ne_zero _)).symm
    rw [e', det_mul_row, ← RingHom.map_det, ← Units.coe_prod] at e
    have := congrArg V.1.valuation e
    rw [map_mul, map_mul, show V.1.valuation (V.1.subtype Z.det) = 1 from le_antisymm (V.1.valuation_le_one _) (not_lt.1 h2)] at this
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (1 : Fin (k + 1)))) with s | s <;> simpa [s, AffineRootScale] using this.symm
  obtain ⟨Y, hY⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices (V := V) (y := h.val - 1) fun a b => (hh a b).trans (by split_ifs; exacts [ht.1.le, le_rfl])
  have h4 : ∀ a b, b ≤ a → IsLocalRing.residue V.1 (Y a b) = 0 := fun a b e => (z _).2 (by
    have := hh a b
    rw [if_pos e, ← hY] at this
    exact this.trans_lt ht.1)
  have h5 : Y.charpoly.map (IsLocalRing.residue V.1) = X ^ (k + 1) := by
    rw [← charpoly_map, charpoly, det_of_isUpperTriangular fun a b (e : b < a) => by simp [charmatrix_apply_ne _ _ _ e.ne', h4 a b e.le]]
    simp [h4]
  rw [← hY, ← RingHom.map_det, det_eq_sign_charpoly_coeff] at h3
  rw [← hY, RingHom.mapMatrix_apply, charpoly_map]
  refine (Y.charpoly_monic.irreducible_iff_irreducible_map_fraction_map (K := K)).1 (irreducible_of_eisenstein_criterion (P := IsLocalRing.maximalIdeal V.1) inferInstance
    (by simp [Y.charpoly_monic.leadingCoeff]) (fun n hn => ?_) (by rw [charpoly_degree_eq_dim]; exact_mod_cast Fintype.card_pos) (fun e => ?_) Y.charpoly_monic.isPrimitive)
  · rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, h5, coeff_X_pow, if_neg]
    rintro rfl; simp at hn
  · have : ∀ a ∈ IsLocalRing.maximalIdeal V.1 ^ 2, V.1.valuation a < V.1.valuation (π : K) := fun a ha => by
      rw [pow_two] at ha
      refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b => V.1.valuation.map_add_lt
      rw [V.1.valuation_lt_one_iff] at ha hb
      rw [MulMemClass.coe_mul, map_mul]
      exact (mul_le_mul' (ht.2 _ ha) (ht.2 _ hb)).trans_lt (mul_lt_of_lt_one_right (valuation_units_pos _ _) ht.1)
    exact (this _ e).ne (by simpa using h3)

variable {X : Ce ka K}
theorem twistedNorm_scalar_mul (s : Kˣ) (δ : G X k) (n) : nm (tg X) n (io X (sc k s) * δ) = io X (sc k s) ^ n * nm (tg X) n δ := by
  induction n with
  | zero => simp [nm]
  | succ n ih => rw [twistedNorm_succ, twistedNorm_succ, ih, iterate_map_mul, iterate_fixed (tg_io_eq _), pow_succ, mul_assoc, mul_assoc, ← mul_assoc (nm _ _ _), ← io_scalar_mul_comm, mul_assoc]

theorem liftedWeights_four_of_traceFormula : E0 → ClosureApproximationDescent → WeightLiftsMatch → BaseChangeBasicFacts → BaseChangeAuxiliaryStatement := by
  rintro h hB - - ka K Om _ _ _ _ gen K0 om ψ k F pi T un - X m D v ω r l Φ δ hX hD - hl ⟨W', hW, H⟩ ⟨hv, -, -, -, c0, hi, hw, -⟩ hs
  obtain ⟨g, hg⟩ := exists_local_twistedConj_ne_zero_of_support h hB hX (by omega) hD H hl hs hv
  obtain ⟨h1, h2⟩ := mem_jj_and_ne_zero_of_bx_ne_zero hg
  have H := localExtensionProperties_of_isUnif h hX (un v)
  obtain ⟨c, hc, κ, hκ, γ, γ', e1, e2, e5, e3, e4⟩ := lifted_weight_value H hD hv (hW _ hv) h1
  obtain ⟨V, hV⟩ := H.ex
  have hI := (hD.2.2.2.2 _ hv).1
  obtain rfl : c = 1 := by
    rw [c0] at hc
    refine (Subgroup.closure_le ⊥).2 (fun g hg => Units.ext (sub_eq_zero.1 ?_)) hc
    exact constantExtensionSpan_le (W := ⊥) (fun y hy => by obtain rfl : y = 0 := (NonUnitalAlgebra.mem_bot.1 hy); simp) hg
  obtain rfl : γ = 1 := Units.ext (matrixBaseChangeHom_injective (X := X) (by
    rw [Units.val_one, map_one]; exact congrArg Units.val (e2.symm.trans (show _ = 1 by simp [TwistedNorm₃, nm]))))
  rw [one_mul] at e1 e4
  let π : X.Lˣ := Units.map (algebraMap K X.L : K →* X.L) (pi v)
  have i0 : ∀ y ∈ D.i v, ∀ a b, v.1.valuation (y a b) ≤ if b ≤ a then v.1.valuation (pi v : K) else 1 := fun y hy a b => by
    split_ifs with e
    · exact (un v).2 _ (((hi y).1 hy a b).2 e)
    · exact (v.1.valuation_le_one_iff _).2 ((hi y).1 hy a b).1
  have i1 : ∀ u ∈ OnePlusExtendedSubalgebra X (D.i v), MemProUnipotentIwahori V π u := fun u hu a b => by
    have := sub_one_mem_constantExtensionSpan_of_mem_JJ H hI hu
    generalize u.val - 1 = y at this
    induction this using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, rfl⟩ := hy
      have := i0 y hy a b
      split_ifs at this ⊢
      · exact (valuation_map_le_iff_of_comap_eq₂ _ hV _ _).2 this
      · simpa using (valuation_map_le_iff_of_comap_eq₂ _ hV _ 1).2 (by simpa using this)
    | zero => simp
    | add y z _ _ p q => exact Valuation.map_add_le _ p q
    | smul o y _ p =>
      rw [Matrix.smul_apply, Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 o))).trans p
  have i2 : ∀ i n, ResidueClassAtPlace V (AffineSimpleCoord π (nm (tg X) n κ) i) = ∑ a ∈ Finset.range n, ResidueClassAtPlace V (AffineSimpleCoord π ((tg X)^[a] κ) i) := fun i n => by
    induction n with
    | zero => simp [nm, AffineSimpleCoord, residueClass_eq_zero_iff]
    | succ n ih => rw [twistedNorm_succ, residueClass_affineSimpleCoord_mul (H.up V hV) (i1 _ (nm_tg_mem_jj hX hκ n).1) (i1 _ (nm_tg_mem_jj hX hκ n).2), ih, Finset.sum_range_succ]
  have i3 : ∀ i, ResidueClassAtPlace v (AffineSimpleCoord (pi v) γ' i) ≠ 0 := by
    have a := affineSimpleCoord_mem (h := γ') (i0 _ e3)
    rw [e4, hw γ' (mem_onePlusExtendedSubalgebra_one_of_sub_one_mem e3) ⟨∏ i, AffineSimpleCoord (pi v) γ' i, prod_mem fun i _ => a i⟩ (by simp only [Fin.prod_univ_castSucc, affineSimpleCoord_castSucc, affineSimpleCoord_last]),
      ← residueClass_coe, (residueClass_sum_and_prod a).2] at h2
    exact fun i e => h2 (by rw [Finset.prod_eq_zero (Finset.mem_univ i) e, MulChar.map_zero, mul_zero])
  have i4 := eisenstein_irreducible_charpoly_sub_one_of_proUnipotentIwahori (π := π) (H.up V hV) (i1 _ (nm_tg_mem_jj hX hκ X.n).1) fun i => by
    have a := fun n : Fin X.n => affineSimpleCoord_mem (i1 _ (nm_tg_mem_jj hX hκ n).2) i
    have e : ∑ n : Fin X.n, AffineSimpleCoord π ((tg X)^[n] κ) i = algebraMap K X.L (AffineSimpleCoord (pi v) γ' i) := by
      rw [Finset.sum_range, io_val_sub_one] at e5
      simp only [AffineSimpleCoord, ← Finset.sum_div, ← Matrix.sum_apply, ← e5, map_div₀, AffineRootScale]
      split_ifs <;> simp [π]
    rw [i2, Finset.sum_range, ← (residueClass_sum_and_prod a).1, Ne, residueClass_eq_zero_iff (sum_mem fun n _ => a n), e, valuation_map_lt_one_iff_of_comap_eq₅ _ hV, ← residueClass_eq_zero_iff (affineSimpleCoord_mem (i0 _ e3) i)]
    exact i3 i
  rw [← e1, twistedNorm_scalar_mul, io_sc_eq_sc_map, sc, ← map_pow] at i4
  generalize (_ ^ X.n : X.Lˣ) = s at i4
  have := irreducible_charpoly_aeval_linear i4 (s⁻¹).val (s⁻¹).ne_zero
  rw [← charpoly_units_conj' g]
  convert this
  rw [← mul_add_one, map_mul, map_add, aeval_X, map_one, sub_add_cancel, aeval_C, Units.val_mul, ← mul_assoc, ← TwistedNorm₃, norm_twistedConj_of_localExtension H]
  simp [algebraMap_eq_diagonal, Pi.algebraMap_def]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
