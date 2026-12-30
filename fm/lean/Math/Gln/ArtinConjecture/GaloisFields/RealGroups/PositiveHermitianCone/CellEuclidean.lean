import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.Cone
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_cell

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

variable (ι N) in
def PosDefTuplesDetProdOne : Type := {Q : ι → Mxn N // (∀ w, (Q w).PosDef) ∧ ∏ w, (Q w).det = 1}

instance : TopologicalSpace (PosDefTuplesDetProdOne ι N) := instTopologicalSpaceSubtype

variable (ι N) in
abbrev Vsp : Type := ι → hermitianSubspace N

variable (ι N) in
def trL : Vsp ι N →ₗ[ℝ] ℝ where
  toFun x := ∑ w, ((x w : Mxn N).trace).re
  map_add' x y := by simp [Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Matrix.trace_smul, Finset.mul_sum]

theorem totalTrace_apply (x : Vsp ι N) : trL ι N x = ∑ w, ((x w : Mxn N).trace).re := rfl

theorem trace_re_pos {A : Mxn N} (hA : A.PosDef) (hN : 0 < N) : 0 < A.trace.re := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (Complex.pos_iff.1 hA.trace_pos).1

def hq (Q : PosDefTuplesDetProdOne ι N) : Vsp ι N := fun w => ⟨Q.1 w, (Q.2.1 w).1⟩

theorem totalTrace_hermitianTuple_pos [Nonempty ι] (hN : 0 < N) (Q : PosDefTuplesDetProdOne ι N) : 0 < trL ι N (hq Q) :=
  Finset.sum_pos (fun w _ => trace_re_pos (Q.2.1 w) hN) Finset.univ_nonempty

variable (ι N) in
def slc : Type := {x : Vsp ι N // (∀ w, (x w : Mxn N).PosDef) ∧ trL ι N x = 1}

instance : TopologicalSpace (slc ι N) := instTopologicalSpaceSubtype

def dP (x : Vsp ι N) : ℂ := ∏ w, (x w : Mxn N).det

theorem det_rsmul (t : ℝ) (A : Mxn N) : (t • A).det = (t : ℂ) ^ N * A.det := by
  rw [← Complex.coe_smul, Matrix.det_smul, Fintype.card_fin]

theorem dP_smul (t : ℝ) (x : Vsp ι N) : dP (t • x) = (t : ℂ) ^ (N * Fintype.card ι) * dP x := by
  simp only [dP, Pi.smul_apply, Submodule.coe_smul, det_rsmul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, pow_mul]

theorem dP_pos {x : Vsp ι N} (hx : ∀ w, (x w : Mxn N).PosDef) : 0 < dP x :=
  Finset.prod_pos fun w _ => (hx w).det_pos

theorem eq_re_of_pos {z : ℂ} (hz : 0 < z) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [(Complex.pos_iff.1 hz).2])

theorem rpow_pow_inv {d : ℝ} (hd : 0 < d) {m : ℕ} (hm : 0 < m) : (d ^ (-(1 / (m : ℝ)))) ^ m = d⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
  have : -(1 / (m : ℝ)) * m = -1 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [this, Real.rpow_neg_one]

theorem pow_rpow_inv {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) : ((s⁻¹) ^ m) ^ (-(1 / (m : ℝ))) = s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hs).le]
  have : (m : ℝ) * -(1 / (m : ℝ)) = -1 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [this, Real.rpow_neg_one, inv_inv]

variable (ι N) in
abbrev rankMulCardExponent : ℕ := N * Fintype.card ι

def tS (x : Vsp ι N) : ℝ := (dP x).re ^ (-(1 / (rankMulCardExponent ι N : ℝ)))

theorem auxQuantity_pos {x : Vsp ι N} (hx : ∀ w, (x w : Mxn N).PosDef) : 0 < tS x :=
  Real.rpow_pos_of_pos (Complex.pos_iff.1 (dP_pos hx)).1 _

theorem rankMulCardExponent_pos [Nonempty ι] (hN : 0 < N) : 0 < rankMulCardExponent ι N := Nat.mul_pos hN Fintype.card_pos

def scaleToDetProdOne [Nonempty ι] (hN : 0 < N) (x : slc ι N) : PosDefTuplesDetProdOne ι N :=
  ⟨fun w => tS x.1 • (x.1 w : Mxn N), fun w => PosDef.smul (x.2.1 w) (auxQuantity_pos x.2.1), by
    have h := dP_smul (tS x.1) x.1
    simp only [dP, Pi.smul_apply, Submodule.coe_smul] at h
    rw [h]
    have hd := (Complex.pos_iff.1 (dP_pos x.2.1)).1
    have e := eq_re_of_pos (dP_pos x.2.1)
    rw [show (∏ w, (x.1 w : Mxn N).det) = dP x.1 from rfl, e]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, tS, rpow_pow_inv hd (rankMulCardExponent_pos hN),
      inv_mul_cancel₀ hd.ne', Complex.ofReal_one]⟩

def scaleToTraceSumOne [Nonempty ι] (hN : 0 < N) (Q : PosDefTuplesDetProdOne ι N) : slc ι N :=
  ⟨(trL ι N (hq Q))⁻¹ • hq Q, fun w => PosDef.smul (Q.2.1 w) (inv_pos.2 (totalTrace_hermitianTuple_pos hN Q)), by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (totalTrace_hermitianTuple_pos hN Q).ne']⟩

theorem hq_scaleToDetProdOne [Nonempty ι] (hN : 0 < N) (x : slc ι N) : hq (scaleToDetProdOne hN x) = tS x.1 • x.1 := rfl

theorem detProd_hermitianTuple (Q : PosDefTuplesDetProdOne ι N) : dP (hq Q) = 1 := Q.2.2

theorem continuous_hermitianTuple : Continuous (hq : PosDefTuplesDetProdOne ι N → Vsp ι N) :=
  continuous_pi fun w => ((continuous_apply w).comp continuous_subtype_val).subtype_mk _

theorem cont_dP : Continuous (dP : Vsp ι N → ℂ) :=
  continuous_finsetProd _ fun w _ => (continuous_subtype_val.comp (continuous_apply w)).matrix_det

def scaleH [Nonempty ι] (hN : 0 < N) : PosDefTuplesDetProdOne ι N ≃ₜ slc ι N where
  toFun := scaleToTraceSumOne hN
  invFun := scaleToDetProdOne hN
  left_inv Q := by
    have hs := totalTrace_hermitianTuple_pos hN Q
    have e1 : dP (scaleToTraceSumOne hN Q).1 = (((trL ι N (hq Q))⁻¹ ^ rankMulCardExponent ι N : ℝ) : ℂ) := by
      rw [scaleToTraceSumOne, dP_smul, detProd_hermitianTuple, mul_one, Complex.ofReal_pow]
    have e2 : tS (scaleToTraceSumOne hN Q).1 = trL ι N (hq Q) := by
      rw [tS, e1, Complex.ofReal_re, pow_rpow_inv hs (rankMulCardExponent_pos hN)]
    refine Subtype.ext (funext fun w => ?_)
    show tS (scaleToTraceSumOne hN Q).1 • ((trL ι N (hq Q))⁻¹ • Q.1 w) = Q.1 w
    rw [e2, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  right_inv x := by
    have ht := auxQuantity_pos x.2.1
    refine Subtype.ext ?_
    show (trL ι N (hq (scaleToDetProdOne hN x)))⁻¹ • hq (scaleToDetProdOne hN x) = x.1
    rw [hq_scaleToDetProdOne, map_smul, x.2.2, smul_eq_mul, mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  continuous_toFun := by
    have c1 : Continuous fun Q : PosDefTuplesDetProdOne ι N => trL ι N (hq Q) :=
      (trL ι N).continuous_of_finiteDimensional.comp continuous_hermitianTuple
    exact ((c1.inv₀ fun Q => (totalTrace_hermitianTuple_pos hN Q).ne').smul continuous_hermitianTuple).subtype_mk _
  continuous_invFun := by
    have c0 : Continuous fun x : slc ι N => x.1 := continuous_subtype_val
    have c1 : Continuous fun x : slc ι N => tS x.1 :=
      (Complex.continuous_re.comp (cont_dP.comp c0)).rpow_const fun x =>
        Or.inl (Complex.pos_iff.1 (dP_pos x.2.1)).1.ne'
    exact (continuous_pi fun w => c1.smul (continuous_subtype_val.comp ((continuous_apply w).comp c0))).subtype_mk _

variable (ι N) in
def pZ : Vsp ι N := fun _ => ((rankMulCardExponent ι N : ℝ))⁻¹ • hermitianIdentity N

theorem totalTrace_basePoint [Nonempty ι] (hN : 0 < N) : trL ι N (pZ ι N) = 1 := by
  have hm : ((rankMulCardExponent ι N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (rankMulCardExponent_pos (ι := ι) hN).ne'
  rw [totalTrace_apply]
  simp only [pZ, hermitianIdentity, Submodule.coe_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ]
  simp only [rankMulCardExponent, Nat.cast_mul] at hm ⊢
  simp
  field_simp

variable (ι N) in
def uS : Set (LinearMap.ker (trL ι N)) := {k | ∀ w, ((k : Vsp ι N) + pZ ι N) w ∈ posCone N}

theorem isOpen_traceSlice : IsOpen (uS ι N) := by
  have hW : IsOpen (⋂ w, (fun p : Vsp ι N => p w) ⁻¹' posCone N) :=
    isOpen_iInter_of_finite fun w => (posCone_open N).preimage (continuous_apply w)
  have e : uS ι N = (fun k : LinearMap.ker (trL ι N) => (k : Vsp ι N) + pZ ι N) ⁻¹'
      (⋂ w, (fun p : Vsp ι N => p w) ⁻¹' posCone N) := by
    ext k
    simp only [uS, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter]
  rw [e]
  exact hW.preimage (continuous_subtype_val.add continuous_const)

theorem convex_traceSlice : Convex ℝ (uS ι N) := by
  intro k hk l hl a b ha hb hab
  have e : ((a • k + b • l : LinearMap.ker (trL ι N)) : Vsp ι N) + pZ ι N =
      a • ((k : Vsp ι N) + pZ ι N) + b • ((l : Vsp ι N) + pZ ι N) := by
    have : a • ((k : Vsp ι N) + pZ ι N) + b • ((l : Vsp ι N) + pZ ι N) =
        a • (k : Vsp ι N) + b • (l : Vsp ι N) + (a + b) • pZ ι N := by module
    rw [this, hab, one_smul]
    rfl
  intro w
  rw [e]
  exact posCone_convex N (hk w) (hl w) ha hb hab

theorem zero_mem_traceSlice [Nonempty ι] (hN : 0 < N) : (0 : LinearMap.ker (trL ι N)) ∈ uS ι N := by
  intro w
  show (((0 : Vsp ι N) + pZ ι N) w : Mxn N).PosDef
  rw [zero_add]
  have hm : (0 : ℝ) < (rankMulCardExponent ι N : ℝ) := by exact_mod_cast rankMulCardExponent_pos (ι := ι) hN
  exact PosDef.smul (hermitianIdentity_mem_posCone N) (inv_pos.2 hm)

def shiftF [Nonempty ι] (hN : 0 < N) (x : slc ι N) : uS ι N := by
  refine ⟨⟨x.1 - pZ ι N, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker, map_sub, x.2.2, totalTrace_basePoint hN, sub_self]
  · intro w
    show ((x.1 - pZ ι N + pZ ι N) w : Mxn N).PosDef
    rw [sub_add_cancel]
    exact x.2.1 w

def shiftB [Nonempty ι] (hN : 0 < N) (k : uS ι N) : slc ι N := by
  refine ⟨k.1.1 + pZ ι N, k.2, ?_⟩
  rw [map_add, LinearMap.mem_ker.1 k.1.2, totalTrace_basePoint hN, zero_add]

def shiftH [Nonempty ι] (hN : 0 < N) : slc ι N ≃ₜ uS ι N where
  toFun := shiftF hN
  invFun := shiftB hN
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (Subtype.ext (add_sub_cancel_right _ _))
  continuous_toFun := ((continuous_subtype_val.sub continuous_const).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).add continuous_const).subtype_mk _

theorem finrank_ker [Nonempty ι] (hN : 0 < N) :
    Module.finrank ℝ (LinearMap.ker (trL ι N)) = Fintype.card ι * N ^ 2 - 1 := by
  have h1 := (trL ι N).finrank_range_add_finrank_ker
  have hs : LinearMap.range (trL ι N) = ⊤ :=
    LinearMap.range_eq_top.2 fun t => ⟨t • pZ ι N, by rw [map_smul, totalTrace_basePoint hN, smul_eq_mul, mul_one]⟩
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at h1
  simp only [finrank_herm, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  generalize Fintype.card ι * N ^ 2 = M at h1 ⊢
  omega

variable (ι N) in
def kerFlat :
    LinearMap.ker (trL ι N) ≃L[ℝ] (Fin (Module.finrank ℝ (LinearMap.ker (trL ι N))) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (E := LinearMap.ker (trL ι N))
    (F := Fin (Module.finrank ℝ (LinearMap.ker (trL ι N))) → ℝ) (by simp only [Module.finrank_fin_fun]; try rfl)

theorem posDefDetOneTuples_homeomorph_euclidean₂ [Nonempty ι] (hN : 0 < N) :
    Nonempty (PosDefTuplesDetProdOne ι N ≃ₜ (Fin (Fintype.card ι * N ^ 2 - 1) → ℝ)) := by
  have ho : IsOpen ((kerFlat ι N).symm ⁻¹' uS ι N) := isOpen_traceSlice.preimage (kerFlat ι N).symm.continuous
  have hc : Convex ℝ ((kerFlat ι N).symm ⁻¹' uS ι N) :=
    convex_traceSlice.linear_preimage (kerFlat ι N).symm.toLinearEquiv.toLinearMap
  have hn : ((kerFlat ι N).symm ⁻¹' uS ι N).Nonempty :=
    ⟨kerFlat ι N 0, by
      show (kerFlat ι N).symm (kerFlat ι N 0) ∈ uS ι N
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact zero_mem_traceSlice hN⟩
  obtain ⟨e⟩ := UniformisedCohomology.convexCellThm _ _ ho hc hn
  rw [Module.finrank_fin_fun] at e
  have e2 : uS ι N ≃ₜ ((kerFlat ι N).symm ⁻¹' uS ι N) :=
    (kerFlat ι N).toHomeomorph.subtype fun k => by
      show k ∈ uS ι N ↔ (kerFlat ι N).symm (kerFlat ι N k) ∈ uS ι N
      rw [ContinuousLinearEquiv.symm_apply_apply]
  have f := (((scaleH hN).trans (shiftH hN)).trans e2).trans e
  rw [finrank_ker hN] at f
  exact ⟨f⟩

end ArtinGaloisProofs.t6_cell
