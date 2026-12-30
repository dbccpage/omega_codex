import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped TensorProduct
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z Polynomial Matrix
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFieldsProofs.UnipotentResidualBasis
variable {p : ℕ} [Fact p.Prime]
abbrev al : Qp p →+* TT p := algebraMap _ _

def AlgDvd (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b : PadicHodge.BmaxPlusWithCoefficients p ℤ_[p], b ≠ 0 → ∀ P : Polynomial ℤ_[p], P ≠ 0 →
    ∑ i ∈ Finset.range (P.natDegree + 1), PadicHodge.rB p _ (PadicHodge.aR p _ (P.coeff i)) * a ^ i * b ^ (P.natDegree - i) = 0 → b ∣ a

theorem isUnit_of_ne_zero_deRham {x : BdR p} (h : x ≠ 0) : IsUnit x := by
  obtain ⟨k, y, hy⟩ := W.D_rep x
  obtain ⟨m, v, rfl⟩ := D_fac (x := y) (fun e => h (by
    rw [e, map_zero] at hy; exact ((tU p).isUnit.pow k).mul_right_eq_zero.1 hy.symm))
  refine isUnit_of_mul_isUnit_right (x := (tU p).val ^ k) ?_
  erw [← hy]
  rw [map_mul, map_pow]
  refine ((IsUnit.pow m ?_)).mul (v.isUnit.map _)
  exact isUnit_dD_xB

theorem fix_div (hR : AlgDvd p) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {c c₀ : B1 p} (h0 : c₀ ≠ 0)
    (h : ∀ u ∈ U, c₀ * σT _ u c = σT _ u c₀ * c) : ∃ d, c = d * c₀ := by
  obtain ⟨d, b, hb⟩ := T_rep c₀
  obtain ⟨d', a, ha⟩ := T_rep c
  set A := tB p _ ^ d * a with hA
  set B := tB p _ ^ d' * b with hB
  have eA : bT p _ A = bT p _ (tB p _) ^ (d + d') * c := by rw [hA, map_mul, map_pow, ha]; ring
  have eB : bT p _ B = bT p _ (tB p _) ^ (d + d') * c₀ := by rw [hB, map_mul, map_pow, hb]; ring
  have hBn : B ≠ 0 := fun e => h0 (by
    rw [e, map_zero] at eB; exact (tT_unit.pow _).mul_right_eq_zero.1 eB.symm)
  have hκ : Function.Injective (κT (p := p)) := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨e, w, hw⟩ := T_rep y
    have : bT p _ w = 0 := by
      have := congrArg κT hw
      rw [map_mul, hy, mul_zero, κT_b] at this
      rw [ιp_inj (dD_injective (this.trans (map_zero _).symm) |>.trans (map_zero _).symm), map_zero]
    exact (tT_unit.pow _).mul_right_eq_zero.1 (hw.symm.trans this)
  obtain ⟨u₀, hu₀⟩ := isUnit_of_ne_zero_deRham (x := κT c₀) (fun e => h0 (hκ (e.trans (map_zero _).symm)))
  obtain ⟨α, hα⟩ := W.D_inv hU (κT c * ↑u₀⁻¹) fun g hg => by
    have e := congrArg κT (h g hg)
    rw [map_mul, map_mul, κT_σ, κT_σ, ← hu₀] at e
    have i : σD g ((u₀⁻¹ : (BdR p)ˣ) : BdR p) * σD g u₀.val = 1 := by rw [← map_mul]; simp
    calc σD g (κT c * ↑u₀⁻¹) = (u₀.val * σD g (κT c)) * σD g ↑u₀⁻¹ * ↑u₀⁻¹ := by
          rw [map_mul]; calc σD g (κT c) * σD g ↑u₀⁻¹ = (u₀.val * ↑u₀⁻¹) * (σD g (κT c) * σD g ↑u₀⁻¹) := by simp
            _ = _ := by ring
      _ = (σD g ↑u₀⁻¹ * σD g u₀.val) * κT c * ↑u₀⁻¹ := by rw [e]; ring
      _ = _ := by rw [i, one_mul]
  have hc : κT c = fZ p α * κT c₀ := by rw [← hα, ← hu₀]; simp [mul_assoc]
  obtain ⟨Q, hQ, hQα⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) α)
  obtain ⟨s, hs, hs'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ_[p]) Q
  set P := IsLocalization.integerNormalization (nonZeroDivisors ℤ_[p]) Q with hP
  have hPα : Polynomial.aeval α P = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ_[p], hs', Algebra.smul_def, map_mul, hQα, mul_zero]
  have hP0 : P ≠ 0 := fun e => by
    rw [e, Polynomial.map_zero] at hs'
    exact hQ ((smul_eq_zero.1 hs'.symm).resolve_left (nonZeroDivisors.ne_zero hs))
  have key : ∑ i ∈ Finset.range (P.natDegree + 1), rB p _ (aR p _ (P.coeff i)) * A ^ i * B ^ (P.natDegree - i) = 0 := by
    refine ιp_inj (dD_injective ?_)
    rw [← κT_b, ← κT_b, map_sum, map_sum, map_zero, map_zero]
    calc _ = ∑ i ∈ Finset.range (P.natDegree + 1),
          (fZ p (P.coeff i • α ^ i)) * κT (bT p _ B) ^ P.natDegree := Finset.sum_congr rfl fun i hi => by
            have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have e : κT (bT p _ A) = fZ p α * κT (bT p _ B) := by rw [eA, eB, map_mul, map_mul, hc]; ring
            have ez : κT (bT p _ (rB p _ (aR p _ (P.coeff i)))) = algebraMap ℤ_[p] (BdR p) (P.coeff i) := by
              rw [← κT.commutes (P.coeff i)]
              refine congrArg κT (congrArg (bT p _) (congrArg (rB p _) ?_))
              exact congrArg (algebraMap _ _) ((Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := ℤ_[p]) (B := Ainf p)).commutes (P.coeff i)).symm
            rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow, e, ez, mul_pow, map_smul, map_pow,
              Algebra.smul_def, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi', ← mul_assoc]
      _ = 0 := by
            rw [← Finset.sum_mul, ← map_sum, ← Polynomial.aeval_eq_sum_range, hPα, map_zero, zero_mul]
  obtain ⟨z, hz⟩ := hR A B hBn P hP0 key
  refine ⟨bT p _ z, (tT_unit.pow (d + d')).mul_left_cancel ?_⟩
  rw [← eA, hz, map_mul, eB]; ring

theorem fix_sol (hR : AlgDvd p) {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) {m n : ℕ} (hmn : m < n)
    (X : Matrix (Fin m) (Fin n) (TT p)) (R : Γ p → Matrix (Fin m) (Fin m) (TT p))
    (h : ∀ u ∈ U, R u * X.map (algClosureTensorMap (σT _ u)) = X) :
    ∃ v : Fin n → TT p, v ≠ 0 ∧ (∀ u ∈ U, ∀ j, algClosureTensorMap (σT _ u) (v j) = v j) ∧ X *ᵥ v = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
  let cd : (Fin n → TT p) → (Fin n × Module.Basis.ofVectorSpaceIndex ℚ_[p] (Qp p)) → B1 p := fun v z => co q1 (b.coord z.2) (v z.1)
  have ext0 : ∀ x : TT p, (∀ i, co q1 (b.coord i) x = 0) → x = 0 := fun x hx => co_ext q1 fun l => by
    rw [map_zero]
    obtain ⟨s, hs⟩ : ∃ s : Finset _, x = ∑ i ∈ s, b i ⊗ₜ co q1 (b.coord i) x := co_bas x
    rw [hs, map_sum]; exact Finset.sum_eq_zero fun i _ => by simp [hx i]
  have fin : ∀ v : Fin n → TT p, (Function.support (cd v)).Finite := fun v => by
    choose s hs using fun j => co_bas (v j)
    refine (Finset.univ.biUnion fun j => (s j).image fun i => (j, i)).finite_toSet.subset fun z hz => ?_
    by_contra hzs
    refine hz ?_
    change co q1 (b.coord z.2) (v z.1) = 0
    rw [hs z.1, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have ne : i ≠ z.2 := fun e => hzs (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z.1, Finset.mem_univ _, Finset.mem_image.2 ⟨i, hi, by rw [e]⟩⟩))
    rw [co_tmul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm ne), map_zero, zero_mul]
  obtain ⟨v₀, hv₀, hXv₀⟩ : ∃ v : Fin n → TT p, v ≠ 0 ∧ X *ᵥ v = 0 := by
    by_contra hh
    push Not at hh
    have hi : Function.Injective X.mulVecLin := (injective_iff_map_eq_zero _).2 fun v hv => by
      by_contra hv0; exact hh v hv0 hv
    have := le_of_fin_injective (TT p) X.mulVecLin hi
    omega
  have ex : ∃ N : ℕ, ∃ v : Fin n → TT p, v ≠ 0 ∧ X *ᵥ v = 0 ∧ (fin v).toFinset.card = N := ⟨_, v₀, hv₀, hXv₀, rfl⟩
  obtain ⟨v, hv, hXv, hc⟩ := Nat.find_spec ex
  have hmin : ∀ w : Fin n → TT p, X *ᵥ w = 0 → (fin w).toFinset.card < (fin v).toFinset.card → w = 0 := fun w hw hl => by
    by_contra hw0
    exact Nat.find_min ex (hc ▸ hl) ⟨w, hw0, hw, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z, cd v z ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hv (funext fun j => ext0 _ fun i => hh (j, i))
  set c₀ := cd v z₀ with hc₀
  have hrel : ∀ u ∈ U, ∀ z, c₀ * σT _ u (cd v z) = σT _ u c₀ * cd v z := fun u hu z => by
    set w : Fin n → TT p := fun j => (1 ⊗ₜ c₀) * algClosureTensorMap (σT _ u) (v j) - (1 ⊗ₜ σT _ u c₀) * v j with hw
    have cw : ∀ z, cd w z = c₀ * σT _ u (cd v z) - σT _ u c₀ * cd v z := fun z => by
      simp only [cd, hw, map_sub]
      rw [mul_comm (1 ⊗ₜ[ℤ_[p]] c₀), co_mul, co_tmap_eq_map_co, mul_comm (1 ⊗ₜ[ℤ_[p]] (σT _ u c₀)), co_mul]
      ring
    have hXu : X *ᵥ (fun j => algClosureTensorMap (σT _ u) (v j)) = 0 := by
      conv_lhs => rw [← h u hu]
      rw [← Matrix.mulVec_mulVec]
      have : X.map (algClosureTensorMap (σT _ u)) *ᵥ (fun j => algClosureTensorMap (σT _ u) (v j)) = 0 := funext fun i => by
        have := congrArg (algClosureTensorMap (σT _ u)) (congrFun hXv i)
        simpa [Matrix.mulVec, dotProduct] using this
      rw [this, Matrix.mulVec_zero]
    have hXw : X *ᵥ w = 0 := by
      have : w = (1 ⊗ₜ[ℤ_[p]] c₀ : TT p) • (fun j => algClosureTensorMap (σT _ u) (v j)) - (1 ⊗ₜ[ℤ_[p]] (σT _ u c₀) : TT p) • v := rfl
      rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hXu, hXv, smul_zero, smul_zero, sub_zero]
    have w0 : w = 0 := hmin w hXw (Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun z hz => by
        rw [Set.Finite.mem_toFinset, Function.mem_support] at hz ⊢
        exact fun e => hz (by rw [cw, e]; simp)) |>.2 ⟨z₀, by simpa using hz₀, by
          simp [cw, ← hc₀, mul_comm]⟩))
    have := cw z
    rw [w0] at this
    exact sub_eq_zero.1 (by simpa [cd] using this.symm)
  choose D hD using fun z => fix_div hR hU hz₀ (fun u hu => hrel u hu z)
  have hDf : ∀ u ∈ U, ∀ z, σT _ u (D z) = D z := fun u hu z => by
    have e := hrel u hu z
    rw [hD z, map_mul] at e
    have hu0 : σT _ u c₀ ≠ 0 := fun e' => hz₀ (by
      have := congrArg (σT _ u⁻¹) e'
      rwa [← σT_mul, inv_mul_cancel, σT_one, map_zero] at this)
    exact mul_left_cancel₀ (mul_ne_zero hz₀ hu0) (by linear_combination e)
  choose s hs using fun j => co_bas (v j)
  let v' : Fin n → TT p := fun j => ∑ i ∈ s j, b i ⊗ₜ D (j, i)
  have hv' : ∀ j, v j = v' j * (1 ⊗ₜ c₀) := fun j => by
    conv_lhs => rw [hs j]
    simp only [v', Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    exact Finset.sum_congr rfl fun i _ => by rw [← hD (j, i)]
  refine ⟨v', fun e => hv (funext fun j => by rw [hv', e]; simp), fun u hu j => by
    simp [v', map_sum, algClosureTensorMap, hDf u hu], funext fun i => ext0 _ fun l => ?_⟩
  have e : (X *ᵥ v') i * (1 ⊗ₜ c₀) = 0 := by
    have := congrFun hXv i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_mul, hv', mul_assoc] using this
  have := congrArg (co q1 (b.coord l)) e
  rw [co_mul, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right hz₀
where
  co_bas {p : ℕ} [Fact p.Prime] (x : TT p) : ∃ s : Finset (Module.Basis.ofVectorSpaceIndex ℚ_[p] (Qp p)),
      x = ∑ i ∈ s, (Module.Basis.ofVectorSpace ℚ_[p] (Qp p)) i ⊗ₜ co q1 ((Module.Basis.ofVectorSpace ℚ_[p] (Qp p)).coord i) x := by
    classical
    let b := Module.Basis.ofVectorSpace ℚ_[p] (Qp p)
    suffices ∃ s, ∀ s' ⊇ s, x = ∑ i ∈ s', b i ⊗ₜ co q1 (b.coord i) x from
      let ⟨s, h⟩ := this; ⟨s, h s subset_rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      refine ⟨(b.repr a).support, fun s hs => ?_⟩
      simp only [co_tmul, ← q_tmul, ← TensorProduct.sum_tmul]
      congr 1
      conv_lhs => rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hs _ (by simp)]
      rfl
    | add x y h h' =>
      obtain ⟨s, h⟩ := h
      obtain ⟨s', h'⟩ := h'
      refine ⟨s ∪ s', fun t ht => ?_⟩
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [← h t (Finset.subset_union_left.trans ht), ← h' t (Finset.subset_union_right.trans ht)]

theorem no_quot (hR : AlgDvd p) {n m : ℕ} (hmn : m < n) {H : Subgroup (Γ p)} {ρ : LRep p n}
    {rW : Γ p → Matrix (Fin n) (Fin n) (Qp p)} (hW : IsWeilDeligneRepOf H ρ rW 0) (hirr : Submodule.span (PadicHodge.Qp p) {M | ∃ γ ∈ H, ∃ a b : ℕ, PadicHodge.Deg γ a b ∧ rW γ = M} = ⊤)
    (Q : Matrix (Fin m) (Fin n) (Qp p)) (R : Γ p → Matrix (Fin m) (Fin m) (Qp p))
    (hQ : ∀ g ∈ H, Q * (ρ g).val = R g * Q) : Q = 0 := by
  obtain ⟨U, V, hU, hUH, hV, hN, hφ⟩ := SemistableCompatibility.WeilDeligneFrobeniusIterate.wd_full hW
  set V₀ : Matrix (Fin n) (Fin n) (TT p) := V.val.map fun f => f.coeff 0 with hV₀
  have eV : V.val = V₀.map C := by
    ext i j : 1
    have := congrFun (congrFun hN i) j
    simp [SemistableCompatibility.WeilDeligneFrobeniusIterate.NegDerivativeMatrix] at this
    rw [hV₀, Matrix.map_apply, Matrix.map_apply]
    have htf : IsAddTorsionFree (TT p) := ⟨fun n hn a b h => by
      simp only [nsmul_eq_mul] at h
      rw [← map_natCast (al (p := p))] at h
      exact ((IsUnit.mk0 (n : Qp p) (Nat.cast_ne_zero.2 hn)).map _).mul_left_cancel h⟩
    exact eq_C_of_derivative_eq_zero this
  have algC : ∀ M : Matrix (Fin n) (Fin n) (Qp p), M.map (algebraMap _ (TT p)[X]) = (M.map al).map C :=
    fun M => by ext i j : 1; rfl
  have itC : ∀ (k : ℕ) (M : Matrix (Fin n) (Fin n) (TT p)), (M.map C).map (⇑φX)^[k] = (M.map (⇑(algClosureTensorMap φT))^[k]).map C := fun k M => by
    rw [Matrix.map_map, Matrix.map_map]; congr 1; funext x
    exact (Function.Semiconj.iterate_right (f := C) (fun y => (φX_C y).symm) k x).symm
  have acC : ∀ g, acT σX ρ g V.val = ((ρ g).val.map (al) * V₀.map (algClosureTensorMap (σT _ g))).map C := fun g => by
    rw [acT, eV, algC, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    refine congrArg₂ (· * ·) rfl ?_
    ext i j : 1; simp only [Matrix.map_apply, Function.comp_apply]; exact σX_C g _
  have cinj : Function.Injective fun M : Matrix (Fin n) (Fin n) (TT p) => M.map C := fun A B e => by
    ext i j; exact C_injective (congrFun (congrFun e i) j)
  set X : Matrix (Fin m) (Fin n) (TT p) := Q.map (al) * V₀ with hX
  have hQ' : ∀ g ∈ H, Q.map (al) * (ρ g).val.map (al) =
      (R g).map (al) * Q.map (al) := fun g hg => by
    rw [← Matrix.map_mul, hQ g hg, Matrix.map_mul]
  have Xσ : ∀ g, X.map (algClosureTensorMap (σT _ g)) = Q.map (al) * V₀.map (algClosureTensorMap (σT _ g)) := fun g => by
    rw [hX, Matrix.map_mul, Matrix.map_map]
    congr 1; congr 1; funext a; exact AlgHom.commutes _ a
  have hfix : ∀ u ∈ U, (R u).map (al) * X.map (algClosureTensorMap (σT _ u)) = X := fun u hu => by
    have e : (ρ u).val.map (al) * V₀.map (algClosureTensorMap (σT _ u)) = V₀ :=
      cinj ((acC u).symm.trans ((hV u hu).trans eV))
    rw [Xσ, ← Matrix.mul_assoc, ← hQ' u (hUH hu), Matrix.mul_assoc, e]
  obtain ⟨v, hv0, hvf, hXv⟩ := fix_sol hR hU hmn X _ hfix
  let S : Submodule (Qp p) (Matrix (Fin n) (Fin n) (Qp p)) :=
    { carrier := {M | X *ᵥ (M.map (al) *ᵥ v) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [Matrix.map_add _ (map_add _), Matrix.add_mulVec, Matrix.mulVec_add, ha, hb, add_zero]
      smul_mem' := fun c a ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [show (c • a).map (al) = al c • a.map (al) by ext i j; simp,
          Matrix.smul_mulVec, Matrix.mulVec_smul, ha, smul_zero] }
  have hS : S = ⊤ := top_unique (hirr.symm.le.trans (Submodule.span_le.2 ?_))
  swap
  · rintro M ⟨g, hg, a, b, hd, rfl⟩
    obtain ⟨k, hk⟩ := SemistableCompatibility.WeilGroupFrobeniusDegree.deg_norm hd
    have rel : ∀ a b, Deg g a b → ((R g).map (al) * X.map (algClosureTensorMap (σT _ g))).map (⇑(algClosureTensorMap φT))^[b] =
        X.map (⇑(algClosureTensorMap φT))^[a] * (rW g).map (al) := fun a b hd => by
      have e := hφ g hg a b hd
      rw [acC, itC, eV, itC, algC, ← Matrix.map_mul] at e
      have e' := congrArg (fun M => Q.map (al) * M) (cinj e)
      have qm : ∀ (c : ℕ) (M : Matrix (Fin n) (Fin n) (TT p)),
          (Q.map (al) * M).map (⇑(algClosureTensorMap φT))^[c] = Q.map (al) * M.map (⇑(algClosureTensorMap φT))^[c] := fun c M => by
        rw [← AlgHom.coe_pow, Matrix.map_mul, Matrix.map_map]
        congr 1; congr 1; funext x; exact AlgHom.commutes _ x
      simp only [← Matrix.mul_assoc, ← qm] at e'
      rw [Xσ, ← Matrix.mul_assoc, ← hQ' g hg, Matrix.mul_assoc]
      rw [hX, ← Matrix.mul_assoc]
      exact e'
    have mv : ∀ (c : ℕ) (Y : Matrix (Fin m) (Fin n) (TT p)) (w : Fin n → TT p),
        Y.map (⇑(algClosureTensorMap φT))^[c] *ᵥ (fun j => (⇑(algClosureTensorMap φT))^[c] (w j)) = fun i => (⇑(algClosureTensorMap φT))^[c] ((Y *ᵥ w) i) := fun c Y w => by
      funext i; simp [← AlgHom.coe_pow, Matrix.mulVec, dotProduct, map_sum]
    have σv : ((R g).map (al) * X.map (algClosureTensorMap (σT _ g))) *ᵥ (fun j => algClosureTensorMap (σT _ g) (v j)) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have : X.map (algClosureTensorMap (σT _ g)) *ᵥ (fun j => algClosureTensorMap (σT _ g) (v j)) = 0 := funext fun i => by
        have := congrArg (algClosureTensorMap (σT _ g)) (congrFun hXv i)
        simpa [Matrix.mulVec, dotProduct] using this
      rw [this, Matrix.mulVec_zero]
    change X *ᵥ ((rW g).map (al) *ᵥ v) = 0
    rcases hk with hk | hk
    · have fv : (fun j => algClosureTensorMap (σT _ g) (v j)) = fun j => (⇑(algClosureTensorMap φT))^[k] (v j) :=
        funext fun j => SemistableCompatibility.GaloisActionAsFrobeniusIterate.tensor_galois_eq_frobenius_iterate_of_invariant hU (fun u hu => hvf u hu j) hk
      have e := congrArg (· *ᵥ fun j => algClosureTensorMap (σT _ g) (v j)) (rel k 0 hk)
      simp only [Function.iterate_zero, Matrix.map_id] at e
      rw [σv, fv, ← Matrix.mulVec_mulVec] at e
      have w : (rW g).map (al) *ᵥ (fun j => (⇑(algClosureTensorMap φT))^[k] (v j)) =
          fun j => (⇑(algClosureTensorMap φT))^[k] (((rW g).map (al) *ᵥ v) j) := funext fun j => by
        simp only [← AlgHom.coe_pow, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, al, AlgHom.commutes]
      rw [w, mv] at e
      exact funext fun i => φi.iterate k ((congrFun e i).symm.trans (iterate_map_zero _ k).symm)
    · have fv : ∀ j, (⇑(algClosureTensorMap φT))^[k] (algClosureTensorMap (σT _ g) (v j)) = v j :=
        fun j => SemistableCompatibility.GaloisActionAsFrobeniusIterate.tensor_frobenius_iterate_galois_of_invariant hU (fun u hu => hvf u hu j) hk
      have e := congrArg (· *ᵥ v) (rel 0 k hk)
      simp only [Function.iterate_zero, Matrix.map_id] at e
      rw [← Matrix.mulVec_mulVec] at e
      rw [← e]
      conv_lhs => rw [← funext fv]
      rw [mv, σv]
      funext i; exact iterate_map_zero _ k
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra hh; push Not at hh; exact hv0 (funext hh)
  have z : ∀ k j, X k j * v j₀ = 0 := fun k j => by
    have hm : Matrix.single j j₀ (1 : Qp p) ∈ S := hS ▸ Submodule.mem_top
    have := congrFun (show X *ᵥ ((Matrix.single j j₀ (1 : Qp p)).map (al) *ᵥ v) = 0 from hm) k
    rw [Matrix.map_single, map_one, Matrix.single_mulVec, one_mul] at this
    change (X *ᵥ Pi.single j (v j₀)) k = 0 at this
    rw [Matrix.mulVec_single] at this
    exact this
  obtain ⟨Vi, hVi⟩ : ∃ Vi : Matrix (Fin n) (Fin n) (TT p), V₀ * Vi = 1 := by
    refine ⟨(↑V⁻¹ : Matrix (Fin n) (Fin n) (TT p)[X]).map fun f => f.coeff 0, ?_⟩
    have e := congrArg (fun M => M.map (Polynomial.constantCoeff (R := TT p))) (show V.val * (↑V⁻¹ : Matrix _ _ (TT p)[X]) = 1 by simp)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e
    exact e
  have eQ : X * Vi = Q.map (al) := by rw [hX, Matrix.mul_assoc, hVi, Matrix.mul_one]
  refine Matrix.ext fun i j => ?_
  have e : al (Q i j) * v j₀ = 0 := by
    have := congrFun (congrFun eQ i) j
    rw [Matrix.map_apply] at this
    rw [← this, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_eq_zero fun l _ => by rw [mul_right_comm, z, zero_mul]
  by_contra hq
  exact hj₀ ((((IsUnit.mk0 (Q i j) hq).map (al)).mul_right_eq_zero).1 e)
where
  φi {p : ℕ} [Fact p.Prime] : Function.Injective (algClosureTensorMap (φT (p := p))) := (injective_iff_map_eq_zero _).2 fun x hx =>
    co_ext q1 fun l => by
      rw [map_zero]
      exact EichlerShimuraIwahori.CrystallineFrobeniusInjective.φT_inj ((co_tmap_eq_map_co q1 φT l x).symm.trans (by rw [hx, map_zero, map_zero]))

end ArtinAllFieldsProofs.UnipotentResidualBasis
