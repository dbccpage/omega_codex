import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.ArtinSchreierBlochKato
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
noncomputable section
open PadicHodge PadicHodge.G PadicHodge.W Filter Topology TensorProduct
namespace ArtinSoluble.C.Rec.Leg.BlochKato
variable {p : ℕ} [hp : Fact p.Prime] {g s : Γ p} {n : ℕ}

open P P.Log in
theorem wt_of_period {μ : Γ p → (Qp p)ˣ} {Ω : ℂ_[p]} (ne : Ω ≠ 0)
    (h : ∀ᶠ g in 𝓝 1, toPadicComplex₂ (μ g : Qp p) * σC (s * g * s⁻¹) Ω = toPadicComplex₂ (epsL g : Qp p) ^ n * Ω) : P.wt μ s = n := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Γ p → Qp p, ∀ g, φ g = epsL g ^ n / s⁻¹ (μ g) := ⟨_, fun _ => rfl⟩
  have co : ∀ a : Qp p, σC s⁻¹ (toPadicComplex₂ a) = toPadicComplex₂ (s⁻¹ a) := σC_coe _
  have ep : ∀ g : Γ p, s⁻¹ (epsL g : Qp p) = epsL g := fun g => (s⁻¹.restrictScalars ℤ_[p]).commutes _
  have ne := (map_ne_zero (σC s⁻¹)).2 ne
  have per : ∀ᶠ g in 𝓝 1, σC g (σC s⁻¹ Ω) = toPadicComplex₂ (φ g) * σC s⁻¹ Ω := h.mono fun g e => by
    have e := congrArg (σC s⁻¹) e
    rw [map_mul, map_mul, map_pow, co, co, ep, ← σC_mul, mul_assoc s, inv_mul_cancel_left, σC_mul] at e
    rw [hφ, map_div₀, map_pow, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ ((map_ne_zero _).2 (by simp))]
  have t := ((PhiModuleTheory.T.GaloisActionContinuity.cont_σC (σC s⁻¹ Ω)).tendsto 1).div_const (σC s⁻¹ Ω)
  rw [σC_one, div_self ne] at t
  refine HasWt.wt_eq (PadicPeriodWeights.hasWt_iff.2 ?_)
  obtain ⟨c, hc⟩ := ClassFieldsTheory.LA.Per.cob (φ := φ) ⟨_, ne, per⟩
  refine ⟨-c, ?_⟩
  filter_upwards [per, hc, Metric.tendsto_nhds.1 t _ (ClassFieldsTheory.LA.p_pos (p := p))] with g a b nr
  rw [a, mul_div_cancel_right₀ _ ne, dist_eq_norm] at nr
  have n0 : ‖φ g‖ = ‖(-1 : Qp p)‖ := IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_right (by
    simpa [sub_eq_add_neg] using (nr_iff.1 nr).trans_le (IsUltrametricDist.norm_natCast_le_one _ p)))
  have n1 := PadicPeriodWeights.norm_eq (H := ⊤) (g := g) PadicPeriodWeights.isChar_eps isOpen_univ trivial
  have n2 : ‖s⁻¹ (μ g : Qp p)‖ = 1 := by
    rwa [hφ, norm_div, norm_pow, n1, one_pow, norm_neg, norm_one, one_div, inv_eq_one] at n0
  rw [map_neg, ← neg_sub', ← (toCp_padicLog_eq_lg nr).trans b, ← map_neg, hφ, padicLogarithm_div (by simp [n1]) n2, plog_pow n1,
    padicLogarithm_galois (((isometry_gal s⁻¹).norm_map_of_map_zero (map_zero _) _).symm.trans n2), map_natCast, neg_sub, mul_comm]

theorem tiltEndomorphismMap_galois_tmul (a : Qp p) (b : Ainf p) : tiltEndomorphismMap (σF g) (a ⊗ₜ b) = a ⊗ₜ σA g b := rfl
theorem ofA_eq_one_tmul (b : Ainf p) : ofA b = 1 ⊗ₜ b := rfl

theorem eventually_cmp_wmap_eq (y : TensorAinf p) : ∀ᶠ g in 𝓝 1, cmp 1 (tiltEndomorphismMap (σF g) y) = σDp g (cmp 1 y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add _ _ a b => filter_upwards [a, b] with g a b; simp only [map_add, a, b]
  | tmul a b =>
    filter_upwards [(stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) a).mem_nhds (one_mem _)] with g (h : g a = a)
    simp only [tiltEndomorphismMap_galois_tmul, cmp_tmul, map_mul, galois_ainfToBdRPlus, galois_algClosureToBdRPlus, AlgEquiv.one_apply, h]

theorem wt_of_pole {μ : Γ p → (Qp p)ˣ} (hn : n ≠ 0) {y : TensorAinf p} {d : Ainf p} {m x : BdRPlus p} (d0 : aD p d ≠ 0)
    (inv : ∀ᶠ g in 𝓝 1, ofA d * ofA (σA (s * g * s⁻¹) d) ∣
      (μ g : Qp p) • tiltEndomorphismMap (σF (s * g * s⁻¹)) y * ofA d - y * ofA (σA (s * g * s⁻¹) d))
    (hm : Associated m (xiBdRPlus p)) (lead : m ^ n * cmp 1 y = aD p d * x) (ne : thD p x ≠ 0) : P.wt μ s = n := by
  obtain ⟨x, ne, lead⟩ : ∃ x, IsUnit x ∧ W.tD p ^ n * cmp 1 y = aD p d * x := by
    obtain ⟨u, e⟩ := hm.trans W.tBdRPlus_associated_xi.symm
    exact ⟨x * u.1 ^ n, ((G.D_unit x).2 ne).mul (u.isUnit.pow n), by rw [← e]; linear_combination u.1 ^ n * lead⟩
  refine wt_of_period ((G.D_unit x).1 ne) ?_
  filter_upwards [inv, ((IsTopologicalGroup.continuous_conj s).tendsto' 1 1 (by simp)).eventually (eventually_cmp_wmap_eq y)] with g ⟨r, e⟩ c
  rw [show epsL g = epsL (s * g * s⁻¹) from
    let f := MonoidHom.mk' (epsL (p := p)) fun a b => (P.PadicPeriodWeights.isChar_eps (H := ⊤)).1 a trivial b trivial
    show f g = f _ by simp]
  generalize s * g * s⁻¹ = j at *
  have e := congrArg (cmp 1) e
  have l := congrArg (σDp j) lead
  simp only [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, map_sub, map_mul, map_pow, c, ofA_eq_one_tmul, cmp_tmul, map_one, one_mul,
    mul_one, W.galois_tBdRPlus, ← galois_ainfToBdRPlus, AlgEquiv.one_apply, Algebra.algebraMap_self_apply] at e l
  have d1 : σDp j (aD p d) ≠ 0 := fun z => ((PeriodModulesAndTowers.PeriodRingRegularity.D_field ((map_ne_zero_iff _ dD_injective).2 d0)).map (σD j)).ne_zero (by rw [sD_d, z, map_zero])
  have k : fD p (μ g) * σDp j x = fD p (epsL j) ^ n * (x + W.tD p ^ n * cmp 1 r) :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero d0 d1) (pow_ne_zero n (W.tBdRPlus_associated_xi.ne_zero_iff.2 xB_ne_zero))) (by
      linear_combination (fD p (epsL j) * W.tD p) ^ n * (W.tD p ^ n * e + σDp j (aD p d) * lead) - W.tD p ^ n * aD p d * fD p (μ g) * l)
  have k := congrArg (thD p) k
  simp only [map_mul, map_pow, map_add, thetaBdR_algClosureToBdRPlus, thetaBdR_galois, (thetaBdR_eq_zero_iff_xi_dvd _).2 (W.tBdRPlus_associated_xi (p := p)).symm.dvd, zero_pow hn, zero_mul, add_zero] at k
  exact k

variable (p) in
def plus : Submodule ℤ_[p] (BdR p) :=
  Subalgebra.toSubmodule ⟨(dD p).rangeS, fun a => ⟨aD p (algebraMap _ _ a), rfl⟩⟩

variable (p) in
def be : Submodule ℤ_[p] (BdR p) := (LinearMap.eqLocus (φB (p := p)).toLinearMap .id).map (P.Cris.incl p).toLinearMap

theorem const_tensor {R E M ι : Type} [CommRing R] [AddCommGroup E] [Module R E] [Module.Flat R E] [AddCommGroup M] [Module R M] [Fintype ι]
    (A B : Submodule R M) (o : M) (h : ∀ x ∈ A, x ∈ B → ∀ a : E, ∃ c : E, c ⊗ₜ[R] o = a ⊗ₜ x) (a a' : ι → E) (b b' : ι → A)
    (z : ∑ i, a i ⊗ₜ[R] B.mkQ (b i) - ∑ i, a' i ⊗ₜ B.mkQ (b' i) = 0) : ∃ c, ∑ i, (a i ⊗ₜ[R] (b i).1 - a' i ⊗ₜ (b' i).1) = c ⊗ₜ o := by
  have k : ∀ y, A.subtype.lTensor E ((LinearMap.ker (B.mkQ ∘ₗ A.subtype)).subtype.lTensor E y) ∈
      LinearMap.range ((TensorProduct.mk R E M).flip o) := fun y => by
    induction y with
    | zero => simp
    | add _ _ a b => rw [map_add, map_add]; exact add_mem a b
    | tmul a x => exact h _ x.1.2 ((Submodule.Quotient.mk_eq_zero _).1 x.2) a
  obtain ⟨y, e⟩ := (Module.Flat.lTensor_exact E (B.mkQ ∘ₗ A.subtype).exact_subtype_ker_map (∑ i, (a i ⊗ₜ b i - a' i ⊗ₜ b' i))).1
    (by simpa using z)
  exact (k y).imp fun c k => by simpa [e] using k.symm

theorem exists_coboundary {ι : Type} [Fintype ι] (a : ι → Qp p) {y : ι → Ainf p} {b : ι → BdR p} {u : ι → BdRPlus p} {d : Ainf p} {χ : Qp p}
    (d0 : IsUnit (dD p (aD p d))) (m : ∀ i, b i ∈ P.BcrisFrobeniusInvariants p) (e : ∀ i, dD p (aD p d) * (b i - dD p (u i)) = dD p (aD p (y i)))
    (inv : ofA d * ofA (σA g d) ∣ χ • tiltEndomorphismMap (σF g) (∑ i, a i ⊗ₜ y i) * ofA d - (∑ i, a i ⊗ₜ y i) * ofA (σA g d)) :
    ∃ c, ∑ i, ((χ * a i) ⊗ₜ σD g (b i) - a i ⊗ₜ b i) = (c ⊗ₜ 1 : P.BdRScalarExtension p) := by
  have m' : ∀ i, σD g (b i) ∈ be p := fun i => by
    obtain ⟨c, f, e⟩ := P.Cris.mem_bcrisFrobeniusInvariants_iff.1 (m i)
    exact ⟨σB g c, (galois_frobenius_comm_bcris g c).symm.trans (congrArg _ f), e ▸ P.Cris.incl_σ g c⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Ainf p →ₗ[ℤ_[p]] BdR p ⧸ plus p, ∀ v b u,
      dD p (aD p d) * σD g (dD p (aD p d)) * (b - dD p u) = dD p (aD p v) → Λ v = (plus p).mkQ b := by
    obtain ⟨i, hi⟩ := (d0.mul (d0.map (σD g))).exists_left_inv
    refine ⟨(plus p).mkQ ∘ₗ LinearMap.mulLeft _ i ∘ₗ (⟨(dD p).comp (aD p), fun _ => rfl⟩ : Ainf p →ₐ[ℤ_[p]] BdR p).toLinearMap,
      fun v b u e => (Submodule.Quotient.eq _).2 ⟨-u, show _ = i * dD p (aD p v) - b from ?_⟩⟩
    rw [← e, ← mul_assoc, hi, map_neg]; ring
  have l0 := fun v => hΛ (d * σA g d * v) 0 (-aD p v) (by simp only [map_mul, map_neg, sD_d, galois_ainfToBdRPlus]; ring)
  have l1 := fun i => hΛ (σA g (y i) * d) (σD g (b i)) (σDp g (u i)) (by simp only [map_mul, ← galois_ainfToBdRPlus, ← sD_d, ← e, map_sub]; ring)
  have l2 := fun i => hΛ (y i * σA g d) (b i) (u i) (by simp only [map_mul, ← galois_ainfToBdRPlus, ← sD_d, ← e]; ring)
  have z : ∀ r : TensorAinf p, Λ.lTensor (Qp p) (ofA d * ofA (σA g d) * r) = 0 := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero]
    | add _ _ a b => rw [mul_add, map_add, a, b, add_zero]
    | tmul a v => simp only [ofA_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, l0, map_zero, tmul_zero]
  obtain ⟨r, hr⟩ := inv
  have z := z r
  rw [← hr] at z
  simp only [map_sub, map_sum, Finset.smul_sum, Finset.sum_mul, tiltEndomorphismMap_galois_tmul, smul_tmul', ofA_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    LinearMap.lTensor_tmul, l1, l2, smul_eq_mul, mul_one] at z
  have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  refine const_tensor (be p) (plus p) 1 (fun x h k a => ?_) _ _ (fun i => ⟨_, m' i⟩) (fun i => ⟨b i, P.Cris.mem_bcrisFrobeniusInvariants_iff.1 (m i)⟩) z
  obtain ⟨c, r, e⟩ := const_of_plus (P.Cris.mem_bcrisFrobeniusInvariants_iff.2 h) k
  refine ⟨r • (a / p ^ c), ?_⟩
  rw [smul_tmul, ← e, ← smul_tmul, Algebra.smul_def, map_pow, map_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))]

end ArtinSoluble.C.Rec.Leg.BlochKato
