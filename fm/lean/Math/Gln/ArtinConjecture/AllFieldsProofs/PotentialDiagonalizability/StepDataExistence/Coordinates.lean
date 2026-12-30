import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

variable (E) in
abbrev bO : Module.Basis (Module.Free.ChooseBasisIndex ℤ_[p] (OE E)) ℤ_[p] (OE E) :=
  Module.Free.chooseBasis ℤ_[p] (OE E)

def tensorAinfCoord (i : Module.Free.ChooseBasisIndex ℤ_[p] (OE E)) : IntegersTensorAinf E →ₗ[ℤ_[p]] Ainf p :=
  TensorProduct.lift ((LinearMap.lsmul ℤ_[p] (Ainf p)).comp ((bO E).coord i))

theorem coordinate_tmul_eq_coord_smul (i) (a : OE E) (x : Ainf p) : tensorAinfCoord i (a ⊗ₜ x) = (bO E).coord i a • x := by
  simp [tensorAinfCoord]

theorem repr_T (r : IntegersTensorAinf E) : r = ∑ i, algebraMap _ (IntegersTensorAinf E) (bO E i) * iT E (tensorAinfCoord i r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [coordinate_tmul_eq_coord_smul, aT_eq, ainfInclusion_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    conv_lhs => rw [← (bO E).sum_repr a]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul, Module.Basis.coord_apply]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, mul_add, Finset.sum_add_distrib]

theorem coordinate_sum_basis_mul (c : Module.Free.ChooseBasisIndex ℤ_[p] (OE E) → Ainf p) (j) :
    tensorAinfCoord j (∑ i, algebraMap _ (IntegersTensorAinf E) (bO E i) * iT E (c i)) = c j := by
  classical
  simp only [map_sum, aT_eq, ainfInclusion_eq_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, coordinate_tmul_eq_coord_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

theorem ext_of_coord_eq₂ {r s : IntegersTensorAinf E} (h : ∀ i, tensorAinfCoord i r = tensorAinfCoord i s) : r = s := by
  rw [repr_T r, repr_T s]; simp only [h]

theorem coord_cmap (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (i) (r : IntegersTensorAinf E) : tensorAinfCoord i (coeffTensorMap _ f r) = f (tensorAinfCoord i r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [coeffTensorMap_tmul, coordinate_tmul_eq_coord_smul, coordinate_tmul_eq_coord_smul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem coord_algebraMap_padicInt_mul (z : ℤ_[p]) (i) (r : IntegersTensorAinf E) : tensorAinfCoord i (algebraMap ℤ_[p] (IntegersTensorAinf E) z * r) =
    algebraMap ℤ_[p] (Ainf p) z * tensorAinfCoord i r := by
  rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

theorem coord_algebraMap_coeff_mul (c : OE E) (i) (r : IntegersTensorAinf E) : tensorAinfCoord i (algebraMap _ (IntegersTensorAinf E) c * r) =
    ∑ j, (bO E).coord i (c * bO E j) • tensorAinfCoord j r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [aT_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, coordinate_tmul_eq_coord_smul]
    simp only [coordinate_tmul_eq_coord_smul, smul_smul]
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [← (bO E).sum_repr a]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  | add x y hx hy => simp only [mul_add, map_add, hx, hy, smul_add, Finset.sum_add_distrib]

variable {K : PadicCoeffField p} {W : Subring (Ainf p)} {u : Fl p} (hW : IsWittRingOfResidueField K W) (hv : IsTopologicallyNilpotentNeZero u)
include hW hv

theorem padicInt_smul_mem_SS (z : ℤ_[p]) {s : Ainf p} (hs : s ∈ BreuilKisinRingClosure W u) : z • s ∈ BreuilKisinRingClosure W u := by
  rw [Algebra.smul_def]; exact mul_mem (mem_closedAdjoin_of_mem (hW.zp z)) hs

theorem mem_breuilKisinCoeffSubmodule_iff {r : IntegersTensorAinf E} : r ∈ BreuilKisinCoeffSubmodule K E u ↔ ∀ i, tensorAinfCoord i r ∈ BreuilKisinRingClosure W u := by
  constructor
  · intro hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      intro i
      rw [coordinate_tmul_eq_coord_smul]; exact padicInt_smul_mem_SS hW hv _ ((mem_SS_iff_mem_Sfr hW hv).2 hs)
    | zero => intro i; simp
    | add x y _ _ a b => intro i; rw [map_add]; exact add_mem (a i) (b i)
    | smul c x _ a =>
      intro i
      rw [Algebra.smul_def, coord_algebraMap_coeff_mul]
      exact sum_mem fun j _ => padicInt_smul_mem_SS hW hv _ (a j)
  · intro h
    rw [repr_T r]
    refine sum_mem fun i _ => ?_
    rw [← Algebra.smul_def, show iT E (tensorAinfCoord i r) = (1 : OE E) ⊗ₜ tensorAinfCoord i r from rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (mem_SS_iff_mem_Sfr hW hv).1 (h i), rfl⟩)

theorem breuilKisinCoeffSubmodule_sat_p {r : IntegersTensorAinf E} (h : (p : IntegersTensorAinf E) * r ∈ BreuilKisinCoeffSubmodule K E u) : r ∈ BreuilKisinCoeffSubmodule K E u := by
  rw [mem_breuilKisinCoeffSubmodule_iff hW hv] at h ⊢
  intro i
  have := h i
  rw [show (p : IntegersTensorAinf E) = algebraMap ℤ_[p] (IntegersTensorAinf E) p by simp, coord_algebraMap_padicInt_mul] at this
  exact mem_SS_of_p_mul_mem hW hv (by simpa using this)

theorem breuilKisinCoeffSubmodule_sat {ϖ : OE E} (hϖ : IsUnif E ϖ) {r : IntegersTensorAinf E} (h : algebraMap _ (IntegersTensorAinf E) ϖ * r ∈ BreuilKisinCoeffSubmodule K E u) :
    r ∈ BreuilKisinCoeffSubmodule K E u := by
  obtain ⟨c, hc⟩ := u_dvd_p hϖ
  refine breuilKisinCoeffSubmodule_sat_p hW hv ?_
  have : (p : IntegersTensorAinf E) * r = c • (algebraMap _ (IntegersTensorAinf E) ϖ * r) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm c, ← hc, map_natCast]
  rw [this]; exact Submodule.smul_mem _ _ h

theorem breuilKisinCoeffSubmodule_closed_p {x : IntegersTensorAinf E} (h : ∀ N : ℕ, ∃ y ∈ BreuilKisinCoeffSubmodule K E u, (p : IntegersTensorAinf E) ^ N ∣ x - y) :
    x ∈ BreuilKisinCoeffSubmodule K E u := by
  rw [mem_breuilKisinCoeffSubmodule_iff hW hv]
  intro i
  refine mem_SS_of_mem_Cl fun k => ?_
  obtain ⟨y, hy, t, ht⟩ := h k
  refine ⟨tensorAinfCoord i y, (mem_breuilKisinCoeffSubmodule_iff hW hv).1 hy i, ?_⟩
  have : tensorAinfCoord i x - tensorAinfCoord i y = (p : Ainf p) ^ k * tensorAinfCoord i t := by
    rw [← map_sub, ht, show (p : IntegersTensorAinf E) ^ k = algebraMap ℤ_[p] (IntegersTensorAinf E) ((p : ℤ_[p]) ^ k) by
      rw [map_pow, map_natCast], coord_algebraMap_padicInt_mul, map_pow, map_natCast]
  show _ ∈ (J0 p ^ k).toAddSubgroup
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow p_mem_J k)

theorem breuilKisinCoeffSubmodule_closed {ϖ : OE E} (hϖ : IsUnif E ϖ) {x : IntegersTensorAinf E}
    (h : ∀ N : ℕ, ∃ y ∈ BreuilKisinCoeffSubmodule K E u, algebraMap _ (IntegersTensorAinf E) ϖ ^ N ∣ x - y) : x ∈ BreuilKisinCoeffSubmodule K E u := by
  refine breuilKisinCoeffSubmodule_closed_p hW hv fun N => ?_
  have h1 : ‖(ϖ : Qp p)‖ < 1 := hϖ.2.2.1
  have h0 : 0 < ‖(p : Qp p)‖ ^ N := pow_pos (norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) N
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one h0 h1
  obtain ⟨y, hy, hd⟩ := h M
  refine ⟨y, hy, dvd_trans ?_ hd⟩
  have : (p : OE E) ^ N ∣ ϖ ^ M := by
    have hp0 : (p : OE E) ≠ 0 := by
      intro e
      have h2 := congrArg (OE E).val e
      rw [map_natCast, map_zero] at h2
      exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h2)
    rw [O_dvd (pow_ne_zero _ hp0)]
    simp only [SubmonoidClass.coe_pow, norm_pow]
    exact hM.le.trans (by simp)
  simpa [map_pow] using map_dvd (algebraMap (OE E) (IntegersTensorAinf E)) this

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
