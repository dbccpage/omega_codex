import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniformPeriodApproximation.LatticeEmbedding

open scoped TensorProduct

noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge PadicHodge.Z PadicHodge.G
variable {p : ℕ} [Fact p.Prime]
attribute [local instance] algB bdRPlusPadicIntAlgebra

abbrev FiltrationTensorSpan (E : ArtinSoluble.L.PField p) (κ : ℤ) : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (x : BdR p), x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p κ ∧ y = e ⊗ₜ x}
abbrev IntegralAinfTensorSpan (E : ArtinSoluble.L.PField p) (κ : ℤ) : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (a : Ainf p), ‖(e : PadicAlgCl p)‖ ≤ 1 ∧ y = e ⊗ₜ ArtinSoluble.P.DeRhamPeriods₂.ai a} ⊔ FiltrationTensorSpan E κ
abbrev IntegralAmaxTensorSpan (E : ArtinSoluble.L.PField p) : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (z : AmaxWithCoefficients p ℤ_[p]), ‖(e : PadicAlgCl p)‖ ≤ 1 ∧
    y = e ⊗ₜ W.dD p (PadicHodge.Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) z))}
abbrev BeS (E : ArtinSoluble.L.PField p) : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
  Submodule.span ℤ_[p] {y | ∃ (e : E) (b : BdR p), b ∈ ArtinSoluble.P.DeRhamPeriods₂.be p ∧ y = e ⊗ₜ b}

theorem dD_tD_pow_eq_tt (k : ℕ) : W.dD p (tD p ^ k) = ArtinSoluble.P.DeRhamPeriods₂.tt p k := by
  rw [ArtinSoluble.P.DeRhamPeriods₂.tt_nat, map_pow]

theorem dD_apply_mem_Fil_zero (y : BdRPlus p) : W.dD p y ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 0 :=
  ⟨thD p y, y, by rw [ArtinSoluble.P.DeRhamPeriods₂.tt_zero, one_mul], rfl⟩

theorem Fil_nat {k : ℕ} {x : BdR p} (h : x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p k) : ∃ y, x = W.dD p (tD p ^ k * y) := by
  obtain ⟨Ω, y, hy, -⟩ := h
  exact ⟨y, by rw [map_mul, dD_tD_pow_eq_tt, hy]⟩

variable (E : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] E]

theorem latticeEmbedding_mem_filtrationTensorSpan (z : BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E) : toE E (dA p) z ∈ FiltrationTensorSpan E 0 := by
  induction z with
  | zero => simp
  | tmul a o => exact Submodule.subset_span ⟨o, _, dD_apply_mem_Fil_zero a, rfl⟩
  | add a c ha hc => rw [map_add]; exact add_mem ha hc

theorem tmul_range (e : E) (y : BdRPlus p) : ∃ z, toE E (dA p) z = e ⊗ₜ W.dD p y := by
  obtain ⟨k, hk⟩ := exists_pow_mem E e
  obtain ⟨u, hu⟩ := ((PadicHodge.G.isUnit_p_bdRPlus (p := p)).pow k).exists_right_inv
  refine ⟨(u * y) ⊗ₜ (⟨_, hk⟩ : UnitBallSubalgebra E), ?_⟩
  rw [latticeEmbedding_tmul]
  show ((p : E) ^ k * e) ⊗ₜ W.dD p (u * y) = _
  have e1 : (p : E) ^ k * e = ((p : ℤ_[p]) ^ k) • e := by rw [Algebra.smul_def, map_pow, map_natCast]
  rw [e1, TensorProduct.smul_tmul, Algebra.smul_def]
  congr 1
  rw [map_pow, map_natCast, ← map_natCast (W.dD p), ← map_pow, ← map_mul, ← mul_assoc, hu, one_mul]

theorem exists_latticeEmbedding_eq_of_mem_filtrationTensorSpan {x : E ⊗[ℤ_[p]] BdR p} (h : x ∈ FiltrationTensorSpan E 0) : ∃ z, toE E (dA p) z = x := by
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ ?_ ?_ h
  · rintro _ ⟨e, x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := Fil_nat (k := 0) (by exact_mod_cast hx)
    exact tmul_range E e _
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
    exact ⟨a + c, map_add _ _ _⟩
  · rintro r _ _ ⟨a, rfl⟩
    exact ⟨r • a, map_smul _ _ _⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ_[p] (UnitBallSubalgebra E))

theorem alg_coordSubgroup {k : ℕ} {a : ℤ} {x : BdRPlus p} (h : x ∈ (S0 p).G k a) :
    algebraMap (BdRPlus p) (BdRPlus p ⊗[ℤ_[p]] UnitBallSubalgebra E) x ∈ coordSubgroup b ((S0 p).G k a) := fun i => by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, tensorCoord_tmul]
  exact lin.Gsmul _ _ _ _ h

theorem exists_lift_of_mem_integralAinfTensorSpan {k : ℕ} {x : E ⊗[ℤ_[p]] BdR p} (h : x ∈ IntegralAinfTensorSpan E k) :
    ∃ z ∈ coordSubgroup b ((S0 p).G k 0), toE E (dA p) z = x := by
  let M : Submodule ℤ_[p] (E ⊗[ℤ_[p]] BdR p) :=
    { carrier := {x | ∃ z ∈ coordSubgroup b ((S0 p).G k 0), toE E (dA p) z = x}
      zero_mem' := ⟨0, zero_mem _, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
        exact ⟨a + c, add_mem ha hc, map_add _ _ _⟩
      smul_mem' := by
        rintro r _ ⟨a, ha, rfl⟩
        refine ⟨r • a, fun i => ?_, map_smul _ _ _⟩
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[p] (BdRPlus p), coord_algebraMap_mul, ← Algebra.smul_def]
        exact lin.Gsmul _ _ _ _ (ha i) }
  refine (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) : IntegralAinfTensorSpan E k ≤ M) h
  · rintro _ ⟨e, a, he, rfl⟩
    refine ⟨aD p a ⊗ₜ (⟨e, he⟩ : UnitBallSubalgebra E), fun i => ?_, ?_⟩
    · rw [tensorCoord_tmul]; exact lin.Gsmul _ _ _ _ (ainf_mem_deRhamLattice k a)
    · rw [latticeEmbedding_tmul, ArtinSoluble.P.DeRhamPeriods₂.ai_eq_dD_aD]; rfl
  · rintro _ ⟨e, x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := Fil_nat hx
    obtain ⟨u, hu⟩ := (associated_tBdRPlus_xi (p := p)).symm
    obtain ⟨z, hz⟩ := tmul_range E e ((u : BdRPlus p) ^ k * y)
    refine ⟨algebraMap (BdRPlus p) _ (xiBdRPlus p ^ k) * z, fun i => ?_, ?_⟩
    · rw [coord_algebraMap_mul]; exact (S0 p).Gxi k 0 _
    · rw [map_mul, hz, latticeEmbedding_algebraMap, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      show e ⊗ₜ (W.dD p (xiBdRPlus p ^ k) * _) = _
      rw [← map_mul, ← mul_assoc, ← mul_pow, hu]

theorem exists_mem_integralAmaxTensorSpan_eq_prime_pow_mul {n : ℕ} {s : ℤ} (hs : (n : ℤ) ≤ s) {x : B0 p ⊗[ℤ_[p]] UnitBallSubalgebra E}
    (hx : x ∈ coordSubgroup b ((S0 p).F s)) :
    ∃ y ∈ IntegralAmaxTensorSpan E, toE E ((dA p).comp (iA p)) x = (p : E ⊗[ℤ_[p]] BdR p) ^ n * y := by
  have h : ∀ i, ∃ z, tensorBasisCoord b (B0 p) x i = (p : B0 p) ^ n * algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) z := fun i => by
    have := (S0 p).Fmono hs (hx i)
    rw [S0_F, mem_FB_natCast_iff_SmB] at this
    exact this
  choose z hz using h
  refine ⟨∑ i, (b i : E) ⊗ₜ W.dD p (PadicHodge.Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) (z i))),
    sum_mem fun i _ => Submodule.subset_span ⟨_, z i, (b i).2, rfl⟩, ?_⟩
  rw [latticeEmbedding_eq_sum_basis E _ b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_natCast (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := E) (B := BdR p)), ← map_pow,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hz, map_mul, map_pow,
    map_natCast]
  rfl

def beA : E ⊗[ℤ_[p]] ArtinSoluble.P.DeRhamPeriods₂.be p →ₐ[ℤ_[p]] E ⊗[ℤ_[p]] BdR p :=
  Algebra.TensorProduct.map (AlgHom.id ℤ_[p] E) (ArtinSoluble.P.DeRhamPeriods₂.be p).val

theorem beTensorMap_mem_beSpan (z : E ⊗[ℤ_[p]] ArtinSoluble.P.DeRhamPeriods₂.be p) : beA E z ∈ BeS E := by
  induction z with
  | zero => simp
  | tmul a c => exact Submodule.subset_span ⟨a, c, c.2, rfl⟩
  | add a c ha hc => rw [map_add]; exact add_mem ha hc

theorem exists_beTensorMap_eq_of_mem_beSpan {x : E ⊗[ℤ_[p]] BdR p} (h : x ∈ BeS E) : ∃ z, beA E z = x := by
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩ ?_ ?_ h
  · rintro _ ⟨e, c, hc, rfl⟩
    exact ⟨e ⊗ₜ ⟨c, hc⟩, rfl⟩
  · rintro _ _ _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
    exact ⟨a + c, map_add _ _ _⟩
  · rintro r _ _ ⟨a, rfl⟩
    exact ⟨r • a, map_smul _ _ _⟩

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation
