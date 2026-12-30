import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreParallelWeightTwo
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.ResiduallyIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.HilbertFormStatement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
open NumberField IsDedekindDomain Filter Valued
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible
namespace SerreEigenvalueIntegrality
open SerreParallelWeightTwo OpenLevelForms

section residue
variable {p : ℕ} [Fact p.Prime]

theorem mem_int (x : PadicAlgCl p) : x ∈ 𝒪[PadicAlgCl p] ↔ ‖x‖ ≤ 1 := by
  show Valued.v x ≤ 1 ↔ _
  rw [PadicAlgCl.valuation_def]
  exact NNReal.coe_le_one

theorem mem_padicAlgClValuationRing_iff (x : PadicAlgCl p) : x ∈ PadicAlgClValuationRing p ↔ ‖x‖ ≤ 1 := by
  show Valued.v x ≤ 1 ↔ _
  rw [PadicAlgCl.valuation_def]
  exact NNReal.coe_le_one

def toInt : PadicAlgClValuationRing p →+* 𝒪[PadicAlgCl p] where
  toFun y := ⟨y.1, (mem_int _).2 ((mem_padicAlgClValuationRing_iff _).1 y.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem red_zero (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) (y : PadicAlgClValuationRing p) (hy : ¬ IsUnit y) : θ (toInt y) = 0 := by
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have n1 : ‖(y : PadicAlgCl p)‖ < 1 := by
    by_contra h
    have h1 : 1 ≤ ‖(y : PadicAlgCl p)‖ := not_lt.1 h
    have y0 : (y : PadicAlgCl p) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos h1)
    have hi : (y : PadicAlgCl p)⁻¹ ∈ PadicAlgClValuationRing p := (mem_padicAlgClValuationRing_iff _).2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1)
    exact hy (IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ y0)))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hp0) n1
  have hu : (y : PadicAlgCl p) ^ n / p ∈ 𝒪[PadicAlgCl p] := (mem_int _).2 (by
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hn.le (norm_nonneg _))
  have e : toInt y ^ n = (p : 𝒪[PadicAlgCl p]) * ⟨_, hu⟩ := Subtype.ext (by
    show (y : PadicAlgCl p) ^ n = (p : PadicAlgCl p) * ((y : PadicAlgCl p) ^ n / p)
    field_simp)
  have z : θ (toInt y) ^ n = 0 := by
    rw [← map_pow, e, map_mul, map_natCast, CharP.cast_eq_zero (PrimeFieldAlgebraicClosure₂ p) p, zero_mul]
  by_contra hne
  exact pow_ne_zero n hne z

theorem locHom (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) : IsLocalHom (θ.comp (toInt (p := p))) :=
  ⟨fun y hy => by_contra fun h => (isUnit_iff_ne_zero.1 hy) (red_zero θ y h)⟩

def resMap (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) : PadicAlgClResidueField₂ p →+* PrimeFieldAlgebraicClosure₂ p :=
  haveI := locHom θ
  IsLocalRing.ResidueField.lift (θ.comp toInt)

theorem resMap_res (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) (c : PadicAlgClValuationRing p) :
    resMap θ (IsLocalRing.residue (PadicAlgClValuationRing p) c) = θ (toInt c) :=
  haveI := locHom θ
  IsLocalRing.ResidueField.lift_residue_apply _ _

theorem resMap_surj (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) : Function.Surjective (resMap θ) := by
  have ac : IsAlgClosed (PadicAlgClResidueField₂ p) := ValuationSubring.isAlgClosed_residueField _
  let _ : Algebra (PadicAlgClResidueField₂ p) (PrimeFieldAlgebraicClosure₂ p) := (resMap θ).toAlgebra
  have cp : CharP (PadicAlgClResidueField₂ p) p := (RingHom.charP_iff (resMap θ) (resMap θ).injective p).2 inferInstance
  have : Algebra.IsIntegral (PadicAlgClResidueField₂ p) (PrimeFieldAlgebraicClosure₂ p) := ⟨fun x => by
    obtain ⟨f, mf, hf⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral
    refine ⟨f.map (ZMod.castHom dvd_rfl (PadicAlgClResidueField₂ p)), mf.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.ext_zmod ((algebraMap (PadicAlgClResidueField₂ p) (PrimeFieldAlgebraicClosure₂ p)).comp (ZMod.castHom dvd_rfl (PadicAlgClResidueField₂ p)))
      (algebraMap (ZMod p) (PrimeFieldAlgebraicClosure₂ p))]
    exact hf⟩
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := PadicAlgClResidueField₂ p) (K := PrimeFieldAlgebraicClosure₂ p)).2

def resEquiv (θ : 𝒪[PadicAlgCl p] →+* PrimeFieldAlgebraicClosure₂ p) : PadicAlgClResidueField₂ p ≃+* PrimeFieldAlgebraicClosure₂ p :=
  RingEquiv.ofBijective (resMap θ) ⟨(resMap θ).injective, resMap_surj θ⟩
end residue

section transport
variable {H K K' : Type} [Group H] [Field K] [Field K'] (e : K ≃+* K') (r : H →* GL (Fin 2) K')

def moveCoeff : H →* GL (Fin 2) K := (Matrix.GeneralLinearGroup.map (e.symm : K' →+* K)).comp r

theorem moveCoeff_ent (σ : H) (i j : Fin 2) : e ((moveCoeff e r σ).val i j) = (r σ).val i j := by
  simp [moveCoeff]

theorem moveCoeff_trace (σ : H) : e (moveCoeff e r σ).val.trace = (r σ).val.trace := by
  simp only [Matrix.trace_fin_two, map_add, moveCoeff_ent]

theorem moveCoeff_det (σ : H) : e (moveCoeff e r σ).val.det = (r σ).val.det := by
  simp only [Matrix.det_fin_two, map_sub, map_mul, moveCoeff_ent]

theorem moveCoeff_ker : (moveCoeff e r).ker = r.ker := by
  ext σ
  simp only [MonoidHom.mem_ker]
  constructor
  · intro h
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [← moveCoeff_ent e r, h]
    by_cases hij : i = j <;> simp [hij]
  · intro h
    simp [moveCoeff, h]
end transport

section irreducible
variable {F L : Type} [Field F] [Field L] [Algebra F L] {p : ℕ} [Fact p.Prime]

theorem irr_line (r : Gal(L/F) →* GL (Fin 2) (PrimeFieldAlgebraicClosure₂ p)) (ζ : L) (h : IrreducibleOver r ζ)
    (v : Fin 2 → PrimeFieldAlgebraicClosure₂ p) (hv : v ≠ 0) :
    ∃ τ ∈ (IntermediateField.adjoin F {ζ}).fixingSubgroup, ∀ c : PrimeFieldAlgebraicClosure₂ p, (r τ).val *ᵥ v ≠ c • v := by
  by_contra hn
  push Not at hn
  let W : Subrepresentation ((matrixRep r).comp (IntermediateField.adjoin F {ζ}).fixingSubgroup.subtype) :=
    ⟨Submodule.span _ {v}, fun τ x hx => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      obtain ⟨c, hc⟩ := hn τ.1 τ.2
      have e : matrixRep r τ.1 v = c • v := by
        rw [← hc]; simp [matrixRep]
      show matrixRep r τ.1 (a • v) ∈ _
      rw [map_smul, e]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))⟩
  have : IsSimpleOrder _ := h
  rcases eq_bot_or_eq_top W with h0 | h1
  · have e : W.toSubmodule = ⊥ := by rw [h0]; rfl
    have : v ∈ W.toSubmodule := Submodule.mem_span_singleton_self v
    rw [e] at this
    exact hv (by simpa using this)
  · have e : W.toSubmodule = ⊤ := by rw [h1]; rfl
    have : Module.finrank (PrimeFieldAlgebraicClosure₂ p) (Submodule.span (PrimeFieldAlgebraicClosure₂ p) {v}) = 2 := by
      rw [show Submodule.span (PrimeFieldAlgebraicClosure₂ p) {v} = ⊤ from e]; simp
    have := finrank_span_singleton (K := PrimeFieldAlgebraicClosure₂ p) hv
    omega

theorem fix_of (g : AlgebraicClosure F ≃ₐ[F] L) {ζ : L} (hζ : IsPrimitiveRoot ζ p) {τ : Gal(L/F)}
    (hτ : τ ∈ (IntermediateField.adjoin F {ζ}).fixingSubgroup) (ξ : AlgebraicClosure F) (hξ : ξ ^ p = 1) :
    cg g.symm τ ξ = ξ := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : g ξ ^ p = 1 := by rw [← map_pow, hξ, map_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  have fz : τ ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ ζ
    (IntermediateField.mem_adjoin_simple_self F ζ)
  rw [cg_apply, AlgEquiv.symm_symm, ← hi, map_pow, fz, hi, AlgEquiv.symm_apply_apply]

theorem degEq [CharZero F] [Algebra.IsIntegral F L] {ζ : L} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank F (IntermediateField.adjoin F {ζ}) = Module.finrank F (CyclotomicField p F) := by
  have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := hζ.intermediateField_adjoin_isCyclotomicExtension F
  exact (IsCyclotomicExtension.algEquiv {p} F _ _).toLinearEquiv.finrank_eq

theorem pb_cg_symm_eq {R : Type} [Monoid R] (g : AlgebraicClosure F ≃ₐ[F] L) (r : Gal(L/F) →* R) (τ : Gal(L/F)) :
    pb g r (cg g.symm τ) = r τ := by
  show r (cg g (cg g.symm τ)) = _
  rw [cg_symm']
end irreducible

def EigenIntegral : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GT.G F → ℂ), IsWeightTwoCuspFormWithCharacter φ →
  (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c, IsSphericalHeckeEigenvector φ v c) →
  ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ c, IsSphericalHeckeEigenvector φ v c → IsIntegral ℤ c
end SerreEigenvalueIntegrality
open SerreEigenvalueIntegrality OpenLevelForms

theorem serreIrr_of_eigenIntegral (h : ResiduallyIrreducibleStatements.SerreIrr) (hG : GT.Main) (hI : EigenIntegral) : SerreParallelWeightTwo.SerreIrr := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun F L _ _ _ _ _ _ p _ hC ζ hζ h4 r cont odd irr ι θ => ?_⟩
  let g : AlgebraicClosure F ≃ₐ[F] L := IsAlgClosure.equiv F (AlgebraicClosure F) L
  let e := SerreEigenvalueIntegrality.resEquiv θ
  obtain ⟨φ, hφ, ev⟩ := h F p (moveCoeff e (pb g r)) ι hC (by rw [← degEq (F := F) hζ]; exact h4)
    (by rw [moveCoeff_ker]; exact isOpen_ker_pb g cont)
    (fun ψ c hc => e.injective (by
      rw [moveCoeff_det, map_neg, map_one]
      refine odd (ψ.comp (g.symm : L →+* AlgebraicClosure F)) (cg g c) (RingHom.ext fun x => ?_)
      have := DFunLike.congr_fun hc (g.symm x)
      simpa [cg_apply] using this))
    (fun v hv => by
      have hv' : (fun i => e (v i)) ≠ 0 := fun h0 => hv (funext fun i => e.injective (by
        simpa using congrFun h0 i))
      obtain ⟨τ, hτ, hc⟩ := irr_line r ζ irr _ hv'
      refine ⟨cg g.symm τ, fix_of g hζ hτ, fun c hcv => hc (e c) (funext fun i => ?_)⟩
      have := congrArg e (congrFun hcv i)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul, moveCoeff_ent, pb_cg_symm_eq, Pi.smul_apply,
        smul_eq_mul] at this ⊢
      exact this)
  have hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v := ev.mono fun v ⟨c, h, _⟩ => h.1
  have hi := hI F φ hφ (ev.mono fun v ⟨c, h, _⟩ => ⟨_, h⟩)
  obtain ⟨cu, w, o⟩ := hφ
  refine ⟨φ, ⟨cu, level_open cu.cont o hu, fun u hu' => TotallyRealModularity.H.hol' hG cu u hu' (w u hu').1⟩,
    (ev.and hi).mono fun v ⟨⟨c, he, hc⟩, hint⟩ => ⟨ι c, he.1, he.2, hint _ he, fun Φ => ?_⟩⟩
  refine ⟨toInt c, by simp [toInt], ?_⟩
  rw [← resMap_res θ c, hc (frT g.symm Φ)]
  have := moveCoeff_trace e (pb g r) (frT g.symm Φ).σ
  rw [show (pb g r) ((frT g.symm Φ).σ : Γ F) = r Φ.σ from pb_cg_symm_eq g r _] at this
  exact this
end TotallyRealModularity.ResiduallyIrreducible
