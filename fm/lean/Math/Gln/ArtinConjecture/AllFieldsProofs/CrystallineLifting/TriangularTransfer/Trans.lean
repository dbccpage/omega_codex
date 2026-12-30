import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularTransfer.Core
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusPeriodPassage
open PadicHodge.G ArtinSoluble ArtinSoluble.L ArtinSoluble.P.DeRhamPeriods₂ ArtinSoluble.L.CharacterCase.PeriodRingComparison
open PadicHodge hiding io
open PadicHodge.W (zB)
open ArtinSoluble.L.Blk (Weil weil deg gal weilToGalois Per)
open ArtinSoluble.P (toPadicComplex₂)
open BreuilKisin (aB iB fB gB FF)
open BreuilKisin.GaloisInvariantsOfPeriods (periodRingBaseChange₂ baseChange_padicInt_scalar)
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem mor_a {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (m : Mor p A A') (a : A) :
    m.B (aB A a) = aB A' (m.x a) := (m.morphism_map_toBmax _).trans (congrArg _ (m.morphism_map_coeff a))

theorem periodAlgebraMap_padicInt (z : ℤ_[p]) : aB A (algebraMap ℤ_[p] A z) = zB p A z := congrArg (rB p A) (aR_alg z)

theorem aB_smul (z : ℤ_[p]) (a : A) : aB A (z • a) = periodRingBaseChange₂ A (zB p ℤ_[p] z) * aB A a := by
  rw [Algebra.smul_def, map_mul, periodAlgebraMap_padicInt, baseChange_padicInt_scalar]

theorem mor_z (m : Mor p ℤ_[p] ℤ_[p]) (z : ℤ_[p]) : m.B (zB p ℤ_[p] z) = zB p ℤ_[p] z :=
  (m.morphism_map_toBmax _).trans (congrArg _ ((m.morphism_map_ainf _).trans (congrArg _ (m.f.commutes z))))

theorem frobenius_periodInclusion (X : BmaxPlusWithCoefficients p ℤ_[p]) : fB A (periodRingBaseChange₂ A X) = periodRingBaseChange₂ A (fB ℤ_[p] X) := (coeffMap_frobenius_comm _ X).symm
theorem galois_periodInclusion (g : Γ p) (X : BmaxPlusWithCoefficients p ℤ_[p]) : gB A g (periodRingBaseChange₂ A X) = periodRingBaseChange₂ A (gB ℤ_[p] g X) := (coeffMap_galois_comm _ g X).symm

theorem coefficientMap_periodInclusion {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (π : A →ₐ[ℤ_[p]] A') (X : BmaxPlusWithCoefficients p ℤ_[p]) :
    (mx π).B (periodRingBaseChange₂ A X) = periodRingBaseChange₂ A' X := by
  rw [mx_B_mx_B_eq_comp, Subsingleton.elim (π.comp (Algebra.ofId ℤ_[p] A)) (Algebra.ofId ℤ_[p] A')]

variable {d : ℕ}

def ofC (b : Module.Basis (Fin d) ℤ_[p] A) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : BmaxPlusWithCoefficients p A := ∑ l, aB A (b l) * periodRingBaseChange₂ A (c l)

variable (b : Module.Basis (Fin d) ℤ_[p] A)

theorem ofCoordinates_bijective (hA : FF p A) : Function.Bijective (ofC b) := ((BreuilKisin.fn p A hA).2 d b).B

theorem fB_ofC_eq_ofC_fB (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : fB A (ofC b c) = ofC b fun l => fB ℤ_[p] (c l) := by
  simp only [ofC, map_sum, map_mul, frobenius_periodInclusion]
  exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (mor_a _ _)

theorem gB_ofC_eq_ofC_gB (g : Γ p) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : gB A g (ofC b c) = ofC b fun l => gB ℤ_[p] g (c l) := by
  simp only [ofC, map_sum, map_mul, galois_periodInclusion]
  exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (mor_a _ _)

theorem periodInclusion_mul_ofCoordinates (X : BmaxPlusWithCoefficients p ℤ_[p]) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) : periodRingBaseChange₂ A X * ofC b c = ofC b fun l => X * c l := by
  simp only [ofC, Finset.mul_sum, map_mul]; exact Finset.sum_congr rfl fun l _ => by ring

theorem scalar_mul_ofCoordinates (a : A) (c : Fin d → BmaxPlusWithCoefficients p ℤ_[p]) :
    aB A a * ofC b c = ofC b fun m => ∑ l, zB p ℤ_[p] (b.repr (a * b l) m) * c l := by
  simp only [ofC, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm (γ := Fin d)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← map_mul]
  conv_lhs => rw [← b.sum_repr (a * b l)]
  simp only [map_sum, aB_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Γ p → Matrix ι ι A} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
  {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {x : ι → BmaxPlusWithCoefficients p A} {H : Subgroup (Γ p)}

theorem exists_coord (hA : FF p A) (h : PeriodModule.Per H V o g (fun _ => 0) x) : ∃ c : ι → Fin d → BmaxPlusWithCoefficients p ℤ_[p],
    (∀ i, x i = ofC b (c i)) ∧ (∀ i l, fB ℤ_[p] (c i l) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ g * c i l) ∧
    ∀ s ∈ H, ∀ i m, ∑ j, ∑ l, zB p ℤ_[p] (b.repr (V s i j * b l) m) * gB ℤ_[p] s (c j l) =
      zB p ℤ_[p] (chi s) ^ g * c i m := by
  choose c hc using fun i => (ofCoordinates_bijective b hA).2 (x i)
  refine ⟨c, fun i => (hc i).symm, fun i l => ?_, fun s hs i m => ?_⟩
  · refine congrFun ((ofCoordinates_bijective b hA).1 (a₁ := fun l => fB ℤ_[p] (c i l)) (a₂ := fun l => (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ g * c i l) ?_) l
    rw [← fB_ofC_eq_ofC_fB, ← periodInclusion_mul_ofCoordinates, hc, h.1, map_pow, map_natCast]
  · refine congrFun ((ofCoordinates_bijective b hA).1 (a₁ := fun m => ∑ j, ∑ l, zB p ℤ_[p] (b.repr (V s i j * b l) m) * gB ℤ_[p] s (c j l))
      (a₂ := fun m => zB p ℤ_[p] (chi s) ^ g * c i m) ?_) m
    have e := congrFun (h.2.1 s hs) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, ← hc, gB_ofC_eq_ofC_gB, scalar_mul_ofCoordinates] at e
    rw [← periodInclusion_mul_ofCoordinates, map_pow, baseChange_padicInt_scalar, ← e]
    simp only [ofC, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
theorem exists_period {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] (p2 : p ≠ 2) (hA : FF p A)
    (h : PeriodModule.Per 𝒦.fixingSubgroup V o g (fun _ => 0) x)
    (S : Type) [CommRing S] [IsLocalRing S] [Algebra ℂ_[p] S] [Module.Finite ℂ_[p] S] (j : A →+* S)
    (hj : ∀ a : OE E, j (o a) = algebraMap ℂ_[p] S (algebraMap (PadicAlgCl p) ℂ_[p] a))
    (E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (π : A →ₐ[ℤ_[p]] OE E') (r : S →ₐ[ℂ_[p]] ℂ_[p])
    (hr : ∀ a, r (j a) = algebraMap (PadicAlgCl p) ℂ_[p] (π a)) (hx : PeriodModule.baseChangePeriodVector π x ≠ 0) :
    ArtinAllFields.EF.LocalAtP.HasPeriod ℂ_[p] fun s : 𝒦.fixingSubgroup => (V s.1).map j := by
  have := hA.1; have := hA.2
  let b := Module.finBasis ℤ_[p] A
  obtain ⟨c, hc, φc, hV⟩ := exists_coord b hA h
  choose y hy using fun i l => exists_global (φc i l)
  have y1 : ∀ i l, res₀ (y i l) = ev (c i l) := fun i l => by
    simpa [Mor.B_id (mσ ℤ_[p] (1 : Γ p)) (fun _ => rfl) σA_one] using hy i l 1
  have jz : ∀ (z : ℤ_[p]), j (algebraMap ℤ_[p] A z) = algebraMap ℂ_[p] S (toPadicComplex₂ (algebraMap ℤ_[p] (Qp p) z)) := fun z => by
    rw [← o.commutes, hj]; rfl
  have inv : ∀ (w : weil 𝒦) (i : ι) (m : Fin (Module.finrank ℤ_[p] A)),
      ∑ k, ∑ l, toPadicComplex₂ (algebraMap ℤ_[p] (Qp p) (b.repr (V (weilToGalois w).1 i k * b l) m)) • (w.1 • y k l) =
        toPadicComplex₂ (nw w.1) ^ g • y i m := fun w i m => by
    refine Per.res_injective (.pure 0) ?_
    have e := congrArg (fun X => CharacterCase.PeriodRingComparison.ev X) (hV (weilToGalois w).1 (weilToGalois w).2 i m)
    simp only [map_sum, map_mul, map_pow, eval_padicInt_eq_algebraMap, ← Algebra.smul_def] at e
    have eg : (weilToGalois w).1 = gal w.1 := rfl
    rw [eg] at e ⊢
    simp only [map_sum, map_smul, hy, smul_comm (toPadicComplex₂ (algebraMap ℤ_[p] (Qp p) _)) (((p : ℂ_[p]) ^ g) ^ deg w.1),
      ← Finset.smul_sum, e, y1]
    rw [← map_pow, ← Algebra.smul_def, smul_smul, nw, map_mul, map_zpow₀, map_natCast, mul_pow,
      show ((p : ℂ_[p]) ^ g) ^ deg w.1 = ((p : ℂ_[p]) ^ deg w.1) ^ g by simp only [← zpow_natCast, ← zpow_mul, mul_comm]]
    rfl
  refine ⟨g, fun i => ∑ l, j (b l) ⊗ₜ[ℂ_[p]] y i l, fun w i => ?_, r, ?_⟩
  · have en : ArtinAllFields.EF.LocalAtP.nrm ℂ_[p] w = toPadicComplex₂ (nw w.1) := by
      rw [nw_eq_prod_recip, ArtinAllFields.EF.LocalAtP.nrm, Blk.mono]; simp
    rw [en, Finset.smul_sum]
    simp only [← TensorProduct.tmul_smul, ← inv, TensorProduct.tmul_sum, ArtinAllFields.EF.LocalAtP.periodTensorAction, map_sum, Finset.smul_sum,
      Matrix.map_apply]
    rw [Finset.sum_comm (γ := Fin _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    change j (V _ i k) • (j (b l) ⊗ₜ[ℂ_[p]] (w.1 • y k l)) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← map_mul]
    conv_lhs => rw [← b.sum_repr (V _ i k * b l), map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, map_mul, jz, ← Algebra.smul_def, TensorProduct.smul_tmul]
  · by_contra! hzero
    refine hx (funext fun i => ?_)
    let fb := Module.finBasis ℤ_[p] (OE E')
    have co : ∑ l, toPadicComplex₂ (π (b l) : Qp p) • y i l = 0 := by
      simpa [hr] using hzero i
    let Z : Fin (Module.finrank ℤ_[p] (OE E')) → BmaxPlusWithCoefficients p ℤ_[p] := fun m => ∑ l, zB p ℤ_[p] (fb.repr (π (b l)) m) * c i l
    have Z0 : Z = 0 := by
      have li : LinearIndependent ℚ_[p] fun m => (⟨(fb m : Qp p), (fb m).2.1⟩ : E') := by
        refine .of_comp E'.val.toLinearMap ?_
        refine (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 ?_
        exact fb.linearIndependent.map' (OE E').val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
      obtain ⟨F⟩ := Blk.nonempty_frame 𝒦 p2
      refine vanish F p2 _ li g Z (fun m => ?_) fun w => ?_
      · simp only [Z, map_sum, map_mul, φc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [mor_z]; ring
      · have e := congrArg (fun y => res₀ (w • y)) co
        simp only [Finset.smul_sum, smul_comm w, map_sum, map_smul, hy, smul_comm (toPadicComplex₂ (π (b _) : Qp p)) (((p : ℂ_[p]) ^ g) ^ deg w),
          smul_zero, map_zero] at e
        rw [← Finset.smul_sum, smul_eq_zero_iff_right (zpow_ne_zero _ (pow_ne_zero _ p_ne))] at e
        refine Eq.trans ?_ e
        simp only [Z, map_sum, map_mul, mor_z, eval_padicInt_eq_algebraMap, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        conv_rhs => rw [← fb.sum_repr (π (b l))]
        simp only [AddSubmonoidClass.coe_finset_sum, map_sum, Algebra.smul_def, Subalgebra.coe_mul, map_mul]
        exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [PeriodModule.baseChangePeriodVector, hc, ofC, map_sum]
    simp only [map_mul, mor_a, coefficientMap_periodInclusion]
    have : ∀ l, aB (OE E') ((mx π).x (b l)) * periodRingBaseChange₂ (OE E') (c i l) = ∑ m, aB (OE E') (fb m) * periodRingBaseChange₂ (OE E') (zB p ℤ_[p] (fb.repr (π (b l)) m) * c i l) := fun l => by
      conv_lhs => rw [show (mx π).x (b l) = π (b l) from rfl, ← fb.sum_repr (π (b l))]
      simp only [map_sum, aB_smul, Finset.sum_mul, map_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← map_sum]
    exact Finset.sum_eq_zero fun m _ => by rw [show ∑ l, _ = Z m from rfl, Z0, Pi.zero_apply, map_zero, mul_zero]

end ArtinAllFieldsProofs.FrobeniusPeriodPassage
