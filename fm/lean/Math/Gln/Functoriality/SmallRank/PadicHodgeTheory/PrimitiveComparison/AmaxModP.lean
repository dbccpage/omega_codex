import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.AlmostBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.WittQuotients

open CategoryTheory CategoryTheory.Abelian Function Ideal PadicHodge Polynomial
namespace PerfectRingCohomology.AlmostBasis
open Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (B : Pf p)
theorem algebraMap_amax_eq_eval_map {m : AmaxRing p} {P : (WittVector p (Pf.O p).T)[X]} (h : (Pf.O p).mq 1 m = (Pf.O p).ev1 P) :
    algebraMap (AmaxRing p) (B.AmaxModPow 1) m = B.ev1 (P.map (WittVector.map B.s)) :=
  (congrArg ((AmaxModPowFunctor p 1).map B.perfectStructureMap) h).trans (G.evalModP_naturality B.perfectStructureMap P)
theorem evalAmaxModP_C (w : WittVector p B.T) : B.ev1 (C w) = B.mq 1 (algebraMap _ B.M w) := by
  rw [G.evalModP_eq, G.ev_C]; rfl
theorem algebraMap_ainf_eq_eval_C (a : Ainf p) : algebraMap (AmaxRing p) (B.AmaxModPow 1) (algebraMap (Ainf p) (AmaxRing p) a) =
    B.ev1 (C (WittVector.map B.s a)) := (algebraMap_amax_eq_eval_map B (evalAmaxModP_C (Pf.O p) a).symm).trans (congrArg _ (map_C _))
def ψ0 (j : ℕ) : B.W →ₛₗ[algebraMap (Ainf p) (AmaxRing p)] B.AmaxModPow 1 where
  toFun w := B.ev1 (monomial j w)
  map_add' a b := (congrArg B.ev1 ((monomial j).map_add a b)).trans (map_add _ _ _)
  map_smul' a w := by
    rw [Algebra.smul_def (algebraMap (Ainf p) (AmaxRing p) a), algebraMap_ainf_eq_eval_C, ← map_mul]
    exact congrArg B.ev1 (C_mul_monomial (R := WittVector p B.T)).symm
theorem J_kill {a : Ainf p} (ha : a ∈ span {(p : Ainf p), tm (pb p)}) :
    algebraMap (AmaxRing p) (B.AmaxModPow 1) (algebraMap (Ainf p) (AmaxRing p) a) = 0 := by
  have : (Pf.O p).ev1 (C a) = 0 := by
    rw [← RingHom.mem_ker, G.ker_evalModP _ fun x hx => (mul_eq_zero (M₀ := Fl p).1 hx).resolve_left PadicHodge.pFlat_ne_zero₇]
    obtain ⟨x, y, rfl⟩ := mem_span_pair.1 ha
    exact mem_span_pair.2 ⟨C x, C y, (congrArg₂ (· + ·) C_mul.symm C_mul.symm).trans C_add.symm⟩
  exact (congrArg ((AmaxModPowFunctor p 1).map B.perfectStructureMap) ((evalAmaxModP_C (Pf.O p) a).symm.trans this)).trans (map_zero _)
def ψ (j : ℕ) : (TiltModTFunctor p).obj B →ₛₗ[algebraMap (Ainf p) (AmaxRing p)] (AmaxModPowFunctor p 1).obj B :=
  (WittDefiningSubmodule B).liftQ (ψ0 B j) (Submodule.smul_le.2 fun a ha w _ => by
    change ψ0 B j (a • w) = 0
    rw [map_smulₛₗ, Algebra.smul_def, J_kill B ha, zero_mul])
def mk (w : WittVector p B.T) : (TiltModTFunctor p).obj B := Submodule.Quotient.mk (p := WittDefiningSubmodule B) (G.bw B w)
theorem mk_surj : Surjective (mk B) := Submodule.Quotient.mk_surjective (WittDefiningSubmodule B)
theorem ψ_mk (j w) : ψ B j (mk B w) = B.ev1 (monomial j w) := rfl
theorem ψ_nat {B B' : Pf p} (u : B ⟶ B') (j x) : ψ B' j ((TiltModTFunctor p).map u x) = (AmaxModPowFunctor p 1).map u (ψ B j x) := by
  obtain ⟨w, rfl⟩ := mk_surj B x
  rw [ψ_mk, G.evalModP_naturality, map_monomial]; rfl
def Ψ : (ℕ →₀ (TiltModTFunctor p).obj B) →ₛₗ[algebraMap (Ainf p) (AmaxRing p)] (AmaxModPowFunctor p 1).obj B where
  toFun := Finsupp.liftAddHom fun j => (ψ B j).toAddMonoidHom
  map_add' := map_add _
  map_smul' a y := by
    induction y using Finsupp.induction_linear with
    | zero => exact (congrArg _ (smul_zero a)).trans ((map_zero _).trans ((smul_zero _).symm.trans
        (congrArg _ (map_zero _).symm)))
    | add x y hx hy => exact (congrArg _ (smul_add a x y)).trans ((map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((smul_add _ _ _).symm.trans (congrArg _ (map_add _ _ _).symm))))
    | single j x => exact (congrArg _ (Finsupp.smul_single a j x)).trans ((Finsupp.liftAddHom_apply_single _ _ _).trans
        (((ψ B j).map_smulₛₗ a x).trans (congrArg _
          (Finsupp.liftAddHom_apply_single (fun j => (ψ B j).toAddMonoidHom) j x).symm)))
theorem Ψ_single (j x) : Ψ B (Finsupp.single j x) = ψ B j x := Finsupp.liftAddHom_apply_single _ _ _
theorem Ψ_nat {B B' : Pf p} (u : B ⟶ B') (y) :
    Ψ B' ((TiltModTFunctor p ⋙ sf (Ainf p) ℕ).map u y) = (AmaxModPowFunctor p 1).map u (Ψ B y) := by
  induction y using Finsupp.induction_linear with
  | zero => exact (congrArg (Ψ B') (map_zero _)).trans ((map_zero _).trans ((map_zero _).symm.trans
      (congrArg _ (map_zero (Ψ B)).symm)))
  | add x y hx hy => exact (congrArg (Ψ B') (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ((map_add _ _ _).symm.trans (congrArg _ (map_add (Ψ B) _ _).symm))))
  | single j x =>
    refine (congrArg (Ψ B') (Finsupp.mapRange_single (hf := map_zero ((TiltModTFunctor p).map u).hom))).trans ?_
    rw [Ψ_single, Ψ_single]; exact ψ_nat u j x
def cf (P : (WittVector p B.T)[X]) : ℕ →₀ (TiltModTFunctor p).obj B :=
  Finsupp.onFinset P.support (fun j => mk B (P.coeff j)) fun j h => mem_support_iff.2 fun e => h (by rw [e]; rfl)
theorem coefficients_add₂ (P Q : (WittVector p B.T)[X]) : cf B (P + Q) = cf B P + cf B Q :=
  Finsupp.ext fun j => congrArg (mk B) (coeff_add P Q j)
theorem wittQuotientCoeff_monomial (j w) : cf B (monomial j w) = Finsupp.single j (mk B w) := Finsupp.ext fun k => by
  change mk B ((monomial j w).coeff k) = _
  rw [coeff_monomial, Finsupp.single_apply]
  split_ifs <;> rfl
theorem finsuppToAmaxModP_wittQuotientCoeff (P : (WittVector p B.T)[X]) : Ψ B (cf B P) = B.ev1 P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [coefficients_add₂, map_add B.ev1, ← hP, ← hQ]; exact map_add (Ψ B) _ _
  | monomial j w => rw [wittQuotientCoeff_monomial, Ψ_single, ψ_mk]
theorem wittQuotientCoeff_surjective (y : ℕ →₀ (TiltModTFunctor p).obj B) : ∃ P, cf B P = y := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, Finsupp.ext fun _ => rfl⟩
  | add x y hx hy => obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy; exact ⟨_, coefficients_add₂ B P Q⟩
  | single j x => obtain ⟨w, rfl⟩ := mk_surj B x; exact ⟨_, wittQuotientCoeff_monomial B j w⟩
theorem Ψ_bij (hB : B.IsTiltParameterTorsionFree) : Bijective (Ψ B) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
  · obtain ⟨P, rfl⟩ := wittQuotientCoeff_surjective B y
    have hP : P ∈ RingHom.ker B.ev1 := (finsuppToAmaxModP_wittQuotientCoeff B P).symm.trans hy
    rw [G.ker_evalModP B hB] at hP
    obtain ⟨x, y, rfl⟩ := mem_span_pair.1 hP
    refine Finsupp.ext fun j => (Submodule.Quotient.mk_eq_zero (WittDefiningSubmodule B)).2 ((G.memI B _ _ _).2 ⟨x.coeff j, y.coeff j, ?_⟩)
    rw [coeff_add, coeff_mul_C, coeff_mul_C, map_natCast, WittVector.map_teichmuller]
  · obtain ⟨P, rfl⟩ := G.evalModP_surjective B z
    exact ⟨_, finsuppToAmaxModP_wittQuotientCoeff B P⟩
theorem ψ_pow {U : AmaxRing p} (hU : (Pf.O p).mq 1 U = (Pf.O p).ev1 X) (j x) : ψ B j x = U ^ j • ψ B 0 x := by
  obtain ⟨w, rfl⟩ := mk_surj B x
  change B.ev1 (monomial j w) = U ^ j • B.ev1 (monomial 0 w)
  rw [Algebra.smul_def, map_pow, (algebraMap_amax_eq_eval_map B hU).trans (congrArg B.ev1 (map_X _)), ← map_pow, ← map_mul, monomial_zero_left, mul_comm,
    C_mul_X_pow_eq_monomial]
end
end PerfectRingCohomology.AlmostBasis
