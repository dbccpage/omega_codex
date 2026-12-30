import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.IntegralAdelicDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.FromEigenvalues
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.IrreducibilityCorollary
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CyclicDivisionAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ExistenceClauses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ClassGroupChebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv DoubleCosetSpace₂ mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ)

set_option maxHeartbeats 1000000 in
theorem Ctx.lam_eq (π : Cusp K (Fin m)) (i : HeckeOperatorIndex₃ X.Z.F × ℕ) (hg : (π.loc i.1.1.1).Good) (hs : (π.loc i.1.1.1).Sph) :
    X.lam π i = (SymplecticTransfer.δnh i.1.1.1 (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (min i.2 m))) : ℂ) *
      (AutomorphicTensorProduct.sat (π.loc i.1.1.1)).esymm (min i.2 m) := by
  have hϖ := i.1.2.2.2.2
  have hj := X.Q.eq i
  have hJ := X.Q.repsL i
  obtain ⟨t0, ht0⟩ := HeckeCosetRepresentatives₃.exists_hecke_eigenvalue_of_isReps hg hs hϖ hj hJ
  have e1 : IsHeckeSumScalarOnFixed (π.loc i.1.1.1) (SymplecticTransfer.IntegralGLSubgroup i.1.1.1 (Fin m)) ((X.Q.J i).image (splitPlaceProjection X.C i.1.1.2.1)) (X.lam π i) :=
    Classical.epsilon_spec ⟨t0, ht0⟩
  have ϖ0 : i.1.1.2.2 ≠ 0 := fun e => by
    have := hϖ; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
  let u : (Fv i.1.1.1)ˣ := Units.mk0 _ ϖ0
  have hu : Unif u := hϖ
  have eg : splitPlaceProjection X.C i.1.1.2.1 (X.Q.g i) = diagonalPowerOnSet u (firstS m (min i.2 m)) := Units.ext (by
    rw [hj]
    simp only [diagonalPowerOnSet, uniformiserDiagonal₂, firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1
    funext a
    have : (a.val < min i.2 m) ↔ a.val < i.2 := by have := a.2; omega
    simp only [this]
    split_ifs <;> simp [u])
  have e2 : IsHeckeSumScalarOnFixed (π.loc i.1.1.1) (SymplecticTransfer.IntegralGLSubgroup i.1.1.1 (Fin m)) ((X.Q.J i).image (splitPlaceProjection X.C i.1.1.2.1))
      ((SymplecticTransfer.δnh i.1.1.1 (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (min i.2 m))) : ℂ) * (AutomorphicTensorProduct.sat (π.loc i.1.1.1)).esymm (min i.2 m)) := by
    intro y hy
    have hfin : Finite (Kx i.1.1.1 m ⧸ cap (Kx i.1.1.1 m) (Kx i.1.1.1 m) (diagonalPowerOnSet u (firstS m (min i.2 m)))) :=
      (TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx K i.1.1.1 m _ _ _).1
    obtain ⟨J₀, h0, e0⟩ := ParahoricBlocks.heckeOperator_eq_sum_representatives₃ (g := diagonalPowerOnSet u (firstS m (min i.2 m))) (t := diagonalPowerOnSet u (firstS m (min i.2 m))) hfin
      (Kx i.1.1.1 m).one_mem (Kx i.1.1.1 m).one_mem (by simp)
    rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at h0
    have hI : y ∈ Iso (π.loc i.1.1.1).π (Kx i.1.1.1 m) 1 := by
      simp only [Iso, Submodule.mem_iInf, LinearMap.mem_ker]
      intro k hk
      rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
      simp [hy k hk]
    rw [eg] at hJ
    rw [HeckeCosetRepresentatives₃.reps_sum (π.loc i.1.1.1).π hJ h0 hy, ← e0]
    exact spherical_hecke_eq_esymm_satake hg hs hu (min_le_right _ _) hI
  exact IsHeckeSumScalarOnFixed.uniq hs e1 e2

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv DoubleCosetSpace₂ mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

theorem adj_ext {O A : Type} [CommRing O] [Algebra O ℂ] [Semiring A] [Algebra O A] {I : Type} {T : I → A}
    {φ ψ : Algebra.adjoin O (Set.range T) →ₐ[O] ℂ}
    (h : ∀ i, φ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = ψ ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) : φ = ψ := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap r =>
    have e : (⟨algebraMap O A r, Subalgebra.algebraMap_mem _ r⟩ : Algebra.adjoin O (Set.range T)) =
      algebraMap O _ r := rfl
    rw [e, AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : Algebra.adjoin O (Set.range T)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : Algebra.adjoin O (Set.range T)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ) {O : Type} [CommRing O] [IsDomain O] [Algebra O ℂ]
  (θO : X.Z.F.K →* O) (hO : ∀ k, algebraMap O ℂ (θO k) = X.D.th k) (hinj : Function.Injective (algebraMap O ℂ))
  [Fintype (DoubleCosetSpace₂ (jG X.B X.C).range X.Z.F.K)] [DecidableEq (DoubleCosetSpace₂ (jG X.B X.C).range X.Z.F.K)]
  (H : StabTriv (jG X.B X.C).range X.Z.F.K θO)

set_option maxHeartbeats 1000000 in
theorem Ctx.chi_of (F : forms (jG X.B X.C).range X.Z.F.K (thC θO)) (F0 : F ≠ 0) (c : HeckeOperatorIndex₃ X.Z.F × ℕ → ℂ)
    (hF : ∀ i, X.ComplexHeckeOperator₂ θO hO hinj i F = c i • F) :
    ∃ χ : Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)) →ₐ[O] ℂ,
      (∀ Y : Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)), EndComplexification θO H Y.1 F = χ Y • F) ∧
      ∀ i, χ ⟨X.IntegralHeckeOperator θO hO hinj i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ = c i := by
  have hall : ∀ Y ∈ Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)), ∃ a : ℂ, EndComplexification θO H Y F = a • F := by
    intro Y hY
    induction hY using Algebra.adjoin_induction with
    | mem Y hY => obtain ⟨i, rfl⟩ := hY; exact ⟨c i, by rw [X.MC_T θO hO hinj H, hF]⟩
    | algebraMap r => exact ⟨algebraMap O ℂ r, by rw [MC_alg]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb, add_smul]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨b * a, by rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul]⟩
  choose a ha using hall
  have uq : ∀ Y hY (d : ℂ), EndComplexification θO H Y F = d • F → a Y hY = d := fun Y hY d e =>
    smul_left_injective ℂ F0 ((ha Y hY).symm.trans e)
  refine ⟨
    { toFun := fun Y => a Y.1 Y.2
      map_one' := uq _ _ 1 (by simp)
      map_mul' := fun x y => uq _ _ _ (by
        rw [Subalgebra.coe_mul, map_mul, Module.End.mul_apply, ha y.1 y.2, map_smul, ha x.1 x.2, smul_smul,
          mul_comm])
      map_zero' := uq _ _ 0 (by simp)
      map_add' := fun x y => uq _ _ _ (by
        rw [Subalgebra.coe_add, map_add, LinearMap.add_apply, ha x.1 x.2, ha y.1 y.2, add_smul])
      commutes' := fun r => uq _ _ _ (by rw [Subalgebra.coe_algebraMap, MC_alg]; rfl) },
    fun Y => ha Y.1 Y.2, fun i => uq _ _ _ (by rw [X.MC_T θO hO hinj H, hF])⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ)

theorem Ctx.out_place {P : Ideal Zb} {w : Pl K} (o : Ov w P) (hs : PolarisedDeformation.Spl K P)
    (ho : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P) : w ∉ X.Tw ∧ conjPlace K w ∉ X.Tw ∧ conjPlace K w ≠ w := by
  have D := UnitaryDatumConstruction₂.dict K X.fd
  have key : ∀ v ∈ X.Tw, (w = v ∨ w = conjPlace K v) → False := fun v hv e => by
    obtain ⟨P', hP'T, hP', e'⟩ := X.pl v hv
    have o' : Ov v P' := (UnitaryDatumConstruction₂.liesOver_iff_exists v P').2 ⟨hP', e'⟩
    exact ho P' hP'T ((D.2.2.2.1 v w P' P o' o).2 e)
  refine ⟨fun h => key w h (.inl rfl), fun h => key _ h (.inr (cPl_cPl w).symm), (D.2.2.2.2.1 w P o).1 hs⟩

theorem Ctx.not_mem_badPlaces_of_not_mem {w : Pl K} (h1 : w ∉ X.Tw) (h2 : conjPlace K w ∉ X.Tw) : w ∉ X.S := fun h =>
  ((X.hS w).1 h).elim h1 h2

theorem good_loc (π : Cusp K (Fin m)) (w : Pl K) : (π.loc w).Good := (UnitaryDatumConstruction₂.locU K m π w).1.1

theorem exists_qv_cast_eq_nat_ne_zero (w : Pl K) : ∃ q : ℕ, (SymplecticTransfer.qv w : ℂ) = q ∧ q ≠ 0 := by
  refine ⟨Ideal.absNorm w.asIdeal, by simp [SymplecticTransfer.qv], fun h => ?_⟩
  have := SymplecticTransfer.one_lt_residueCard₇ (v := w)
  simp [SymplecticTransfer.qv, h] at this
  linarith

theorem delta_fix (w : Pl K) (hm : Odd m) {j : ℕ} (hj : j ≤ m) (σ : ℂ ≃+* ℂ) :
    σ (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j)) : ℂ) = (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j)) : ℂ) ∧
    (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m j)) : ℂ) ≠ 0 := by
  have e := UnitarySimilitudeShimura.HeckePolynomialTransfer.pow_mul_modulusChar_lastIndices (v := w) hm hj
  obtain ⟨q, hq, q0⟩ := exists_qv_cast_eq_nat_ne_zero w
  rw [hq] at e
  have hq0 : (q : ℂ) ^ (j * (j - 1) / 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast q0)
  constructor
  · have e' := congrArg σ e
    rw [map_mul, map_pow, map_pow, map_pow, map_natCast, ← e] at e'
    exact mul_left_cancel₀ hq0 e'
  · intro h0
    rw [h0, mul_zero] at e
    exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast q0)) e.symm

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ) (hLo : PolarisedDeformation.K.Lo)

include hLo in
theorem Ctx.esymm_conj {π y : Cusp K (Fin m)} (hπ : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) (hy : PolarisedDeformation.IsWeightZeroTypedForm T t θ y) (σ : ℂ ≃+* ℂ)
    (h : ∀ i, X.lam y i = σ (X.lam π i)) {w : Pl K} (hTw : w ∉ X.Tw) (hcTw : conjPlace K w ∉ X.Tw)
    (hc : conjPlace K w ≠ w) {j : ℕ} (hj : j ≤ m) :
    (AutomorphicTensorProduct.sat (y.loc w)).esymm j = σ ((AutomorphicTensorProduct.sat (π.loc w)).esymm j) := by
  have hwS := X.not_mem_badPlaces_of_not_mem hTw hcTw
  let i : HeckeOperatorIndex₃ X.Z.F × ℕ := (X.Z.idx w hwS hc, j)
  have e1 := X.lam_eq y i (good_loc y w) (X.sph_out hLo hy hTw hcTw)
  have e2 := X.lam_eq π i (good_loc π w) (X.sph_out hLo hπ hTw hcTw)
  have e := h i
  rw [e1, e2, map_mul] at e
  have hm : min i.2 m = j := Nat.min_eq_left hj
  obtain ⟨d1, d2⟩ := delta_fix w (X.mp.odd_of_ne_two X.m2) hj σ
  change (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (min i.2 m))) : ℂ) * (AutomorphicTensorProduct.sat (y.loc w)).esymm (min i.2 m) =
    σ (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (min i.2 m))) : ℂ) * σ ((AutomorphicTensorProduct.sat (π.loc w)).esymm (min i.2 m)) at e
  rw [hm, d1] at e
  exact mul_left_cancel₀ d2 e

include hLo in
theorem Ctx.hp_conj {π y : Cusp K (Fin m)} (hπ : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) (hy : PolarisedDeformation.IsWeightZeroTypedForm T t θ y) (σ : ℂ ≃+* ℂ)
    (h : ∀ i, X.lam y i = σ (X.lam π i)) (P : Ideal Zb) (hP : P.IsMaximal) (hs : PolarisedDeformation.Spl K P)
    (ho : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P) :
    PolarisedDeformation.hp y (PolarisedDeformation.hf m) P hP = (PolarisedDeformation.hp π (PolarisedDeformation.hf m) P hP).map σ.toRingHom := by
  obtain ⟨w, hw⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
  have o : Ov w P := (UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, hw⟩
  obtain ⟨hTw, hcTw, hc⟩ := X.out_place o hs ho
  have ej := fun j (hj : j ≤ m) => X.esymm_conj hLo hπ hy σ h hTw hcTw hc hj
  obtain ⟨α, -, eα⟩ := TameTaylorWilesSystems.sat_spec (good_loc π w) (X.sph_out hLo hπ hTw hcTw)
  obtain ⟨β, -, eβ⟩ := TameTaylorWilesSystems.sat_spec (good_loc y w) (X.sph_out hLo hy hTw hcTw)
  have cα : Multiset.card (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)) = m := by rw [hw, eα]; simp [AutomorphicRepresentationsGL.ms]
  have cβ : Multiset.card (AutomorphicTensorProduct.sat (y.loc (PolarisedDeformation.pt K P hP).v)) = m := by rw [hw, eβ]; simp [AutomorphicRepresentationsGL.ms]
  ext k
  rw [Polynomial.coeff_map]
  by_cases hk : k ≤ m
  · rw [SphericalHeckeEigenvalues₂.hp_coeff y _ P hP rfl cβ hk, SphericalHeckeEigenvalues₂.hp_coeff π _ P hP rfl cα hk, hw, ej (m - k) (Nat.sub_le _ _)]
    simp [map_mul, map_pow, map_neg, map_one, map_zpow₀, map_natCast]
  · push Not at hk
    rw [SphericalHeckeEigenvalues₂.hp_coeff_big y _ P hP rfl cβ hk, SphericalHeckeEigenvalues₂.hp_coeff_big π _ P hP rfl cα hk]
    simp

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ) (hLo : PolarisedDeformation.K.Lo)

noncomputable def prU (P : Ideal Zb) : ℕ :=
  if h : P.IsMaximal then Classical.choose (@exists_prime_under P h) else 0

theorem primeBelow_prime_and_mem (P : Ideal Zb) (h : P.IsMaximal) : (prU P).Prime ∧ (prU P : Zb) ∈ P := by
  rw [prU, dif_pos h]; exact Classical.choose_spec (@exists_prime_under P h)

theorem out_of_off (hT : ∀ P ∈ T, P.IsMaximal) {P : Ideal Zb} (h : Off (T.image prU) P) :
    PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P := by
  rintro P' hP' ⟨g, -, rfl⟩
  obtain ⟨hp, hm⟩ := primeBelow_prime_and_mem P' (hT P' hP')
  refine h (prU P') (Finset.mem_image_of_mem _ hP') hp ?_
  have : g • (prU P' : Zb) = prU P' := map_natCast (MulSemiringAction.toRingHom G Zb g) _
  rw [← this]
  exact Ideal.smul_mem_pointwise_smul _ _ _ hm

include hLo in
theorem Ctx.cg_of (hT : ∀ P ∈ T, P.IsMaximal) {π π' : Cusp K (Fin m)} (hπ : PolarisedDeformation.IsWeightZeroTypedForm T t θ π)
    (hπ' : PolarisedDeformation.IsWeightZeroTypedForm T t θ π') {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (h : ∀ i, ‖ι.symm (X.lam π i) - ι.symm (X.lam π' i)‖ < 1) : PolarisedDeformation.HasCongruentHeckePolynomials ι π π' := by
  refine ⟨T.image prU, fun P hP hoff hs k => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
  have o : Ov w P := (UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, hw⟩
  obtain ⟨hTw, hcTw, hc⟩ := X.out_place o hs (out_of_off hT hoff)
  have hwS := X.not_mem_badPlaces_of_not_mem hTw hcTw
  refine SphericalHeckeEigenvalues₂.cg_place ι (X.mp.odd_of_ne_two X.m2) hP o hw (good_loc π w) (X.sph_out hLo hπ hTw hcTw)
    (good_loc π' w) (X.sph_out hLo hπ' hTw hcTw) (fun j hj => ?_) k
  let i : HeckeOperatorIndex₃ X.Z.F × ℕ := (X.Z.idx w hwS hc, j)
  have e1 := X.lam_eq π i (good_loc π w) (X.sph_out hLo hπ hTw hcTw)
  have e2 := X.lam_eq π' i (good_loc π' w) (X.sph_out hLo hπ' hTw hcTw)
  have hm : min i.2 m = j := Nat.min_eq_left hj
  have := h i
  rw [e1, e2] at this
  change ‖ι.symm ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (min i.2 m))) : ℂ) * (AutomorphicTensorProduct.sat (π.loc w)).esymm (min i.2 m)) -
    ι.symm ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m (min i.2 m))) : ℂ) * (AutomorphicTensorProduct.sat (π'.loc w)).esymm (min i.2 m))‖ < 1
    at this
  rwa [hm] at this

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv DoubleCosetSpace₂ mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

theorem finiteDimensional_Lf (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] {N : ℕ} (hN : N ≠ 0) :
    FiniteDimensional ℚ (CyclotomicCompositum₂ M N) := by
  haveI : NeZero N := ⟨hN⟩
  have hi : IsIntegral ℚ (zN N) := IsIntegral.of_pow (Nat.pos_of_ne_zero hN)
    (by rw [(Complex.isPrimitiveRoot_exp N hN).pow_eq_one]; exact isIntegral_one)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {zN N}) := IntermediateField.adjoin.finiteDimensional hi
  exact IntermediateField.finiteDimensional_sup _ _

variable {n : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ}

set_option maxHeartbeats 2000000 in
theorem Ctx.heckeAlgebraConnected_of_eigensystems (X : Ctx (n + 1) K T t θ) (hD : CuspFormToEigensystem (m := n + 1) (K := K) (T := T) (t := t) (θ := θ))
    (hU : EigensystemToCuspForm (m := n + 1) (K := K) (T := T) (t := t) (θ := θ))
    (hSp : EigenformsSpan (m := n + 1) (K := K) (T := T) (t := t) (θ := θ)) (hAS : ActSplit) (hLo : PolarisedDeformation.K.Lo)
    (hT : ∀ P ∈ T, P.IsMaximal) (hReps : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T) (hT0 : T.Nonempty)
    (hTP : ∀ P ∈ T, PolarisedDeformation.Spl K P ∧ Dec P ≤ Gal K ∧ (t P).Prime)
    (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (V : Finset (Pl K)) (hV : ∀ w ∈ V, w ∉ X.S ∧ conjPlace K w ≠ w)
    (hV0 : V.Nonempty) (hg : Generates X.C V)
    (ht : ∀ p ∈ T.image t, n + 2 < p ∧ ¬ (p : ℤ) ∣ discr K ∧ ∀ w ∈ V,
      (Ideal.absNorm w.asIdeal ^ (n + 1) - 1) / (Ideal.absNorm w.asIdeal - 1) < p) :
    HeckeAlgebraConnected (n + 1) K T t θ M := by
  classical
  set Pr := T.image t
  have hP : ∀ p ∈ Pr, p.Prime := fun p hp => by
    obtain ⟨P, hPT, rfl⟩ := Finset.mem_image.1 hp; exact (hTP P hPT).2.2
  have hPr : ∀ w ∈ X.Tw, X.D.t w ∈ Pr := fun w hw => by
    obtain ⟨P, hPT, hPm, rfl⟩ := X.pl w hw
    rw [X.ht P hPT hPm]; exact Finset.mem_image_of_mem _ hPT
  have hN : (∏ p ∈ Pr, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hP p hp).ne_zero
  haveI := finiteDimensional_Lf M hN
  set O := 𝓞 (CyclotomicCompositum₂ M (∏ p ∈ Pr, p))
  obtain ⟨θO, hO⟩ := X.exists_integral_levelChar M hP hPr
  have hinj := algebraMap_integers_injective₆ (CyclotomicCompositum₂ M (∏ p ∈ Pr, p))
  have hθ := X.integralLevelChar_eq_one θO hO hinj
  have hp : ∀ k, θO k ^ (∏ p ∈ Pr, p) = 1 := fun k => hinj (by rw [map_pow, hO, map_one, X.th_pow hPr])
  haveI := X.finite_doubleCoset_level
  letI := Fintype.ofFinite (DoubleCosetSpace₂ (jG X.B X.C).range X.Z.F.K)
  have H := X.stab θO hP hp fun p hp' => ⟨(ht p hp').1, (ht p hp').2.1⟩
  have hcomm := X.commute_integralHecke_of_eigenformsSpan θO hO hinj H hSp
  obtain ⟨-, -, hfin, hall, hred⟩ := X.Z.thm62 X.Q X.kn X.sa (eq_zero_of_forall_embedding_norm_lt_one _) hinj hP θO hθ hp V hV hV0 hg
    (fun p hp' => ⟨hP p hp', (ht p hp').1, (ht p hp').2.1, (ht p hp').2.2⟩) hcomm
  have hc' : ∀ X₁ ∈ Set.range (X.IntegralHeckeOperator θO hO hinj), ∀ Y ∈ Set.range (X.IntegralHeckeOperator θO hO hinj), X₁ * Y = Y * X₁ := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hcomm i j
  letI : CommRing (Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj))) :=
    { (Subalgebra.toRing (Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)))) with
      mul_comm := fun x y => Subtype.ext (CellEstimates.HeckeCongruences.adjoin_comm hc' x.2 y.2).eq }
  let gen : HeckeOperatorIndex₃ X.Z.F × ℕ → Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)) := fun i =>
    ⟨X.IntegralHeckeOperator θO hO hinj i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have down : ∀ π, PolarisedDeformation.IsWeightZeroTypedForm T t θ π → ∃ χ : Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)) →ₐ[O] ℂ,
      ∀ i, χ (gen i) = X.lam π i := by
    intro π h
    obtain ⟨f, hf0, hl, hr, he⟩ := hD X π h
    let F : forms (jG X.B X.C).range X.Z.F.K (thC θO) := ⟨f, (X.mem_formsC θO hO hinj f).2 ⟨hl, hr⟩⟩
    have F0 : F ≠ 0 := fun e => hf0 (congrArg Subtype.val e)
    have hF : ∀ i, X.ComplexHeckeOperator₂ θO hO hinj i F = X.lam π i • F := fun i => Subtype.ext (funext fun x => he i x)
    obtain ⟨χ, -, hχ⟩ := X.chi_of θO hO hinj H F F0 _ hF
    exact ⟨χ, hχ⟩
  let eig : Cusp K (Fin (n + 1)) → (Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)) →ₐ[O] ℂ) := fun π =>
    if h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π then Classical.choose (down π h) else Classical.choose (down X.π₀ X.h₀)
  have eig_spec : ∀ π (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) i, eig π (gen i) = X.lam π i := fun π h i => by
    simp only [eig, dif_pos h]; exact Classical.choose_spec (down π h) i
  have surj : ∀ φ : Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)) →ₐ[O] ℂ,
      ∃ π, PolarisedDeformation.IsWeightZeroTypedForm T t θ π ∧ eig π = φ := by
    intro φ
    haveI := hfin
    obtain ⟨F, F0, hF⟩ := eig_forms θO H (Set.range (X.IntegralHeckeOperator θO hO hinj)) hc' hred φ
    obtain ⟨hl, hr⟩ := (X.mem_formsC θO hO hinj F.1).1 F.2
    obtain ⟨y, hy, hly⟩ := hU X F.1 (fun i => φ (gen i)) ⟨fun e => F0 (Subtype.ext e), hl, hr, fun i x => by
      have := hF (gen i)
      change EndComplexification θO H (X.IntegralHeckeOperator θO hO hinj i) F = _ at this
      rw [X.MC_T θO hO hinj H] at this
      exact congrFun (congrArg Subtype.val this) x⟩
    exact ⟨y, hy, adj_ext fun i => (eig_spec y hy i).trans (hly i)⟩
  refine ⟨O, inferInstance, inferInstance, Algebra.adjoin O (Set.range (X.IntegralHeckeOperator θO hO hinj)), inferInstance,
    inferInstance, eig, hall, fun σ z hz => algEquiv_apply_eq_of_mem_field _ σ z (le_sup_left (a := M) hz), surj,
    fun σ π h => ?_, fun π π' h h' hc => ?_⟩
  · obtain ⟨y, hy, hey⟩ := surj ((σ : ℂ →ₐ[O] ℂ).comp (eig π))
    refine ⟨y, hy, ?_, hey⟩
    have hl : ∀ i, X.lam y i = σ.toRingEquiv (X.lam π i) := fun i => by
      rw [← eig_spec y hy i, hey, ← eig_spec π h i]; rfl
    exact hAS (n + 1) K T t θ π y σ.toRingEquiv X.mp X.m2 X.fd hReps hT0 hTP h hy
      (X.hp_conj hLo h hy σ.toRingEquiv hl)
  · obtain ⟨lam, hlam, hcg⟩ := hc
    obtain ⟨l, hl, ι, hι⟩ := CellEstimates.HeckeCongruences.main_iotaInduces lam hlam
    refine ⟨l, hl, ι, X.cg_of hLo hT h' h ι fun i => ?_⟩
    obtain ⟨z, hz, e⟩ := hcg (gen i)
    have := (hι z).1 hz
    rw [e, eig_spec π h, eig_spec π' h', map_sub] at this
    rwa [norm_sub_rev] at this

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {K : Fld} [NumberField K] [IsCMField K] (hK : PolarisedDeformation.Fd K) {T : Finset (Ideal Zb)}
  (hReps : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T)

noncomputable def twOf : Finset (Pl K) :=
  T.attach.image fun P => (show Pl K from (PolarisedDeformation.pt K P.1 (hReps.1 P.1 P.2)).v)

theorem mem_twOf {w : Pl K} : w ∈ twOf hReps ↔ ∃ P ∈ T, ∃ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v = w := by
  unfold twOf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨P, hP⟩, -, e⟩; exact ⟨P, hP, _, e⟩
  · rintro ⟨P, hP, hm, e⟩; exact ⟨⟨P, hP⟩, Finset.mem_attach _ _, e⟩

include hK in
theorem tw_same {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) {w w' : Pl K}
    (e : (PolarisedDeformation.pt K P hP).v = w) (e' : (PolarisedDeformation.pt K P' hP').v = w') (h : w' = w ∨ w' = conjPlace K w) :
    Same (PolarisedDeformation.kp K) P P' :=
  ((UnitaryDatumConstruction₂.dict K hK).2.2.2.1 w w' P P' ((UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, e⟩) ((UnitaryDatumConstruction₂.liesOver_iff_exists w' P').2 ⟨hP', e'⟩)).2 h

include hK in
theorem tw_distinct : ∀ w ∈ twOf hReps, ∀ w' ∈ twOf hReps, w ≠ w' → conjPlace K w ≠ w' := by
  intro w hw w' hw' hne e
  obtain ⟨P, hPT, hP, rfl⟩ := (mem_twOf hReps).1 hw
  obtain ⟨P', hPT', hP', rfl⟩ := (mem_twOf hReps).1 hw'
  have := hReps.2 P hPT P' hPT' (tw_same hK hP hP' rfl rfl (.inr e.symm))
  subst this
  exact hne rfl

include hK hReps in
theorem tw_inj {P P' : Ideal Zb} (hPT : P ∈ T) (hPT' : P' ∈ T) (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (e : (PolarisedDeformation.pt K P hP).v = (PolarisedDeformation.pt K P' hP').v) : P = P' :=
  hReps.2 P hPT P' hPT' (tw_same hK hP hP' rfl e.symm (.inl rfl))

include hK in
theorem tw_split (hTs : ∀ P ∈ T, PolarisedDeformation.Spl K P) : ∀ w ∈ twOf hReps, conjPlace K w ≠ w := by
  intro w hw
  obtain ⟨P, hPT, hP, rfl⟩ := (mem_twOf hReps).1 hw
  exact ((UnitaryDatumConstruction₂.dict K hK).2.2.2.2.1 _ P ((UnitaryDatumConstruction₂.liesOver_iff_exists _ P).2 ⟨hP, rfl⟩)).1 (hTs P hPT)

noncomputable def sOf : Finset (Pl K) := twOf hReps ∪ (twOf hReps).image (conjPlace K)

theorem mem_sOf (w : Pl K) : w ∈ sOf hReps ↔ w ∈ twOf hReps ∨ conjPlace K w ∈ twOf hReps := by
  simp only [sOf, Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨v, hv, e⟩ => by rw [← e, cPl_cPl]; exact hv, fun h => ⟨_, h, cPl_cPl w⟩⟩

include hK in
theorem sOf_split (hTs : ∀ P ∈ T, PolarisedDeformation.Spl K P) : ∀ w ∈ sOf hReps, conjPlace K w ≠ w ∧ conjPlace K w ∈ sOf hReps := by
  intro w hw
  refine ⟨fun e => ?_, (mem_sOf hReps _).2 (by rw [cPl_cPl]; exact ((mem_sOf hReps w).1 hw).symm)⟩
  rcases (mem_sOf hReps w).1 hw with h | h
  · exact tw_split hK hReps hTs w h e
  · exact tw_split hK hReps hTs _ h (by rw [cPl_cPl]; exact e.symm)

theorem qq_eq_absNorm {P : Ideal Zb} (hP : P.IsMaximal) {w : Pl K} (e : (PolarisedDeformation.pt K P hP).v = w) :
    GaloisComparison.qq K P = Ideal.absNorm w.asIdeal := by
  have := SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over ((UnitaryDatumConstruction₂.liesOver_iff_exists w P).2 ⟨hP, e⟩)
  simp only [SymplecticTransfer.qv] at this
  exact_mod_cast this

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise DefiniteUnitaryGroup
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

theorem cen_loc {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
    {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
    {C : AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} (D : Datum B n C S) (w : AutomorphyLiftingStatement.Pl E) :
    Algebra.IsCentral (Ew E w) (LocalAlgebraAt B w) ∧ Module.finrank (Ew E w) (LocalAlgebraAt B w) = n ^ 2 := by
  have := D.central
  refine ⟨⟨fun x hx => ?_⟩, by rw [Module.finrank_baseChange, D.dim]⟩
  obtain ⟨a, e⟩ := exists_eq_algebraMap_of_central_baseChange x fun y => ((Subalgebra.mem_center_iff.1 hx) y).symm
  exact ⟨a, e.symm⟩

set_option maxHeartbeats 1600000 in
theorem exists_unitaryContext (hDepthZeroTypeSupercuspidal : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (hB3c : BaseChangeAndInduction.B3c) (hJL : SimpleTraceFormula.LocalJacquetLanglandsTransfer) {n : ℕ} {K : Fld} [NumberField K] [IsCMField K]
    (hm : (n + 1).Prime) (h2 : n + 1 ≠ 2) (hK : PolarisedDeformation.Fd K) {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
    {θ : Ideal Zb → G → ℂˣ} (hReps : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T) (hT0 : T.Nonempty)
    (hTP : ∀ P ∈ T, PolarisedDeformation.Spl K P ∧ Dec P ≤ Gal K ∧ (t P).Prime ∧ n + 2 < t P ∧ n + 2 < GaloisComparison.qq K P)
    (π₀ : Cusp K (Fin (n + 1))) (h₀ : PolarisedDeformation.IsWeightZeroTypedForm T t θ π₀) (C : AdConj K) :
    ∃ X : Ctx (n + 1) K T t θ, X.C = C ∧ X.S = sOf hReps ∧ X.Tw = twOf hReps := by
  classical
  have Dc := UnitaryDatumConstruction₂.dict K hK
  have unr := Dc.1
  have hTs : ∀ P ∈ T, PolarisedDeformation.Spl K P := fun P h => (hTP P h).1
  set Tw := twOf hReps
  set S := sOf hReps
  have hTwS : ∀ w ∈ Tw, w ∈ S := fun w h => (mem_sOf hReps w).2 (.inl h)
  have hS0 : S.Nonempty := by
    obtain ⟨P, hP⟩ := hT0
    exact ⟨_, hTwS _ ((mem_twOf hReps).2 ⟨P, hP, hReps.1 P hP, rfl⟩)⟩
  obtain ⟨B, _, _, _, _, _, hDat, hKn, ⟨A⟩⟩ := existsKneserDatum_holds K (n + 1) C S unr hm h2 hS0 (sOf_split hK hReps hTs)
  obtain ⟨Z⟩ := nonempty_unitarySetup hm h2 hDat unr
  have hsa := sAU (n + 1) K B C S Z hm h2 unr
  obtain ⟨Q⟩ := Frame.hkj Z.F Z.D
  choose! Pw hPwT hPwm hPwe using fun w (hw : w ∈ Tw) => (mem_twOf hReps).1 hw
  have lev0 : ∀ w (hw : w ∈ Tw), BaseChangeAndInduction.JacquetLanglandsLevelZero π₀ (Pw w) (hPwm w hw) (t (Pw w)) := fun w hw =>
    hB3c (n + 1) K π₀ (Pw w) (hPwm w hw) (t (Pw w)) (θ (Pw w)) hm h2 hK h₀.1.1.1 (hTP _ (hPwT w hw)).1
      (hTP _ (hPwT w hw)).2.1 (hTP _ (hPwT w hw)).2.2.1 (by have := (hTP _ (hPwT w hw)).2.2.2.1; omega)
      (by have := (hTP _ (hPwT w hw)).2.2.2.2; omega) (h₀.2.2 _ (hPwT w hw))
  have ev := fun w (hw : w ∈ Tw) =>
    lev0 w hw B C S hDat w (hPwe w hw).symm (hTwS w hw) (Z.L w (hTwS w hw))
  choose η hηt hηe using ev
  have jl : ∀ w (hw : w ∈ Tw), ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧
      SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) (π₀.loc w) := fun w hw => by
    have hsc : AutomorphicRepresentationsGL.SC (π₀.loc w) := by
      have s := (hDepthZeroTypeSupercuspidal (n + 1) K π₀ (Pw w) (t (Pw w)) (θ (Pw w)) hm hK h₀.1.1.1 (h₀.2.2 _ (hPwT w hw))).1
      have e := (Dc.2.2.2.2.2.2.2 (n + 1) π₀ (Pw w) (hPwm w hw)).1 s
      rwa [hPwe w hw] at e
    have descentField1 := cen_loc hDat w
    haveI : IsModuleTopology (Ew K w) (LocalAlgebraAt B w) := ⟨rfl⟩
    obtain ⟨d, r, hr, hj, -⟩ := hJL K w (n + 1) (LocalAlgebraAt B w) (Nat.succ_pos n) (hDat.div w (hTwS w hw)) descentField1.1 descentField1.2
      _ hsc
    exact ⟨d, r, hr, hj⟩
  choose! d hd using jl
  choose r hr hjl using hd
  have yex := fun w (hw : w ∈ Tw) => hηe w hw π₀
    ((Dc.2.2.2.2.2.2.1 (n + 1) π₀ π₀ (Pw w) (hPwm w hw)).2 (DefiniteUnitaryGroup.IsUnramifiedTwist.of_iso ⟨.refl _ _, fun _ _ => rfl⟩)) (d w) (r w hw)
    (hr w hw) (hjl w hw)
  choose y hy0 hy using yex
  let D : LocalTypeData Z Tw :=
    { hS := hTwS
      L := fun w hw => Z.L w (hTwS w hw)
      η := η
      t := fun w => t (Pw w)
      tpos := fun w hw => (hTP _ (hPwT w hw)).2.2.1.pos
      hη := hηt
      d := d
      r := r
      isOpenKernel := fun w hw => (hr w hw).1
      y := y
      y0 := hy0
      hy := hy }
  refine ⟨
    { mp := hm, m2 := h2, fd := hK, π₀ := π₀, h₀ := h₀, B := B, C := C, S := S, A := A, Z := Z, kn := hKn,
      sa := hsa, Q := Q, Tw := Tw, D := D, hS := mem_sOf hReps, hTw := tw_distinct hK hReps,
      pl := fun w hw => (mem_twOf hReps).1 hw
      plT := fun P hP hPm => (mem_twOf hReps).2 ⟨P, hP, hPm, rfl⟩
      ht := fun P hP hPm => ?_
      lev := fun w hw π' P hP hPT e hut d' r' hr' hjl' => ?_
      rep_jacquetLanglands := fun w hw => ⟨hr w hw, hjl w hw⟩ }, rfl, rfl, rfl⟩
  · have hw : (PolarisedDeformation.pt K P hPm).v ∈ Tw := (mem_twOf hReps).2 ⟨P, hP, hPm, rfl⟩
    show t (Pw _) = t P
    rw [tw_inj hK hReps (hPwT _ hw) hP (hPwm _ hw) hPm (hPwe _ hw)]
  · have e' : P = Pw w := tw_inj hK hReps hPT (hPwT w hw) hP (hPwm w hw) (e.trans (hPwe w hw).symm)
    rw [e'] at hut
    exact hηe w hw π' hut d' r' hr' hjl'

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ}

theorem sph_of_rIso_of_sph {F : Type} [Field F] [NumberField F] {w : AdelicSymplecticBasics.Pl F} {n : ℕ} {σ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)}
    (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (h : σ.Sph) : σ'.Sph := by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, y0, hy⟩ := h
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} (A : UnitaryTraceComparison.Arch n (E := E) B)

def z0 : (l0 A).κ := fun _ => (0 : Fin 1)

theorem κ_eq (a : (l0 A).κ) : a = z0 A := funext fun _ => Subsingleton.elim (α := Fin 1) _ _

theorem form_rational_mul_left {ι : Type} [Fintype ι] [DecidableEq ι] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ} {f} (hf : f ∈ SmoothAlgebraicForms (RationalPoints B C) τ)
    {γ} (hγ : γ ∈ RationalPoints B C) (x) : f (γ * x) = f x := by
  induction hf using Submodule.span_induction with
  | mem _ h => exact h.1 γ hγ x
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

theorem act_one_apply₂ (g : FiniteAdelicUnitaryGroup₄ B C) (f : FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ) (x) :
    act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) g f x = f (x * g) := by
  change (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) g *ᵥ f (x * g) = _
  simp
end

theorem Ctx.down_const (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (hLo : PolarisedDeformation.K.Lo) (X : Ctx m K T t θ) {π : Cusp K (Fin m)}
    (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π) : ∃ πU, UnitaryBaseChange.ConstA (C := X.C) (l0 X.A) πU ∧ UnitaryBaseChange.IsUnitaryBaseChangeOf X.S (l0 X.A).a πU π ∧
      ∃ f ∈ πU, f ≠ 0 ∧ ∀ k : X.Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) k.1 f = (X.D.th k : ℂ) • f := by
  have D := UnitaryDatumConstruction₂.dict K X.fd
  have cσ : UnitaryBaseChange.IsConjugateSelfDual₂ π := let ⟨_, _, e⟩ := h.1.1; e
  obtain ⟨πU, c1, c2, c3, c4⟩ := hD K X.B m X.C X.S X.A D.1 (X.mp.odd_of_ne_two X.m2) X.mp.one_lt X.Z.D (l0 X.A) π
    h.1.1.1 cσ h.1.2 (fun w hw => X.sc_S hLo h hw) (fun w hw => X.sph_inert hLo h hw)
  refine ⟨πU, c1, c2, down_vec X.D X.A X.hTw c1 (fun w hw => ?_) fun u hu hcu => ?_⟩
  · obtain ⟨P, hPT, hP, e⟩ := X.pl w hw
    obtain ⟨-, d, r, hI, hJ, j, j0, jπ, hj⟩ := c3 w (X.D.hS w hw)
    obtain ⟨y, y0, hy⟩ := X.lev w hw π P hP hPT e (X.ut hB h hPT) d r hI hJ
    exact ⟨d, r, j, y, hI.2, j0, jπ, hj, y0, hy⟩
  · by_cases e : conjPlace K u = u
    · exact c4 u e _ (X.Z.hyperspecial_level_inf_localGL e)
    have uS : u ∉ X.S := fun a => ((X.hS u).1 a).elim hu hcu
    obtain ⟨σ, hσ, hl⟩ := c2.split u uS e (X.Z.F.ψ u uS)
    exact hasFixedVector_of_spherical X.Z.H X.Q (X.Z.idx u uS e) hσ
      (sph_of_rIso_of_sph (repIso_symm₇ ((UnitaryDatumConstruction₂.locU K m π u).2 σ hl)) (X.sph_out hLo h hu hcu))

theorem Ctx.th_one (X : Ctx m K T t θ) {u : AutomorphyLiftingStatement.Pl K} (hu : u ∉ X.Tw) (hcu : conjPlace K u ∉ X.Tw) (k : X.Z.F.K)
    (hk : k.1 ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ X.B X.C u) : X.D.th k = 1 := by
  rw [LocalTypeData.th, MonoidHom.finsetProd_apply]
  refine Finset.prod_eq_one fun w hw => ?_
  have e := X.D.eta_congr w (k := k) (k' := 1) (by
    rw [mem_Gv'.1 hk w (fun e => hu (e ▸ hw)) (fun e => hcu (e ▸ hw))]; simp)
  rw [e, map_one]

theorem Ctx.down_eig (hLo : PolarisedDeformation.K.Lo) (X : Ctx m K T t θ) {π : Cusp K (Fin m)} (h : PolarisedDeformation.IsWeightZeroTypedForm T t θ π)
    {πU : Submodule ℂ (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ)} (c1 : UnitaryBaseChange.ConstA (C := X.C) (l0 X.A) πU)
    (c2 : UnitaryBaseChange.IsUnitaryBaseChangeOf X.S (l0 X.A).a πU π) {f} (hf : f ∈ πU)
    (hk : ∀ k : X.Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) k.1 f = (X.D.th k : ℂ) • f)
    (i : HeckeOperatorIndex₃ X.Z.F × ℕ) :
    ∑ j ∈ X.Q.J i, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) j f = X.lam π i • f := by
  have uS := i.1.2.1
  obtain ⟨σ, hσ, hl⟩ := c2.split _ uS i.1.2.2.1 i.1.1.2.1
  have r := (UnitaryDatumConstruction₂.locU K m π i.1.1.1).2 σ hl
  have hu : i.1.1.1 ∉ X.Tw := fun a => uS (X.D.hS _ a)
  have hcu : conjPlace K i.1.1.1 ∉ X.Tw := fun a => uS ((X.hS _).2 (.inr a))
  have he : IsHeckeSumScalarOnFixed (π.loc i.1.1.1) (SymplecticTransfer.IntegralGLSubgroup i.1.1.1 (Fin m)) ((X.Q.J i).image (splitPlaceProjection X.C i.1.1.2.1)) (X.lam π i) :=
    Classical.epsilon_spec (HeckeCosetRepresentatives₃.exists_hecke_eigenvalue_of_isReps ((UnitaryDatumConstruction₂.locU K m π _).1).1 (X.sph_out hLo h hu hcu) i.1.2.2.2.2 (X.Q.eq i)
      (X.Q.repsL i))
  have he' := IsHeckeSumScalarOnFixed.aut (isConjugateRep_refl_of_iso (repIso_symm₇ r)) he
  refine hecke_scalarJ X.Z.H X.Q (const_of X.A X.Z.F X.Z.H c1) i hσ (X.lam π i) he' hf fun k hk' => ?_
  have := hk ⟨k, hk'.1⟩
  rw [X.th_one hu hcu ⟨k, hk'.1⟩ hk'.2] at this
  simpa using this

theorem downCtx (hD : UnitaryBaseChange.UnitaryBaseChangeDescent) (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (hLo : PolarisedDeformation.K.Lo) : CuspFormToEigensystem (m := m) (K := K) (T := T) (t := t) (θ := θ) := by
  intro X π h
  obtain ⟨πU, c1, c2, f, hf, f0, hk⟩ := X.down_const hD hB hLo h
  have hC := const_of X.A X.Z.F X.Z.H c1
  refine ⟨fun x => f x (z0 X.A), fun e => f0 ?_, fun γ hγ x => ?_, fun x k => ?_, fun i x => ?_⟩
  · funext x a
    rw [κ_eq X.A a]
    exact congrFun e x
  · show f (γ * x) (z0 X.A) = f x (z0 X.A)
    rw [form_rational_mul_left (hC.1 hf) hγ x]
  · have := congrFun (congrFun (hk k) x) (z0 X.A)
    rw [act_one_apply₂] at this
    simpa using this
  · have := congrFun (congrFun (X.down_eig hLo h c1 c2 hf hk i) x) (z0 X.A)
    simp only [Finset.sum_apply, act_one_apply₂, Pi.smul_apply, smul_eq_mul] at this
    exact this

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

theorem sep {V I ι : Type} [AddCommGroup V] [Module ℂ V] (Tt : I → V →ₗ[ℂ] V) (c : I → ℂ) (a : ι → I → ℂ)
    (s : Finset ι) : ∀ (g : ι → V) (f : V), f = ∑ p ∈ s, g p → f ≠ 0 → (∀ i, Tt i f = c i • f) →
      (∀ p ∈ s, ∀ i, Tt i (g p) = a p i • g p) → ∃ p ∈ s, g p ≠ 0 ∧ ∀ i, a p i = c i := by
  induction s using Finset.induction_on with
  | empty => intro g f hf f0; simp at hf; exact (f0 hf).elim
  | insert p s hp ih =>
    intro g f hf f0 hc ha
    have ha' := fun q hq => ha q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hp] at hf
    by_cases hg : g p = 0
    · obtain ⟨q, hq, h⟩ := ih g f (by rw [hf, hg, zero_add]) f0 hc ha'
      exact ⟨q, Finset.mem_insert_of_mem hq, h⟩
    by_cases h : ∀ i, a p i = c i
    · exact ⟨p, Finset.mem_insert_self _ _, hg, h⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hb : c i - a p i ≠ 0 := sub_ne_zero.2 hi.symm
    obtain ⟨q, hq, h1, h2⟩ := ih (fun q => (a q i - a p i) • g q) ((c i - a p i) • f) (by
        have e := hc i
        rw [hf, map_add, map_sum, ha p (Finset.mem_insert_self _ _) i,
          Finset.sum_congr rfl fun q hq => ha' q hq i, ← hf] at e
        rw [sub_smul, ← e, hf, smul_add, Finset.smul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ => (sub_smul _ _ _).symm)
      (smul_ne_zero hb f0) (fun j => by rw [map_smul, hc, smul_comm])
      (fun q hq j => by rw [map_smul, ha' q hq, smul_comm])
    exact ⟨q, Finset.mem_insert_of_mem hq, fun e => h1 (by simp [e]), h2⟩

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : AdelicSymplecticBasics.Pl k}

theorem sum_fix (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)) {γ} {J : Finset (AutomorphicComparison.GLv (Fin N) w)}
    (hJ : IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) γ J) {y : ρ.Y} (hy : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ρ.π u y = y)
    {u} (hu : u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) : ρ.π u (∑ j ∈ J, ρ.π j y) = ∑ j ∈ J, ρ.π j y := by
  set Kk := SymplecticTransfer.IntegralGLSubgroup w (Fin N)
  have ex : ∀ u ∈ Kk, ∀ j ∈ J, ∃ j', j' ∈ J ∧ j'⁻¹ * (u * j) ∈ Kk := fun u hu j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hJ.1 j hj
    obtain ⟨j', h, -⟩ := hJ.2 (u * a) (mul_mem hu ha) b hb
    exact ⟨j', h.1, by simpa [mul_assoc] using h.2⟩
  have uq : ∀ j ∈ J, ∀ j' ∈ J, j'⁻¹ * j ∈ Kk → j' = j := fun j hj j' hj' h => by
    obtain ⟨a, ha, b, hb, e⟩ := hJ.1 j hj
    obtain ⟨x, -, hx⟩ := hJ.2 a ha b hb
    rw [hx j' ⟨hj', by rw [← e]; exact h⟩, hx j ⟨hj, by rw [← e, inv_mul_cancel]; exact one_mem _⟩]
  choose! f f1 f2 using ex u hu
  choose! f' f1' f2' using ex u⁻¹ (inv_mem hu)
  have tr : ∀ j ∈ J, ∀ x : AutomorphicComparison.GLv (Fin N) w, x⁻¹ * (u * j) ∈ Kk → ρ.π (u * j) y = ρ.π x y := fun j _ x h => by
    have e : u * j = x * (x⁻¹ * (u * j)) := by group
    rw [e, map_mul, Module.End.mul_apply, hy _ h]
  rw [map_sum]
  simp only [← Module.End.mul_apply, ← map_mul]
  refine Finset.sum_bij' (fun j _ => f j) (fun j _ => f' j) (fun j hj => f1 j hj) (fun j hj => f1' j hj)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => tr j hj _ (f2 j hj))
  · refine uq j hj _ (f1' _ (f1 j hj)) ?_
    have := mul_mem (f2' _ (f1 j hj)) (f2 j hj)
    simpa [mul_assoc] using this
  · refine uq j hj _ (f1 _ (f1' j hj)) ?_
    have := mul_mem (f2 _ (f1' j hj)) (f2' j hj)
    simpa [mul_assoc] using this

theorem exists_heckeEigenvalue_of_spherical {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (g : ρ.Good) (s : ρ.Sph) {γ} {J : Finset (AutomorphicComparison.GLv (Fin N) w)}
    (hJ : IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) γ J) : ∃ t, IsHeckeSumScalarOnFixed ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) J t := by
  obtain ⟨y, y0, hy⟩ := s
  obtain ⟨t, ht⟩ := UnitaryBaseChange.UQ.sph_line ρ g y _ y0 hy fun u hu => sum_fix ρ hJ hy hu
  refine ⟨t, fun z hz => ?_⟩
  obtain ⟨b, rfl⟩ := UnitaryBaseChange.UQ.sph_line ρ g y z y0 hy hz
  simp only [map_smul]
  rw [← Finset.smul_sum, ht, smul_comm]

theorem heckeEigenvalue_of_iso {H : Type} [Group H] {σ σ' : AutomorphicComparison.Rp H} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') {Kk J t} (h : IsHeckeSumScalarOnFixed σ Kk J t) : IsHeckeSumScalarOnFixed σ' Kk J t := by
  simpa using IsHeckeSumScalarOnFixed.aut (isConjugateRep_refl_of_iso e) h

def dualRep {Γ : Type} [Group Γ] {d : ℕ} (R : Γ →* WeilDeligneTheory.Mat d ℂ) : Γ →* Module.End ℂ ((Fin d → ℂ) →ₗ[ℂ] ℂ) where
  toFun g :=
    { toFun := fun ℓ => ℓ ∘ₗ Matrix.mulVecLin (R g⁻¹)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  map_one' := LinearMap.ext fun ℓ => LinearMap.ext fun v => by simp
  map_mul' a b := LinearMap.ext fun ℓ => LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

theorem dualRep_apply {Γ : Type} [Group Γ] {d : ℕ} (R : Γ →* WeilDeligneTheory.Mat d ℂ) (g : Γ) (ℓ) (v : Fin d → ℂ) :
    dualRep R g ℓ v = ℓ (R g⁻¹ *ᵥ v) := rfl

theorem ell_gen {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {d : ℕ} (J : Subgroup Γ)
    (hJ : IsCompact (J : Set Γ)) (R : Γ →* WeilDeligneTheory.Mat d ℂ) (hR : IsOpen {k : J | R k = 1}) (χ : J →* ℂˣ)
    (hχ : IsOpen {k | χ k = 1}) (y : Fin d → ℂ) (y0 : y ≠ 0) (eig : ∀ x : J, R x *ᵥ y = (χ x : ℂ) • y) :
    ∃ ℓ : (Fin d → ℂ) →ₗ[ℂ] ℂ, ℓ y ≠ 0 ∧ ∀ (k : J) (v : Fin d → ℂ), ℓ (R k *ᵥ v) = (χ k : ℂ) * ℓ v := by
  have hop : IsOpen {k | (χ⁻¹) k = 1} := by simpa [MonoidHom.inv_apply, inv_eq_one] using hχ
  obtain ⟨i, hi⟩ := Function.ne_iff.1 y0
  let ℓ0 : (Fin d → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  have hℓ0 : ℓ0 y ≠ 0 := hi
  have hs : IsOpen {k : J | dualRep R k ℓ0 = ℓ0} := by
    let Hh : Subgroup J :=
      { carrier := {k | dualRep R k ℓ0 = ℓ0}
        mul_mem' := fun {a b} ha hb => by
          change dualRep R (a * b : J).1 ℓ0 = ℓ0
          have ha' : dualRep R a.1 ℓ0 = ℓ0 := ha
          have hb' : dualRep R b.1 ℓ0 = ℓ0 := hb
          rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hb', ha']
        one_mem' := by
          change dualRep R (1 : J).1 ℓ0 = ℓ0
          simp
        inv_mem' := fun {a} ha => by
          have ha' : dualRep R a.1 ℓ0 = ℓ0 := ha
          change dualRep R (a⁻¹ : J).1 ℓ0 = ℓ0
          conv_lhs => rw [← ha']
          rw [← Module.End.mul_apply, ← map_mul]; simp }
    refine Subgroup.isOpen_of_mem_nhds Hh (Filter.mem_of_superset (hR.mem_nhds (x := 1) (by simp)) fun k hk => ?_)
    refine LinearMap.ext fun v => ?_
    have e : R k.1 = 1 := hk
    have e' : R k.1⁻¹ = 1 := by
      calc R k.1⁻¹ = R k.1 * R k.1⁻¹ := by rw [e, one_mul]
        _ = 1 := by rw [← R.map_mul, mul_inv_cancel, R.map_one]
    show dualRep R k.1 ℓ0 v = ℓ0 v
    rw [dualRep_apply, e', Matrix.one_mulVec]
  obtain ⟨Q, _, _, q, hq⟩ := avgη (ρ := dualRep R) J hJ χ⁻¹ hop {ℓ0} (by simpa using hs)
  have hI := hq ℓ0 (Finset.mem_singleton_self _)
  set ℓ : (Fin d → ℂ) →ₗ[ℂ] ℂ := ∑ c, ((χ⁻¹ (q c))⁻¹ : ℂˣ) • dualRep R (q c) ℓ0 with hℓ
  refine ⟨ℓ, ?_, fun k v => ?_⟩
  · have term : ∀ c, (((χ⁻¹ (q c))⁻¹ : ℂˣ) • dualRep R (q c) ℓ0) y = ℓ0 y := fun c => by
      have e1 : ((χ⁻¹ (q c))⁻¹ : ℂˣ) = χ (q c) := by simp [MonoidHom.inv_apply]
      have e2 := eig (q c)⁻¹
      rw [InvMemClass.coe_inv] at e2
      rw [e1, Units.smul_def, LinearMap.smul_apply, dualRep_apply, e2, map_smul, map_inv, smul_smul,
        Units.mul_inv, one_smul]
    have e : ℓ y = (Fintype.card Q : ℂ) * ℓ0 y := by
      rw [hℓ, LinearMap.sum_apply, Finset.sum_congr rfl fun c _ => term c]
      simp [Finset.card_univ]
    rw [e]
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hℓ0
  · have := LinearMap.congr_fun (hI k⁻¹) v
    rw [InvMemClass.coe_inv, dualRep_apply, inv_inv] at this
    rw [this]
    simp [MonoidHom.inv_apply]

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {K : Fld} [NumberField K] [IsCMField K]
  {B : Type} [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B]
  {C : AdConj K} {S : Finset (Pl K)}

theorem UnitarySetup.mem_inf_Gv_of_mem_KD (Z : UnitarySetup n B C S) {u : Pl K} (hu : u ∈ S) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalReducedNormUnitSet B n C u) :
    g ∈ (Z.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C u : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  obtain ⟨h1, h2⟩ := hg
  refine ⟨(Z.H.mem_K _).2 fun w => ?_, h1⟩
  by_cases a : w = u
  · subst a; exact (Z.F.O_div _ hu _).2 h2.le
  by_cases b : w = conjPlace K u
  · subst b
    have c : Valued.v (reducedNorm₂ n (Ew K u) (prG C u g : LocalAlgebraAt B u)) *
        Valued.v (reducedNorm₂ n (Ew K u) (prG C u g⁻¹ : LocalAlgebraAt B u)) = 1 := by
      rw [← map_mul, ← Z.N.mul, ← Units.val_mul, ← map_mul]; simp [Z.N.one]
    rw [h2, one_mul] at c
    have := Z.F.stab u _ ((Z.F.O_div _ hu (prG C u g⁻¹ : LocalAlgebraAt B u)).2 c.le)
    have e : dag B (adc C) ((g⁻¹ : FiniteAdelicUnitaryGroup₄ B C).1 : Ad K ⊗[K] B) = g.1 := by
      have := (g⁻¹).2
      exact Units.mul_inv_eq_one.1 this
    exact (congrArg (fun z => pr B (conjPlace K u) z ∈ Z.F.O _) e).mp this
  · rw [mem_Gv'.1 h1 w a b]; exact one_mem _

variable {Z : UnitarySetup n B C S} {Tw : Finset (Pl K)} (D : LocalTypeData Z Tw)

theorem LocalTypeData.levelChar_eq_localChar_of_mem_localGL (hTw : ∀ w ∈ Tw, ∀ w' ∈ Tw, w ≠ w' → conjPlace K w ≠ w') {w : Pl K} (hw : w ∈ Tw) (k : Z.F.K)
    (hk : k.1 ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w) : D.th k = D.eta w k := by
  rw [LocalTypeData.th, MonoidHom.finset_prod_apply]
  refine Finset.prod_eq_single_of_mem w hw fun u hu e => ?_
  have h : prG C u k.1 = prG C u (1 : Z.F.K).1 := by
    simpa using mem_Gv'.1 hk u e (hTw w hw u hu (Ne.symm e)).symm
  rw [D.eta_congr u h, map_one]

theorem LocalTypeData.th_fix {u : Pl K} (h1 : u ∉ Tw) (h2 : conjPlace K u ∉ Tw) (k : Z.F.K) (hk : k.1 ∈ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C u) : D.th k = 1 := by
  rw [LocalTypeData.th, MonoidHom.finset_prod_apply]
  refine Finset.prod_eq_one fun w hw => ?_
  have h : prG C w k.1 = prG C w (1 : Z.F.K).1 := by
    simpa using mem_Gv'.1 hk w (fun e => h1 (e ▸ hw)) (fun e => h2 (e ▸ hw))
  rw [D.eta_congr w h, map_one]

theorem LocalTypeData.ell (w : Pl K) (hw : w ∈ Tw) : ∃ ℓ : (Fin (D.d w) → ℂ) →ₗ[ℂ] ℂ, ℓ (D.y w hw) ≠ 0 ∧
    ∀ (k : ↥(Z.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) (v : Fin (D.d w) → ℂ),
      ℓ (D.r w hw (prG C w k.1) *ᵥ v) = (D.eta w (Subgroup.inclusion inf_le_left k) : ℂ) * ℓ v := by
  have := Z.H.top
  exact ell_gen _ (Z.H.cptV w) ((D.r w hw).comp (prG C w))
    ((D.isOpenKernel w hw).preimage ((Z.H.projectionContinuous₂ w).comp continuous_subtype_val))
    ((D.eta w).comp (Subgroup.inclusion inf_le_left)) (D_open D w) (D.y w hw) (D.y0 w hw) fun x => by
      rw [show (((D.eta w).comp (Subgroup.inclusion inf_le_left)) x : ℂ) =
          D.η w hw ((D.L w hw).red ⟨_, Z.mem_O (D.hS w hw) (D.L w hw) x.2.1⟩) by
        simp only [MonoidHom.comp_apply]; rw [D.eta_of w hw]; rfl]
      exact D.hy w hw _ ⟨_, Z.mem_O (D.hS w hw) (D.L w hw) x.2.1⟩ rfl (Z.red_ne (D.hS w hw) (D.L w hw) x.2.1)

theorem LocalTypeData.local_component_unramified_twist_of_type (un : UnitaryLift.Unr K) (ho : Odd n) (h1 : 1 < n) (A : UnitaryTraceComparison.Arch n (E := K) B)
    (hTw : ∀ w ∈ Tw, ∀ w' ∈ Tw, w ≠ w' → conjPlace K w ≠ w') {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ)}
    (hπ : UnitaryBaseChange.ConstA (C := C) (l0 A) π) {v} (hv : v ∈ π) (v0 : v ≠ 0)
    (hk : ∀ k : Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k.1 v = (D.th k : ℂ) • v)
    {w : Pl K} (hw : w ∈ Tw) {σ} (hσ : AutomorphicRepresentationsGL.SC σ) (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep (D.r w hw))
    (hj : SimpleTraceFormula.JLs (v := w) (fun g => (D.r w hw g).trace) σ) :
    ∃ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ := by
  obtain ⟨ℓ, hl0, hℓ⟩ := D.ell w hw
  refine TameTaylorWilesSystems.soft4'' K B n C S A un ho h1 Z.D (l0 A) π hπ w (D.hS w hw) σ hσ (D.d w) (D.r w hw) hr hj
    (ℓ.smulRight v) ?_ (fun y => Submodule.smul_mem _ _ hv) fun g hg y => ?_
  · intro e
    have := LinearMap.congr_fun e (D.y w hw)
    simp only [LinearMap.smulRight_apply, LinearMap.zero_apply, smul_eq_zero] at this
    exact this.elim hl0 v0
  · have hgK := Z.mem_inf_Gv_of_mem_KD (D.hS w hw) hg
    have e1 := hℓ ⟨g, hgK⟩ y
    have e2 := hk ⟨g, hgK.1⟩
    rw [D.levelChar_eq_localChar_of_mem_localGL hTw hw ⟨g, hgK.1⟩ hgK.2] at e2
    simp only [LinearMap.smulRight_apply, map_smul]
    rw [e1]
    change _ = ℓ y • act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) g v
    rw [show act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) g v = _ from e2, smul_smul, mul_comm]
    rfl

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

namespace TameTaylorWilesSystems.SupercuspidalCongruence

def Decomp : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B]
  [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (C : AdConj E) (S : Finset (AutomorphyLiftingStatement.Pl E))
  (A : UnitaryTraceComparison.Arch N (E := E) B) (F : Frame N B C S), UnitaryLift.Unr E → Odd N → 1 < N → Datum B N C S → FrameFacts F →
  ∀ θ : F.K →* ℂˣ, IsOpen {k | θ k = 1} → ∀ f ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C (l0 A),
    (∀ k : F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k f = (θ k : ℂ) • f) →
    ∃ (s : Finset (Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ))) (g : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ) →
      (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ)), f = ∑ π ∈ s, g π ∧ ∀ π ∈ s, UnitaryBaseChange.ConstA (C := C) (l0 A) π ∧ g π ∈ π ∧
      ∀ k : F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k (g π) = (θ k : ℂ) • g π

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

namespace TameTaylorWilesSystems.SupercuspidalCongruence

theorem fin_sum {V : Type} [AddCommGroup V] [Module ℂ V] (P : Set (Submodule ℂ V)) (W : Submodule ℂ V)
    {v : V} (hv : v ∈ Submodule.span ℂ {u | u ∈ W ∧ ∃ π ∈ P, u ∈ π}) :
    ∃ (s : Finset (Submodule ℂ V)) (g : Submodule ℂ V → V),
      v = ∑ π ∈ s, g π ∧ ∀ π ∈ s, π ∈ P ∧ g π ∈ π ∧ g π ∈ W := by
  induction hv using Submodule.span_induction with
  | mem u h =>
    obtain ⟨a, π, hπ, b⟩ := h
    exact ⟨{π}, fun _ => u, by simp, by simpa using ⟨hπ, b, a⟩⟩
  | zero => exact ⟨∅, 0, by simp, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, g, rfl, hg⟩ := ha
    obtain ⟨s', g', rfl, hg'⟩ := hb
    refine ⟨s ∪ s', fun π => (if π ∈ s then g π else 0) + (if π ∈ s' then g' π else 0), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
    · intro π hπ
      have hP : π ∈ P := (Finset.mem_union.1 hπ).elim (fun h => (hg π h).1) fun h => (hg' π h).1
      refine ⟨hP, add_mem ?_ ?_, add_mem ?_ ?_⟩ <;> split_ifs with h <;>
        first
          | exact zero_mem _
          | exact (hg π h).2.1
          | exact (hg π h).2.2
          | exact (hg' π h).2.1
          | exact (hg' π h).2.2
  | smul c a _ ha =>
    obtain ⟨s, g, rfl, hg⟩ := ha
    exact ⟨s, fun π => c • g π, Finset.smul_sum, fun π h =>
      ⟨(hg π h).1, Submodule.smul_mem _ _ (hg π h).2.1, Submodule.smul_mem _ _ (hg π h).2.2⟩⟩

theorem decomp_core {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B]
    [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ} {C : AdConj E}
    {S : Finset (AutomorphyLiftingStatement.Pl E)} (A : UnitaryTraceComparison.Arch N (E := E) B) (F : Frame N B C S) (H : FrameFacts F)
    (hs : UnitaryBaseChange.AlgebraicAutomorphicForms C (l0 A) ≤ sSup {π | UnitaryBaseChange.ConstA (C := C) (l0 A) π})
    (θ : F.K →* ℂˣ) (hθ : IsOpen {k | θ k = 1}) (f : FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ) (hf : f ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C (l0 A))
    (hk : ∀ k : F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k f = (θ k : ℂ) • f) :
    ∃ (s : Finset (Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ))) (g : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ) →
      (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ)), f = ∑ π ∈ s, g π ∧ ∀ π ∈ s, UnitaryBaseChange.ConstA (C := C) (l0 A) π ∧ g π ∈ π ∧
      ∀ k : F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k (g π) = (θ k : ℂ) • g π := by
  have := H.top
  have hsp := split_sup (ρ := act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ))
    {π | UnitaryBaseChange.ConstA (C := C) (l0 A) π} (fun π h => h.2.2.1)
    (fun π h f hf => isOpen_stabilizer_of_mem_SF (formSpace_le A F H (h.1 hf))) F.K H.K_cpt θ hθ (hs hf) hk
  obtain ⟨s, g, e, hg⟩ := fin_sum _ _ hsp
  exact ⟨s, g, e, fun π h => ⟨(hg π h).1, (hg π h).2.1, (hg π h).2.2⟩⟩

def DecompF : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (B : Type) [DivisionRing B]
  [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (C : AdConj E) (S : Finset (AutomorphyLiftingStatement.Pl E))
  (A : UnitaryTraceComparison.Arch N (E := E) B) (F : Frame N B C S), UnitaryLift.Unr E → Odd N → 1 < N → Datum B N C S → FrameFacts F →
  ∀ θ : F.K →* ℂˣ, IsOpen {k | θ k = 1} → ∀ f ∈ UnitaryBaseChange.AlgebraicAutomorphicForms C (l0 A),
    (∀ k : F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k f = (θ k : ℂ) • f) →
    ∃ (s : Finset (Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ))) (g : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ) →
      (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ)), f = ∑ π ∈ s, g π ∧ ∀ π ∈ s, UnitaryBaseChange.ConstA (C := C) (l0 A) π ∧ g π ∈ π ∧
      ∀ k : F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k (g π) = (θ k : ℂ) • g π

theorem decomp (h3 : TameTaylorWilesSystems.FormsLeSupConstituents) : DecompF := by
  intro E _ _ B _ _ _ _ _ N C S A F hU hO h1 hD H θ hθ f hf hk
  exact decomp_core A F H (h3 E B N C S A hU hO h1 hD (l0 A)) θ hθ f hf hk

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ}

theorem Ctx.odd (X : Ctx m K T t θ) : Odd m := X.mp.odd_of_ne_two X.m2

theorem Ctx.not_mem_typePlaces_of_not_mem_badPlaces (X : Ctx m K T t θ) {w : Pl K} (hw : w ∉ X.S) : w ∉ X.Tw ∧ conjPlace K w ∉ X.Tw :=
  ⟨fun h => hw ((X.hS w).2 (.inl h)), fun h => hw ((X.hS w).2 (.inr h))⟩

structure TypeVector (X : Ctx m K T t θ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ)) (v : FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ) :
    Prop where
  c : UnitaryBaseChange.ConstA (C := X.C) (l0 X.A) π
  m : v ∈ π
  n : v ≠ 0
  k : ∀ k : X.Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) k.1 v = (X.D.th k : ℂ) • v

variable {X : Ctx m K T t θ} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ)} {v : FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ}

theorem TypeVector.fix (h : TypeVector X π v) {u : Pl K} (hu : u ∉ X.S) {k} (hk : k ∈ (X.Z.F.K ⊓ DefiniteUnitaryGroup.LocalUnitarySubgroup₂ X.B X.C u : Subgroup _)) :
    act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) k v = v := by
  have := h.k ⟨k, hk.1⟩
  rw [X.D.th_fix (X.not_mem_typePlaces_of_not_mem_badPlaces hu).1 (X.not_mem_typePlaces_of_not_mem_badPlaces hu).2 ⟨k, hk.1⟩ hk.2] at this
  simpa using this

theorem TypeVector.loc (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (h : TypeVector X π v) {P : Ideal Zb} (hP : P ∈ T) (hM : P.IsMaximal) :
    ∃ σ', UnitaryBaseChange.LocalJacquetLanglandsComponent π (PolarisedDeformation.pt K P hM).v σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' (X.π₀.loc (PolarisedDeformation.pt K P hM).v) := by
  obtain ⟨un, -, -, -, -, -, -, sc⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K X.fd
  have hw := X.plT P hP hM
  have b := hB m K X.π₀ P (t P) (θ P) X.mp X.fd X.h₀.1.1.1 (X.h₀.2.2 P hP)
  exact X.D.local_component_unramified_twist_of_type un X.odd X.mp.one_lt X.A X.hTw h.c h.m h.n h.k hw ((sc m X.π₀ P hM).1 b.1)
    (X.rep_jacquetLanglands _ hw).1 (X.rep_jacquetLanglands _ hw).2

theorem TypeVector.sph (h : TypeVector X π v) {Pi : Cusp K (Fin m)} (bc : UnitaryBaseChange.IsUnitaryBaseChangeOf X.S (l0 X.A).a π Pi) (i : HeckeOperatorIndex₃ X.Z.F) :
    (Pi.loc i.1.1).Sph := by
  obtain ⟨σ, h1, h2⟩ := bc.split i.1.1 i.2.1 i.2.2.1 i.1.2.1
  have hs := sph_ofJ X.Z.H X.Q (const_of X.A X.Z.F X.Z.H h.c) i h1 ⟨v, h.m, h.n, fun k hk => h.fix i.2.1 hk⟩
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨e, he⟩ := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.locU K m Pi i.1.1).2 σ h2
  exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩

theorem TypeVector.sph_out (h : TypeVector X π v) {Pi : Cusp K (Fin m)} (bc : UnitaryBaseChange.IsUnitaryBaseChangeOf X.S (l0 X.A).a π Pi) {w : Pl K}
    (nS : w ∉ X.S) : (Pi.loc w).Sph := by
  by_cases hin : conjPlace K w = w
  · exact bc.inert _ hin ⟨_, X.Z.hyperspecial_level_inf_localGL hin, v, h.m, h.n, fun k hk => h.fix nS hk⟩
  · exact h.sph bc (X.Z.idx w nS hin)

theorem TypeVector.lam (h : TypeVector X π v) {Pi : Cusp K (Fin m)} (bc : UnitaryBaseChange.IsUnitaryBaseChangeOf X.S (l0 X.A).a π Pi) (i : HeckeOperatorIndex₃ X.Z.F × ℕ) :
    ∑ j ∈ X.Q.J i, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) j v = X.lam Pi i • v := by
  obtain ⟨σ, h1, h2⟩ := bc.split i.1.1.1 i.1.2.1 i.1.2.2.1 i.1.1.2.1
  have hg : (Pi.loc i.1.1.1).Good := ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.locU K m Pi i.1.1.1).1).1
  have hE := Classical.epsilon_spec (exists_heckeEigenvalue_of_spherical hg (h.sph bc i.1) (X.Q.repsL i))
  exact hecke_scalarJ X.Z.H X.Q (const_of X.A X.Z.F X.Z.H h.c) i h1 (X.lam Pi i)
    (heckeEigenvalue_of_iso (repIso_symm₇ ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.locU K m Pi i.1.1.1).2 σ h2)) hE) h.m fun k hk => h.fix i.1.2.1 hk

theorem TypeVector.key (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (h : TypeVector X π v) : ∃ Pi, PolarisedDeformation.IsWeightZeroTypedForm T t θ Pi ∧
    ∀ i, ∑ j ∈ X.Q.J i, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) j v = X.lam Pi i • v := by
  obtain ⟨un, ov, -, same, -, -, ut, sc⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K X.fd
  obtain ⟨w₀, hw₀⟩ : ∃ w, w ∈ X.Tw := by
    obtain ⟨u, hu⟩ := X.Z.D.ne
    exact ((X.hS u).1 hu).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨P₀, hP₀, hM₀, rfl⟩ := X.pl w₀ hw₀
  obtain ⟨σ₀, hL₀, -⟩ := h.loc hB hP₀ hM₀
  obtain ⟨Pi, bc⟩ := hup K X.B m X.C X.S X.A un X.odd X.mp.one_lt X.Z.D (l0 X.A) π h.c
    ⟨_, X.D.hS _ hw₀, σ₀, hL₀⟩
  refine ⟨Pi, ⟨⟨⟨bc.unit, inferInstance, bc.conjSelfDual₂⟩, bc.wt⟩, fun P hM hO => ⟨hM, ?_⟩, fun P hP => ?_⟩, h.lam bc⟩
  · have o := (ov _ P).2 ⟨hM, rfl⟩
    have nS : (PolarisedDeformation.pt K P hM).v ∉ X.S := fun hs => by
      rcases (X.hS _).1 hs with e | e
      · obtain ⟨P', h1, h2, h3⟩ := X.pl _ e
        exact hO P' h1 ((same _ _ P' P ((ov _ P').2 ⟨h2, rfl⟩) (h3 ▸ o)).2 (.inl h3.symm))
      · obtain ⟨P', h1, h2, h3⟩ := X.pl _ e
        refine hO P' h1 ((same _ _ P' P ((ov _ P').2 ⟨h2, rfl⟩) o).2 (.inr ?_))
        rw [h3]; exact (cPl_cPl (E := K) _).symm
    exact h.sph_out bc nS
  · have b := hB m K X.π₀ P (t P) (θ P) X.mp X.fd X.h₀.1.1.1 (X.h₀.2.2 P hP)
    obtain ⟨hM, -⟩ := b.1
    obtain ⟨σ', hL, hU⟩ := h.loc hB hP hM
    have e := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.locU K m Pi _).2 σ' (bc.div _ (X.D.hS _ (X.plT P hP hM)) σ' hL)
    obtain ⟨χ, h1, h2⟩ := hU
    exact (b.2 Pi bc.unit).2 ((ut m Pi X.π₀ P hM).2 ⟨χ, h1, repIso_trans₆ (repIso_symm₇ e) h2⟩)

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} {X : Ctx m K T t θ}

def lift (X : Ctx m K T t θ) (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) : FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ := fun x _ => f x

def pt0 (X : Ctx m K T t θ) : (l0 X.A).κ := fun _ => (0 : Fin 1)

theorem algebraicForm_rational_mul_left {F : FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ} (hF : F ∈ UnitaryBaseChange.AlgebraicAutomorphicForms X.C (l0 X.A)) {γ} (hγ : γ ∈ RationalPoints X.B X.C)
    (x : FiniteAdelicUnitaryGroup₄ X.B X.C) : F (γ * x) = F x := by
  rw [← range_jG_eq_rationalPoints] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  induction hF using Submodule.span_induction with
  | mem F h =>
    have := h.1 γ x
    rwa [l0_rho, Matrix.one_mulVec] at this
  | zero => rfl
  | add a b _ _ ha hb => simp only [_root_.Pi.add_apply, ha, hb]
  | smul c a _ ha => simp only [_root_.Pi.smul_apply, ha]

theorem act_apply' (g x : FiniteAdelicUnitaryGroup₄ X.B X.C) (F : FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ) :
    act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) g F x = F (x * g) := by
  simp [act]

theorem lift_act {f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ} (hk : ∀ x (k : X.Z.F.K), f (x * k) = X.D.th k * f x) (k : X.Z.F.K) :
    act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) k.1 (lift X f) = (X.D.th k : ℂ) • lift X f := by
  ext x a
  rw [act_apply']
  exact hk x k

theorem lift_mem {f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ} (hg : ∀ γ ∈ RationalPoints X.B X.C, ∀ x, f (γ * x) = f x)
    (hk : ∀ x (k : X.Z.F.K), f (x * k) = X.D.th k * f x) : lift X f ∈ UnitaryBaseChange.AlgebraicAutomorphicForms X.C (l0 X.A) := by
  have := X.Z.H.top
  refine Submodule.subset_span ⟨fun γ x => ?_, (X.D.th.ker.map X.Z.F.K.subtype), ?_, fun u hu => ?_⟩
  · rw [l0_rho, Matrix.one_mulVec]
    ext a
    exact hg _ (range_jG_eq_rationalPoints (B := X.B) (C := X.C) ▸ ⟨γ, rfl⟩) x
  · have h := X.Z.H.K_open.isOpenMap_subtype_val _ X.D.th_open
    have e : (X.D.th.ker : Set X.Z.F.K) = {k | X.D.th k = 1} := Set.ext fun k => MonoidHom.mem_ker
    rw [Subgroup.coe_map, e]
    exact h
  · obtain ⟨k, hk1, rfl⟩ := hu
    have e := lift_act hk k
    rw [MonoidHom.mem_ker.1 hk1] at e
    simpa using e

theorem span_aux (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (X : Ctx m K T t θ) (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ)
    (hg : ∀ γ ∈ RationalPoints X.B X.C, ∀ x, f (γ * x) = f x) (hk : ∀ x (k : X.Z.F.K), f (x * k) = X.D.th k * f x) :
    ∃ (s : Finset (Submodule ℂ (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ))) (g : Submodule ℂ (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ) →
      (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ)) (Pi : Submodule ℂ (FiniteAdelicUnitaryGroup₄ X.B X.C → (l0 X.A).κ → ℂ) → Cusp K (Fin m)),
      lift X f = ∑ π ∈ s, g π ∧ ∀ π ∈ s, g π ∈ UnitaryBaseChange.AlgebraicAutomorphicForms X.C (l0 X.A) ∧
        (∀ k : X.Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) k.1 (g π) = (X.D.th k : ℂ) • g π) ∧
        (g π ≠ 0 → PolarisedDeformation.IsWeightZeroTypedForm T t θ (Pi π)) ∧
        ∀ i, ∑ j ∈ X.Q.J i, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) j (g π) = X.lam (Pi π) i • g π := by
  obtain ⟨un, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K X.fd
  obtain ⟨s, g, e, hs⟩ := decomp TameTaylorWilesSystems.soft3' K X.B m X.C X.S X.A X.Z.F un X.odd X.mp.one_lt X.Z.D X.Z.H X.D.th
    X.D.th_open _ (lift_mem hg hk) (lift_act hk)
  have key : ∀ π, ∃ Pi, π ∈ s → (g π ≠ 0 → PolarisedDeformation.IsWeightZeroTypedForm T t θ Pi) ∧ ∀ i, ∑ j ∈ X.Q.J i,
      act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) j (g π) = X.lam Pi i • g π := fun π => by
    by_cases hπ : π ∈ s ∧ g π ≠ 0
    · obtain ⟨h1, h2, h3⟩ := hs π hπ.1
      obtain ⟨Pi, a, b⟩ := TypeVector.key (X := X) hup hB ⟨h1, h2, hπ.2, h3⟩
      exact ⟨Pi, fun _ => ⟨fun _ => a, b⟩⟩
    · refine ⟨X.π₀, fun h => ⟨fun h' => (hπ ⟨h, h'⟩).elim, fun i => ?_⟩⟩
      have : g π = 0 := by_contra fun h' => hπ ⟨h, h'⟩
      simp [this]
  choose Pi hPi using key
  exact ⟨s, g, Pi, e, fun π hπ => ⟨(hs π hπ).1.1 (hs π hπ).2.1, (hs π hπ).2.2, (hPi π hπ).1, (hPi π hπ).2⟩⟩

theorem spanCtx (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) : EigenformsSpan (m := m) (K := K) (T := T) (t := t) (θ := θ) := by
  intro X f hg hk
  obtain ⟨s, g, Pi, e, hs⟩ := span_aux hup hB X f hg hk
  have ev : ∀ x, f x = ∑ π ∈ s, g π x (pt0 X) := fun x => by
    have := congrFun (congrFun e x) (pt0 X)
    simpa [lift, Finset.sum_apply] using this
  let q := s.equivFin
  refine ⟨s.card, fun k x => g (q.symm k).1 x (pt0 X), fun k => X.lam (Pi (q.symm k).1), ?_, fun k => ?_⟩
  · funext x
    rw [ev, Finset.sum_apply, Fintype.sum_equiv q.symm (fun k => g (q.symm k).1 x (pt0 X))
      (fun π : s => g π.1 x (pt0 X)) (fun _ => rfl), Finset.sum_coe_sort s fun π => g π x (pt0 X)]
  · obtain ⟨h1, h2, -, h4⟩ := hs _ (q.symm k).2
    refine ⟨fun γ hγ x => congrFun (algebraicForm_rational_mul_left h1 hγ x) _, fun x k' => ?_, fun i x => ?_⟩
    · have := congrFun (congrFun (h2 k') x) (pt0 X)
      rwa [act_apply'] at this
    · have := congrFun (congrFun (h4 i) x) (pt0 X)
      simpa only [Finset.sum_apply, act_apply', _root_.Pi.smul_apply, smul_eq_mul] using this

theorem upCtx (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hB : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) : EigensystemToCuspForm (m := m) (K := K) (T := T) (t := t) (θ := θ) := by
  rintro X f c ⟨f0, hg, hk, hc⟩
  obtain ⟨s, g, Pj, e, hs⟩ := span_aux hup hB X f hg hk
  obtain ⟨π, hπ, h0, h⟩ := sep (fun i => ∑ j ∈ X.Q.J i, act (1 : FiniteAdelicUnitaryGroup₄ X.B X.C →* Matrix (l0 X.A).κ (l0 X.A).κ ℂ) j) c
    (fun π => X.lam (Pj π)) s g (lift X f) e (fun e0 => f0 (funext fun x => congrFun (congrFun e0 x) (pt0 X)))
    (fun i => by
      ext x a
      simp only [LinearMap.sum_apply, Finset.sum_apply, act_apply', _root_.Pi.smul_apply, smul_eq_mul]
      exact hc i x)
    (fun π hπ i => by rw [LinearMap.sum_apply]; exact (hs π hπ).2.2.2 i)
  exact ⟨Pj π, (hs π hπ).2.2.1 h0, h⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation Polynomial
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems.SupercuspidalCongruence

lemma charpoly_closed {L : Fld} [FiniteDimensional ℚ L] {a l : ℕ} [Fact l.Prime] {r r' : Rep a (Ol l)}
    (hr : IsRep (Gal L) r) (hr' : IsRep (Gal L) r') :
    IsClosed {g : G | g ∈ Gal L → (gen r g).val.charpoly = (gen r' g).val.charpoly} := by
  let d : Ql l → G → Ql l := fun x g =>
    (Matrix.scalar (Fin a) x - (gen r g).val).det - (Matrix.scalar (Fin a) x - (gen r' g).val).det
  have hZ : {g : G | g ∈ Gal L → (gen r g).val.charpoly = (gen r' g).val.charpoly} =
      ⋂ x, (↑(Gal L) ∩ d x ⁻¹' {0}ᶜ)ᶜ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff, not_and, not_not, SetLike.mem_coe, d]
    constructor
    · intro h x hg
      rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly, h hg, sub_self]
    · intro h hg
      refine Polynomial.funext fun x => ?_
      have := h x hg
      rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly] at this
      exact sub_eq_zero.1 this
  rw [hZ]
  refine isClosed_iInter fun x => ?_
  rw [isClosed_compl_iff]
  have hd : ContinuousOn (d x) (Gal L) := by
    have hc : Continuous fun M : Matrix (Fin a) (Fin a) (Ql l) => (Matrix.scalar (Fin a) x - M).det :=
      (continuous_const.sub continuous_id).matrix_det
    exact (hc.comp_continuousOn hr.2).sub (hc.comp_continuousOn hr'.2)
  exact hd.isOpen_inter_preimage (isOpen_Gal L) isClosed_singleton.isOpen_compl

lemma inUnitaryRange_of_mem_family (hL : K.Lo) {m : ℕ} {F : Fld} [NumberField F] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
    {θ : Ideal Zb → G → ℂˣ} {x : Cusp F (Fin m)} (hm : m.Prime) (hm2 : m ≠ 2) (hFd : Fd F)
    (hTs : ∀ P ∈ T, Spl F P) (hx : IsWeightZeroTypedForm T t θ x) : Rg x := by
  have hU : x.Unitary := hx.1.1.1
  have hodd : Odd m := hm.odd_of_ne_two hm2
  have lo := fun P => hL m F x P hm.pos hFd hU
  obtain ⟨P₀⟩ : Nonempty (Ideal Zb) := ⟨⊥⟩
  refine ⟨hodd, hm.one_lt, hFd, hx.1.1, (lo P₀).2.1 1 one_pos hodd ((lo P₀).1.1 hx.1).2, fun P hP => ?_⟩
  by_cases hO : GreenbergWilesCohomology.Out (kp F) T P
  · exact Or.inr (hx.2.1 P hP hO)
  · simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at hO
    obtain ⟨P', hP', g, hg, rfl⟩ := hO
    exact Or.inl (((lo P').2.2.2.2.2.2.2.2.2.2 g hg hx.1.1).1 (hTs P' hP'))

theorem actSplit (hG : GaloisRepresentationAtSplitPlace) (hC : ClozelAlgebraicConjugates) (hA : K.At) (hL : K.Lo) : ActSplit := by
  intro m F _ T t θ π y σ hm hm2 hFd hR hT hTs hπ hy hh
  obtain ⟨P₁, hP₁⟩ := hT
  have hS : ∀ P ∈ T, Spl F P := fun P h => (hTs P h).1
  have rπ := inUnitaryRange_of_mem_family hL hm hm2 hFd hS hπ
  have ry := inUnitaryRange_of_mem_family hL hm hm2 hFd hS hy
  have hsc : ∀ x : Cusp F (Fin m), IsWeightZeroTypedForm T t θ x → IsSupercuspidalAt₂ x P₁ := fun x hx =>
    (hL m F x P₁ hm.pos hFd hx.1.1.1).2.2.2.2.2.2.2.2.1 _ _ (hx.2.2 P₁ hP₁)
  have hmax : P₁.IsMaximal := hR.1 P₁ hP₁
  obtain ⟨l, hl, hlP⟩ : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P₁ := by
    by_contra hc
    push Not at hc
    have h2 := hc 2 Nat.prime_two
    have h3 := hc 3 Nat.prime_three
    have h1 : (1 : Zb) ∈ P₁ := by
      have := P₁.sub_mem h3 h2
      norm_num at this
      exact this
    exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  let ι' : Ql l ≃+* ℂ := ι.trans σ.symm
  have hι : σ.toRingHom.comp ι'.toRingHom = ι.toRingHom := by
    ext x
    simp [ι']
  obtain ⟨Q, conjSelfDual₂, act, -⟩ := (hC m F π P₁ rπ (hS _ hP₁) (hsc π hπ)).1 σ
  obtain ⟨R₁, a₁, -, -⟩ := hG l m F ι' π P₁ rπ (Or.inl hπ.1.2) (hS _ hP₁) (hsc π hπ) hlP
  obtain ⟨R₂, a₂, -, -⟩ := hG l m F ι y P₁ ry (Or.inl hy.1.2) (hS _ hP₁) (hsc y hy) hlP
  have a₁' := a₁
  have a₂' := a₂
  obtain ⟨i₁, B₁, f₁⟩ := a₁'
  obtain ⟨i₂, B₂, f₂⟩ := a₂'
  have aQ : IsAttachedIntegerExponent Q ι (hf m) R₁ := by
    refine ⟨i₁, B₁, fun P hP hO => ?_⟩
    obtain ⟨s, u, c⟩ := f₁ P hP hO
    refine ⟨(act P hP).1.1 s, u, fun φ hφ => ?_⟩
    rw [(act P hP).2 s, ← c φ hφ, Polynomial.map_map, hι]
  have hfd : FiniteDimensional ℚ F := hFd.1.fd
  have hZ := charpoly_closed (L := F) i₁ i₂
  have hall := TaylorWilesLevels.splitDense (kp F) F T (B₁ ∪ B₂) _ hFd.1 hZ (fun w P φ hw hP hO hφ _ => by
    obtain ⟨hout, hspl⟩ := hw P hP
    have o₁ : Off B₁ P := fun p hp => hO p (Finset.mem_union_left _ hp)
    have o₂ : Off B₂ P := fun p hp => hO p (Finset.mem_union_right _ hp)
    have c₁ := (f₁ P hP.1 o₁).2.2 φ hφ
    have c₂ := (f₂ P hP.1 o₂).2.2 φ hφ
    refine Polynomial.map_injective ι.toRingHom ι.injective ?_
    rw [c₂, hh P hP.1 hspl hout, ← c₁, Polynomial.map_map, hι])
  have aY : IsAttachedIntegerExponent y ι (hf m) R₁ := (hA l m F ι y (hf m) R₂ hm.pos hy.1.1.1 a₂).2.2.2.2.1 R₁ i₁
    (fun g hg => (hall hg hg).symm) ⟨B₁, fun P hP hO => (f₁ P hP hO).2.1⟩
  have e : y = Q := (hA l m F ι Q (hf m) R₁ hm.pos conjSelfDual₂.1 aQ).2.2.2.2.2.1 y hy.1.1.1 aY
  rw [e]
  exact act

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems
namespace SupercuspidalCongruence

theorem cheb : ClassCheb :=
  have h := WeilDeligneTheory.localFacts_localShape_weilDeligne ClassFieldsTheory.reciprocity_main_statements
  WeilDeligneTheory.classCheb h.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.1 WeilDeligneTheory.monodromy_and_kummer_and_steinberg.1

theorem h63 (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hdn : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJL : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hab : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (hc : BaseChangeAndInduction.B3c)
    (hG : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (hC : PolarisedDeformation.ClozelAlgebraicConjugates) (hA : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) : IrreducibilityHypothesis := by
  intro m K _ hm h2 hK
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := hm.pos; omega⟩
  obtain ⟨cm⟩ := UnitaryDatumConstruction₂.placesAndPrimesCM_holds K hK
  obtain ⟨C⟩ := adConjExists K
  obtain ⟨V, hV0, hV, hg⟩ := lemma61 cheb K C ∅
  let b : ℕ := (V ∪ V.image (conjPlace K)).sup fun w => Ideal.absNorm w.asIdeal ^ (n + 1)
  have hb : ∀ w ∈ V ∪ V.image (conjPlace K), Ideal.absNorm w.asIdeal ^ (n + 1) ≤ b := fun w hw =>
    Finset.le_sup (f := fun w : AutomorphyLiftingStatement.Pl K => Ideal.absNorm w.asIdeal ^ (n + 1)) hw
  refine ⟨n + 2 + (discr K).natAbs + b, fun T t θ M hR hT0 hM hP π₀ h₀ => ?_⟩
  obtain ⟨X, eC, eS, -⟩ := exists_unitaryContext hab hc hJL hm h2 hK hR hT0 (fun P h =>
    ⟨(hP P h).1, (hP P h).2.1, (hP P h).2.2.1, by have := (hP P h).2.2.2.1; omega,
      by have := (hP P h).2.2.2.2; omega⟩) π₀ h₀ C
  have off : ∀ w ∈ V ∪ V.image (conjPlace K), w ∉ twOf hR := fun w hw h => by
    obtain ⟨P, hPT, hPm, e⟩ := (mem_twOf hR).1 h
    have h1 := (hP P hPT).2.2.2.2
    rw [qq_eq_absNorm hPm e] at h1
    have h3 := (Nat.le_self_pow (Nat.succ_ne_zero n) _).trans (hb w hw)
    omega
  refine X.heckeAlgebraConnected_of_eigensystems (downCtx hdn hab hLo) (upCtx hup hab) (spanCtx hup hab) (actSplit hG hC hA hLo) hLo hR.1 hR hT0
    (fun P h => ⟨(hP P h).1, (hP P h).2.1, (hP P h).2.2.1⟩) M V (fun w hw => ⟨fun h => ?_, (hV w hw).1⟩) hV0
    (eC ▸ hg) fun p hp => ?_
  · rw [eS] at h
    rcases (mem_sOf hR w).1 h with h | h
    · exact off w (Finset.mem_union_left _ hw) h
    · exact off _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw)) h
  · obtain ⟨P, hPT, rfl⟩ := Finset.mem_image.1 hp
    have h1 := (hP P hPT).2.2.2.1
    refine ⟨by omega, fun h => ?_, fun w hw => ?_⟩
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 h)
      omega
    · have h3 := (Nat.div_le_self _ (Ideal.absNorm w.asIdeal - 1)).trans
        ((Nat.sub_le _ 1).trans (hb w (Finset.mem_union_left _ hw)))
      omega
end SupercuspidalCongruence

theorem primeRankTameTypeExistence₂ (hup : UnitaryBaseChange.UnitaryBaseChangeAscent) (hdn : UnitaryBaseChange.UnitaryBaseChangeDescent) (hJL : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hab : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (hc : BaseChangeAndInduction.B3c)
    (hG : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (hC : PolarisedDeformation.ClozelAlgebraicConjugates) (hA : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) : PolarisedDeformation.PrimeRankTameTypeExistence :=
  SupercuspidalCongruence.primeRankTameTypeExistence_of_irreducibility (SupercuspidalCongruence.h63 hup hdn hJL hab hc hG hC hA hLo)

end TameTaylorWilesSystems
end
