import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.CentralElements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.UnitAction
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.PELDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Existence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Form
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.Uniformisation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticeBasis
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.UniformizationSurjectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.Surjectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura hiding ForallShimuraModels AtW ConstU Del Ext UnitarySimilitudeGroupType GUs GoodAt Hyp ActsTriviallyOnIgusa InP IsOppositeCentral IsInc IsUOperatorElement IsUni LineStabiliser MM Model ShVar Sim Slope FixedPointsReduceToOrdinary Tower Tri ct cw cwG upW
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}

def LocalDataAdelicLattice (b : Br (B := B) D C E₀ φ₀) : AddSubgroup (Ad k ⊗[k] B) where
  carrier := {x | b.eV.symm x ∈ D.Λ}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact add_mem hx hy
  neg_mem' {x} hx := by
    simp only [Set.mem_setOf_eq, map_neg] at *
    exact neg_mem hx

variable (b : Br (B := B) D C E₀ φ₀)

theorem mem_localDataAdelicLattice {x} : x ∈ LocalDataAdelicLattice b ↔ b.eV.symm x ∈ D.Λ := Iff.rfl
theorem eV_mem {y : D.V} : b.eV y ∈ LocalDataAdelicLattice b ↔ y ∈ D.Λ := by simp [mem_localDataAdelicLattice]

theorem coe_localDataAdelicLattice : (LocalDataAdelicLattice b : Set (Ad k ⊗[k] B)) = b.eV '' D.Λ := by
  ext x
  constructor
  · intro h; exact ⟨_, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact (eV_mem b).2 hy

theorem isOpen_localDataAdelicLattice : IsOpen (LocalDataAdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_localDataAdelicLattice]; exact b.Λ_open
theorem isCompact_localDataAdelicLattice : IsCompact (LocalDataAdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_localDataAdelicLattice]; exact b.Λ_cpt

theorem torsion_exists_nsmul_mem_localDataAdelicLattice (x : Ad k ⊗[k] B) : ∃ M : ℕ, 0 < M ∧ M • x ∈ LocalDataAdelicLattice b := by
  obtain ⟨M, h0, h⟩ := D.tors (b.eV.symm x)
  exact ⟨M, h0, by rw [mem_localDataAdelicLattice, map_nsmul]; exact h⟩

theorem mul_order_mem_localDataAdelicLattice (o : D.O) {x} (hx : x ∈ LocalDataAdelicLattice b) : x * (1 ⊗ₜ[k] (b.eO o).unop) ∈ LocalDataAdelicLattice b := by
  have := b.eV_lin o (b.eV.symm x)
  rw [AddEquiv.apply_symm_apply] at this
  rw [← this]
  exact (eV_mem b).2 (D.Λ.smul_mem o hx)

theorem mem_order_of_stabilizes_localDataAdelicLattice (hS : Sat b) (β : B) (h : ∀ x ∈ LocalDataAdelicLattice b, x * (1 ⊗ₜ[k] β) ∈ LocalDataAdelicLattice b) :
    ∃ o, (b.eO o).unop = β :=
  hS β fun y hy => h _ ((eV_mem b).2 hy)

def AdelicStabilizerSubring : Subring (Ad k) where
  carrier := {z | ∀ x ∈ LocalDataAdelicLattice b, z • x ∈ LocalDataAdelicLattice b}
  one_mem' x hx := by simpa using hx
  mul_mem' {a c} ha hc x hx := by rw [mul_smul]; exact ha _ (hc _ hx)
  zero_mem' x _ := by simp
  add_mem' {a c} ha hc x hx := by rw [add_smul]; exact add_mem (ha _ hx) (hc _ hx)
  neg_mem' {a} ha x hx := by rw [neg_smul]; exact neg_mem (ha _ hx)


theorem R_open : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ finiteIntegralAdeles k, M • z ∈ AdelicStabilizerSubring b := by
  let e := Module.finBasis k B
  obtain ⟨M₁, h1, h1'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (isCompact_localDataAdelicLattice b)
  obtain ⟨M₂, h2, h2'⟩ := den_cpt (LocalDataAdelicLattice b) (isOpen_localDataAdelicLattice b) (torsion_exists_nsmul_mem_localDataAdelicLattice b) (isCompact_adelicBasisLattice e)
  refine ⟨M₂ * M₁, by positivity, fun z hz x hx => ?_⟩
  have := h2' _ (smul_mem_adelicBasisLattice e hz (h1' x hx))
  convert this using 1
  rw [smul_comm z, smul_smul, smul_assoc]

theorem stab_R {u : Pl k} (h : Stab b u) {z : Ew k u} (hz : Valued.v z ≤ 1) : singleTerm₂ u z ∈ AdelicStabilizerSubring b := fun x hx => by
  have := h z hz _ hx
  simpa [mem_localDataAdelicLattice] using this

end TwistedShimuraGeometry.AdelicLocalData

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (prime_idempotent_sum intM_mul mul_singleAdelicAlgebra nat_ne singleAdelicAlgebra_eq)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}

variable (b : Br (B := B) D C E₀ φ₀)

theorem datumMap_of_mem_integralAdeles {p : ℕ} (hp : p.Prime) (hs : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumTransport.Stab b u) {z : Ad k}
    (hz : z ∈ finiteIntegralAdeles k) : eP (k := k) p * z ∈ AdelicStabilizerSubring b := by
  rw [prime_idempotent_sum p hp]
  exact sum_mem fun u hu => stab_R b (hs u (by simpa using hu)) (hz u)


theorem R_coprime {p : ℕ} (hp : p.Prime) (hs : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumTransport.Stab b u) :
    ∃ M : ℕ, 0 < M ∧ ¬ p ∣ M ∧ ∀ z ∈ finiteIntegralAdeles k, M • z ∈ AdelicStabilizerSubring b := by
  obtain ⟨M₀, h0, hM₀⟩ := R_open b
  obtain ⟨a, M, hM, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0.ne' p hp.ne_one
  have hMp : 0 < M := Nat.pos_of_ne_zero fun e' => hM (by simp [e'])
  refine ⟨M, hMp, hM, fun z hz => ?_⟩
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  set q : Ad k := algebraMap k (Ad k) ((p ^ a : ℕ) : k)⁻¹
  have hq : ((p ^ a : ℕ) : Ad k) * q = 1 := N_mul_inv hpa
  have h1 : (1 - eP (k := k) p) * q * z ∈ finiteIntegralAdeles k := fun u => by
    change Valued.v ((1 - (if (p : 𝓞 k) ∈ u.asIdeal then (1 : Ew k u) else 0)) * q u * z u) ≤ 1
    by_cases h : (p : 𝓞 k) ∈ u.asIdeal
    · rw [if_pos h]; simp
    · rw [if_neg h, sub_zero, one_mul, map_mul]
      have h2 : Valued.v (q u) = 1 := by
        have : ((p ^ a : ℕ) : Ew k u) * q u = 1 := by
          have := congrArg (ev u) hq
          rwa [map_mul, map_natCast, map_one, ev_apply] at this
        have h3 : Valued.v ((p ^ a : ℕ) : Ew k u) = 1 := by
          rw [Nat.cast_pow, map_pow, nat_ne h, one_pow]
        have := congrArg Valued.v this
        rwa [map_mul, h3, one_mul, map_one] at this
      rw [h2, one_mul]; exact hz u
  have h2 := hM₀ _ h1
  have h3 := datumMap_of_mem_integralAdeles b hp hs (nsmul_mem hz M)
  have : M • z = eP (k := k) p * (M • z) + M₀ • ((1 - eP (k := k) p) * q * z) := by
    rw [e]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    have : ((p ^ a : ℕ) : Ad k) * (M : Ad k) * ((1 - eP (k := k) p) * q * z) =
        (((p ^ a : ℕ) : Ad k) * q) * ((M : Ad k) * (1 - eP (k := k) p) * z) := by ring
    rw [this, hq]; ring
  rw [this]
  exact add_mem h3 h2
section loc
variable {w : Pl k} {ψ : Spl B D.N w} {A : GL (Fin D.N) (Ew k w)}
variable (hst : PELDatumTransport.Stab b w) (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (A.val * ψ y))
include hst hl

theorem loc_int {x} (hx : x ∈ LocalDataAdelicLattice b) : IsIntegralMatrix₅ (A.val * ψ (pr B w x)) := by
  rw [← hl, ← mem_localDataAdelicLattice, singleAdelicAlgebra_eq]
  exact stab_R b hst (by simp) _ hx

theorem right_loc {y : LocalAlgebraAt B w} (hy : IsIntegralMatrix₅ (ψ y)) {x} (hx : x ∈ LocalDataAdelicLattice b) : x * singleAdelicAlgebra w y ∈ LocalDataAdelicLattice b := by
  rw [mul_singleAdelicAlgebra, mem_localDataAdelicLattice, hl, map_mul, ← mul_assoc]
  exact intM_mul (loc_int b hst hl hx) hy
end loc
end TwistedShimuraGeometry.AdelicLocalData

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (bez mul_alg singleAdelicAlgebra_mul)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}



variable (b : Br (B := B) D C E₀ φ₀)

theorem cen_ex (hS : Sat b) (a : k) (ha : algebraMap k (Ad k) a ∈ AdelicStabilizerSubring b) : ∃ z : D.Z, ((D.τ z : 𝓞 k) : k) = a := by
  obtain ⟨o, ho⟩ := mem_order_of_stabilizes_localDataAdelicLattice b hS (algebraMap k B a) fun x hx => by
    rw [mul_alg]; exact ha x hx
  have hc : o ∈ Subring.center D.O := Subring.mem_center_iff.2 fun g => by
    apply b.twistedIntegersEquivInjective
    apply MulOpposite.unop_injective
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, ho, Algebra.commutes]
  refine ⟨⟨o, hc⟩, ?_⟩
  have := b.orderEmbedding_center ⟨o, hc⟩
  rw [show (b.eO ((⟨o, hc⟩ : D.Z) : D.O)).unop = algebraMap k B a from ho] at this
  exact ((algebraMap k B).injective this).symm

theorem eV_cen (z : D.Z) (y : D.V) : b.eV ((z : D.O) • y) = algebraMap k (Ad k) ((D.τ z : 𝓞 k) : k) • b.eV y := by
  rw [b.eV_lin, b.orderEmbedding_center, mul_alg]

section
variable {M : ℕ} (hM : ∀ z ∈ finiteIntegralAdeles k, M • z ∈ AdelicStabilizerSubring b) (hS : Sat b)
include hM hS

theorem exists_center_eq_mul (x : 𝓞 k) : ∃ z : D.Z, D.τ z = M * x := by
  have hx : algebraMap k (Ad k) (x : k) ∈ finiteIntegralAdeles k := (algebraMap_mem_finiteIntegralAdeles_iff _).2 (RingOfIntegers.isIntegral_coe x)
  obtain ⟨z, hz⟩ := cen_ex b hS ((M * x : 𝓞 k) : k) (by
    have := hM _ hx
    convert this using 1
    have e : ((M * x : 𝓞 k) : k) = (M : k) * (x : k) := by push_cast; rfl
    rw [nsmul_eq_mul, e, map_mul, map_natCast])
  exact ⟨z, RingOfIntegers.ext hz⟩

variable {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
include hp hpM

variable {w : Pl k} (hpw : (p : 𝓞 k) ∈ w.asIdeal)
include hpw

theorem tau_surj (n : ℕ) (x : 𝓞 k) : ∃ z : D.Z, D.τ z - x ∈ w.asIdeal ^ n := by
  obtain ⟨s, t, e⟩ := bez hp hpM n
  have e' : (s : 𝓞 k) * M + t * (p : 𝓞 k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
  obtain ⟨z, hz⟩ := exists_center_eq_mul b hM hS (s * x)
  refine ⟨z, ?_⟩
  have : D.τ z - x = (p : 𝓞 k) ^ n * (-t * x) := by rw [hz]; linear_combination x * e'
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpw n)

theorem tau_pow {b₀ : D.Z} (hb : D.τ b₀ ∈ w.asIdeal)
    (H : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) (n : ℕ) (z : D.Z) :
    D.τ z ∈ w.asIdeal ^ n ↔ ∃ z₁ z₂ : D.Z, z = b₀ ^ n * z₁ + (p : D.Z) ^ n * z₂ := by
  constructor
  · intro hz
    obtain ⟨h, y, x, e1, e2, e3⟩ := H n
    obtain ⟨g, hg⟩ := e3 _ hz
    obtain ⟨s, t, e⟩ := bez hp hpM n
    have e' : (s : 𝓞 k) * M + t * (p : 𝓞 k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
    obtain ⟨z₁, h₁⟩ := exists_center_eq_mul b hM hS (s * g)
    obtain ⟨z₂, h₂⟩ := exists_center_eq_mul b hM hS (s * (y * D.τ z))
    refine ⟨z₁, z₂ + t * z, D.τ_inj ?_⟩
    have hk : (D.τ b₀) ^ n * g = h * D.τ z := by
      apply RingOfIntegers.ext
      have : ((D.τ b₀ : 𝓞 k) : k) ^ n * (g : k) = (h : k) * ((D.τ z : 𝓞 k) : k) := by
        rw [← hg, ← e2]; ring
      exact_mod_cast this
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_pow, map_pow, h₁, h₂, map_natCast, map_intCast]
    linear_combination (-(D.τ z)) * e' + (-(M : 𝓞 k) * s) * hk + (-(M : 𝓞 k) * s * D.τ z) * e1
  · rintro ⟨z₁, z₂, rfl⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hb n))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpw n))
end

def rho {w : Pl k} (ψ : Spl B D.N w) : D.O →+* (Matrix (Fin D.N) (Fin D.N) (Ew k w))ᵐᵒᵖ :=
  ((ψ.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := Ew k w) (B := B)).toRingHom).op).comp b.eO

theorem rho_apply {w : Pl k} (ψ : Spl B D.N w) (o : D.O) :
    (rho b ψ o).unop = ψ (1 ⊗ₜ[k] (b.eO o).unop) := rfl

section loc
variable {w : Pl k} {ψ : Spl B D.N w} {A : GL (Fin D.N) (Ew k w)}

theorem rho_cen (z : D.Z) : (rho b ψ (z : D.O)).unop = Matrix.scalar _ (integersToCompletion w (D.τ z)) := by
  rw [rho_apply, b.orderEmbedding_center]
  have : (1 : Ew k w) ⊗ₜ[k] algebraMap k B ((D.τ z : 𝓞 k) : k) = algebraMap (Ew k w) (LocalAlgebraAt B w) (integersToCompletion w (D.τ z)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, integersToCompletion]
    simp [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  rw [this, AlgEquiv.commutes]
  rfl

theorem rho_int (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (A.val * ψ y)) (o : D.O) :
    IsIntegralMatrix₅ (rho b ψ o).unop := by
  have h0 : singleAdelicAlgebra w (ψ.symm (A⁻¹).val) ∈ LocalDataAdelicLattice b := by
    rw [mem_localDataAdelicLattice, hl]
    rw [AlgEquiv.apply_symm_apply, Units.mul_inv]
    intro i j
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h1 := mul_order_mem_localDataAdelicLattice b o h0
  rw [singleAdelicAlgebra_mul, mem_localDataAdelicLattice, hl, map_mul, AlgEquiv.apply_symm_apply, Units.mul_inv_cancel_left, localComponent_tmul] at h1
  exact h1
end loc
end TwistedShimuraGeometry.AdelicLocalData

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (E_fin alg_apply bez exp_pow le_of_mul single_adele_mul_eq valuation_intCast_le_one₂ v_le v_pow x_val)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}






variable (b : Br (B := B) D C E₀ φ₀)

section loc
variable {w : Pl k} {ψ : Spl B D.N w} {A : GL (Fin D.N) (Ew k w)}
variable (hS : Sat b) (hst : PELDatumTransport.Stab b w) (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (A.val * ψ y))
include hS hst hl

theorem rho_surj (n : ℕ) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hY : IsIntegralMatrix₅ Y) :
    ∃ o, ∀ i j, Valued.v (((rho b ψ o).unop - Y) i j) ≤ WithZero.exp (-n : ℤ) := by
  have hopen : IsOpen ((fun q : (Ad k ⊗[k] B) × (Ad k ⊗[k] B) => q.1 * q.2) ⁻¹' (LocalDataAdelicLattice b : Set (Ad k ⊗[k] B))) :=
    (isOpen_localDataAdelicLattice b).preimage continuous_mul
  obtain ⟨U, V, -, hV, hLU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_localDataAdelicLattice b)
    (isCompact_singleton (x := (0 : Ad k ⊗[k] B))) hopen (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have : y = 0 := hy
      subst this
      simp)
  obtain ⟨t, ht⟩ : ∃ t : Ew k w, Valued.v t = WithZero.exp (n : ℤ) :=
    HeightOneSpectrum.valuedAdicCompletion_surjective k w _
  have ht0 : t ≠ 0 := fun e => by rw [e, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  set W : Set (Ad k ⊗[k] B) := (fun x => algebraMap (Ew k w) (LocalAlgebraAt B w) t * pr B w x) ⁻¹' ordOf B ψ with hW
  have hWo : IsOpen W := (ord_top ψ).1.preimage (continuous_const.mul (continuous_auxiliary w))
  have h0W : (0 : Ad k ⊗[k] B) ∈ W := by
    intro i j
    simp
  set x₀ : Ad k ⊗[k] B := singleAdelicAlgebra w (ψ.symm Y)
  have hO : IsOpen ((fun x => x - x₀) ⁻¹' (V ∩ W)) := (hV.inter hWo).preimage (continuous_id.sub continuous_const)
  obtain ⟨β, hβ⟩ := (dense_B (E := k) (B := B)).exists_mem_open hO ⟨x₀, by
    simpa using ⟨h0V rfl, h0W⟩⟩
  obtain ⟨o, ho⟩ := mem_order_of_stabilizes_localDataAdelicLattice b hS β fun x hx => by
    have e : x * (1 ⊗ₜ[k] β) = x * ((1 ⊗ₜ[k] β) - x₀) + x * x₀ := by rw [← mul_add]; simp
    rw [e]
    refine add_mem (hUV (Set.mk_mem_prod (hLU hx) hβ.1)) (right_loc b hst hl ?_ hx)
    simpa using hY
  refine ⟨o, fun i j => ?_⟩
  have h1 := hβ.2 i j
  have e2 : (rho b ψ o).unop - Y = ψ (pr B w ((1 ⊗ₜ[k] β) - x₀)) := by
    rw [rho_apply, ho, map_sub, map_sub, localComponent_tmul, pr_singleAdelicAlgebra, AlgEquiv.apply_symm_apply]
    rfl
  rw [e2]
  rw [map_mul, AlgEquiv.commutes, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, map_mul] at h1
  exact le_of_mul ht h1
end loc

theorem orderEmbedding_center_mul (z : D.Z) (o : D.O) :
    (b.eO ((z : D.O) * o)).unop = ((D.τ z : 𝓞 k) : k) • (b.eO o).unop := by
  rw [map_mul, MulOpposite.unop_mul, b.orderEmbedding_center, Algebra.smul_def, Algebra.commutes]

theorem rho_center_mul {w : Pl k} (ψ : Spl B D.N w) (z : D.Z) (o : D.O) (i j) :
    (rho b ψ ((z : D.O) * o)).unop i j = (rho b ψ o).unop i j * integersToCompletion w (D.τ z) := by
  rw [map_mul, MulOpposite.unop_mul, rho_cen]
  simp [Matrix.scalar_apply, Matrix.mul_diagonal]

section ker
variable {w : Pl k} {ψ : Spl B D.N w} {A : GL (Fin D.N) (Ew k w)}
variable (hS : Sat b) (hst : PELDatumTransport.Stab b w)
  (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (A.val * ψ y))
include hl

theorem rho_small {n : ℕ} {z : D.Z} (hz : D.τ z ∈ w.asIdeal ^ n) (o : D.O) (i j) :
    Valued.v ((rho b ψ ((z : D.O) * o)).unop i j) ≤ WithZero.exp (-n : ℤ) := by
  rw [rho_center_mul, map_mul]
  exact mul_le_of_le_one_of_le (rho_int b hl o i j) (v_pow hz)

include hS hst
theorem rho_ker {M p : ℕ} (hM : ∀ z ∈ finiteIntegralAdeles k, M • z ∈ AdelicStabilizerSubring b) (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) {b₀ : D.Z} (hbv : Valued.v (integersToCompletion w (D.τ b₀)) = WithZero.exp (-1 : ℤ))
    (hb : D.τ b₀ ∈ w.asIdeal)
    (H : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) (n : ℕ) (o : D.O) :
    (∀ i j, Valued.v ((rho b ψ o).unop i j) ≤ WithZero.exp (-n : ℤ)) ↔
      ∃ o₁ o₂ : D.O, o = (b₀ : D.O) ^ n * o₁ + (p : D.O) ^ n * o₂ := by
  have c1 : (b₀ : D.O) ^ n = ((b₀ ^ n : D.Z) : D.O) := by simp
  have c2 : (p : D.O) ^ n = (((p : D.Z) ^ n : D.Z) : D.O) := by simp
  constructor
  · intro hz
    obtain ⟨h, y, x, e1, e2, e3⟩ := H n
    obtain ⟨s, t, e⟩ := bez hp hpM n
    have e' : (s : k) * M + t * (p : k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → k) e
    have e1k : (h : k) + (p : k) ^ n * (y : k) = 1 := by exact_mod_cast congrArg (fun q : 𝓞 k => (q : k)) e1
    have hxu : ∀ u, u ≠ w → Valued.v (algebraMap k (Ew k u) x) ≤ 1 := fun u hu => x_val hu e3
    have hxw : Valued.v (algebraMap k (Ew k w) x) ≤ WithZero.exp (n : ℤ) := by
      have h1 := v_le w h
      rw [← e2, map_mul, map_mul, map_pow, map_pow] at h1
      have h2 : Valued.v (algebraMap k (Ew k w) ((D.τ b₀ : 𝓞 k) : k)) = WithZero.exp (-1 : ℤ) := hbv
      rw [h2, exp_pow] at h1
      simpa using le_of_mul rfl h1
    set a₁ : k := s * M * x with ha₁
    set zh : Ad k := (s : Ad k) * (1 - singleTerm₂ w 1) * algebraMap k (Ad k) x with hzh
    set aw : Ew k w := algebraMap k (Ew k w) a₁ with haw
    have hsplit : algebraMap k (Ad k) a₁ = M • zh + singleTerm₂ w aw := by
      have : singleTerm₂ w aw = singleTerm₂ w 1 * algebraMap k (Ad k) a₁ := by rw [single_adele_mul_eq, alg_apply, one_mul]
      rw [this, nsmul_eq_mul, hzh, ha₁, map_mul, map_mul, map_natCast, map_intCast]
      ring
    have hawv : Valued.v aw ≤ WithZero.exp (n : ℤ) := by
      rw [haw, ha₁, map_mul, map_mul, map_mul, map_mul, map_natCast, map_intCast]
      exact mul_le_of_le_one_of_le (mul_le_one' (valuation_intCast_le_one₂ w s) (v_nat w M)) hxw
    obtain ⟨o₁, ho₁⟩ := mem_order_of_stabilizes_localDataAdelicLattice b hS (a₁ • (b.eO o).unop) fun X hX => by
      have e3 : (1 : Ad k) ⊗ₜ[k] (a₁ • (b.eO o).unop) = algebraMap k (Ad k) a₁ • ((1 : Ad k) ⊗ₜ[k] (b.eO o).unop) := by
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      have e4 : singleAdelicAlgebra w (aw • ((1 : Ew k w) ⊗ₜ[k] (b.eO o).unop)) = singleTerm₂ w aw • ((1 : Ad k) ⊗ₜ[k] (b.eO o).unop) := by
        simp [singleAdelicAlgebra, TensorProduct.smul_tmul', TensorProduct.map_tmul]
      have e5 : X * ((1 : Ad k) ⊗ₜ[k] (a₁ • (b.eO o).unop)) = ((M • zh) • X) * ((1 : Ad k) ⊗ₜ[k] (b.eO o).unop) +
          X * singleAdelicAlgebra w (aw • ((1 : Ew k w) ⊗ₜ[k] (b.eO o).unop)) := by
        rw [e3, e4, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← add_smul, hsplit]
      rw [e5]
      refine add_mem (mul_order_mem_localDataAdelicLattice b o (hM zh (E_fin s hxu) X hX)) (right_loc b hst hl (fun i j => ?_) hX)
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
      have := hz i j
      rw [rho_apply] at this
      calc _ ≤ WithZero.exp (n : ℤ) * WithZero.exp (-n : ℤ) := mul_le_mul' hawv this
        _ = 1 := by rw [← WithZero.exp_add]; simp
    obtain ⟨z₂, hz₂⟩ := exists_center_eq_mul b hM hS (s * y)
    refine ⟨o₁, ((z₂ + (t : D.Z) : D.Z) : D.O) * o, ?_⟩
    apply b.twistedIntegersEquivInjective
    apply MulOpposite.unop_injective
    rw [c1, c2, map_add, MulOpposite.unop_add, orderEmbedding_center_mul, orderEmbedding_center_mul, orderEmbedding_center_mul, ho₁, smul_smul, smul_smul, ← add_smul]
    have : (((D.τ (b₀ ^ n) : 𝓞 k) : k) * a₁ + ((D.τ ((p : D.Z) ^ n) : 𝓞 k) : k) * ((D.τ (z₂ + (t : D.Z)) : 𝓞 k) : k)) = 1 := by
      have e6 : ((D.τ (t : D.Z) : 𝓞 k) : k) = (t : k) := by rw [map_intCast]; simp
      have e7 : ((D.τ z₂ : 𝓞 k) : k) = (M : k) * ((s : k) * (y : k)) := by rw [hz₂]; simp
      have e8 : ((D.τ (z₂ + (t : D.Z)) : 𝓞 k) : k) = ((D.τ z₂ : 𝓞 k) : k) + ((D.τ (t : D.Z) : 𝓞 k) : k) := by
        rw [map_add]; simp
      have e9 : ((D.τ (b₀ ^ n) : 𝓞 k) : k) = ((D.τ b₀ : 𝓞 k) : k) ^ n := by rw [map_pow]; simp
      have e10 : ((D.τ ((p : D.Z) ^ n) : 𝓞 k) : k) = (p : k) ^ n := by rw [map_pow, map_natCast]; simp
      rw [e8, e9, e10, e6, e7, ha₁]
      linear_combination ((s : k) * M) * e2 + ((s : k) * M) * e1k + e'
    rw [this, one_smul]
  · rintro ⟨o₁, o₂, rfl⟩ i j
    rw [c1, c2, map_add, MulOpposite.unop_add, Matrix.add_apply]
    refine (Valuation.map_add_le _ (rho_small b hl ?_ o₁ i j) (rho_small b hl ?_ o₂ i j))
    · rw [map_pow]; exact Ideal.pow_mem_pow hb n
    · rw [map_pow, map_natCast]; exact Ideal.pow_mem_pow hpw n
end ker
end TwistedShimuraGeometry.AdelicLocalData

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (E_fin bez mul_singleAdelicAlgebra singleAdelicAlgebra_eq singleAdelicAlgebra_mul v_le x_val)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (ψ : Spl B D.N w) (A : GL (Fin D.N) (Ew k w))

def iota : Matrix (Fin D.N) (Fin D.N) (Kw w) →+ D.V :=
  AddMonoidHom.mk' (fun Y => b.eV.symm (singleAdelicAlgebra w (ψ.symm ((A⁻¹).val * Y)))) fun x y => by
    simp only [mul_add, map_add]

theorem eV_iota (Y) : b.eV (iota b ψ A Y) = singleAdelicAlgebra w (ψ.symm ((A⁻¹).val * Y)) := by
  simp [iota]

theorem iota_lin (Y) (o : D.O) : iota b ψ A (Y * (rho b ψ o).unop) = o • iota b ψ A Y := by
  apply b.eV.injective
  rw [b.eV_lin, eV_iota, eV_iota, singleAdelicAlgebra_mul]
  congr 1
  apply ψ.injective
  rw [map_mul ψ, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, rho_apply, localComponent_tmul, mul_assoc]
  rfl

theorem iota_mem {A : GL (Fin D.N) (Ew k w)} (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (A.val * ψ y)) (Y) :
    iota b ψ A Y ∈ D.Λ ↔ IsIntegralMatrix₅ Y := by
  have : iota b ψ A Y = b.eV.symm (singleAdelicAlgebra w (ψ.symm ((A⁻¹).val * Y))) := rfl
  rw [this, hl, AlgEquiv.apply_symm_apply, Units.mul_inv_cancel_left]

def twistedLocalMatrixHom : D.G →* Matrix (Fin D.N) (Fin D.N) (Kw w) where
  toFun δ := TwistedShimuraCohomology.cw ψ (b.eG δ)
  map_one' := by simp [TwistedShimuraCohomology.cw]
  map_mul' x y := by simp [TwistedShimuraCohomology.cw]

theorem localComponentMatrix_apply (δ : D.G) : twistedLocalMatrixHom b ψ δ = ψ (pr B w ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) := rfl

theorem smul_embedding_eq_localMatrix_mul {ψ₀ : Spl B D.N w} (h : ∀ y, ψ₀ y * A.val = A.val * ψ y) (δ : D.G) (Y) :
    δ • iota b ψ A Y = iota b ψ A (twistedLocalMatrixHom b ψ₀ δ * Y) := by
  apply b.eV.injective
  rw [b.groupEquiv_smul, eV_iota, eV_iota, mul_singleAdelicAlgebra]
  congr 1
  apply ψ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← h,
    mul_assoc, Units.mul_inv_cancel_left]
  rfl

theorem iota_range (hS : Sat b) (hst : PELDatumTransport.Stab b w)
    {M p : ℕ} (hM : ∀ z ∈ finiteIntegralAdeles k, M • z ∈ AdelicStabilizerSubring b) (hp : p.Prime) (hpM : ¬ p ∣ M) {b₀ : D.Z}
    (H : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) (y : D.V)
    (hy : ∃ n : ℕ, (b₀ : D.O) ^ n • y ∈ D.Λ ∧ p ^ n • y ∈ D.Λ) : ∃ Y, y - iota b ψ A Y ∈ D.Λ := by
  obtain ⟨n, h1, h2⟩ := hy
  obtain ⟨h, y', x, e1, e2, e3⟩ := H n
  obtain ⟨s, t, e⟩ := bez hp hpM n
  have e' : (s : k) * M + t * (p : k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → k) e
  have e1k : (h : k) + (p : k) ^ n * (y' : k) = 1 := by exact_mod_cast congrArg (fun q : 𝓞 k => (q : k)) e1
  set X := b.eV y
  have hxu : ∀ u, u ≠ w → Valued.v (algebraMap k (Ew k u) x) ≤ 1 := fun u hu => x_val hu e3
  have hyu : ∀ u, Valued.v (algebraMap k (Ew k u) (y' : k)) ≤ 1 := fun u => v_le u y'
  set Em : Ad k := 1 - singleTerm₂ w 1
  have hEm : Em ∈ AdelicStabilizerSubring b := sub_mem (one_mem _) (stab_R b hst (by simp))
  have hX1 : algebraMap k (Ad k) (((D.τ b₀ : 𝓞 k) : k) ^ n) • X ∈ LocalDataAdelicLattice b := by
    have c1 : (b₀ : D.O) ^ n = ((b₀ ^ n : D.Z) : D.O) := by simp
    rw [c1] at h1
    have := (eV_mem b).2 h1
    rw [eV_cen] at this
    have e9 : ((D.τ (b₀ ^ n) : 𝓞 k) : k) = ((D.τ b₀ : 𝓞 k) : k) ^ n := by rw [map_pow]; simp
    rwa [e9] at this
  have hX2 : (p ^ n) • X ∈ LocalDataAdelicLattice b := by
    have := (eV_mem b).2 h2
    rwa [map_nsmul] at this
  set z₁ : Ad k := (s : Ad k) * Em * algebraMap k (Ad k) x
  set z₂ : Ad k := (s : Ad k) * Em * algebraMap k (Ad k) (y' : k)
  have hz₁ : M • z₁ ∈ AdelicStabilizerSubring b := hM _ (E_fin s hxu)
  have hz₂ : M • z₂ ∈ AdelicStabilizerSubring b := hM _ (E_fin s fun u _ => hyu u)
  have key : Em • X = (M • z₁) • (algebraMap k (Ad k) (((D.τ b₀ : 𝓞 k) : k) ^ n) • X) +
      (M • z₂ + (t : Ad k) * Em) • ((p ^ n) • X) := by
    have hk : (s : k) * M * x * ((D.τ b₀ : 𝓞 k) : k) ^ n + (p : k) ^ n * ((s : k) * M * (y' : k) + t) = 1 := by
      linear_combination ((s : k) * M) * e2 + ((s : k) * M) * e1k + e'
    have hk' := congrArg (algebraMap k (Ad k)) hk
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_one] at hk'
    rw [← Nat.cast_smul_eq_nsmul (Ad k) (p ^ n) X, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [nsmul_eq_mul, z₁, z₂]
    rw [map_pow]
    push_cast
    linear_combination (-Em) * hk'
  refine ⟨A.val * ψ (pr B w X), ?_⟩
  have e4 : iota b ψ A (A.val * ψ (pr B w X)) = b.eV.symm (singleTerm₂ w 1 • X) := by
    apply b.eV.injective
    rw [eV_iota, Units.inv_mul_cancel_left, AlgEquiv.symm_apply_apply, singleAdelicAlgebra_eq]
    simp
  have e5 : y - iota b ψ A (A.val * ψ (pr B w X)) = b.eV.symm (Em • X) := by
    apply b.eV.injective
    rw [map_sub, e4]
    simp [Em, sub_smul, X]
  rw [e5, ← mem_localDataAdelicLattice, key]
  exact add_mem (hz₁ _ hX1) (add_mem hz₂ (mul_mem (intCast_mem _ t) hEm) _ hX2)
end TwistedShimuraGeometry.AdelicLocalData

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (chi_act chi_surj primePowerRatioAdele apx_primePowerRatioAdele primePowerRatioAdele_mul)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}











theorem sim_u (b : Br (B := B) D C E₀ φ₀) {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    ∃ u : RatModInt ≃+ RatModInt, ∀ x, b.χ (primePowerRatioAdele p i j * x) = u (b.χ x) :=
  chi_act (fun z hz => b.χ_int z hz) (chi_surj b.χ_rat) (apx_primePowerRatioAdele hp i j) (apx_primePowerRatioAdele hp j i) (primePowerRatioAdele_mul hp.ne_zero i j)
end TwistedShimuraGeometry.AdelicLocalData

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (alg_apply eP_isIdempotent exp_pow nat_ne local_projection_smul v_pow)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀)

theorem tors_T {p : ℕ} (hp : p.Prime) (hsp : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumTransport.Stab b u)
    (T : Set (Pl k)) (hT : ∀ u ∈ T, (p : 𝓞 k) ∈ u.asIdeal) (V : Ad k ⊗[k] B) (hV : ∀ u, u ∉ T → pr B u V = 0)
    (E : 𝓞 k) (hE : ∀ u ∈ T, E ∈ u.asIdeal) :
    ∃ n : ℕ, p ^ n • V ∈ LocalDataAdelicLattice b ∧ algebraMap k (Ad k) ((E : k) ^ n) • V ∈ LocalDataAdelicLattice b := by
  have Tfin : T.Finite := (finite_over (k := k) p hp).subset hT
  let f : Ad k := mkAd (fun u => if u ∈ T then 1 else 0) (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))
  have hfa : ∀ u, f u = if u ∈ T then 1 else 0 := fun u => rfl
  have hfV : f • V = V := ext_localComponent₂ fun u => by
    rw [local_projection_smul, hfa]
    by_cases h : u ∈ T
    · rw [if_pos h, one_smul]
    · rw [if_neg h, zero_smul, hV u h]
  have hPf : eP (k := k) p * f = f := FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul, hfa, primeIdempotent_apply]
    by_cases h : u ∈ T
    · rw [if_pos h, if_pos (hT u h)]; simp
    · rw [if_neg h, mul_zero]
  have hPV : eP (k := k) p • V = V := by
    conv_lhs => rw [← hfV]
    rw [smul_smul, hPf, hfV]
  obtain ⟨m, hm0, hmV⟩ := torsion_exists_nsmul_mem_localDataAdelicLattice b V
  obtain ⟨a, m', hm', e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' p hp.ne_one
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun e' => hm' (by simp [e'])
  set q : Ad k := algebraMap k (Ad k) ((m' : k)⁻¹)
  have hq : (m' : Ad k) * q = 1 := N_mul_inv hm'0
  have hzq : eP (k := k) p * q ∈ finiteIntegralAdeles k := fun u => by
    rw [ad_mul, primeIdempotent_apply]
    by_cases hpu : (p : 𝓞 k) ∈ u.asIdeal
    · have hdu : (m' : 𝓞 k) ∉ u.asIdeal := fun e => by
        have := (int_mem_iff hp hpu (m' : ℤ)).1 (by exact_mod_cast e)
        exact hm' (by exact_mod_cast this)
      have h1 : (m' : Ew k u) * q u = 1 := by
        have := congrArg (ev u) hq
        rwa [map_mul, map_natCast, map_one, ev_apply] at this
      have h2 := congrArg Valued.v h1
      rw [map_mul, nat_ne hdu, one_mul, map_one] at h2
      rw [if_pos hpu, one_mul, h2]
    · rw [if_neg hpu]; simp
  have s1 : p ^ a • V ∈ LocalDataAdelicLattice b := by
    have h1 := datumMap_of_mem_integralAdeles b hp hsp hzq _ hmV
    have e1 : (eP (k := k) p * (eP (k := k) p * q)) • (m • V) = p ^ a • V := by
      rw [← Nat.cast_smul_eq_nsmul (Ad k) m V, smul_smul, e, ← mul_assoc, eP_isIdempotent]
      have : eP (k := k) p * q * ((p ^ a * m' : ℕ) : Ad k) = ((p ^ a : ℕ) : Ad k) * eP (k := k) p := by
        push_cast
        linear_combination ((p : Ad k) ^ a * eP (k := k) p) * hq
      rw [this, mul_smul, hPV, Nat.cast_smul_eq_nsmul]
    rwa [e1] at h1
  have hev : ∀ᶠ n : ℕ in atTop, ∀ u ∈ T, Valued.v (algebraMap k (Ew k u) (E : k)) ^ n ≤ Valued.v (p : Ew k u) ^ a := by
    refine (Filter.eventually_all_finite Tfin).2 fun u hu => ?_
    have hp0 : Valued.v (p : Ew k u) ^ a ≠ 0 := by
      have : (p : Ew k u) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 this)
    refine (eventually_ge_atTop (-WithZero.log (Valued.v (p : Ew k u) ^ a)).toNat).mono fun n hn => ?_
    have h1 : Valued.v (algebraMap k (Ew k u) (E : k)) ≤ WithZero.exp (-1 : ℤ) := by
      have := v_pow (u := u) (n := 1) (x := E) (by simpa using hE u hu)
      simpa using this
    calc _ ≤ (WithZero.exp (-1 : ℤ)) ^ n := pow_le_pow_left' h1 n
      _ = WithZero.exp (-(n : ℤ)) := exp_pow n
      _ ≤ WithZero.exp (WithZero.log (Valued.v (p : Ew k u) ^ a)) := WithZero.exp_le_exp.2 (by omega)
      _ = _ := WithZero.exp_log hp0
  obtain ⟨n, hn, hna⟩ := (hev.and (eventually_ge_atTop a)).exists
  refine ⟨n, ?_, ?_⟩
  · have : p ^ n • V = p ^ (n - a) • p ^ a • V := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel hna]
    rw [this]
    exact nsmul_mem s1 _
  · have hpa : 0 < p ^ a := pow_pos hp.pos a
    set qa : Ad k := algebraMap k (Ad k) ((p ^ a : ℕ) : k)⁻¹
    have hqa : ((p ^ a : ℕ) : Ad k) * qa = 1 := N_mul_inv hpa
    set z₃ : Ad k := algebraMap k (Ad k) ((E : k) ^ n) * f * qa
    have hz₃ : z₃ ∈ finiteIntegralAdeles k := fun u => by
      rw [ad_mul, ad_mul, hfa]
      by_cases h : u ∈ T
      · have h1 : ((p ^ a : ℕ) : Ew k u) * qa u = 1 := by
          have := congrArg (ev u) hqa
          rwa [map_mul, map_natCast, map_one, ev_apply] at this
        have h2 := congrArg Valued.v h1
        rw [map_mul, map_one, Nat.cast_pow, map_pow] at h2
        rw [if_pos h, mul_one, map_mul, alg_apply, map_pow, map_pow]
        calc _ ≤ Valued.v (p : Ew k u) ^ a * Valued.v (qa u) := mul_le_mul_left (hn u h) _
          _ = 1 := h2
      · rw [if_neg h]; simp
    have h1 := datumMap_of_mem_integralAdeles b hp hsp hz₃ _ s1
    have e1 : (eP (k := k) p * z₃) • (p ^ a • V) = algebraMap k (Ad k) ((E : k) ^ n) • V := by
      rw [← Nat.cast_smul_eq_nsmul (Ad k) (p ^ a) V, smul_smul]
      have : eP (k := k) p * z₃ * ((p ^ a : ℕ) : Ad k) = algebraMap k (Ad k) ((E : k) ^ n) * f := by
        simp only [z₃]
        linear_combination (eP (k := k) p * algebraMap k (Ad k) ((E : k) ^ n) * f) * hqa + algebraMap k (Ad k) ((E : k) ^ n) * hPf
      rw [this, mul_smul, hfV]
    rwa [e1] at h1

theorem eV_rat (c : ℚ) (y : D.V) : b.eV (c • y) = algebraMap k (Ad k) (c : k) • b.eV y := by
  have hd : 0 < c.den := c.den_pos
  have e1 : c.den • b.eV (c • y) = c.num • b.eV y := by
    rw [← map_nsmul, ← map_zsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm, Rat.mul_den_eq_num]
  have hinv := N_mul_inv (E := k) (A := Ad k) hd
  calc b.eV (c • y) = (algebraMap k (Ad k) ((c.den : k))⁻¹ * (c.den : Ad k)) • b.eV (c • y) := by
        rw [mul_comm, hinv, one_smul]
    _ = algebraMap k (Ad k) ((c.den : k))⁻¹ • (c.den • b.eV (c • y)) := by
        rw [mul_smul, Nat.cast_smul_eq_nsmul]
    _ = _ := by
        rw [e1, ← Int.cast_smul_eq_zsmul (Ad k), smul_smul]
        congr 1
        rw [← map_intCast (algebraMap k (Ad k)), ← map_mul]
        congr 1
        rw [Rat.cast_def]; field_simp


end TwistedShimuraGeometry.AdelicLocalData

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (adelic_involution_smul primePowerRatioAdele primePowerRatioAdele_of_pow_div_pow_mul_eq_one trA_smul)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀)

def toSimilitudeGroup (g : GAt C) : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C := ⟨g.1, 1, TwistedShimuraCohomology.auxiliary_characterisation.2 (g.2.trans (by simp [Algebra.TensorProduct.one_def]))⟩

theorem sim_of {p : ℕ} (hp : p.Prime) (e : ℤ) (δ : D.G) (z : Ad k)
    (hν : dg C ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = z ⊗ₜ[k] (1 : B))
    (hz : z = 1 + algebraMap k (Ad k) ((((p : ℚ) ^ e - 1 : ℚ)) : k) * eP p) : D.Sim δ ((p : ℚ) ^ e) := by
  have hp' : (p : k) ≠ 0 := by exact_mod_cast hp.ne_zero
  set a : ℚ := (p : ℚ) ^ e with ha
  set i := (-e).toNat
  set j := e.toNat
  have hak : (p : k) ^ i / (p : k) ^ j * (a : k) = 1 := by
    have h1 : ((a : ℚ) : k) = (p : k) ^ e := by rw [ha]; push_cast; rfl
    have h2 : e = (j : ℤ) - (i : ℤ) := by simp only [i, j]; omega
    rw [h1, h2, zpow_sub₀ hp', zpow_natCast, zpow_natCast]
    field_simp
  have ht := primePowerRatioAdele_of_pow_div_pow_mul_eq_one (k := k) (p := p) i j (a : k) hak
  obtain ⟨u, hu⟩ := sim_u b hp i j
  refine ⟨u, fun y y' => ?_⟩
  have hz' : z = primePowerRatioAdele p i j * algebraMap k (Ad k) (a : k) := by
    rw [ht, hz]; push_cast; rfl
  rw [b.ψ_eq, b.ψ_eq, b.groupEquiv_smul, b.groupEquiv_smul, eV_rat, twistedAdjoint_smul, twistedAdjoint_mul, mul_smul_comm, smul_mul_assoc, trA_smul, mul_assoc (1 ⊗ₜ[k] _)]
  have e1 : dg C (b.eV y) * dg C ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val *
      (((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * b.eV y') = z • (dg C (b.eV y) * b.eV y') := by
    rw [mul_assoc, ← mul_assoc (dg C ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val), hν, ← mul_assoc,
      ← UnitarySimilitudeShimura.cen, mul_assoc, Algebra.smul_def]
    rfl
  have hs : (IsCMField.complexConj k) (a : k) = (a : k) := map_ratCast _ a
  have e2 : C.c (algebraMap k (Ad k) (a : k)) = algebraMap k (Ad k) (a : k) := by rw [C.ext, hs]
  rw [e1, mul_smul_comm, trA_smul, e2, ← hu, hz', ← mul_assoc (1 ⊗ₜ[k] _)]
  congr 1
  ring

theorem sec_ex (h : UnitarySimilitudeShimura.Base k E₀) {w : Pl k} (hs : UnitarySimilitudeShimura.SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (hsp : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumTransport.Stab b u)
    (ψ : Spl B D.N w) {b₀ π : D.Z} (hb : D.τ b₀ ∈ w.asIdeal) (hπ : ∀ u : Pl k, TwistedShimuraCohomology.Opp E₀ w u → D.τ π ∈ u.asIdeal)
    (Y : GL (Fin D.N) (Kw w)) (e : ℤ) :
    ∃ δ : D.G, twistedLocalMatrixHom b ψ δ = Y.val ∧ D.Sim δ ((p : ℚ) ^ e) ∧ ∀ y : D.V, ∃ n : ℕ,
      ((b₀ * π : D.Z) : D.O) ^ n • (δ • y - y) ∈ D.Λ ∧ p ^ n • (δ • y - y) ∈ D.Λ := by
  have hw : conjPlace k w ≠ w := split_ne hs
  let x : (LocalAlgebraAt B w)ˣ := Units.map (ψ.symm : Matrix (Fin D.N) (Fin D.N) (Ew k w) →* LocalAlgebraAt B w) Y
  have hx : (x : LocalAlgebraAt B w) = ψ.symm Y.val := rfl
  obtain ⟨g, hg⟩ := localInclusion_group_twisted C hw x
  have ha : ((p : ℚ) ^ e) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨-, cz, ⟨z, hzv, hzu⟩, -, -⟩ := exists_unique_isTwistedOppositeCentral (B := B) (C := C) h w ((p : ℚ) ^ e) hs ha
  have hzz : z = zO E₀ w hp hpw ((p : ℚ) ^ e) := FiniteAdeleRing.ext _ fun u => by rw [hzu, zO_apply_eq_ite]; congr
  set Δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C := toSimilitudeGroup g * cz with hΔ
  have hΔv : (Δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 * z ⊗ₜ[k] (1 : B) := by
    rw [← hzv]; rfl
  refine ⟨b.eG.symm Δ, ?_, ?_, fun y => ?_⟩
  · have e1 : ¬ TwistedShimuraCohomology.Opp E₀ w w := fun ⟨_, x, hxw, _, hxu⟩ => hxu hxw
    have e2 : pr B w (z ⊗ₜ[k] (1 : B)) = 1 := by
      rw [localComponent_tmul, hzu, if_neg e1]; rfl
    rw [localComponentMatrix_apply, MulEquiv.apply_symm_apply, hΔv, map_mul, e2, mul_one, hg, localInclusion_self_twisted C hw, hx, AlgEquiv.apply_symm_apply]
  · refine sim_of b hp e _ (C.c z * z) ?_ ?_
    · rw [MulEquiv.apply_symm_apply, hΔv, twistedAdjoint_mul, mul_assoc, ← mul_assoc (dg C g.1.1), g.2]
      rw [twistedAdjoint_tmul_one, one_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · rw [hzz]; exact nu_eq h hs hp hpw _
  · set δ := b.eG.symm Δ
    have hGv : ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 * z ⊗ₜ[k] (1 : B) := by
      rw [MulEquiv.apply_symm_apply]; exact hΔv
    set V := b.eV (δ • y - y) with hVd
    have hVe : V = (g.1.1 * z ⊗ₜ[k] (1 : B) - 1) * b.eV y := by
      rw [hVd, map_sub, b.groupEquiv_smul, hGv, sub_mul, one_mul]
    let T : Set (Pl k) := {u | u = w ∨ TwistedShimuraCohomology.Opp E₀ w u}
    have hcw : TwistedShimuraCohomology.Opp E₀ w (conjPlace k w) := by
      obtain ⟨x', hxw, hxE, hxc⟩ := hs
      exact ⟨⟨p, hp, hpw, mem_cPl.2 (by rw [cc_nat]; exact hpw)⟩, x', hxw, hxE, hxc⟩
    have hT : ∀ u ∈ T, (p : 𝓞 k) ∈ u.asIdeal := by
      rintro u (rfl | hu)
      · exact hpw
      · by_contra hc
        exact (opp_not (E₀ := E₀) hp hpw hc).1 hu
    have hV : ∀ u, u ∉ T → pr B u V = 0 := fun u hu => by
      have h1 : u ≠ w := fun e => hu (Or.inl e)
      have h2 : ¬ TwistedShimuraCohomology.Opp E₀ w u := fun e => hu (Or.inr e)
      have h3 : u ≠ conjPlace k w := fun e => h2 (e ▸ hcw)
      have h4 : pr B u (z ⊗ₜ[k] (1 : B)) = 1 := by
        rw [localComponent_tmul, hzu, if_neg h2]; rfl
      rw [hVe, map_mul, map_sub, map_mul, hg, localInclusion_ne_twisted C h1 h3, h4, map_one, mul_one, sub_self, zero_mul]
    have hE : ∀ u ∈ T, D.τ (b₀ * π) ∈ u.asIdeal := by
      rintro u (rfl | hu)
      · rw [map_mul]; exact Ideal.mul_mem_right _ _ hb
      · rw [map_mul]; exact Ideal.mul_mem_left _ _ (hπ u hu)
    obtain ⟨n, h1, h2⟩ := tors_T b hp hsp T hT V hV _ hE
    refine ⟨n, ?_, ?_⟩
    · have c1 : ((b₀ * π : D.Z) : D.O) ^ n = (((b₀ * π) ^ n : D.Z) : D.O) := by simp
      rw [c1, ← eV_mem b, eV_cen]
      have e9 : ((D.τ ((b₀ * π) ^ n) : 𝓞 k) : k) = ((D.τ (b₀ * π) : 𝓞 k) : k) ^ n := by rw [map_pow]; simp
      rwa [e9]
    · rw [← eV_mem b, map_nsmul]; exact h1
end TwistedShimuraGeometry.AdelicLocalData

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumLattice
export _root_.UnitaryShimuraModels.PELDatumLattice (arith exists_r split_of v_int)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty LocalDatumProperty localDatumProperty_holds Sat Stab
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup hiding comp_c localComponent_eq_one_of_splitComponentGL_eq_one existsUnique_isOppositeCentral jU continuous_unitaryInclusion mem_unitarySimilitudes_iff sim_iff splitW t2 tg unitaryCentralElement centralSimilitude_mem_center
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀)

include b in
theorem tau_star : D.τ D.a' = cc (D.τ D.a) := by
  apply RingOfIntegers.ext
  have h1 : ((D.a' : D.Z) : D.O) = star (D.a : D.O) := by
    have := D.a_tr
    have e : ((D.a' : D.Z) : D.O) = (D.t₀ : D.O) - D.a := by simp [Dat.a']
    rw [e, ← this]; abel
  have h2 := b.orderEmbedding_center D.a'
  rw [h1, b.orderEquiv_star, b.orderEmbedding_center, ← algebraMap_star_comm] at h2
  exact ((algebraMap k B).injective h2).symm.trans (by
    rw [IsCMField.coe_ringOfIntegersComplexConj]; rfl)

theorem loc_ex {w : Pl k} (ψ ψ₀ : Spl B D.N w) (A : GL (Fin D.N) (Ew k w)) (hB : UnitarySimilitudeShimura.Base k E₀) (hS : Sat b)
    (hst : ∀ u, UnitarySimilitudeShimura.SplitE E₀ u → PELDatumTransport.Stab b u) (hs : UnitarySimilitudeShimura.SplitE E₀ w) (hA : ∀ y, ψ₀ y * A.val = A.val * ψ y)
    (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (A.val * ψ y)) : ∃ l : Loc D w, b.IsLoc l ψ₀ := by
  obtain ⟨p, hp, hpw⟩ := ex_prime w
  have hsp : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumTransport.Stab b u := fun u hu => hst u (split_of hB hs hp hpw hu)
  obtain ⟨M, hM0, hpM, hM⟩ := R_coprime b hp hsp
  have hMw : (M : 𝓞 k) ∉ w.asIdeal := fun e => by
    have := (int_mem_iff hp hpw (M : ℤ)).1 (by exact_mod_cast e)
    exact hpM (by exact_mod_cast this)
  obtain ⟨b₁, ⟨t, ht⟩, hv, H⟩ := arith w hpw hp.ne_zero hM0.ne' hMw
  obtain ⟨zt, hzt⟩ := exists_center_eq_mul b hM hS t
  set b₀ : D.Z := 1 + zt with hb₀
  have hτ : D.τ b₀ = b₁ := by rw [hb₀, map_add, map_one, hzt, ht]
  have H' : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
      ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g := by rw [hτ]; exact H
  have hbv : Valued.v (integersToCompletion w (D.τ b₀)) = WithZero.exp (-1 : ℤ) := by
    rw [hτ]; exact (v_int w b₁).trans hv
  have hbw : D.τ b₀ ∈ w.asIdeal := by
    rw [hτ, ← HeightOneSpectrum.intValuation_lt_one_iff_mem, hv, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.2 (by norm_num)
  obtain ⟨r, hr1, hr2⟩ := exists_r hB hs hp hpw (D.τ D.a) b.a_mem
  have hπ : ∀ u : Pl k, TwistedShimuraCohomology.Opp E₀ w u → D.τ (D.a' - (r : D.Z)) ∈ u.asIdeal := fun u hu => by
    rw [map_sub, map_intCast, tau_star b]; exact hr2 u hu
  have hstw := hst w hs
  let l : Loc D w :=
    { p := p
      prime := hp
      p_mem := hpw
      r := r
      r_mem := hr1
      dis_notMem := b.twistedDisNotMemOfSplit w hs
      b₀ := b₀
      τ_pow := tau_pow b hM hS hp hpM hpw hbw H'
      τ_surj := tau_surj b hM hS hp hpM hpw
      b₀_val := hbv
      ρ := rho b ψ
      ρ_int := rho_int b hl
      ρ_cen := rho_cen b
      ρ_surj := rho_surj b hS hstw hl
      ρ_ker := rho_ker b hS hstw hl hM hp hpM hpw hbv hbw H'
      ι := iota b ψ A
      ι_lin := fun o Y => iota_lin b ψ A Y o
      ι_mem := iota_mem b ψ hl
      ι_range := iota_range b ψ A hS hstw hM hp hpM H'
      cw := twistedLocalMatrixHom b ψ₀
      smul_embedding_eq_localMatrix_mul := smul_embedding_eq_localMatrix_mul b ψ A hA
      sec := fun Y e => sec_ex b hB hs hp hpw hsp ψ₀ hbw hπ Y e }
  refine ⟨l, fun δ => rfl, A⁻¹, fun Y => ⟨?_, fun u hu => ?_⟩⟩
  · change ψ₀ (pr B w (b.eV (iota b ψ A Y))) = Y * (A⁻¹).val
    rw [eV_iota, pr_singleAdelicAlgebra, Units.eq_mul_inv_iff_mul_eq, hA, AlgEquiv.apply_symm_apply, Units.mul_inv_cancel_left]
  · change pr B u (b.eV (iota b ψ A Y)) = 0
    rw [eV_iota, pr_singleAdelicAlgebra_ne hu]
end TwistedShimuraGeometry.AdelicLocalData
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
theorem local_property_holds : LocalLatticeDatum := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b w ψ c g hB hS hst hs hc hl
  let e : LocalAlgebraAt B w ≃ₐ[Ew k w] LocalAlgebraAt B w := MulSemiringAction.toAlgEquiv (Ew k w) (LocalAlgebraAt B w) (ConjAct.toConjAct g⁻¹)
  have he : ∀ y, g * e y = y * g := fun y => by
    change g * ((g⁻¹ : (LocalAlgebraAt B w)ˣ) * y * (g⁻¹⁻¹ : (LocalAlgebraAt B w)ˣ)) = _
    rw [inv_inv, mul_assoc, Units.mul_inv_cancel_left]
  let A : GL (Fin D.N) (Ew k w) := Units.mk0 c hc • Units.map (ψ : LocalAlgebraAt B w →* Matrix _ _ _) g
  have hA : ∀ y, A.val * (e.trans ψ) y = c • ψ (y * g) := fun y => by
    change (c • ψ g) * ψ (e y) = _
    rw [smul_mul_assoc, ← map_mul, he]
  refine TwistedShimuraGeometry.AdelicLocalData.loc_ex b (e.trans ψ) ψ A hB hS hst hs (fun y => ?_) fun y => by rw [hA]; exact hl y
  rw [hA, map_mul, ← mul_smul_comm]; rfl
end TwistedShimuraGeometry.PELDatumTransport

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDivisionPlaceModule
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDivisionPlaceModule
export _root_.UnitaryShimuraModels.PELDivisionPlaceModule (e_idem ex_c ex_prime kill mul_alg not_mem pr_sgl_one_smul pr_sgl_smul_of_ne tors)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding DivisionPlaceProperty divisionPlaceProperty_holds LocalDatumProperty CharacterTraceForm₂ Ps_alt Ps_apply Ps_bd Ps_skew Ps_smul Sat Stab TwistedAdelicTraceForm twistedAdelicTraceForm_mul_tmul_star continuous_twistedAdelicTraceForm twistedAdelicTraceForm_mul_left twistedAdelicTraceForm_smul_left twistedAdelicTraceForm_smul_right twistedAdelicTraceForm_singleAdelicAlgebra
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura hiding ForallShimuraModels AtW ConstU Del Ext UnitarySimilitudeGroupType GUs GoodAt Hyp ActsTriviallyOnIgusa InP IsOppositeCentral IsInc IsUOperatorElement IsUni LineStabiliser MM Model ShVar Sim Slope FixedPointsReduceToOrdinary Tower Tri ct cw cwG upW
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels.PELDatumLattice hiding DatumAdelicLattice isCompact_datumAdelicLattice coe_datumAdelicLattice isOpen_datumAdelicLattice datumAdelicLattice_mul_eO_mem exists_eO_of_stabilises_datumAdelicLattice torsion_exists_nsmul_mem_datumAdelicLattice R_coprime R_open LatticeStabilisingAdeles datumMap_of_mem_integralAdeles eV_mem loc_int mem_datumAdelicLattice right_loc stab_R
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}

def piV (b : Br (B := B) D C E₀ φ₀) : Ad k ⊗[k] B →+ D.V ⧸ D.Λ :=
  AddMonoidHom.mk' (fun y => D.Λ.mkQ (b.eV.symm y)) fun x y => by simp

variable (b : Br (B := B) D C E₀ φ₀)

theorem latticeQuotientMap_apply (y) : piV b y = D.Λ.mkQ (b.eV.symm y) := rfl
theorem latticeQuotientMap_eq_zero_iff (y) : piV b y = 0 ↔ y ∈ LocalDataAdelicLattice b := by
  rw [latticeQuotientMap_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
theorem latticeQuotientMap_surjective : Function.Surjective (piV b) := fun x => by
  obtain ⟨v, rfl⟩ := D.Λ.mkQ_surjective x
  exact ⟨b.eV v, by simp [latticeQuotientMap_apply]⟩
theorem smul_latticeQuotientMap (o : D.O) (y) : o • piV b y = piV b (y * 1 ⊗ₜ[k] (b.eO o).unop) := by
  have := b.eV_lin o (b.eV.symm y)
  rw [AddEquiv.apply_symm_apply] at this
  rw [latticeQuotientMap_apply, latticeQuotientMap_apply, ← this, AddEquiv.symm_apply_apply, map_smul]





structure DivisionPlaceCoefficients (s : Pl k) (l : ℕ) (z : D.Z) (c S w : Ad k) : Prop where
  prime : l.Prime
  hl : (l : 𝓞 k) ∈ s.asIdeal
  act : ∀ y, (z : D.O) • piV b y = piV b (c • y)
  stab : Stab b s
  S_mem : S ∈ AdelicStabilizerSubring b
  w_mem : w ∈ AdelicStabilizerSubring b
  c_eq : c = (1 - singleTerm₂ s 1) + l * S
  ce : c * singleTerm₂ s 1 = l * w * singleTerm₂ s 1

variable {b} {s : Pl k} {l : ℕ} {z : D.Z} {c S w : Ad k}

theorem e_mem (H : DivisionPlaceCoefficients b s l z c S w) : singleTerm₂ s (1 : Ew k s) ∈ AdelicStabilizerSubring b := stab_R b H.stab (by simp)

theorem pow_act (H : DivisionPlaceCoefficients b s l z c S w) (n : ℕ) (y) : (z : D.O) ^ n • piV b y = piV b (c ^ n • y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, H.act, ih, pow_succ, mul_smul]


theorem mem_T1 (H : DivisionPlaceCoefficients b s l z c S w) (y) : piV b (singleTerm₂ s (1 : Ew k s) • y) ∈ T1 D l z := by
  obtain ⟨N, hN, hy⟩ := torsion_exists_nsmul_mem_localDataAdelicLattice b y
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l H.prime.ne_one
  have hv : Valued.v ((m : Ew k s)⁻¹) ≤ 1 := by
    rw [map_inv₀, nat_ne (not_mem H.prime H.hl hm)]; simp
  have hm0 : (m : Ew k s) ≠ 0 := fun e0 => by
    have := nat_ne (k := k) (u := s) (not_mem H.prime H.hl hm)
    rw [e0] at this; simp at this
  have h1 : l ^ a • (singleTerm₂ s (1 : Ew k s) • y) ∈ LocalDataAdelicLattice b := by
    have h2 := stab_R b H.stab hv _ hy
    convert h2 using 1
    rw [← Nat.cast_smul_eq_nsmul (Ad k) N, smul_smul, single_adele_mul, ← Nat.cast_smul_eq_nsmul (Ad k) (l ^ a), smul_smul,
      mul_comm, single_adele_mul]
    congr 2
    have hc : ∀ n : ℕ, ((n : Ad k) s) = (n : Ew k s) := fun n => map_natCast (ev s) n
    rw [e, hc, hc]
    push_cast
    field_simp
  have h3 := tors (LocalDataAdelicLattice b) (AdelicStabilizerSubring b) (fun r hr y hy => hr y hy) H.w_mem (e_idem s) H.ce a y h1
  refine ⟨a, ?_, ?_⟩
  · rw [← map_nsmul, latticeQuotientMap_eq_zero_iff]; exact h1
  · rw [pow_act H, latticeQuotientMap_eq_zero_iff]; exact h3

theorem T1_eq (H : DivisionPlaceCoefficients b s l z c S w) {x} (hx : x ∈ T1 D l z) : ∃ y, x = piV b (singleTerm₂ s (1 : Ew k s) • y) := by
  obtain ⟨y, rfl⟩ := latticeQuotientMap_surjective b x
  obtain ⟨n, h1, h2⟩ := hx
  rw [← map_nsmul, latticeQuotientMap_eq_zero_iff] at h1
  rw [pow_act H, latticeQuotientMap_eq_zero_iff] at h2
  have h3 := kill (LocalDataAdelicLattice b) (AdelicStabilizerSubring b) (fun r hr y hy => hr y hy) (e_mem H) H.S_mem (e_idem s) H.c_eq n y h1 h2
  refine ⟨y, ?_⟩
  have h4 : piV b y = piV b (singleTerm₂ s (1 : Ew k s) • y) + piV b ((1 - singleTerm₂ s 1) • y) := by
    rw [← map_add, ← add_smul]; simp
  rw [h4, (latticeQuotientMap_eq_zero_iff b _).2 h3, add_zero]

theorem algebraDatum_adelicLattice_aux (b : Br (B := B) D C E₀ φ₀) : IsCompactOpenSubgroup₃ (LocalDataAdelicLattice b) := ⟨isOpen_localDataAdelicLattice b, isCompact_localDataAdelicLattice b⟩

def LocalComponentProjection (H : DivisionPlaceCoefficients b s l z c S w) : Ad k ⊗[k] B →+ T1 D l z :=
  AddMonoidHom.mk' (fun y => ⟨piV b (singleTerm₂ s (1 : Ew k s) • y), mem_T1 H y⟩) fun x y =>
    Subtype.ext (by simp [smul_add])

theorem localComponentProjection_val (H : DivisionPlaceCoefficients b s l z c S w) (y) : (LocalComponentProjection H y : D.V ⧸ D.Λ) = piV b (singleTerm₂ s (1 : Ew k s) • y) := rfl

theorem localComponentProjection_idempotent_smul (H : DivisionPlaceCoefficients b s l z c S w) (y) : LocalComponentProjection H (singleTerm₂ s (1 : Ew k s) • y) = LocalComponentProjection H y :=
  Subtype.ext (by rw [localComponentProjection_val, localComponentProjection_val, smul_smul, e_idem])

theorem T1_ne (H : DivisionPlaceCoefficients b s l z c S w) : T1 D l z ≠ ⊥ := fun hb => by
  have h1 : ∀ y, (singleTerm₂ s (1 : Ew k s) • (1 : Ad k ⊗[k] B)) * y ∈ LocalDataAdelicLattice b := fun y => by
    have := mem_T1 H y
    rw [hb, Submodule.mem_bot, latticeQuotientMap_eq_zero_iff] at this
    rwa [smul_mul_assoc, one_mul]
  have h2 := (algebraDatum_adelicLattice_aux b).faith h1
  have h3 := congrArg (pr B s) h2
  rw [pr_sgl_one_smul, map_one, map_zero] at h3
  have : Nontrivial (LocalAlgebraAt B s) := inferInstance
  exact one_ne_zero h3

theorem nonil (hS : Sat b) (hd : ∀ x : LocalAlgebraAt B s, x ≠ 0 → IsUnit x) (H : DivisionPlaceCoefficients b s l z c S w)
    (u : Module.End D.O (T1 D l z)) (hu : IsNilpotent u) : u = 0 := by
  set e := singleTerm₂ s (1 : Ew k s) with he
  let f : Ad k ⊗[k] B →+ D.V ⧸ D.Λ := (T1 D l z).subtype.toAddMonoidHom.comp (u.toAddMonoidHom.comp (LocalComponentProjection H))
  have hf : ∀ y, f y = (u (LocalComponentProjection H y) : D.V ⧸ D.Λ) := fun _ => rfl
  have hP0 : ∀ y ∈ LocalDataAdelicLattice b, LocalComponentProjection H y = 0 := fun y hy => Subtype.ext (by
    rw [localComponentProjection_val]; exact (latticeQuotientMap_eq_zero_iff b _).2 (e_mem H y hy))
  have hlin : ∀ (o : D.O) y, LocalComponentProjection H (y * 1 ⊗ₜ[k] (b.eO o).unop) = o • LocalComponentProjection H y := fun o y => Subtype.ext (by
    rw [Submodule.coe_smul, localComponentProjection_val, localComponentProjection_val, smul_latticeQuotientMap, smul_mul_assoc])
  obtain ⟨g, hg⟩ := (algebraDatum_adelicLattice_aux b).exists_eq_mul_left_of_linear (piV b) f (latticeQuotientMap_eq_zero_iff b) (latticeQuotientMap_surjective b)
    (fun y hy => by rw [hf, hP0 y hy, map_zero]; rfl)
    (fun β hβ y x hyx => by
      obtain ⟨o, rfl⟩ := mem_order_of_stabilizes_localDataAdelicLattice b hS β hβ
      rw [hf, hlin, map_smul, Submodule.coe_smul, ← hf, hyx, smul_latticeQuotientMap])
  set h := e • g with hh
  have hee : e • h = h := by rw [hh, smul_smul, he, e_idem]
  have hfh : ∀ y, f y = piV b (h * y) := fun y => by
    have h1 : f y = f (e • y) := by rw [hf, hf, localComponentProjection_idempotent_smul]
    rw [h1, hg, mul_smul_comm, hh, smul_mul_assoc]
  have hpow : ∀ (j : ℕ) y, (u ^ j) (LocalComponentProjection H y) = LocalComponentProjection H (h ^ j * y) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih]
      refine Subtype.ext ?_
      rw [← hf, hfh, localComponentProjection_val, pow_succ', mul_assoc, ← smul_mul_assoc e, hee]
  obtain ⟨j, hj⟩ := hu
  have h1 : ∀ y, (e • h ^ j) * y ∈ LocalDataAdelicLattice b := fun y => by
    have := hpow j y
    rw [hj, LinearMap.zero_apply] at this
    have h2 := congrArg Subtype.val this.symm
    rw [localComponentProjection_val, ZeroMemClass.coe_zero, latticeQuotientMap_eq_zero_iff] at h2
    rwa [smul_mul_assoc]
  have h2 := (algebraDatum_adelicLattice_aux b).faith h1
  have h3 := congrArg (pr B s) h2
  rw [pr_sgl_one_smul, map_pow, map_zero] at h3
  have h4 : pr B s h = 0 := by
    by_contra hne
    have h5 := (hd _ hne).pow j
    rw [h3, isUnit_zero_iff] at h5
    exact hne (by rw [← mul_one (pr B s h), ← h5, mul_zero])
  have h0 : h = 0 := ext_localComponent₂ fun v => by
    by_cases hv : v = s
    · subst hv; rw [h4, map_zero]
    · rw [hh, pr_sgl_smul_of_ne hv, map_zero]
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨y, hy⟩ := T1_eq H x.2
  have hx : x = LocalComponentProjection H y := Subtype.ext hy
  rw [hx, ← hf, hfh, h0, zero_mul, map_zero]
  rfl

end TwistedShimuraGeometry.PELDivisionPlaceModule

namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
export _root_.UnitaryShimuraModels.PELDatumExistence (IsCompactOpenSubgroup₃ single_adele_mul)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDivisionPlaceModule
open _root_.UnitaryShimuraModels.PELDivisionPlaceModule hiding DivisionPlaceData PlaceComponentMap₂ placeComponentMap_sgl_one_smul coe_placeComponentMap T1_eq T1_ne algebraDatum_adelicLattice_aux e_mem mem_T1 nonil piV piV_apply smul_piV piV_surjective piV_eq_zero_iff pow_act
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.AdelicLocalData
open _root_.UnitaryShimuraModels.PELDatumLattice hiding DatumAdelicLattice isCompact_datumAdelicLattice coe_datumAdelicLattice isOpen_datumAdelicLattice datumAdelicLattice_mul_eO_mem exists_eO_of_stabilises_datumAdelicLattice torsion_exists_nsmul_mem_datumAdelicLattice R_coprime R_open LatticeStabilisingAdeles datumMap_of_mem_integralAdeles eV_mem loc_int mem_datumAdelicLattice right_loc stab_R
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry
open _root_.UnitaryShimuraModels hiding UnitaryAlgebraSetting Br PELDatumDictionary DivisionAlgebraDatumExists GenFib GenPure GenSmooth PerEx RealApp UnC CMPointsAlgebraic UniformisationExists₂ UnIff UniformisationSurjective₃
open _root_.HilbertGaloisRepresentation.TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura hiding ForallShimuraModels AtW ConstU Del Ext UnitarySimilitudeGroupType GUs GoodAt Hyp ActsTriviallyOnIgusa InP IsOppositeCentral IsInc IsUOperatorElement IsUni LineStabiliser MM Model ShVar Sim Slope FixedPointsReduceToOrdinary Tower Tri ct cw cwG upW

theorem divisionPlaceDatum_holds : DivisionPlaceDatum := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b s hSat hRestrictionMapsStabilizers hd
  obtain ⟨l, hp, hl⟩ := ex_prime s
  obtain ⟨M, hM, hR⟩ := R_open b
  obtain ⟨a, z, hz, ha0, has, ha⟩ := ex_c s hl hp.pos hM
  set e := singleTerm₂ s (1 : Ew k s) with he
  have heR : e ∈ AdelicStabilizerSubring b := stab_R b hRestrictionMapsStabilizers (by simp)
  have htR : M • z ∈ AdelicStabilizerSubring b := hR z hz
  set t := M • z with ht
  have hlR : (l : Ad k) ∈ AdelicStabilizerSubring b := natCast_mem _ _
  have hc : algebraMap k (Ad k) (a : k) = (1 - e) + l * (e - l * t) := by
    rw [ha, ht, mul_nsmul' ]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  have hee : e * e = e := e_idem s
  have hce : algebraMap k (Ad k) (a : k) * e = l * (1 - l * t) * e := by
    rw [hc]; linear_combination (-(1 : Ad k) + l) * hee
  have hS : e - l * t ∈ AdelicStabilizerSubring b := sub_mem heR (mul_mem hlR htR)
  have hw : 1 - l * t ∈ AdelicStabilizerSubring b := sub_mem (one_mem _) (mul_mem hlR htR)
  have hcR : algebraMap k (Ad k) (a : k) ∈ AdelicStabilizerSubring b := by
    rw [hc]; exact add_mem (sub_mem (one_mem _) heR) (mul_mem hlR hS)
  obtain ⟨o, ho⟩ := mem_order_of_stabilizes_localDataAdelicLattice b hSat (algebraMap k B (a : k)) fun x hx => by
    rw [_root_.UnitaryShimuraModels.PELDivisionPlaceModule.mul_alg]; exact hcR x hx
  have descentField1 : o ∈ Subring.center D.O := Subring.mem_center_iff.2 fun o' => b.twistedIntegersEquivInjective (by
    apply MulOpposite.unop_injective
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, ho, Algebra.commutes])
  have hne : (⟨o, descentField1⟩ : D.Z) ≠ 0 := fun e0 => by
    have h1 : o = 0 := congrArg Subtype.val e0
    rw [h1, map_zero, MulOpposite.unop_zero] at ho
    have h2 : (a : k) = 0 := (map_eq_zero_iff _ (algebraMap k B).injective).1 ho.symm
    exact ha0 (by exact_mod_cast h2)
  have H : DivisionPlaceCoefficients b s l ⟨o, descentField1⟩ (algebraMap k (Ad k) (a : k)) (e - l * t) (1 - l * t) :=
    { prime := hp, hl := hl, stab := hRestrictionMapsStabilizers, S_mem := hS, w_mem := hw, c_eq := hc, ce := hce
      act := fun y => by
        change o • piV b y = _
        rw [smul_latticeQuotientMap, ho, _root_.UnitaryShimuraModels.PELDivisionPlaceModule.mul_alg] }
  exact ⟨⟨l, hp, ⟨o, descentField1⟩, hne, T1_ne H, fun u hu => nonil hSat hd H u hu⟩, hl⟩

end TwistedShimuraGeometry.PELDatumTransport

end
end
section
theorem TwistedShimuraGeometry.algebraDatumExists_holds : TwistedShimuraGeometry.AlgebraDatumExists :=
  TwistedShimuraGeometry.algebraDatumExists_of_parts (TwistedShimuraGeometry.datumTransport_of_groupStatement TwistedShimuraGeometry.PELDatumTransport.groupStatement_holds) TwistedShimuraGeometry.PELDatumTransport.divisionPlaceDatum_holds TwistedShimuraGeometry.PELDatumTransport.local_property_holds

end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry.ComplexUniformization
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
export _root_.UnitaryShimuraModels.UniformisationSurjectivity (lat_basis)
variable (c : TwistedCommonSetting)
theorem cz : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
theorem phi_star (a : c.k) : (c.I.φ.comp (algebraMap c.k Qb)) (star a) = conj ((c.I.φ.comp (algebraMap c.k Qb)) a) := by
  have hN : 0 < c.D.N := by have := c.one_lt; omega
  have e : star (algebraMap c.k c.B a) = algebraMap c.k c.B (star a) := by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
  have := c.I.arch.2 (algebraMap c.k c.B a)
  rw [e, c.I.arch.1, c.I.arch.1] at this
  have := congrFun (congrFun this ⟨0, hN⟩) ⟨0, hN⟩
  simpa [Matrix.scalar_apply, conjTranspose_apply] using this
theorem a_star : (c.D.τ c.D.a' : c.k) = star (c.D.τ c.D.a : c.k) := by
  apply FaithfulSMul.algebraMap_injective c.k c.B
  have e1 : ((c.D.a' : c.D.Z) : c.D.O) = star (c.D.a : c.D.O) := by
    have := c.D.a_tr
    simp only [Dat.a']
    push_cast
    rw [← this]; abel
  have h1 := c.b.orderEmbedding_center c.D.a'
  have h2 := c.b.orderEmbedding_center c.D.a
  have h3 := c.b.orderEquiv_star (c.D.a : c.D.O)
  rw [e1, h3, h2] at h1
  rw [← h1, Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one (A := c.B) (star _), ]
theorem alpha_conj : sC c.k c.I.φ (c.D.τ c.D.a') = conj (sC c.k c.I.φ (c.D.τ c.D.a)) := by
  have := phi_star c (c.D.τ c.D.a : c.k)
  rw [← a_star] at this
  exact this
theorem alpha_im : (sC c.k c.I.φ (c.D.τ c.D.a)).im ≠ 0 := fun e => by
  have e1 := alpha_conj c
  rw [Complex.conj_eq_iff_im.2 e] at e1
  have h2 : (c.D.τ c.D.a' : c.k) = (c.D.τ c.D.a : c.k) := (c.I.φ.comp (algebraMap c.k Qb)).injective e1
  exact c.D.a_ne (RingOfIntegers.coe_injective h2).symm
theorem rkB [CharZero c.B] : Module.finrank ℚ c.B = 2 * c.D.g := by
  have hf : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
  let f : c.D.O →+ c.B := { toFun := fun o => (c.b.eO o).unop, map_zero' := by simp, map_add' := by simp }
  have hfi : Function.Injective f := fun a b h => c.b.twistedIntegersEquivInjective (MulOpposite.unop_injective h)
  let L : Submodule ℤ c.B := LinearMap.range f.toIntLinearMap
  have hfg : L.FG := by
    rw [show L = Submodule.map f.toIntLinearMap ⊤ from LinearMap.range_eq_map _]
    exact (Module.Finite.fg_top).map _
  have ht : ∀ y : c.B, ∃ n : ℕ, 0 < n ∧ n • y ∈ L := fun y => by
    obtain ⟨n, o, hn, h⟩ := c.b.orderEmbedding_span y
    exact ⟨n, hn, ⟨o, h.symm⟩⟩
  have h1 := (lat_basis L hfg ht).1
  have h2 : Module.finrank ℤ L = Module.finrank ℤ c.D.O :=
    (LinearMap.finrank_range_of_inj (f := f.toIntLinearMap) hfi)
  rw [← h1, h2, c.D.rk]
variable {c}
structure Cx (τ : c.Tri) where
  j : c.B →+ (Fin c.D.g → ℂ)
  T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ)
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  q : ℚ
  u : RatModInt ≃+ RatModInt
  κ : (Fin c.D.N → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)
  lat : UnitarySimilitudeShimura.IsLat Γ
  rf : UnitarySimilitudeShimura.RForm Γ E
  mem : ∀ y, j y ∈ Γ ↔ y ∈ TripleIntegralLattice c τ
  all : ∀ z ∈ Γ, ∃ y, j y = z
  FormEqTwistedTrace : ∀ y y', E (j y) (j y') = (q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ)
  TwistedActionEquivariant : ∀ b y, T b (j y) = j (y * (c.b.eO b).unop)
  FormAdjoint : ∀ b z w, E (T b z) w = E z (T (star b) w)
  form : ∀ y y' : c.B,
    c.D.ψ (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y))) (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y'))) =
      u ((q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ) : RatModInt)
  κinj : Function.Injective κ
  κeq : ∀ y, T (c.D.a : c.D.O) (j y) - sC c.k c.I.φ (c.D.τ c.D.a') • j y =
    κ (star τ.v ᵥ* (c.I.ψ τ.β * c.I.ψ y))
  ker : ∀ z, T (c.D.a : c.D.O) z = sC c.k c.I.φ (c.D.τ c.D.a) • z ↔ z ∈ LinearMap.range κ
  cen : ∀ (z : c.D.Z) x, x ∈ LinearMap.range κ → T (z : c.D.O) x = sC c.k c.I.φ (c.D.τ z) • x
end TwistedShimuraGeometry.ComplexUniformization

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry.ComplexUniformization
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
export _root_.UnitaryShimuraModels.UniformisationSurjectivity (Sys Tc complexRightMul_apply bf exists_linearEquiv_complexStructure lat_basis)
variable {c : TwistedCommonSetting} {τ : c.Tri}
section
variable {S : Sys c.k c.B c.D.N} {w₀ : S.W} {ι : S.H ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
  (hι : ∀ h, ι (S.J w₀ (τ.β : c.B) τ.v h) = I • ι h)
def RightMulRingHom : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ) :=
  RingHom.mk' { toFun := fun b => Tc hι (c.b.eO b).unop
                map_one' := LinearMap.ext fun z => by
                  simp [Tc, Sys.T_one]
                map_mul' := fun a b => LinearMap.ext fun z => by
                  simp [Tc, Sys.T_mul] }
    fun a b => LinearMap.ext fun z => by
      simp [Tc, Sys.T_add]
theorem rightMulRingHom_apply (b : c.D.O) (Y : S.H) : RightMulRingHom hι b (ι Y) = ι (S.T (c.b.eO b).unop Y) := complexRightMul_apply hι _ Y
end
theorem nonempty_complexTorusOfTriple (sy : ExistsCMTypeSplitting) (la : LatticeFGAndDense) (fo : FormScaledByRational) (τ : c.Tri) : Nonempty (Cx τ) := by
  have := cz c
  have hd := c.dat.dim
  have hc := c.dat.central
  have hfq : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
  obtain ⟨S, w₀, hph, hps, hal, hPt, hrk⟩ := sy c τ
  obtain ⟨ι, hι⟩ := exists_linearEquiv_complexStructure (S.J w₀ (τ.β : c.B) τ.v) hPt.J_sq c.D.g hrk
  set e := (S.ph w₀ c.b.ξ).im with he
  obtain ⟨q, u, hq, hf⟩ := fo c τ e hPt.ne
  obtain ⟨hfg, ht, hdn⟩ := la c τ
  have hdim := rkB c
  obtain ⟨-, u₀, hu₀⟩ := lat_basis (TripleIntegralLattice c τ) hfg ht
  let j : c.B →+ (Fin c.D.g → ℂ) := (ι.toLinearMap.toAddMonoidHom).comp S.rho
  have hjv : ∀ y, j y = ι (S.rho y) := fun _ => rfl
  have hNp : 0 < c.D.N := by have := c.one_lt; omega
  have hne : Nonempty (Fin c.D.N) := ⟨⟨0, hNp⟩⟩
  have hjI : Function.Injective j := fun a b h => by
    have h1 : S.rho a = S.rho b := ι.injective h
    have h2 : S.ps w₀ a = S.ps w₀ b := congrFun h1 w₀
    exact RingHom.injective (S.ps w₀) h2
  let Γ : Submodule ℤ (Fin c.D.g → ℂ) := (TripleIntegralLattice c τ).map j.toIntLinearMap
  have hmem : ∀ y, j y ∈ Γ ↔ y ∈ TripleIntegralLattice c τ := fun y => by
    constructor
    · rintro ⟨l, hl, e1⟩
      have : l = y := hjI e1
      exact this ▸ hl
    · exact fun h => ⟨y, h, rfl⟩
  have lat : UnitarySimilitudeShimura.IsLat Γ := by
    let f : Fin (Module.finrank ℚ c.B) → (Fin c.D.g → ℂ) := fun l => j (u₀ l)
    have hLI : LinearIndependent ℝ f :=
      (S.rho_indep hd u₀).map' ι.toLinearMap (LinearEquiv.ker ι)
    have hcard : Fintype.card (Fin (Module.finrank ℚ c.B)) = Module.finrank ℝ (Fin c.D.g → ℂ) := by
      rw [Fintype.card_fin, hdim, ← hrk, ι.finrank_eq]
    have hnz : Nonempty (Fin (Module.finrank ℚ c.B)) := ⟨⟨0, by have := c.D.g_pos; omega⟩⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hLI hcard
    refine ⟨b.reindex (finCongr hdim), ?_⟩
    rw [Module.Basis.range_reindex, coe_basisOfLinearIndependentOfCardEqFinrank]
    change Submodule.map _ _ = _
    rw [← hu₀, Submodule.map_span, ← Set.range_comp]
    rfl
  let E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ :=
    (q : ℝ) • (S.RealTwistedTraceForm c.b.ξ (τ.β : c.B)).compl₁₂ ι.symm.toLinearMap ι.symm.toLinearMap
  have hE : ∀ z w, E z w = (q : ℝ) * S.RealTwistedTraceForm c.b.ξ (τ.β : c.B) (ι.symm z) (ι.symm w) := fun _ _ => rfl
  have hEj : ∀ y y', E (j y) (j y') = (q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ) := fun y y' => by
    rw [hE, hjv, hjv, ι.symm_apply_apply, ι.symm_apply_apply, S.Ef_rho_rho_eq_trB hd]
    push_cast; rfl
  have hJ : ∀ z, ι.symm (I • z) = S.J w₀ (τ.β : c.B) τ.v (ι.symm z) := fun z => by
    rw [LinearEquiv.symm_apply_eq, hι, ι.apply_symm_apply]
  have rf : UnitarySimilitudeShimura.RForm Γ E := by
    refine ⟨⟨fun v => ?_, fun v w => ?_, fun a ha b hb => ?_⟩, fun v hv => ?_⟩
    · rw [hE, hPt.Ef_self_eq_zero, mul_zero]
    · rw [hE, hE, hJ, hJ, hPt.Ef_J_invariant]
    · obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨y', hy', rfl⟩ := hb
      have h0 := (c.D.perf _).1 hy _ hy'
      have h1 := hf y y'
      rw [h0] at h1
      have h2 : (((q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ)) : RatModInt) = 0 :=
        u.injective (by rw [← h1, map_zero])
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
      refine ⟨n, ?_⟩
      change E (j y) (j y') = _
      rw [hEj, ← hn]; simp
    · have h1 := hPt.im_mul_Ef_J_self_pos (ι.symm v) (fun c' => hv (by simpa using congrArg ι c'))
      rw [hE, hJ]
      set F := S.RealTwistedTraceForm c.b.ξ (τ.β : c.B) (S.J w₀ (τ.β : c.B) τ.v (ι.symm v)) (ι.symm v)
      have h2 : 0 < (q : ℝ) * e * (e * F) := mul_pos hq h1
      have h3 : 0 < e * e := mul_self_pos.2 hPt.ne
      have h4 : (q : ℝ) * e * (e * F) = (e * e) * ((q : ℝ) * F) := by ring
      rw [h4] at h2
      exact (mul_pos_iff_of_pos_left h3).1 h2
  set a : c.k := (c.D.τ c.D.a : c.k) with ha
  set α := sC c.k c.I.φ (c.D.τ c.D.a) with hα
  have hsc : ∀ x : 𝓞 c.k, S.ph w₀ (x : c.k) = sC c.k c.I.φ x := fun x => by rw [hph]; rfl
  have hal' : ∀ w, S.ph w a = α := fun w => by rw [hal w, hsc]
  have him := alpha_im c
  have hne2 : α - conj α ≠ 0 := fun e0 => him (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 e0).symm)
  set c₀ : ℂ := (α - conj α) * (bf (S.ps w₀ (τ.β : c.B)) τ.v τ.v)⁻¹ with hc₀
  have hc0 : c₀ ≠ 0 := mul_ne_zero hne2 (inv_ne_zero hPt.v0)
  let κ : (Fin c.D.N → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ) := c₀ • hPt.kap hι
  have hκ : ∀ r, κ r = c₀ • hPt.kap hι r := fun _ => rfl
  have hT : RightMulRingHom hι (c.D.a : c.D.O) = Tc hι (algebraMap c.k c.B a) := by
    change Tc hι _ = _
    rw [c.b.orderEmbedding_center]
  have hrange : ∀ z, z ∈ LinearMap.range κ ↔ z ∈ LinearMap.range (hPt.kap hι) := fun z => by
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨c₀ • r, by rw [map_smul, hκ]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨c₀⁻¹ • r, by rw [hκ, map_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
  refine ⟨⟨j, RightMulRingHom hι, Γ, E, q, u, κ, lat, rf, hmem, ?_, ?_, ?_, ?_, hf, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · exact hEj
  · intro b y
    rw [hjv, hjv, rightMulRingHom_apply, S.T_rho]
  · intro b z w
    obtain ⟨Y, rfl⟩ := ι.surjective z
    obtain ⟨Y', rfl⟩ := ι.surjective w
    rw [rightMulRingHom_apply, rightMulRingHom_apply, hE, hE, ι.symm_apply_apply, ι.symm_apply_apply, ι.symm_apply_apply,
      ι.symm_apply_apply, Sys.Ef_T_adjoint_star, c.b.orderEquiv_star]
  · intro r r' h
    exact hPt.kap_inj hι (smul_right_injective _ hc0 h)
  · intro y
    rw [hT, alpha_conj c, hjv, hPt.complexRightMul_rho_sub hι hal' y, hκ, ← hps]
  · intro z
    rw [hT, hrange]
    exact hPt.ker_iff hι hal' him z
  · intro z x hx
    obtain ⟨r, rfl⟩ := (hrange x).1 hx
    have hz : RightMulRingHom hι (z : c.D.O) = Tc hι (algebraMap c.k c.B (c.D.τ z : c.k)) := by
      change Tc hι _ = _
      rw [c.b.orderEmbedding_center]
    rw [hz, hPt.Tc_algebraMap_kap_eq_smul hι hal', hsc]
end TwistedShimuraGeometry.ComplexUniformization

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry.ComplexUniformization
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
open AbS
variable {c : TwistedCommonSetting} {τ : c.Tri} (C : Cx τ)
variable (τ) in
def th : c.B →+ c.D.V where
  toFun y := c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y))
  map_zero' := by simp [TensorProduct.tmul_zero]
  map_add' a b := by simp [TensorProduct.tmul_add, mul_add]
theorem th_mem (y : c.B) : th τ y ∈ c.D.Λ ↔ y ∈ TripleIntegralLattice c τ := Iff.rfl
theorem th_lin (b : c.D.O) (y : c.B) : th τ (y * (c.b.eO b).unop) = b • th τ y := by
  apply c.b.eV.injective
  rw [c.b.eV_lin]
  simp only [th, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
theorem lt_stable {y : c.B} (hy : y ∈ TripleIntegralLattice c τ) (b : c.D.O) : y * (c.b.eO b).unop ∈ TripleIntegralLattice c τ := by
  rw [← th_mem, th_lin]
  exact c.D.Λ.smul_mem b hy
theorem T_mem (b : c.D.O) {z} (hz : z ∈ C.Γ) : C.T b z ∈ C.Γ := by
  obtain ⟨y, rfl⟩ := C.all z hz
  rw [C.TwistedActionEquivariant, C.mem]
  exact lt_stable ((C.mem y).1 hz) b
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem hom_uniq {T : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)} {u v : Hom X X} (hu : Un.Ind h h T u)
    (hv : Un.Ind h h T v) : u = v :=
  HeckeRelationCalculus.ptDet rigid_holds₂ u v fun x _ _ _ => by
    obtain ⟨z, rfl⟩ := Un.pt_surj h x
    rw [hu z, hv z]
theorem exists_i : ∃ i : c.D.O →+* End X, ∀ b, Un.Ind h h (C.T b) (End.h (i b)) := by
  choose φ hφ using fun b => Un.ex_hom h h (C.T b) (fun z hz => T_mem C b hz)
  have h1 : φ 1 = Hom.id X := hom_uniq C h (hφ 1) fun z => by
    rw [map_one]
    exact Subtype.ext (Category.comp_id _)
  have h2 : ∀ a b, φ (a * b) = Hom.comp (φ a) (φ b) := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.comp_app, hφ b, hφ a, map_mul]; rfl
  have h3 : ∀ a b, φ (a + b) = φ a + φ b := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.add_app, hφ a, hφ b, map_add, LinearMap.add_apply, map_add]
  exact ⟨RingHom.mk' { toFun := φ, map_one' := h1, map_mul' := h2 } h3, hφ⟩
end TwistedShimuraGeometry.ComplexUniformization

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry.ComplexUniformization
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
open AbS
variable {c : TwistedCommonSetting} {τ : c.Tri} (C : Cx τ)
theorem den (y : c.D.V) : ∃ yB : c.B, y - th τ yB ∈ c.D.Λ := by
  obtain ⟨yB, h⟩ := (latticeFGAndDense_holds c τ).2.2 (c.b.eV y)
  refine ⟨yB, ?_⟩
  rw [map_sub, AddEquiv.symm_apply_apply] at h
  exact h
theorem psi_val {y y' : c.D.V} {yB yB' : c.B} (m : ℕ) (h1 : y - th τ yB ∈ c.D.Λ) (h2 : y' - th τ yB' ∈ c.D.Λ)
    (hy : m • y ∈ c.D.Λ) (hy' : m • y' ∈ c.D.Λ) :
    c.D.ψ (m • y) y' = C.u (((m : ℚ) * (C.q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star yB * (τ.β : c.B) * yB')) : ℚ) : ℚ) : RatModInt) := by
  obtain ⟨l, rfl⟩ : ∃ l, y = th τ yB + l := ⟨y - th τ yB, by abel⟩
  obtain ⟨l', rfl⟩ : ∃ l', y' = th τ yB' + l' := ⟨y' - th τ yB', by abel⟩
  have h1' : l ∈ c.D.Λ := by simpa using h1
  have h2' : l' ∈ c.D.Λ := by simpa using h2
  have a1 : c.D.ψ (m • (th τ yB + l)) l' = 0 := (c.D.perf _).1 hy _ h2'
  have a2 : m • th τ yB' ∈ c.D.Λ := by
    have := c.D.Λ.sub_mem hy' (Submodule.smul_of_tower_mem _ m h2')
    rwa [smul_add, add_sub_cancel_right] at this
  have a3 : c.D.ψ l (m • th τ yB') = 0 := (c.D.perf _).1 h1' _ a2
  have a4 : m • c.D.ψ l (th τ yB') = 0 := by rw [← map_nsmul]; exact a3
  rw [map_add, a1, add_zero, smul_add, map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply,
    map_nsmul, AddMonoidHom.nsmul_apply, a4, add_zero]
  have := C.form yB yB'
  change c.D.ψ (th τ yB) (th τ yB') = _ at this
  rw [this, ← map_nsmul]
  congr 1
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem pt_eq_zero_iff_mem_lattice {y : c.B} : Un.pt h (C.j y) = 0 ↔ y ∈ TripleIntegralLattice c τ := by
  rw [Un.pt_zero, C.mem]
theorem exists_eta : ∃ η : c.D.V →+ X.P ℂ, ∀ y yB, y - th τ yB ∈ c.D.Λ → η y = Un.pt h (C.j yB) := by
  choose lf hlf using den (τ := τ)
  have key : ∀ yB yB', th τ yB - th τ yB' ∈ c.D.Λ → Un.pt h (C.j yB) = Un.pt h (C.j yB') := fun a b hab => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, pt_eq_zero_iff_mem_lattice, ← th_mem, map_sub]
    exact hab
  refine ⟨AddMonoidHom.mk' (fun y => Un.pt h (C.j (lf y))) fun a b => ?_, fun y yB hy => key _ _ ?_⟩
  · rw [← map_add, ← map_add]
    refine key _ _ ?_
    have := c.D.Λ.sub_mem (c.D.Λ.add_mem (hlf a) (hlf b)) (hlf (a + b))
    convert this using 1
    simp only [map_add]; abel
  · have := c.D.Λ.sub_mem hy (hlf y)
    convert this using 1
    abel
end TwistedShimuraGeometry.ComplexUniformization

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory NumberField AlgebraicGeometry
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry.ComplexUniformization
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
export _root_.UnitaryShimuraModels.UniformisationSurjectivity (exists_zeta)
open AbS
variable {c : TwistedCommonSetting} {τ : c.Tri} (C : Cx τ)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem exists_mark (i : c.D.O →+* End X) (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b))) {M : X.A.Modules}
    (hp : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg X.f X.L C.Γ e M C.E) :
    ∃ μ : Mark c.D X i M 1, ∀ y, μ.η (th τ y) = Un.pt h (C.j y) := by
  have := cz c
  obtain ⟨η, hη⟩ := exists_eta C h
  obtain ⟨ζ, ζi, hζ⟩ := exists_zeta C.u c.sg c.hsg
  have hj0 : ∀ y, η (th τ y) = Un.pt h (C.j y) := fun y => hη _ y (by simp [c.D.Λ.zero_mem])
  refine ⟨⟨η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ζ, ζi, fun m y y' hm hy hy' => ?_⟩, hj0⟩
  · obtain ⟨yB, hB⟩ := den (τ := τ) y
    have h1 : b • y - th τ (yB * (c.b.eO b).unop) ∈ c.D.Λ := by
      rw [th_lin, ← smul_sub]
      exact c.D.Λ.smul_mem b hB
    rw [hη _ _ h1, hη _ _ hB, orderActionOnPoints, hi b, C.TwistedActionEquivariant]
  · obtain ⟨yB, hB⟩ := den (τ := τ) y
    rw [hη _ _ hB, pt_eq_zero_iff_mem_lattice C h, ← th_mem]
    constructor
    · intro hh
      have := c.D.Λ.add_mem hB hh
      simpa using this
    · intro hh
      have := c.D.Λ.sub_mem hh hB
      simpa using this
  · obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hn hx
    obtain ⟨l, rfl⟩ := C.all a ha
    refine ⟨th τ ((n : ℚ)⁻¹ • l), ?_⟩
    rw [hj0]
    congr 1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e1 : l = n • ((n : ℚ)⁻¹ • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    nth_rw 2 [e1]
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · rw [one_mul] 
    obtain ⟨yB, hB⟩ := den (τ := τ) y
    obtain ⟨yB', hB'⟩ := den (τ := τ) y'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have mem : ∀ {y : c.D.V} {yB : c.B}, y - th τ yB ∈ c.D.Λ → m • y ∈ c.D.Λ → C.j (m • yB) ∈ C.Γ := fun {y yB} h1 h2 => by
      rw [C.mem, ← th_mem, map_nsmul]
      have := c.D.Λ.sub_mem h2 (Submodule.smul_of_tower_mem _ m h1)
      rwa [smul_sub, sub_sub_cancel] at this
    have pe : ∀ yB : c.B, (m : ℂ)⁻¹ • C.j (m • yB) = C.j yB := fun yB => by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm', one_smul]
    have W := Un.pair_W h hp hm (mem hB hy) (mem hB' hy')
    rw [pe, pe] at W
    rw [hη _ _ hB, hη _ _ hB', psi_val C m hB hB' hy hy', hζ]
    have e2 : C.E (C.j (m • yB)) (C.j (m • yB')) = (m : ℝ) * (m : ℝ) * C.E (C.j yB) (C.j yB') := by
      have s1 : ∀ y : c.B, C.j (m • y) = (m : ℝ) • C.j y := fun y => by
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      simp only [s1, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have e3 : c.sg * C.E (C.j (m • yB)) (C.j (m • yB')) / (m : ℝ) = c.sg *
        (((m : ℚ) * (C.q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star yB * (τ.β : c.B) * yB')) : ℚ) : ℚ) : ℝ) := by
      rw [e2, C.FormEqTwistedTrace]
      push_cast
      field_simp
    rw [e3] at W
    exact W
end TwistedShimuraGeometry.ComplexUniformization

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate MonoidalCategory
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS KottwitzCondition₂ lieD_holds IsLieDifferentialOfUniformization DifferentialInducesHom sC)
open AbS
namespace ComplexUniformization
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
variable {c : TwistedCommonSetting} {τ : c.Tri} (C : Cx τ)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem kottwitz_lieAlgebra_condition (un0 : DifferentialInducesHom) {i : c.D.O →+* End X} (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b)))
    (d : X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)) (hl : IsLieDifferentialOfUniformization d C.Γ e ℓ) :
    ∃ Dv : c.D.O →+* Module.End ℂ d.V, (∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b)) ∧
      (∀ b v, ℓ (Dv b v) = C.T b (ℓ v)) ∧ KottwitzCondition₂ c.D (sC c.k c.I.φ) X i := by
  let Dv : c.D.O →+* Module.End ℂ d.V := RingHom.mk'
    { toFun := fun b => ℓ.symm.toLinearMap ∘ₗ (C.T b) ∘ₗ ℓ.toLinearMap
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun a b => LinearMap.ext fun v => by simp }
    fun a b => LinearMap.ext fun v => by simp
  have hv : ∀ b v, ℓ (Dv b v) = C.T b (ℓ v) := fun b v => by
    change ℓ (ℓ.symm _) = _
    simp
  have hD : ∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b) := fun b => by
    obtain ⟨D, hD, -⟩ := lieD_holds ℂ c.D.g c.D.g X X d d (End.h (i b))
    have ind := Un.ind_of h h un0 hl hl hD
    have e1 := Un.Ind.uniq ind (hi b)
    have e2 : D = Dv b := LinearMap.ext fun v => by
      apply ℓ.injective
      rw [hv, ← e1]
      simp
    rwa [← e2]
  refine ⟨Dv, hD, hv, d, Dv, hD, fun z v hz => ?_, fun 𝔭 => ?_⟩
  · have h1 : ℓ v ∈ LinearMap.range C.κ := by
      rw [← C.ker, ← hv, hz, map_smul]
    apply ℓ.injective
    rw [hv, C.cen z _ h1, map_smul]
  · set K := Dv (c.D.a : c.D.O) - sC c.k c.I.φ (c.D.τ c.D.a) • (1 : Module.End ℂ d.V) with hK
    have hm : Submodule.map ℓ.toLinearMap (LinearMap.ker K) = LinearMap.range C.κ := by
      ext z
      rw [← C.ker]
      constructor
      · rintro ⟨v, hv', rfl⟩
        have : Dv (c.D.a : c.D.O) v = sC c.k c.I.φ (c.D.τ c.D.a) • v := by
          have := LinearMap.mem_ker.1 hv'
          simpa [hK, sub_eq_zero] using this
        change C.T _ (ℓ v) = _ • ℓ v
        rw [← hv, this, map_smul]
      · intro hz
        refine ⟨ℓ.symm z, ?_, by simp⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hK]
        apply ℓ.injective
        simp [hv, hz]
    rw [Module.rankAtStalk_eq_finrank_of_free]
    have h1 := LinearEquiv.finrank_map_eq ℓ (LinearMap.ker K)
    rw [← h1]
    change Module.finrank ℂ (Submodule.map ℓ.toLinearMap (LinearMap.ker K)) = _
    rw [hm, LinearMap.finrank_range_of_inj C.κinj, Module.finrank_fin_fun]
end ComplexUniformization
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate MonoidalCategory
open Matrix Complex
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds clCalc_of_bcEx KEq lieEx_holds Pos root_holds₃ Ros rosatiCalculus_of_clCalc DifferentialInducesHom rosatiOfAdjointForm_holds tp)
open AbS
namespace ComplexUniformization
open _root_.UnitaryShimuraModels.UniformisationSurjectivity
section
variable {g : ℕ} {X : AbS ℂ g}
end
end ComplexUniformization
theorem uniformisationSurjective_holds₂ (un0 : DifferentialInducesHom) : UniformisationSurjective₂ := by
  intro c τ
  obtain ⟨C⟩ := ComplexUniformization.nonempty_complexTorusOfTriple existsCMTypeSplitting_holds latticeFGAndDense_holds formScaledByRational_holds τ
  obtain ⟨A, f, Lg, e, m, 𝓛, hU, hm, hI, hV, hP⟩ := c.un2 c.D.g C.Γ C.E C.lat C.rf
  let X : AbS ℂ c.D.g := ⟨A, f, Lg, hU.comm, hU.ab, hU.dim⟩
  have h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e := hU
  obtain ⟨i, hi⟩ := ComplexUniformization.exists_i C h
  have RT := root_holds₃ ℂ c.D.g X
  have CC := clCalc_of_bcEx bcEx_holds ℂ c.D.g c.D.g X X
  have hsg := c.hsg
  have hK𝓛 : ∀ x : X.P ℂ, m • x = 0 → MemPolarisationKernel X 𝓛 x := fun x hx => by
    rw [Lvc.mem_polarisationKernel_iff_weilPairing hI hm hx]
    intro x' hx'
    obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hm hx
    obtain ⟨b, hb, rfl⟩ := Un.tors_pt h hm hx'
    have W := Un.pair_W h hP hm ha hb
    obtain ⟨n, hn⟩ := C.rf.1.int a ha b hb
    have e1 : c.sg * ((m : ℝ) • C.E) a b / (m : ℝ) = ((c.sg * n : ℝ)) := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hn, smul_eq_mul]
      field_simp
    rw [e1] at W
    have e2 : exp (2 * Real.pi * I * ((c.sg * n : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      rcases hsg with e0 | e0
      · exact ⟨n, by rw [e0]; push_cast; ring⟩
      · exact ⟨-n, by rw [e0]; push_cast; ring⟩
    rwa [e2] at W
  obtain ⟨M₀, hM₀, hS⟩ := RT.1 𝓛 m hI hm hK𝓛
  obtain ⟨E₀, -, hP₀, -⟩ := c.un1 f Lg c.D.g C.Γ e hU M₀ hM₀
  have hE₀ : E₀ = C.E := by
    have cl : SameCl X (tp M₀ m) (tp 𝓛 1) :=
      UniformisationSurjectivity.sc_symm (RosatiCalculusLemmas.inv_tensorPower hI 1) (RosatiCalculusLemmas.inv_tensorPower hM₀ m)
        (UniformisationSurjectivity.sc_trans (RosatiCalculusLemmas.inv_tensorPower hI 1) hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) (UniformisationSurjectivity.sameCl_tensorPower_one hI) hS)
    have key := Un.form_of_cl h hsg hI hM₀ hP hP₀ one_pos hm cl
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine LinearMap.ext₂ fun z w => ?_
    have e1 := key z w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at e1
    simp only [Nat.cast_one, one_mul] at e1
    exact mul_left_cancel₀ this e1
  subst hE₀
  have hRos₀ : Ros X i M₀ := rosatiOfAdjointForm_holds c.D.g X C.Γ e h c.sg M₀ _ c.D.O i (fun b => C.T b) hsg hM₀ hP₀ hi C.FormAdjoint
  obtain ⟨μ₀, -⟩ := ComplexUniformization.exists_mark C h i hi hP₀
  have hKeq₀ : KEq X M₀ 1 := by
    obtain ⟨ζ, ζi, hw⟩ := μ₀.weil
    exact RT.2.1 M₀ 1 hM₀ one_pos (LevelGroupActionPolarization.pairingPolarisationKernel_holds _ c.D ℂ X M₀ μ₀.η 1 ζ one_pos hM₀ μ₀.ker μ₀.surj ζi hw)
  have RC := rosatiCalculus_of_clCalc (clCalc_of_bcEx bcEx_holds) ℂ c.D.g X c.D.O i
  obtain ⟨M, hM, hSM, hN⟩ := (RC.2.2.2.2 (c.D.a : c.D.O) c.D.t₀ c.D.a.2 c.D.odd c.D.a_tr).2.2 M₀ hM₀ hRos₀
  have hRos : Ros X i M := RC.1 M₀ M hM₀ hM hSM hRos₀
  have hKeq : KEq X M 1 := fun T _ _ x => by
    rw [← hKeq₀ T x]
    exact (CC.2.2.2.2.2.2.1 M₀ M hM₀ hM hSM T x).symm
  have hPM : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg X.f X.L C.Γ e M C.E := fun n hn a ha b hb => by
    have W := Un.pair_W h hP₀ hn ha hb
    have W' := LevelGroupActionPolarization.pairCl_holds ℂ c.D.g X M₀ M n _ _ _ hM₀ hM hSM hn (Un.pt_tors h hn ha) (Un.pt_tors h hn hb) W
    rw [Un.pt_eq, Un.pt_eq] at W'
    exact W'
  have hS' : SameCl X 𝓛 (tp M m) :=
    UniformisationSurjectivity.sc_trans hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) (RosatiCalculusLemmas.inv_tensorPower hM m) hS ((CC.2.2.2.1 M₀ M m hM₀ hM hm).2 hSM)
  have hK𝓛e : KEq X 𝓛 m := fun T _ _ x => by
    rw [CC.2.2.2.2.2.2.1 𝓛 (tp M₀ m) hI (RosatiCalculusLemmas.inv_tensorPower hM₀ m) hS T x,
      CC.2.2.2.2.2.2.2.1 M₀ m hM₀ T x, hKeq₀ T, one_smul]
  have hPos : Pos X M := (RT.2.2 𝓛 M m m hI hM hm hm hK𝓛e hS').1 fun k _ _ sk =>
    GoodReductionJacobian.AbelianSchemePropertyBundle.geomFibreH0Finrank_pos_of_closedImmersionBySections X.f X.bundle 𝓛 hI hV k sk
  obtain ⟨μ, hμ⟩ := ComplexUniformization.exists_mark C h i hi hPM
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ c.D.g X
  obtain ⟨ℓ, hl⟩ := un0.1 c.D.g X d C.Γ e h
  obtain ⟨Dv, hD, hv, hK⟩ := ComplexUniformization.kottwitz_lieAlgebra_condition C h un0 hi d ℓ hl
  refine ⟨{ X := X, i := i, L := M, inv := hM, ker := hKeq, nrm := hN, ros := hRos, pos := hPos, kott := hK, μ := μ },
    C.Γ, e, d, ℓ, Dv (c.D.a : c.D.O), C.j, C.E, C.q, C.κ, h, hl, hD _, C.mem, C.all, fun y => ?_, C.rf, hPM, C.FormEqTwistedTrace,
    C.κinj, fun y => ?_⟩
  · have := hμ y
    change (μ.η (ComplexUniformization.th τ y)).1 = _
    rw [this, Un.pt_val]
  · rw [hv, LinearEquiv.apply_symm_apply]
    exact C.κeq y
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
