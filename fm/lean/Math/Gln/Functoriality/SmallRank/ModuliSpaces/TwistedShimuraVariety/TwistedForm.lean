import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Topology
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Form
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.FiniteLevels
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
structure AdelicConjHermitianUnit (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [StarRing B]
    extends AdConj E where
  b0 : Bˣ
  herm : star (b0 : B) = b0
instance {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [StarRing B] :
    CoeOut (AdelicConjHermitianUnit E B) (AdConj E) := ⟨AdelicConjHermitianUnit.toAdConj⟩
structure PositiveInvolutionDivisionAlgebra {E : Type} [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B]
    [StarRing B] (n : ℕ) (S : Finset (Pl E)) : Prop where
  central : Algebra.IsCentral E B
  dim : Module.finrank E B = n ^ 2
  ne : S.Nonempty
  spl : ∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S
  split : ∀ w ∉ S, Nonempty (LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w))
  div : ∀ w ∈ S, ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x
  definite : ∀ φ : E →+* ℂ, ∃ ψ : B →+* Matrix (Fin n) (Fin n) ℂ,
    (∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) ∧ ∀ b, ψ (star b) = (ψ b)ᴴ
section
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] (C : AdelicConjHermitianUnit k B)
def st (x : B) : B := (C.b0⁻¹ : Bˣ) * star x * C.b0
theorem herm_inv : star ((C.b0⁻¹ : Bˣ) : B) = (C.b0⁻¹ : Bˣ) := by
  rw [Units.val_inv_eq_inv_val, star_inv₀, C.herm]
theorem st_st (x : B) : st C (st C x) = x := by
  simp only [st, star_mul, C.herm, herm_inv, star_star]
  simp
theorem st_mul (x y : B) : st C (x * y) = st C y * st C x := by simp [st, mul_assoc]
theorem st_add (x y : B) : st C (x + y) = st C x + st C y := by simp [st, mul_add, add_mul]
theorem st_smul (a : k) (x : B) : st C (a • x) = star a • st C x := by simp [st]
theorem st_one : st C 1 = 1 := by simp [st]
theorem st_b0 : st C (C.b0 : B) = C.b0 := by simp [st, C.herm]
@[reducible] def twistedAdjointStarRing : StarRing B where
  star := st C
  star_involutive := st_st C
  star_mul := st_mul C
  star_add := st_add C
theorem smT : @StarModule k B _ (twistedAdjointStarRing C).toStar _ := @StarModule.mk k B _ (twistedAdjointStarRing C).toStar _ (st_smul C)
abbrev dg : Ad k ⊗[k] B →ₛₗ[starRingEnd k] Ad k ⊗[k] B := @dag k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ _ _ (adc C)
abbrev GAt : Type := @FiniteAdelicUnitaryGroup₄ k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) C
abbrev Gvt (w : Pl k) : Subgroup (GAt C) := @LocalUnitarySubgroup₂ k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) C w
abbrev twistedLocalAdjoint {w u : Pl k} (h : conjPlace k w = u) := @localDagger k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) C w u h
abbrev twistedProjAtPlace (w : Pl k) := @prG k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) C w
abbrev twistedIotaAtPlace (w : Pl k) := @splitPlaceAdelicElement k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) C w
def bA : (Ad k ⊗[k] B)ˣ := UnitaryTraceComparison.rationalToFiniteAdelicUnits C.b0
theorem bA_val_eq_one_tmul : (bA C).val = 1 ⊗ₜ[k] (C.b0 : B) := rfl
theorem bA_inv_val_eq_one_tmul : (bA C)⁻¹.val = 1 ⊗ₜ[k] ((C.b0⁻¹ : Bˣ) : B) := rfl
theorem dg_apply_tmul (a : Ad k) (b : B) : dg C (a ⊗ₜ b) = C.c a ⊗ₜ st C b := rfl
theorem twistedAdjoint_eq (x : Ad k ⊗[k] B) : dg C x = (bA C)⁻¹.val * dag B (adc C) x * (bA C).val := by
  induction x with
  | zero => simp
  | add x y h h' => simp only [map_add, h, h', mul_add, add_mul]
  | tmul a b => rw [dg_apply_tmul, dagger_tmul₂, bA_val_eq_one_tmul, bA_inv_val_eq_one_tmul]; simp [st, adc]
theorem dag_mul_b0_eq_b0_mul_dg (x : Ad k ⊗[k] B) :
    dag B (adc C) x * (1 ⊗ₜ[k] (C.b0 : B)) = (1 ⊗ₜ[k] (C.b0 : B)) * dg C x := by
  rw [twistedAdjoint_eq, ← bA_val_eq_one_tmul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
theorem dag_one_tmul_b0 : dag B (adc C) (1 ⊗ₜ[k] (C.b0 : B)) = 1 ⊗ₜ[k] (C.b0 : B) := by
  rw [dagger_tmul₂, C.herm, map_one]
theorem twistedAdjoint_mul (x y : Ad k ⊗[k] B) : dg C (x * y) = dg C y * dg C x := @adjointInvolution_mul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ _ _ (adc C) x y
theorem twistedAdjoint_one : dg C 1 = 1 := @dagger_one k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ _ _ (adc C)
theorem twistedAdjoint_twistedAdjoint (x : Ad k ⊗[k] B) : dg C (dg C x) = x := by
  induction x with
  | zero => simp
  | add x y h h' => simp only [map_add, h, h']
  | tmul a b => rw [dg_apply_tmul, dg_apply_tmul, C.invol, st_st]
theorem twistedAdjoint_smul (a : Ad k) (x : Ad k ⊗[k] B) : dg C (a • x) = C.c a • dg C x := by
  induction x with
  | zero => simp
  | add x y h h' => simp only [smul_add, map_add, h, h']
  | tmul a' b => rw [TensorProduct.smul_tmul', dg_apply_tmul, dg_apply_tmul, TensorProduct.smul_tmul']; simp
theorem twistedAdjoint_tmul_one (a : Ad k) : dg C (a ⊗ₜ[k] (1 : B)) = C.c a ⊗ₜ[k] (1 : B) := by rw [dg_apply_tmul, st_one]
variable [FiniteDimensional k B]
theorem mem_U_t : type_of% (@mem_U k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @mem_U k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem mem_localGroup_twisted : type_of% (@mem_localUnitarySubgroup_iff₂ k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @mem_localUnitarySubgroup_iff₂ k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem pr_dag_twisted : type_of% (@pr_dagger_eq_localDagger k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @pr_dagger_eq_localDagger k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localDagger_one_t : type_of% (@localDagger_one k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @localDagger_one k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localDagger_tmul_t : type_of% (@localDagger_tmul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @localDagger_tmul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localDagger_mul_t : type_of% (@localDagger_mul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @localDagger_mul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem exists_iota_t : type_of% (@exists_iota k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @exists_iota k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localInclusion_ne_twisted : type_of% (@localComponent_splitPlaceAdelicElement_of_ne k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @localComponent_splitPlaceAdelicElement_of_ne k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localInclusion_group_twisted : type_of% (@exists_unitary_eq_splitPlaceAdelicElement k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @exists_unitary_eq_splitPlaceAdelicElement k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localInclusion_self_twisted : type_of% (@localComponent_splitPlaceAdelicElement_self k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @localComponent_splitPlaceAdelicElement_self k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localGroup_ext_twisted : type_of% (@localUnitarySubgroup_ext k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @localUnitarySubgroup_ext k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem localProjection_val_twisted : type_of% (@coe_unitaryComponent k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @coe_unitaryComponent k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem cont_groupAlgebraAdjoint_t : type_of% (@cont_groupAlgebraAdjoint k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @cont_groupAlgebraAdjoint k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem rat_t : type_of% (@dagger_one_tmul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @dagger_one_tmul k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
theorem G_ext_t : type_of% (@G_ext k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C) := @G_ext k _ _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C
end
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura (RationalFiniteAdeles cen)
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] (C : AdelicConjHermitianUnit E B)
def Sim (β : B) (x : UnitaryTraceComparison.FiniteAdelicUnits E B) (ν : (RationalFiniteAdeles E)ˣ) : Prop :=
  dag B (adc C) x.val * (1 ⊗ₜ[E] β) * x.val = ((ν : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (C.b0 : B)
theorem Sim.mul {C : AdelicConjHermitianUnit E B} {β : B} {x g : UnitaryTraceComparison.FiniteAdelicUnits E B} {a b : (RationalFiniteAdeles E)ˣ} (ha : Sim C β x a)
    (hb : Sim C (C.b0 : B) g b) : Sim C β (x * g) (a * b) := by
  simp only [Sim, Units.val_mul, adjointInvolution_mul] at *
  have e : ∀ (z : Ad E) (y : B), z ⊗ₜ[E] y = (z ⊗ₜ[E] (1 : B)) * (1 ⊗ₜ[E] y) := fun z y => by simp
  calc _ = dag B (adc C) g.val * (dag B (adc C) x.val * (1 ⊗ₜ[E] β) * x.val) * g.val := by simp only [mul_assoc]
    _ = (((a : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)) * (dag B (adc C) g.val * (1 ⊗ₜ[E] (C.b0 : B)) * g.val) := by
      rw [ha, e, ← mul_assoc, ← cen]; simp only [mul_assoc]
    _ = _ := by rw [hb]; simp
theorem Sim.one : Sim C (C.b0 : B) 1 1 := by simp [Sim, dagger_one]
theorem Sim.inv {C : AdelicConjHermitianUnit E B} {g : UnitaryTraceComparison.FiniteAdelicUnits E B} {a : (RationalFiniteAdeles E)ˣ} (ha : Sim C (C.b0 : B) g a) :
    Sim C (C.b0 : B) g⁻¹ a⁻¹ := by
  simp only [Sim] at *
  have h1 : dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val * dag B (adc C) g.val = 1 := by
    rw [← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have h2 : (((a⁻¹ : (RationalFiniteAdeles E)ˣ) : RationalFiniteAdeles E) : Ad E) * ((a : RationalFiniteAdeles E) : Ad E) = 1 := by
    rw [← Subring.coe_mul, Units.inv_mul]; rfl
  have h3 : (1 ⊗ₜ[E] (C.b0 : B) : Ad E ⊗[E] B) =
      ((((a⁻¹ : (RationalFiniteAdeles E)ˣ) : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)) * (((a : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (C.b0 : B)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, h2, one_mul]
  calc _ = ((((a⁻¹ : (RationalFiniteAdeles E)ˣ) : RationalFiniteAdeles E) : Ad E) ⊗ₜ[E] (1 : B)) * ((dag B (adc C) (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val *
        dag B (adc C) g.val) * (1 ⊗ₜ[E] (C.b0 : B)) * (g.val * (g⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits E B).val)) := by
        conv_lhs => rw [h3, ← ha, ← mul_assoc, ← cen]
        simp only [mul_assoc]
    _ = _ := by rw [h1, Units.mul_inv]; simp
variable (B) in
def GUs : Subgroup (UnitaryTraceComparison.FiniteAdelicUnits E B) where
  carrier := {g | ∃ ν, Sim C (C.b0 : B) g ν}
  one_mem' := ⟨1, Sim.one C⟩
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, ha.mul hb⟩
  inv_mem' := fun ⟨_, ha⟩ => ⟨_, ha.inv⟩
variable (B) in
abbrev TwistedUnitarySimilitudeGroup : Type := GUs B C
end
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {C : AdelicConjHermitianUnit k B}
theorem auxiliary_characterisation {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (RationalFiniteAdeles k)ˣ} :
    Sim C (C.b0 : B) x ν ↔ dg C x.val * x.val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
  have e : ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (C.b0 : B) = (bA C).val * (((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) := by
    rw [bA_val_eq_one_tmul]; simp
  rw [Sim, dag_mul_b0_eq_b0_mul_dg, e, ← bA_val_eq_one_tmul, mul_assoc, Units.mul_right_inj]
end TwistedShimuraCohomology
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura (RationalFiniteAdeles cen IsIntegralLocalMatrix₂ qw IsArch Inf Opp Base Unr SplitE Far SmallScheme₃ Sp SP IsFiniteEtale Pts LocalizedIntegers spectrumMap₂ IntegralCorrespondence Over ClosureValuationRing bc)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} (C : AdelicConjHermitianUnit k B)
structure Tri (I : Inf k B N) where
  β : Bˣ
  v : Fin N → ℂ
  x : UnitaryTraceComparison.FiniteAdelicUnits k B
  herm : star (β : B) = β
  line : 0 < (star v ⬝ᵥ (I.ψ β *ᵥ v)).re
  perp : ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (I.ψ β *ᵥ y) = 0 → (star y ⬝ᵥ (I.ψ β *ᵥ y)).re < 0
  defn : ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), IsArch φ ψ →
    InfinitePlace.mk φ ≠ InfinitePlace.mk (I.φ.comp (algebraMap k Qb)) → (ψ β).PosDef
  sim : ∃ ν, Sim C (β : B) x ν
variable {C} {I : Inf k B N}
def Tri.Hom (τ τ' : Tri C I) (γ : Bˣ) (lam : ℂ) (δ : UnitaryTraceComparison.FiniteAdelicUnits k B) : Prop :=
  (∃ c : ℚ, 0 < c ∧ (τ.β : B) = algebraMap k B c * (star (γ : B) * τ'.β * γ)) ∧
    I.ψ γ *ᵥ τ.v = lam • τ'.v ∧ UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x = τ'.x * δ
def cw {w : Pl k} (ψ : Spl B N w) (δ : TwistedUnitarySimilitudeGroup B C) : Matrix (Fin N) (Fin N) (Ew k w) :=
  ψ (pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val)
def IsTwistedLocalAtPlace (w : Pl k) (δ : TwistedUnitarySimilitudeGroup B C) : Prop := ∃ g ∈ Gvt C w, (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B) = δ.1
def Opp (E₀ : Fld) (w u : Pl k) : Prop := (∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ w.asIdeal ∧ (p : 𝓞 k) ∈ u.asIdeal) ∧
  ∃ x ∈ w.asIdeal, ((x : k) : Qb) ∈ E₀ ∧ x ∉ u.asIdeal
def IsTwistedOppositeCentral (E₀ : Fld) (w : Pl k) (a : ℚ) (δ : TwistedUnitarySimilitudeGroup B C) : Prop := ∃ z : Ad k, (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = z ⊗ₜ[k] 1 ∧
  ∀ u : Pl k, z u = if Opp E₀ w u then (a : Ew k u) else 1
def GoodAt (E₀ : Fld) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {w : Pl k} (ψ : Spl B N w) : Prop :=
  (∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) ∧ (∀ δ, IsTwistedLocalAtPlace w δ → IsIntegralLocalMatrix₂ (cw ψ δ) → IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → δ ∈ K) ∧
  ∀ (a : ℚ) δ, Valued.v (a : Ew k w) = 1 → IsTwistedOppositeCentral E₀ w a δ → δ ∈ K
section
variable [NeZero N] {w : Pl k} (ψ : Spl B N w)
def InP (δ : TwistedUnitarySimilitudeGroup B C) : Prop := ∀ i, i ≠ 0 → cw ψ δ i 0 = 0
def TwistedActsTriviallyOnIgusa (E₀ : Fld) (δ : TwistedUnitarySimilitudeGroup B C) : Prop := InP ψ δ ∧ Valued.v (cw ψ δ 0 0) = 1 ∧
  (∀ i j, i ≠ 0 → j ≠ 0 → cw ψ δ i j = if i = j then 1 else 0) ∧
  (∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) ∧
  ∃ ν, Sim C (C.b0 : B) δ.1 ν ∧ Valued.v (((ν : RationalFiniteAdeles k) : Ad k) w) = 1
def Slope (δ : TwistedUnitarySimilitudeGroup B C) : Prop := InP ψ δ ∧
  ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (cw ψ δ i j) < Valued.v (cw ψ δ 0 0)
end
variable (C I) in
structure Tower where
  sm : Subgroup (TwistedUnitarySimilitudeGroup B C) → Prop
  small_isOpen_isCompact : ∀ K, sm K → IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)) ∧ IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C))
  sm_conj : ∀ K g, sm K → sm (K.map (MulAut.conj g).toMonoidHom)
  small_cofinal : ∀ K (U : Subgroup (TwistedUnitarySimilitudeGroup B C)), sm K → IsOpen (U : Set (TwistedUnitarySimilitudeGroup B C)) →
    ∃ K' ≤ K ⊓ U, sm K' ∧ ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K'
  S : Subgroup (TwistedUnitarySimilitudeGroup B C) → SmallScheme₃
  f : ∀ K, S K ⟶ Sp k
  sp : ∀ K, sm K → SP (N - 1) (f K)
  t : ∀ (g : TwistedUnitarySimilitudeGroup B C) K' K, sm K' → sm K → (∀ a ∈ K', g⁻¹ * a * g ∈ K) → (S K' ⟶ S K)
  t_over : ∀ g K' K h₁ h₂ h₃, t g K' K h₁ h₂ h₃ ≫ f K = f K'
  transition_finiteEtale₂ : ∀ g K' K h₁ h₂ h₃, IsFiniteEtale (t g K' K h₁ h₂ h₃)
  t_comp : ∀ g h K'' K' K h₀ h₁ h₂ h₃ h₄ h₅,
    t g K'' K' h₀ h₁ h₃ ≫ t h K' K h₁ h₂ h₄ = t (g * h) K'' K h₀ h₂ h₅
  t_mem : ∀ g K h₁ h₃, g ∈ K → t g K K h₁ h₁ h₃ = 𝟙 _
  Pt : Type
  act : Pt → TwistedUnitarySimilitudeGroup B C → Pt
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act p (g * h) = act (act p g) h
  pt : ∀ K, Pt → Pts (f K) (algebraMap k Qb)
  pt_surj : ∀ K, sm K → Function.Surjective (pt K)
  pt_eq : ∀ K p p', sm K → (pt K p = pt K p' ↔ ∃ a ∈ K, p' = act p a)
  pt_free : ∀ K p a, sm K → a ∈ K → act p a = p → a = 1
  pt_t : ∀ g K' K h₁ h₂ h₃ p, (pt K' p).1 ≫ t g K' K h₁ h₂ h₃ = (pt K (act p g)).1
  Un : Pt → Tri C I → Prop
  un_ex : ∀ p, ∃ τ, Un p τ
  un_iff : ∀ p τ p' τ' (δ : TwistedUnitarySimilitudeGroup B C), Un p τ → Un p' τ' →
    (p = act p' δ ↔ ∃ γ lam, τ.Hom τ' γ lam δ.1)
  hom_property : ∀ p τ τ' γ lam, Un p τ → τ.Hom τ' γ lam 1 → Un p τ'
  cmPoint_algebraic : ∀ (τ : Tri C I) γ lam δ, τ.Hom τ γ lam δ → (minpoly k (γ : B)).natDegree = N → ∃ p, Un p τ
structure Model [NeZero N] (T : Tower C I) (E₀ : Fld) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {w : Pl k}
    (ψ : Spl B N w) where
  X : SmallScheme₃
  f : X ⟶ Sp (LocalizedIntegers w)
  sp : SP (N - 1) f
  j : T.S K ⟶ X
  pb : IsPullback j (T.f K) f (spectrumMap₂ (LocalizedIntegers.toK w))
  corr : ∀ g K' h₁ h₂ h₃ h₄, ∃ (c : IntegralCorrespondence f) (j' : T.S K' ⟶ c.C),
    IsPullback j' (T.f K') c.g (spectrumMap₂ (LocalizedIntegers.toK w)) ∧ j' ≫ c.c₂ = T.t 1 K' K h₁ h₂ h₃ ≫ j ∧
      j' ≫ c.c₁ = T.t g K' K h₁ h₂ h₄ ≫ j
  red : (v : Over k w) → T.Pt → Pts f v.toRes
  red_spec : ∀ (v : Over k w) p (x : Pts f (LocalizedIntegers.toQ w)), x.1 = (T.pt K p).1 ≫ j → v.Red x (red v p)
  red_surj : ∀ v, Function.Surjective (red v)
  W : Over k w → T.Pt → Submodule (Ew k w) (Fin N → Ew k w)
  W_act : ∀ v p δ, W v (T.act p δ) = (W v p).comap (cw ψ δ).mulVecLin
  W_ne : ∀ v p, W v p ≠ ⊥
  W_red : ∀ v p p', red v p = red v p' →
    Module.finrank (Ew k w) (W v p) = Module.finrank (Ew k w) (W v p')
  frob : ∀ (v : Over k w) p δ c (a : ℕ), IsTwistedLocalAtPlace w δ → IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) →
    (∀ y : Fin N → Ew k w, (∀ i, Valued.v (y i) ≤ 1) → ∃ y' : Fin N → Ew k w, (∀ i, Valued.v (y' i) ≤ 1) ∧
      cw ψ δ *ᵥ y - y' ∈ W v p) → Valued.v (cw ψ δ).det = WithZero.exp (a : ℤ) →
    IsTwistedOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c → v.Fr a (red v p) (red v (T.act p (δ * c)))
  Ig : Over k w → T.Pt → T.Pt → Prop
  igusa_standard_line : ∀ v p p', Ig v p p' → W v p = Submodule.span _ {Pi.single 0 1} ∧ W v p' = W v p
  ig_N : ∀ v p δ, W v p = Submodule.span _ {Pi.single 0 1} → TwistedActsTriviallyOnIgusa ψ E₀ δ → Ig v p (T.act p δ)
  ig_symm : ∀ v p p', Ig v p p' → Ig v p' p
  ig_trans : ∀ v p p' p'', Ig v p p' → Ig v p' p'' → Ig v p p''
  ig_act : ∀ v p p' δ, Ig v p p' → InP ψ δ → Ig v (T.act p δ) (T.act p' δ)
  ig_red : ∀ v p p', Ig v p p → Ig v p' p' →
    (red v p = red v p' ↔ ∃ a ∈ K, InP ψ a ∧ Ig v (T.act p a) p')
  ig_free : ∀ v p a, a ∈ K → Ig v p (T.act p a) → TwistedActsTriviallyOnIgusa ψ E₀ a
  lift : ∀ v p δ, Slope ψ δ → Ig v p (T.act p δ) →
    ∃ p' n, Ig v p p' ∧ TwistedActsTriviallyOnIgusa ψ E₀ n ∧ T.act p' (δ * n) = p'
  lift_uniq : ∀ v p p' δ n n', Slope ψ δ → Ig v p p' → TwistedActsTriviallyOnIgusa ψ E₀ n → TwistedActsTriviallyOnIgusa ψ E₀ n' →
    T.act p (δ * n) = p → T.act p' (δ * n') = p' → ∃ m, TwistedActsTriviallyOnIgusa ψ E₀ m ∧ p' = T.act p m
  lie : ∀ (v : Over k w) p (τ : Tri C I) γ (lam : Qb) (δ : TwistedUnitarySimilitudeGroup B C), T.Un p τ → τ.Hom τ γ (I.φ lam) δ.1 → Slope ψ δ →
    (W v p = Submodule.span _ {Pi.single 0 1} ↔ ∀ a : k,
      Valued.v (algebraMap k (Ew k w) a) = Valued.v (cw ψ δ 0 0) → ∃ u : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u)
def Model.Aff [NeZero N] {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w}
    (M : Model T E₀ K ψ) : Prop := ∀ v : Over k w, ∃ U : M.X.Opens, IsAffine (bc (U.ι ≫ M.f) v.toRes) ∧
  ∀ p, ¬ (⊤ ≤ (M.red v p).1 ⁻¹ᵁ U) → 2 ≤ Module.finrank (Ew k w) (M.W v p)
def ShVar : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B)
  (S : Finset (Pl k)), Base k E₀ → 1 < N → PositiveInvolutionDivisionAlgebra B N S → ∀ I : Inf k B N, ∃ T : Tower C I,
  (∀ (w : Pl k) (ψ : Spl B N w) (K₁ : Subgroup (TwistedUnitarySimilitudeGroup B C)), SplitE E₀ w → Far S w →
    IsOpen (K₁ : Set (TwistedUnitarySimilitudeGroup B C)) → IsCompact (K₁ : Set (TwistedUnitarySimilitudeGroup B C)) → GoodAt E₀ K₁ ψ →
    ∃ K ≤ K₁, T.sm K ∧ GoodAt E₀ K ψ ∧ Nonempty (Model T E₀ K ψ)) ∧
  ∀ K, T.sm K → (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, SplitE E₀ w → GoodAt E₀ K ψ →
      Nonempty (Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, SplitE E₀ w ∧ GoodAt E₀ K ψ ∧
      ∃ M : Model T E₀ K ψ, M.Aff
end TwistedShimuraCohomology
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura (RationalFiniteAdeles cen IsIntegralLocalMatrix₂ qw IsArch Inf Opp Base Unr SplitE Far SmallScheme₃ Sp SP IsFiniteEtale Pts LocalizedIntegers spectrumMap₂ IntegralCorrespondence Over ClosureValuationRing bc HFn hk conv subgroupFixedVectors trOn rt DoubleCosetFunctions GLw KOs
  VanishesOnLatticeClassesMod HeckeIndicator₂ EigV IsResultantHeckeFunction IsSubquotientOfBaseChange Coh WeilCoh CrisBox HasFrobeniusCharpoly)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : Inf k B N}
variable (B C) in
def Del : Subgroup (TwistedUnitarySimilitudeGroup B C) := ((UnitaryTraceComparison.rationalToFiniteAdelicUnits (E := k) (B := B)).range).subgroupOf (GUs B C)
def cwG {w : Pl k} (ψ : Spl B N w) : TwistedUnitarySimilitudeGroup B C →* GLw w N :=
  (Units.map ψ.toRingEquiv.toRingHom.toMonoidHom).comp ((UnitaryTraceComparison.prF w).comp (GUs B C).subtype)
def upW (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {w : Pl k} (ψ : Spl B N w) (D : GLw w N → ℤ) (δ : TwistedUnitarySimilitudeGroup B C) : ℤ :=
  if ∃ a, IsTwistedLocalAtPlace w a ∧ a⁻¹ * δ ∈ K then D (cwG ψ δ) else 0
section
variable [NeZero N] (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {w : Pl k} (ψ : Spl B N w)
def MM : Subgroup (TwistedUnitarySimilitudeGroup B C) := Subgroup.closure {δ | InP ψ δ ∧ ∀ j, j ≠ 0 → cw ψ δ 0 j = 0}
def IsUni (n : TwistedUnitarySimilitudeGroup B C) : Prop := IsTwistedLocalAtPlace w n ∧ ∀ i j, i ≠ 0 ∨ j = 0 → cw ψ n i j = if i = j then 1 else 0
def TwistedLineStabiliser : Subgroup (TwistedUnitarySimilitudeGroup B C) := Subgroup.closure {a | a ∈ K ∧ ∀ i, i ≠ 0 → Valued.v (cw ψ a i 0) < 1}
def ct (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (m : MM (C := C) ψ) : ℤ :=
  ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, if ∃ n, IsUni ψ n ∧ ((n * m.1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ then φ δ.out else 0
def IsTwistedUOperatorElement (E₀ : Fld) (r : ℕ) (u : MM (C := C) ψ) (c : TwistedUnitarySimilitudeGroup B C) : Prop := IsTwistedOppositeCentral E₀ w (((qw w : ℚ) ^ r)⁻¹) c ∧
  IsTwistedLocalAtPlace w (u.1 * c⁻¹) ∧ Valued.v (cw ψ u.1 0 0) = WithZero.exp (r : ℤ) ∧
  ∀ i j, i ≠ 0 → j ≠ 0 → cw ψ u.1 i j = if i = j then 1 else 0
structure Ext (f : MM (C := C) ψ → ℤ) (F : TwistedUnitarySimilitudeGroup B C → ℤ) : Prop where
  hf : HFn (K.subgroupOf (MM ψ)) f
  sl : ∀ m, f m ≠ 0 → Slope ψ m.1
  hF : HFn (TwistedLineStabiliser K ψ) F
  res : ∀ m : MM ψ, Slope ψ m.1 → F m.1 = f m
  supp : ∀ g, F g ≠ 0 → ∃ a ∈ TwistedLineStabiliser K ψ, ∃ b ∈ TwistedLineStabiliser K ψ, ∃ m : MM ψ, Slope ψ m.1 ∧ g = a * m.1 * b
end
section
variable [NeZero N] {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w)
def Model.Kills (φ : TwistedUnitarySimilitudeGroup B C → ℤ) : Prop := ∀ p, 2 ≤ Module.finrank (Ew k w) (M.W v p) → ∀ z,
  (∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, if M.red v (T.act p δ.out) = z then φ δ.out else 0) = 0
def Model.fix (φ : TwistedUnitarySimilitudeGroup B C → ℤ) (r : ℕ) : ℤ := ∑ᶠ z, ∑ᶠ δ : TwistedUnitarySimilitudeGroup B C ⧸ K,
  if v.Fr r (M.red v (T.act (M.red_surj v z).choose δ.out)) z then φ δ.out else 0
def Model.twistedOrdinaryFixedPointCount (f : MM (C := C) ψ → ℤ) : ℤ := ∑ᶠ z, if h : ∃ p, M.Ig v p p ∧ M.red v p = z then
  ∑ᶠ a : MM ψ ⧸ K.subgroupOf (MM ψ), if M.red v (T.act h.choose a.out.1) = z then f a.out else 0 else 0
end
structure Hyp (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] (N : ℕ) (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k)) : Prop where
  base : Base k E₀
  one : 1 < N
  dat : PositiveInvolutionDivisionAlgebra B N S
  unr : Unr k
def ForallTwistedModels (P : ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (I : Inf k B N)
    (T : Tower C I) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (w : Pl k) (ψ : Spl B N w), Model T E₀ K ψ → Over k w → Prop) :
    Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k))
    (I : Inf k B N) (T : Tower C I) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ)
    (v : Over k w), Hyp k E₀ B N C S → T.sm K → SplitE E₀ w → GoodAt E₀ K ψ →
    P k E₀ B N C I T K w ψ M v
def FixedPointsViaConstantTerm : Prop := ForallTwistedModels fun _ E₀ _ _ B _ _ _ _ _ N _ C _ _ K w ψ M v =>
  (∀ D, HFn (KOs w N) D → HFn K (upW K ψ D) ∧ (VanishesOnLatticeClassesMod w N D → M.Kills v (upW K ψ D))) ∧
  (∀ φ φ', HFn K φ → HFn K φ' → HFn K (conv K φ φ') ∧ (M.Kills v φ' → M.Kills v (conv K φ φ'))) ∧
  (∀ r, ∃ u, ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedUOperatorElement ψ E₀ r u c) ∧
  ∀ φ, HFn K φ → (M.Kills v φ → ∀ r u c, IsTwistedUOperatorElement ψ E₀ r u c → M.fix v φ r = M.twistedOrdinaryFixedPointCount v fun m => ct K ψ φ (m * u⁻¹)) ∧
    ∀ᶠ r in atTop, ∀ u c, IsTwistedUOperatorElement ψ E₀ r u c → ∃ F, Ext K ψ (fun m => ct K ψ φ (m * u⁻¹)) F
def ConstU (P : Submodule ℂ (TwistedUnitarySimilitudeGroup B C → ℂ)) : Prop :=
  (∀ f ∈ P, ∃ K : Subgroup (TwistedUnitarySimilitudeGroup B C), IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)) ∧ f ∈ DoubleCosetFunctions K (Del B C)) ∧ P ≠ ⊥ ∧
  (∀ g, ∀ f ∈ P, rt _ g f ∈ P) ∧ ∀ P' ≤ P, (∀ g, ∀ f ∈ P', rt _ g f ∈ P') → P' = ⊥ ∨ P' = P
def IsInc {w : Pl k} (ψ : Spl B N w) (a : GLw w N →* TwistedUnitarySimilitudeGroup B C) : Prop := ∀ g, IsTwistedLocalAtPlace w (a g) ∧ cwG ψ (a g) = g
def ParahoricToSphericalLevel : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k))
    (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (w : Pl k) (ψ : Spl B N w) (P : Submodule ℂ (TwistedUnitarySimilitudeGroup B C → ℂ)) D φ r u c F,
    Hyp k E₀ B N C S → IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)) → IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C)) → SplitE E₀ w →
    GoodAt E₀ K ψ → ConstU P → IsResultantHeckeFunction w N D → HFn K φ → IsTwistedUOperatorElement ψ E₀ r u c →
    Ext K ψ (fun m => ct K ψ (conv K φ (upW K ψ D)) (m * u⁻¹)) F →
    (P ⊓ subgroupFixedVectors K (rt _) = ⊥ → trOn (P ⊓ subgroupFixedVectors (TwistedLineStabiliser K ψ) (rt _)) (hk (TwistedLineStabiliser K ψ) (rt _) F) = 0) ∧
    ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
      trOn (P ⊓ subgroupFixedVectors (TwistedLineStabiliser K ψ) (rt _)) (hk (TwistedLineStabiliser K ψ) (rt _) F) = (∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r) *
        trOn (P ⊓ subgroupFixedVectors K (rt _)) (hk K (rt _) (conv K φ (upW K ψ D)) * rt _ c)
structure Pack [NeZero N] (T : Tower C I) (E₀ : Fld) (l : ℕ) [Fact l.Prime] where
  V : ℕ → ModuleCat.{0} ℚ_[l]
  R : ∀ i, TwistedUnitarySimilitudeGroup B C →* Module.End ℚ_[l] (V i)
  ρ : ∀ i, G → Module.End ℚ_[l] (V i)
  hom : ∀ i, IsHom (Gal k) (ρ i) ∧ ρ i 1 = 1
  comm : ∀ i, ∀ g ∈ Gal k, ∀ a, ρ i g * R i a = R i a * ρ i g
  fd : ∀ i K, T.sm K → Module.Finite ℚ_[l] (subgroupFixedVectors K (R i))
  top : ∀ i, 2 * (N - 1) < i → Subsingleton (V i)
  cont : ∀ i K, T.sm K → ∀ x ∈ subgroupFixedVectors K (R i), ∀ u : Module.Dual ℚ_[l] (V i),
    ContinuousOn (fun g => u (ρ i g x)) (Gal k)
  unr : ∀ K (w : Pl k) (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w), T.sm K → (l : Zb) ∉ v.P →
    ∀ i, ∀ g ∈ Ine v.P ⊓ Gal k, ∀ x ∈ subgroupFixedVectors K (R i), ρ i g x = x
  twistedLefschetz : ∀ K (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (v : Over k w) φ σ, T.sm K → (l : Zb) ∉ v.P →
    HFn K φ → IsFrob k v.P σ → ∀ᶠ r in atTop, ∑ i ∈ Finset.range (2 * (N - 1) + 1), (-1) ^ i *
      trOn (subgroupFixedVectors K (R i)) (hk K (R i) φ * ρ i (σ⁻¹ ^ r)) = (M.fix v φ r : ℚ_[l])
  conc : ∀ K (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ) (v : Over k w) φ, T.sm K → (l : Zb) ∉ v.P →
    M.Aff → HFn K φ → M.Kills v φ → M.Kills v (fun g => φ g⁻¹) →
    ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (R i), hk K (R i) φ x = 0
  cris : ∀ K (w : Pl k) (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w) i n (r : Rep n (Ol l)), T.sm K →
    (l : Zb) ∈ v.P → IsRep (loc k v.P) r → IsSubquotientOfBaseChange (loc k v.P) (ρ i) (subgroupFixedVectors K (R i)) (gen r) →
    CrisBox (N - 1) k v.P r
def StA : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (I : Inf k B N)
  (T : Tower C I) (l : ℕ) [Fact l.Prime] (W : Coh l), WeilCoh W → W.Cris → (∃ K, T.sm K) →
  Nonempty (Pack T E₀ l)
def MultiplicityOneRegular (P : Submodule ℂ (TwistedUnitarySimilitudeGroup B C → ℂ)) : Prop := ∀ P', ConstU P' → ∀ φ : P ≃ₗ[ℂ] P',
  (∀ g (f f' : P), (f' : TwistedUnitarySimilitudeGroup B C → ℂ) = rt _ g f → (φ f' : TwistedUnitarySimilitudeGroup B C → ℂ) = rt _ g (φ f)) → P' = P
def GenU (N : ℕ) (P : Submodule ℂ (TwistedUnitarySimilitudeGroup B C → ℂ)) : Prop := ∀ (w : Pl k) (ψ : Spl B N w) a y α, conjPlace k w ≠ w →
  IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α → ∀ i j, α j ≠ qw w * α i
def Tower.Full [NeZero N] (T : Tower C I) (E₀ : Fld) : Prop := ∀ K, T.sm K →
  (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, SplitE E₀ w → GoodAt E₀ K ψ → Nonempty (Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, SplitE E₀ w ∧ GoodAt E₀ K ψ ∧
      ∃ M : Model T E₀ K ψ, M.Aff
def StSoft : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k)),
  Hyp k E₀ B N C S → IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C) ∧ T2Space (TwistedUnitarySimilitudeGroup B C) ∧
  (∀ (w : Pl k) (ψ : Spl B N w), conjPlace k w ≠ w → ∃ a : GLw w N →* TwistedUnitarySimilitudeGroup B C, IsInc ψ a ∧ Continuous a ∧
    Continuous (cwG (C := C) ψ) ∧ ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) ∧
  (∀ (w : Pl k) (a : ℚ), SplitE E₀ w → a ≠ 0 → conjPlace k w ≠ w ∧
    ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedOppositeCentral E₀ w a c ∧ c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C) ∧ ∀ c', IsTwistedOppositeCentral E₀ w a c' → c' = c) ∧
  ∀ K : Subgroup (TwistedUnitarySimilitudeGroup B C), IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)) → IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C)) →
    ∀ K' : Subgroup (TwistedUnitarySimilitudeGroup B C), IsOpen (K' : Set (TwistedUnitarySimilitudeGroup B C)) → IsCompact (K' : Set (TwistedUnitarySimilitudeGroup B C)) →
      ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∃ ψ : Spl B N w, GoodAt E₀ K ψ ∧ GoodAt E₀ K' ψ
namespace LocalRootEigenvalues
def ForallHermitianData (P : ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B), Prop) : Prop :=
  ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k)),
    Hyp k E₀ B N C S → P k E₀ B N C
def Eig : Prop := ForallHermitianData fun k _ _ _ B _ _ _ _ _ N _ _ => ∀ (I : Inf k B N) (γ : B),
  (minpoly k γ).natDegree = N →
  (∀ (z : ℂ) (v : Fin N → ℂ), v ≠ 0 → I.ψ γ *ᵥ v = z • v → ∃ lam : Qb, aeval lam (minpoly k γ) = 0 ∧ z = I.φ lam) ∧
  (∀ lam : Qb, aeval lam (minpoly k γ) = 0 → ∃ v : Fin N → ℂ, v ≠ 0 ∧ I.ψ γ *ᵥ v = I.φ lam • v) ∧
  ∀ (z : ℂ) (v v' : Fin N → ℂ), v ≠ 0 → I.ψ γ *ᵥ v = z • v → I.ψ γ *ᵥ v' = z • v' → ∃ a : ℂ, v' = a • v
def Root : Prop := ForallHermitianData fun k _ _ _ B _ _ _ _ _ N _ _ => ∀ (w : Pl k) (ψ : Spl B N w) (v : Over k w) (γ : B)
  (y d : Matrix (Fin N) (Fin N) (Ew k w)), IsUnit y.det → ψ ((1 : Ew k w) ⊗ₜ[k] γ) * y = y * d →
  (∀ i, i ≠ 0 → d i 0 = 0) → (∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (d i j) < Valued.v (d 0 0)) →
  (minpoly k γ).natDegree = N ∧ ∃! lam : Qb, aeval lam (minpoly k γ) = 0 ∧ ∀ a : k,
    Valued.v (algebraMap k (Ew k w) a) = Valued.v (d 0 0) → ∃ u : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u
def Loc : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k))
  (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (w : Pl k) (ψ : Spl B N w), Hyp k E₀ B N C S → IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)) →
  IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C)) → SplitE E₀ w → GoodAt E₀ K ψ →
  let G := TwistedUnitarySimilitudeGroup B C
  let MMs := MM (C := C) ψ
  (∀ m : G, m ∈ MMs ↔ InP ψ m ∧ ∀ j, j ≠ 0 → cw ψ m 0 j = 0) ∧
  IsOpen (TwistedLineStabiliser K ψ : Set G) ∧ IsCompact (TwistedLineStabiliser K ψ : Set G) ∧
  TwistedActsTriviallyOnIgusa ψ E₀ (1 : G) ∧ (∀ a b : G, TwistedActsTriviallyOnIgusa ψ E₀ a → TwistedActsTriviallyOnIgusa ψ E₀ b → TwistedActsTriviallyOnIgusa ψ E₀ (a * b) ∧ TwistedActsTriviallyOnIgusa ψ E₀ a⁻¹) ∧
  (∀ n m : G, TwistedActsTriviallyOnIgusa ψ E₀ n → m ∈ MMs → TwistedActsTriviallyOnIgusa ψ E₀ (m⁻¹ * n * m)) ∧
  (∀ b ∈ K, InP ψ b → ∃ u : G, TwistedActsTriviallyOnIgusa ψ E₀ u ∧ u ∈ K ∧ b * u⁻¹ ∈ MMs) ∧
  (∀ n : G, TwistedActsTriviallyOnIgusa ψ E₀ n → n ∈ MMs → n ∈ K ∧ ∀ m ∈ MMs, n * m = m * n) ∧
  (∀ δ n : G, δ ∈ MMs → Slope ψ δ → TwistedActsTriviallyOnIgusa ψ E₀ n → ∃ u n₀ : G, TwistedActsTriviallyOnIgusa ψ E₀ u ∧ TwistedActsTriviallyOnIgusa ψ E₀ n₀ ∧ n₀ ∈ MMs ∧
    δ * n = u * (δ * n₀) * u⁻¹) ∧
  (∀ x : G, TwistedActsTriviallyOnIgusa ψ E₀ x → ∃ g : G, g⁻¹ * x * g ∈ K) ∧
  (∀ δ m n : G, δ ∈ MMs → Slope ψ δ → TwistedActsTriviallyOnIgusa ψ E₀ m → TwistedActsTriviallyOnIgusa ψ E₀ n → n ∈ MMs → m * δ * n = δ * m →
    n = 1 ∧ m ∈ MMs) ∧
  (∀ a ∈ TwistedLineStabiliser K ψ, ∀ b ∈ TwistedLineStabiliser K ψ, ∀ m ∈ MMs, Slope ψ m → ∃ c ∈ TwistedLineStabiliser K ψ, ∃ m' ∈ MMs, Slope ψ m' ∧
    a * m * b = c * m' * c⁻¹) ∧
  ∀ c ∈ TwistedLineStabiliser K ψ, ∀ m m' : G, m ∈ MMs → m' ∈ MMs → Slope ψ m → Slope ψ m' → c * m = m' * c → c ∈ MMs
end LocalRootEigenvalues
end TwistedShimuraCohomology
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.TwistedShimuraCohomology
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B}
theorem isTwistedLocalAtPlace_iff₂ {w : Pl k} {δ : TwistedUnitarySimilitudeGroup B C} : IsTwistedLocalAtPlace w δ ↔ Sim C (C.b0 : B) δ.1 1 ∧
    ∀ u : Pl k, u ≠ w → u ≠ conjPlace k w → pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  constructor
  · rintro ⟨g, hg, e⟩
    refine ⟨auxiliary_characterisation.2 ?_, fun u hu hu' => ?_⟩
    · rw [← e]
      exact (show dg C _ * _ = 1 from g.2).trans (by simp [Algebra.TensorProduct.one_def])
    · rw [← e]; exact (mem_localGroup_twisted C).1 hg u hu hu'
  · rintro ⟨h1, h2⟩
    have h : dg C (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
      rw [auxiliary_characterisation.1 h1]; simp [Algebra.TensorProduct.one_def]
    exact ⟨⟨δ.1, h⟩, (mem_localGroup_twisted C).2 h2, rfl⟩
end HilbertGaloisRepresentation.TwistedShimuraCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.LocalRootEigenvalues
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
variable (C) in
structure LL (E₀ : Fld) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {w : Pl k} (ψ : Spl B N w) : Prop where
  inP : ∀ m : TwistedUnitarySimilitudeGroup B C, m ∈ MM (C := C) ψ → InP ψ m
  one : TwistedActsTriviallyOnIgusa ψ E₀ (1 : TwistedUnitarySimilitudeGroup B C)
  mul : ∀ a b : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ a → TwistedActsTriviallyOnIgusa ψ E₀ b → TwistedActsTriviallyOnIgusa ψ E₀ (a * b)
  inv : ∀ a : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ a → TwistedActsTriviallyOnIgusa ψ E₀ a⁻¹
  conj : ∀ n m : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ n → m ∈ MM (C := C) ψ → TwistedActsTriviallyOnIgusa ψ E₀ (m⁻¹ * n * m)
  dec : ∀ b ∈ K, InP ψ b → ∃ u : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ u ∧ u ∈ K ∧ b * u⁻¹ ∈ MM (C := C) ψ
  cen : ∀ n : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ n → n ∈ MM (C := C) ψ → n ∈ K ∧ ∀ m ∈ MM (C := C) ψ, n * m = m * n
  twistedExistsMove : ∀ δ n : TwistedUnitarySimilitudeGroup B C, δ ∈ MM (C := C) ψ → Slope ψ δ → TwistedActsTriviallyOnIgusa ψ E₀ n → ∃ u n₀ : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ u ∧
    TwistedActsTriviallyOnIgusa ψ E₀ n₀ ∧ n₀ ∈ MM (C := C) ψ ∧ δ * n = u * (δ * n₀) * u⁻¹
  stab : ∀ x : TwistedUnitarySimilitudeGroup B C, TwistedActsTriviallyOnIgusa ψ E₀ x → ∃ g : TwistedUnitarySimilitudeGroup B C, g⁻¹ * x * g ∈ K
  rig : ∀ δ m n : TwistedUnitarySimilitudeGroup B C, δ ∈ MM (C := C) ψ → Slope ψ δ → TwistedActsTriviallyOnIgusa ψ E₀ m → TwistedActsTriviallyOnIgusa ψ E₀ n → n ∈ MM (C := C) ψ →
    m * δ * n = δ * m → n = 1 ∧ m ∈ MM (C := C) ψ

variable {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w)

theorem igusa_refl_left {p q : T.Pt} (h : M.Ig v p q) : M.Ig v p p := M.ig_trans v p q p h (M.ig_symm v p q h)
theorem igusa_refl_right {p q : T.Pt} (h : M.Ig v p q) : M.Ig v q q := M.ig_trans v q p q (M.ig_symm v p q h) h
theorem igusa_act_of_actsTrivially {p : T.Pt} {n : TwistedUnitarySimilitudeGroup B C} (h : M.Ig v p p) (hn : TwistedActsTriviallyOnIgusa ψ E₀ n) : M.Ig v p (T.act p n) :=
  M.ig_N v p n (M.igusa_standard_line v p p h).1 hn
theorem red_eq_of_igusa_of_level (L : LL C E₀ K ψ) {p q : T.Pt} (h : M.Ig v p q) : M.red v p = M.red v q :=
  (M.ig_red v p q (igusa_refl_left M v h) (igusa_refl_right M v h)).2 ⟨1, K.one_mem, L.inP 1 (Subgroup.one_mem _), by rwa [T.act_one]⟩
theorem red_act (L : LL C E₀ K ψ) {p : T.Pt} {a : TwistedUnitarySimilitudeGroup B C} (h : M.Ig v p p) (ha : a ∈ K) (hm : a ∈ MM (C := C) ψ) :
    M.red v (T.act p a) = M.red v p :=
  ((M.ig_red v p (T.act p a) h (M.ig_act v p p a h (L.inP a hm))).2
    ⟨a, ha, L.inP a hm, M.ig_act v p p a h (L.inP a hm)⟩).symm

theorem stab_one (L : LL C E₀ K ψ) (hs : T.sm K) {P : T.Pt} {x : TwistedUnitarySimilitudeGroup B C} (hx : TwistedActsTriviallyOnIgusa ψ E₀ x)
    (h : T.act P x = P) : x = 1 := by
  obtain ⟨g, hg⟩ := L.stab x hx
  have e : T.act (T.act P g) (g⁻¹ * x * g) = T.act P g := by
    rw [← T.act_mul, show g * (g⁻¹ * x * g) = x * g by group, T.act_mul, h]
  have := T.pt_free K _ _ hs hg e
  calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    _ = 1 := by rw [this]; group

theorem uniq (L : LL C E₀ K ψ) (hs : T.sm K) {P1 P2 : T.Pt} {D1 D2 : TwistedUnitarySimilitudeGroup B C} (h1 : M.Ig v P1 P2)
    (hD1 : D1 ∈ MM (C := C) ψ) (hs1 : Slope ψ D1) (hk : D1⁻¹ * D2 ∈ K) (hkM : D1⁻¹ * D2 ∈ MM (C := C) ψ)
    (e1 : T.act P1 D1 = P1) (e2 : T.act P2 D2 = P2) :
    ∃ c, c ∈ K ∧ c ∈ MM (C := C) ψ ∧ P2 = T.act P1 c ∧ D2 = D1 ∧ ∀ m ∈ MM (C := C) ψ, c * m = m * c := by
  set k0 := D1⁻¹ * D2 with hk0
  have hD2 : D2 = D1 * k0 := by rw [hk0]; group
  have a1 : T.act P2 k0⁻¹ = T.act P2 D1 := by
    conv_lhs => rw [← e2, hD2]
    rw [← T.act_mul]; congr 1; group
  have i1 : M.Ig v P1 (T.act P2 k0⁻¹) := by
    rw [a1]; have := M.ig_act v P1 P2 D1 h1 (L.inP _ hD1); rwa [e1] at this
  have i2 : M.Ig v P2 (T.act P2 k0⁻¹) := M.ig_trans v _ _ _ (M.ig_symm v _ _ h1) i1
  have n1 : TwistedActsTriviallyOnIgusa ψ E₀ k0⁻¹ := M.ig_free v P2 _ (K.inv_mem hk) i2
  have n0 : TwistedActsTriviallyOnIgusa ψ E₀ k0 := by simpa using L.inv _ n1
  obtain ⟨m', hm', e3⟩ := M.lift_uniq v P1 P2 D1 1 k0 hs1 h1 L.one n0 (by rwa [mul_one]) (by rwa [← hD2])
  have e4 : T.act P1 (m' * (D1 * k0)) = T.act P1 m' := by rw [T.act_mul, ← e3, ← hD2, e2]
  have ex : T.act P1 (m' * D1 * k0 * m'⁻¹ * D1⁻¹) = P1 := by
    calc T.act P1 (m' * D1 * k0 * m'⁻¹ * D1⁻¹) = T.act (T.act (T.act P1 (m' * (D1 * k0))) m'⁻¹) D1⁻¹ := by
          simp only [← T.act_mul]; congr 1; group
      _ = T.act P1 D1⁻¹ := by rw [e4]; simp only [← T.act_mul]; congr 1; group
      _ = P1 := by
        conv_lhs => rw [← e1]
        rw [← T.act_mul, mul_inv_cancel, T.act_one]
  have nx : TwistedActsTriviallyOnIgusa ψ E₀ (m' * D1 * k0 * m'⁻¹ * D1⁻¹) := by
    have a := L.conj (k0 * m'⁻¹) D1⁻¹ (L.mul _ _ n0 (L.inv _ hm')) (Subgroup.inv_mem _ hD1)
    rw [inv_inv] at a
    have b := L.mul _ _ hm' a
    convert b using 1; group
  have x1 := stab_one L hs nx ex
  have e5 : m' * D1 * k0 = D1 * m' := by
    calc m' * D1 * k0 = (m' * D1 * k0 * m'⁻¹ * D1⁻¹) * (D1 * m') := by group
      _ = D1 * m' := by rw [x1, one_mul]
  obtain ⟨r1, r2⟩ := L.rig D1 m' k0 hD1 hs1 hm' n0 hkM e5
  obtain ⟨c1, c2⟩ := L.cen m' hm' r2
  exact ⟨m', c1, r2, e3, by rw [hD2, r1, mul_one], c2⟩
end
end TwistedShimuraCohomology.LocalRootEigenvalues

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.LocalRootEigenvalues
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
  {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) (f : MM (C := C) ψ → ℤ)

abbrev TwistedLeviLevel (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (ψ : Spl B N w) : Subgroup (MM (C := C) ψ) := K.subgroupOf (MM (C := C) ψ)
def TwistedIgusaFixedIndexSet : Set (Pts M.f v.toRes × (MM (C := C) ψ ⧸ TwistedLeviLevel K ψ)) :=
  {α | ∃ h : (∃ p, M.Ig v p p ∧ M.red v p = α.1), M.red v (T.act h.choose α.2.out.1) = α.1 ∧ f α.2.out ≠ 0}
def RepresentsIgusaIndex (α : Pts M.f v.toRes × (MM (C := C) ψ ⧸ TwistedLeviLevel K ψ)) (p : T.Pt) (d : MM (C := C) ψ) : Prop :=
  ∃ h : (∃ p, M.Ig v p p ∧ M.red v p = α.1), M.Ig v h.choose p ∧ T.act p d = p ∧ (d : MM (C := C) ψ ⧸ TwistedLeviLevel K ψ) = α.2

variable {f}
theorem heckeFunction_eq_of_coset_eq (hf : HFn (TwistedLeviLevel K ψ) f) {d d' : MM (C := C) ψ} (h : (d : MM (C := C) ψ ⧸ TwistedLeviLevel K ψ) = d') :
    f d = f d' := by
  have e := (hf.1 _ (QuotientGroup.eq.1 h) d).2
  rw [mul_inv_cancel_left] at e
  exact e.symm
theorem twistedLeviHeckeFunction_mul (hf : HFn (TwistedLeviLevel K ψ) f) (d : MM (C := C) ψ) {m : MM (C := C) ψ} (hm : (m : TwistedUnitarySimilitudeGroup B C) ∈ K) :
    f (d * m) = f d := (hf.1 m (Subgroup.mem_subgroupOf.2 hm) d).2
theorem twisted_heckeFunction_conj (hf : HFn (TwistedLeviLevel K ψ) f) (d : MM (C := C) ψ) {m : MM (C := C) ψ} (hm : (m : TwistedUnitarySimilitudeGroup B C) ∈ K) :
    f (m * d * m⁻¹) = f d := by
  rw [(hf.1 m⁻¹ (Subgroup.mem_subgroupOf.2 (by simpa using K.inv_mem hm)) _).2,
    (hf.1 m (Subgroup.mem_subgroupOf.2 hm) d).1]

theorem igusaCount_eq_finsum (hfin : (TwistedIgusaFixedIndexSet M v f).Finite) : M.twistedOrdinaryFixedPointCount v f = ∑ᶠ α ∈ TwistedIgusaFixedIndexSet M v f, f α.2.out := by
  classical
  let g : Pts M.f v.toRes × (MM (C := C) ψ ⧸ TwistedLeviLevel K ψ) → ℤ := fun α => if α ∈ TwistedIgusaFixedIndexSet M v f then f α.2.out else 0
  have hg : Function.HasFiniteSupport g := hfin.subset fun α h => by
    by_contra h'; exact h (by simp [g, h'])
  have e1 : ∑ᶠ α ∈ TwistedIgusaFixedIndexSet M v f, f α.2.out = ∑ᶠ α, g α := by
    rw [finsum_mem_def]; congr 1
  rw [e1, finsum_curry g hg]
  unfold Model.twistedOrdinaryFixedPointCount
  congr 1; ext z
  split_ifs with h
  · congr 1; ext a
    simp only [g, TwistedIgusaFixedIndexSet, Set.mem_ofPred_eq]
    by_cases r : M.red v (T.act h.choose a.out.1) = z
    · by_cases f0 : f a.out = 0
      · simp [r, f0]
      · rw [if_pos r, if_pos ⟨h, r, f0⟩]
    · rw [if_neg r, if_neg]; rintro ⟨h', r', -⟩; exact r r'
  · symm; refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    simp only [g, TwistedIgusaFixedIndexSet, Set.mem_ofPred_eq]
    rw [if_neg]; rintro ⟨h', -⟩; exact h h'

variable (L : LL C E₀ K ψ) (hs : T.sm K) (hf : HFn (TwistedLeviLevel K ψ) f) (hsl : ∀ m, f m ≠ 0 → Slope ψ m.1)
include L hf hsl

theorem ex1 {α} (hα : α ∈ TwistedIgusaFixedIndexSet M v f) : ∃ p d, RepresentsIgusaIndex M v α p d := by
  obtain ⟨hz, hr, hf0⟩ := hα
  set pz := hz.choose with hpzd
  have hpz : M.Ig v pz pz ∧ M.red v pz = α.1 := hz.choose_spec
  set a := α.2.out with had
  have i0 : M.Ig v (T.act pz a) (T.act pz a) := M.ig_act v pz pz a hpz.1 (L.inP _ a.2)
  obtain ⟨b, hbK, hbP, hb⟩ := (M.ig_red v (T.act pz a) pz i0 hpz.1).1 (hr.trans hpz.2.symm)
  obtain ⟨u, hu, huK, hm⟩ := L.dec b hbK hbP
  let m : MM (C := C) ψ := ⟨b * u⁻¹, hm⟩
  have hmK : (m : TwistedUnitarySimilitudeGroup B C) ∈ K := K.mul_mem hbK (K.inv_mem huK)
  let δ : MM (C := C) ψ := a * m
  have iq : M.Ig v (T.act pz δ) (T.act pz δ) := M.ig_act v pz pz δ hpz.1 (L.inP _ δ.2)
  have e0 : T.act (T.act pz a) b = T.act (T.act pz δ) u := by
    simp only [← T.act_mul]; congr 1; simp only [δ, m, Subgroup.coe_mul]; group
  have iq2 : M.Ig v (T.act pz δ) pz := M.ig_trans v _ _ _ (igusa_act_of_actsTrivially M v iq hu) (e0 ▸ hb)
  have fδ : f δ = f a := twistedLeviHeckeFunction_mul hf a hmK
  have sδ : Slope ψ (δ : TwistedUnitarySimilitudeGroup B C) := hsl δ (by rw [fδ]; exact hf0)
  obtain ⟨p', n, h1, hn, h2⟩ := M.lift v pz δ sδ (M.ig_symm v _ _ iq2)
  obtain ⟨u', n0, hu', hn0, hn0M, e⟩ := L.twistedExistsMove δ n δ.2 sδ hn
  let d : MM (C := C) ψ := δ * ⟨n0, hn0M⟩
  refine ⟨T.act p' u', d, hz, M.ig_trans v _ _ _ h1 (igusa_act_of_actsTrivially M v (igusa_refl_right M v h1) hu'), ?_, ?_⟩
  · show T.act (T.act p' u') ((δ : TwistedUnitarySimilitudeGroup B C) * n0) = T.act p' u'
    have : u' * ((δ : TwistedUnitarySimilitudeGroup B C) * n0) = (δ : TwistedUnitarySimilitudeGroup B C) * n * u' := by rw [e]; group
    rw [← T.act_mul, this, T.act_mul, h2]
  · rw [← QuotientGroup.out_eq' α.2, ← had, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have : ((a⁻¹ * d : MM (C := C) ψ) : TwistedUnitarySimilitudeGroup B C) = (m : TwistedUnitarySimilitudeGroup B C) * n0 := by simp only [d, δ, Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [this]; exact K.mul_mem hmK (L.cen n0 hn0 hn0M).1

theorem rep_f {α p d} (h : RepresentsIgusaIndex M v α p d) : f d = f α.2.out := by
  obtain ⟨-, -, -, e⟩ := h
  exact heckeFunction_eq_of_coset_eq hf (e.trans (QuotientGroup.out_eq' α.2).symm)
end
end TwistedShimuraCohomology.LocalRootEigenvalues

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.LocalRootEigenvalues
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
  {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w) {f : MM (C := C) ψ → ℤ}
  (L : LL C E₀ K ψ) (hs : T.sm K) (hf : HFn (TwistedLeviLevel K ψ) f) (hsl : ∀ m, f m ≠ 0 → Slope ψ m.1)
include L hs hf hsl

theorem surj1 {p : T.Pt} {d : MM (C := C) ψ} (hp : M.Ig v p p) (hd : T.act p d = p) (h0 : f d ≠ 0) :
    ∃ α ∈ TwistedIgusaFixedIndexSet M v f, ∀ P D, RepresentsIgusaIndex M v α P D → ∃ b : TwistedUnitarySimilitudeGroup B C, b ∈ K ∧ b ∈ MM (C := C) ψ ∧ p = T.act P b ∧
      (d : TwistedUnitarySimilitudeGroup B C) = b⁻¹ * D * b := by
  have hz : ∃ q, M.Ig v q q ∧ M.red v q = M.red v p := ⟨p, hp, rfl⟩
  set pz := hz.choose with hpzd
  have hpz : M.Ig v pz pz ∧ M.red v pz = M.red v p := hz.choose_spec
  obtain ⟨b, hbK, hbP, hb⟩ := (M.ig_red v pz p hpz.1 hp).1 hpz.2
  obtain ⟨u, hu, huK, hm⟩ := L.dec b hbK hbP
  set m : TwistedUnitarySimilitudeGroup B C := b * u⁻¹ with hmd
  have hmK : m ∈ K := K.mul_mem hbK (K.inv_mem huK)
  have i1 : M.Ig v (T.act pz m) (T.act pz m) := M.ig_act v pz pz m hpz.1 (L.inP m hm)
  have e0 : T.act pz b = T.act (T.act pz m) u := by rw [← T.act_mul]; congr 1; rw [hmd]; group
  have i2 : M.Ig v (T.act pz m) p := M.ig_trans v _ _ _ (igusa_act_of_actsTrivially M v i1 hu) (e0 ▸ hb)
  have i3 : M.Ig v pz (T.act p m⁻¹) := by
    have := M.ig_act v _ _ m⁻¹ i2 (L.inP _ (Subgroup.inv_mem _ hm))
    rwa [← T.act_mul, mul_inv_cancel, T.act_one] at this
  set q := T.act p m⁻¹ with hqd
  have hq : M.Ig v q q := igusa_refl_right M v i3
  let mm : MM (C := C) ψ := ⟨m, hm⟩
  let d' : MM (C := C) ψ := mm * d * mm⁻¹
  have eq : T.act q d' = q := by
    calc T.act q d' = T.act (T.act p d) m⁻¹ := by
          simp only [hqd, ← T.act_mul]; congr 1; simp only [d', mm, Subgroup.coe_mul, Subgroup.coe_inv]; group
      _ = q := by rw [hd]
  have fd' : f d' = f d := twisted_heckeFunction_conj hf d hmK
  have rq : M.red v q = M.red v p := red_act M v L hp (K.inv_mem hmK) (Subgroup.inv_mem _ hm)
  refine ⟨(M.red v p, (d' : MM (C := C) ψ ⧸ TwistedLeviLevel K ψ)), ⟨hz, ?_, ?_⟩, ?_⟩
  · set o := (d' : MM (C := C) ψ ⧸ TwistedLeviLevel K ψ).out with hod
    have ho : (o : MM (C := C) ψ ⧸ TwistedLeviLevel K ψ) = d' := QuotientGroup.out_eq' _
    have hk : ((d'⁻¹ * o : MM (C := C) ψ) : TwistedUnitarySimilitudeGroup B C) ∈ K := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 ho.symm)
    let κ : TwistedUnitarySimilitudeGroup B C := ((d'⁻¹ * o : MM (C := C) ψ) : TwistedUnitarySimilitudeGroup B C)
    have hκM : κ ∈ MM (C := C) ψ := (d'⁻¹ * o).2
    have a1 : M.Ig v (T.act pz o) (T.act q o) := M.ig_act v _ _ o i3 (L.inP _ o.2)
    have a2 : T.act q o = T.act q κ := by
      have e6 : (o : TwistedUnitarySimilitudeGroup B C) = (d' : TwistedUnitarySimilitudeGroup B C) * κ := by
        show _ = (d' : TwistedUnitarySimilitudeGroup B C) * ((d'⁻¹ * o : MM (C := C) ψ) : TwistedUnitarySimilitudeGroup B C)
        rw [← Subgroup.coe_mul, mul_inv_cancel_left]
      rw [e6, T.act_mul, eq]
    show M.red v (T.act pz o.1) = M.red v p
    rw [red_eq_of_igusa_of_level M v L a1, a2, red_act M v L hq hk hκM, rq]
  · rw [← heckeFunction_eq_of_coset_eq hf (QuotientGroup.out_eq' _).symm, fd']; exact h0
  · rintro P D ⟨hz', h1, h2, h3⟩
    have h1' : M.Ig v pz P := h1
    have iPq : M.Ig v P q := M.ig_trans v _ _ _ (M.ig_symm v _ _ h1') i3
    have fD : f D = f d' := heckeFunction_eq_of_coset_eq hf h3
    have hk : (D : TwistedUnitarySimilitudeGroup B C)⁻¹ * (d' : TwistedUnitarySimilitudeGroup B C) ∈ K := by
      have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h3)
      simpa using this
    obtain ⟨c, cK, cM, e1, e2, e3⟩ := uniq M v L hs iPq D.2 (hsl D (by rw [fD, fd']; exact h0)) hk
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ D.2) d'.2) h2 eq
    refine ⟨c * m, K.mul_mem cK hmK, Subgroup.mul_mem _ cM hm, ?_, ?_⟩
    · rw [T.act_mul, ← e1, hqd, ← T.act_mul, inv_mul_cancel, T.act_one]
    · have e4 : (d : TwistedUnitarySimilitudeGroup B C) = m⁻¹ * (d' : TwistedUnitarySimilitudeGroup B C) * m := by
        simp only [d', mm, Subgroup.coe_mul, Subgroup.coe_inv]; group
      have e5 : c⁻¹ * (D : TwistedUnitarySimilitudeGroup B C) * c = D := by rw [mul_assoc, ← e3 _ D.2]; group
      rw [e4, e2]
      calc m⁻¹ * (D : TwistedUnitarySimilitudeGroup B C) * m = m⁻¹ * (c⁻¹ * D * c) * m := by rw [e5]
        _ = (c * m)⁻¹ * D * (c * m) := by group

omit hs hf hsl in
theorem uniq1 {α α' : Pts M.f v.toRes × (MM (C := C) ψ ⧸ TwistedLeviLevel K ψ)} {P P' : T.Pt} {D D' : MM (C := C) ψ}
    {b : TwistedUnitarySimilitudeGroup B C} (hα : RepresentsIgusaIndex M v α P D) (hα' : RepresentsIgusaIndex M v α' P' D') (hbK : b ∈ K) (hbM : b ∈ MM (C := C) ψ)
    (e1 : P' = T.act P b) (e2 : (D' : TwistedUnitarySimilitudeGroup B C) = b⁻¹ * D * b) : α = α' := by
  obtain ⟨z, a⟩ := α
  obtain ⟨z', a'⟩ := α'
  obtain ⟨hz, h1, -, h3⟩ := hα
  obtain ⟨hz', h1', -, h3'⟩ := hα'
  have r1 : z = M.red v P := hz.choose_spec.2.symm.trans (red_eq_of_igusa_of_level M v L h1)
  have r2 : z' = M.red v P' := hz'.choose_spec.2.symm.trans (red_eq_of_igusa_of_level M v L h1')
  have iP : M.Ig v P P := igusa_refl_right M v h1
  have r3 : M.red v P' = M.red v P := e1 ▸ red_act M v L iP hbK hbM
  obtain rfl : z' = z := by rw [r1, r2, r3]
  have iPP : M.Ig v P P' := M.ig_trans v _ _ _ (M.ig_symm v _ _ h1) h1'
  have hbN : TwistedActsTriviallyOnIgusa ψ E₀ b := M.ig_free v P b hbK (e1 ▸ iPP)
  have cb := (L.cen b hbN hbM).2 D D.2
  have eD : D' = D := Subtype.ext (by rw [e2, mul_assoc, ← cb]; group)
  simp only at h3 h3'
  rw [← h3, ← h3', eD]
end
end TwistedShimuraCohomology.LocalRootEigenvalues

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
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup
export _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup (central_comm)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B}

theorem tg : IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C) := inferInstance
theorem t2 : T2Space (TwistedUnitarySimilitudeGroup B C) := inferInstance

theorem sim_iff {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (RationalFiniteAdeles k)ˣ} :
    Sim C (C.b0 : B) x ν ↔ dg C x.val * x.val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := auxiliary_characterisation

theorem mem_twistedSimilitudeGroup {x : UnitaryTraceComparison.FiniteAdelicUnits k B} : x ∈ GUs B C ↔ ∃ ν : (RationalFiniteAdeles k)ˣ,
    dg C x.val * x.val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
  simp only [GUs, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, sim_iff]

variable (C) in
def jU : GAt C →* TwistedUnitarySimilitudeGroup B C where
  toFun g := ⟨g.1, mem_twistedSimilitudeGroup.2 ⟨1, by rw [(mem_U_t C).1 g.2]; simp [Algebra.TensorProduct.one_def]⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl


theorem continuous_twisted_unitary_map : Continuous (jU (B := B) C) :=
  Continuous.subtype_mk (continuous_subtype_val) _



theorem pr_eq_one_of_localComponent_eq_one {w : Pl k} (ψ : Spl B N w) {δ : TwistedUnitarySimilitudeGroup B C} (h : cwG ψ δ = 1) :
    pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  have := congrArg Units.val h
  change ψ (pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = 1 at this
  exact ψ.injective (by rw [this, map_one])

theorem comp_c {w : Pl k} {δ : TwistedUnitarySimilitudeGroup B C} (h1 : pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    ∃ a : Ew k (conjPlace k w), pr B (conjPlace k w) (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = a ⊗ₜ[k] (1 : B) := by
  obtain ⟨ν, hν⟩ := mem_twistedSimilitudeGroup.1 δ.2
  have := congrArg (pr B (conjPlace k w)) hν
  rw [map_mul, pr_dag_twisted C rfl, h1, localDagger_one_t, one_mul, localComponent_tmul] at this
  exact ⟨_, this⟩

theorem splitW (w : Pl k) (ψ : Spl B N w) (hw : conjPlace k w ≠ w) : ∃ a : GLw w N →* TwistedUnitarySimilitudeGroup B C, IsInc ψ a ∧
    Continuous a ∧ Continuous (cwG (C := C) ψ) ∧ ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ := by
  obtain ⟨ι, hc, hr, hpr, hval⟩ := exists_iota_t C hw
  have : IsModuleTopology (Ew k w) (LocalAlgebraAt B w) := ⟨rfl⟩
  have : IsModuleTopology (Ew k w) (Matrix (Fin N) (Fin N) (Ew k w)) :=
    inferInstanceAs (IsModuleTopology (Ew k w) (Fin N → Fin N → Ew k w))
  let m : GLw w N →* (LocalAlgebraAt B w)ˣ := Units.map ψ.symm.toRingEquiv.toRingHom.toMonoidHom
  refine ⟨(jU C).comp (ι.comp m), fun g => ⟨⟨ι (m g), hr.le ⟨_, rfl⟩, rfl⟩, ?_⟩, ?_, ?_, ?_⟩
  · ext : 1
    change ψ (pr B w (ι (m g)).1.1) = g.val
    have := congrArg Units.val (hpr (m g))
    rw [localProjection_val_twisted C] at this
    rw [this]; simp [m]
  · exact continuous_twisted_unitary_map.comp (hc.comp (Units.continuous_map
      (IsModuleTopology.continuous_of_linearMap ψ.symm.toLinearMap)))
  · exact (Units.continuous_map (IsModuleTopology.continuous_of_linearMap ψ.toLinearMap)).comp
      ((UnitaryTraceComparison.AdelicTopologyLemmas.unitsProj_continuous w).comp continuous_subtype_val)
  · intro g δ hδ
    have h1 := pr_eq_one_of_localComponent_eq_one ψ hδ
    obtain ⟨a, ha⟩ := comp_c (C := C) h1
    refine Subtype.ext (Units.ext (ext_localComponent₂ fun u => ?_))
    change pr B u ((ι (m g)).1.1 * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = pr B u ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (ι (m g)).1.1)
    rw [map_mul, map_mul, hval]
    by_cases hu : u = w
    · subst hu; rw [h1, mul_one, one_mul]
    by_cases hu' : u = conjPlace k w
    · subst hu'; rw [ha, central_comm]
    · rw [localInclusion_ne_twisted C hu hu', one_mul, mul_one]
end TwistedShimuraCohomology.TwistedSimilitudeGroup

end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup
export _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup (ex_prime nu_mem split_ne zO zO_apply_eq_ite zO_mul_zO_inv)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {E₀ : Fld}

def twistedCentralElement (z z' : Ad k) (h1 : z * z' = 1) (ν : (RationalFiniteAdeles k)ˣ) (hν : C.c z * z = ((ν : RationalFiniteAdeles k) : Ad k)) : TwistedUnitarySimilitudeGroup B C :=
  ⟨Units.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := Ad k) (B := B)).toRingHom.toMonoidHom
    ⟨z, z', h1, by rw [mul_comm]; exact h1⟩, mem_twistedSimilitudeGroup.2 ⟨ν, by
      change dg C (z ⊗ₜ[k] (1 : B)) * (z ⊗ₜ[k] (1 : B)) = _
      rw [twistedAdjoint_tmul_one, Algebra.TensorProduct.tmul_mul_tmul]
      change (C.c z * z) ⊗ₜ[k] ((1 : B) * 1) = _
      rw [hν, mul_one]⟩⟩


lemma centralElement_mem_center (z z' : Ad k) (h1 : z * z' = 1) (ν : (RationalFiniteAdeles k)ˣ) (hν : C.c z * z = ((ν : RationalFiniteAdeles k) : Ad k)) :
    twistedCentralElement (B := B) z z' h1 ν hν ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C) :=
  Subgroup.mem_center_iff.2 fun g => Subtype.ext (Units.ext (by
    change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (z ⊗ₜ[k] (1 : B)) = z ⊗ₜ[k] (1 : B) * (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
    exact (cen z _).symm))

theorem exists_unique_isTwistedOppositeCentral (h : Base k E₀) (w : Pl k) (a : ℚ) (hs : SplitE E₀ w) (ha : a ≠ 0) :
    conjPlace k w ≠ w ∧ ∃ c : TwistedUnitarySimilitudeGroup B C, IsTwistedOppositeCentral E₀ w a c ∧ c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C) ∧
      ∀ c', IsTwistedOppositeCentral E₀ w a c' → c' = c := by
  refine ⟨split_ne hs, ?_⟩
  obtain ⟨p, hp, hpw⟩ := ex_prime w
  have m1 := nu_mem (C := C) h hs hp hpw a
  have m2 := nu_mem (C := C) h hs hp hpw a⁻¹
  set z := zO E₀ w hp hpw a
  set z' := zO E₀ w hp hpw a⁻¹
  have hzz : z * z' = 1 := zO_mul_zO_inv w hp hpw ha
  let ν : (RationalFiniteAdeles k)ˣ := ⟨⟨C.c z * z, m1⟩, ⟨C.c z' * z', m2⟩,
    Subtype.ext (by
      change (C.c z * z) * (C.c z' * z') = 1
      rw [mul_mul_mul_comm, ← map_mul, hzz, map_one, one_mul]),
    Subtype.ext (by
      change (C.c z' * z') * (C.c z * z) = 1
      rw [mul_mul_mul_comm, ← map_mul, mul_comm z', hzz, map_one, one_mul])⟩
  refine ⟨twistedCentralElement (B := B) z z' hzz ν rfl, ⟨z, rfl, fun u => zO_apply_eq_ite w hp hpw a u⟩, centralElement_mem_center _ _ _ _ _, ?_⟩
  rintro c' ⟨z₂, hz₂, hc⟩
  have : z₂ = z := FiniteAdeleRing.ext _ fun u => by rw [hc, zO_apply_eq_ite]; rfl
  exact Subtype.ext (Units.ext (by rw [hz₂, this]; rfl))
end TwistedShimuraCohomology.TwistedSimilitudeGroup

end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup
export _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup (IsIntegralVanishingOn exists_finset_one_add_mem_of_mem_nhds_one)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {κ : Type} [Fintype κ]





theorem isInd : Topology.IsInducing fun x : TwistedUnitarySimilitudeGroup B C => ((x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val, ((x.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val) := by
  have h1 := Units.isInducing_embedProduct (M := Ad k ⊗[k] B)
  have h2 := Topology.IsInducing.subtypeVal (t := (GUs B C : Set (UnitaryTraceComparison.FiniteAdelicUnits k B)))
  have h3 : Topology.IsInducing (Prod.map (id : Ad k ⊗[k] B → Ad k ⊗[k] B) MulOpposite.unop) :=
    ((Homeomorph.refl (Ad k ⊗[k] B)).prodCongr (MulOpposite.opHomeomorph (M := Ad k ⊗[k] B)).symm).isInducing
  exact h3.comp (h1.comp h2)

theorem mem_openSubgroup_of_sub_one_small (e : Module.Basis κ k B) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (hK : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) :
    ∃ F : Finset (Pl k), ∀ x : TwistedUnitarySimilitudeGroup B C, IsIntegralVanishingOn e F ((x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val - 1) →
      IsIntegralVanishingOn e F (((x.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val - 1) → x ∈ K := by
  have h := hK.mem_nhds K.one_mem
  rw [isInd.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨S, hS, hsub⟩ := h
  simp only [OneMemClass.coe_one, Units.val_one, inv_one] at hS
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hS
  obtain ⟨W₁, h₁, W₂, h₂, hW⟩ := hS
  obtain ⟨F₁, hF₁⟩ := exists_finset_one_add_mem_of_mem_nhds_one e h₁
  obtain ⟨F₂, hF₂⟩ := exists_finset_one_add_mem_of_mem_nhds_one e h₂
  refine ⟨F₁ ∪ F₂, fun x hx hx' => hsub (hW ⟨?_, ?_⟩)⟩
  · have := hF₁ _ fun u i => ⟨(hx u i).1, fun hu => (hx u i).2 (Finset.mem_union_left _ hu)⟩
    simpa using this
  · have := hF₂ _ fun u i => ⟨(hx' u i).1, fun hu => (hx' u i).2 (Finset.mem_union_right _ hu)⟩
    simpa using this
end TwistedShimuraCohomology.TwistedSimilitudeGroup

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
open scoped Matrix
open Polynomial
noncomputable section
namespace TwistedShimuraCohomology.LocalRootEigenvalues
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup
namespace TwistedFormLemmas
open _root_.UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
variable {E B Ω : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  [Algebra.IsCentral E B] {N : ℕ} [NeZero N] [CharZero E] [Field Ω] [IsAlgClosed Ω] [Algebra E Ω]


end TwistedFormLemmas
theorem eig : Eig := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S hyp I γ hd
  have := hyp.dat.central
  exact Tc.eig_gen I.φ I.ψ I.arch.1 γ hd
end TwistedShimuraCohomology.LocalRootEigenvalues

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Coc Dat Div IsIntegralMatrix₅ IsProj Lev LieScal IsLieDifferentialOfUniformization Loc IsImageAtLevel₂ NaiveModuliObject₂ HodgeBundleData Per RatModInt Rel SmallScheme₄ Sh Sp InfiniteLevelPoint₂ sC sQ spm trA trQ)
open AbS
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B]
structure Br (D : Dat k) (C : AdelicConjHermitianUnit k B) (E₀ : Fld) (φ₀ : Qb →+* ℂ) where
  eO : D.O →+* Bᵐᵒᵖ
  twistedIntegersEquivInjective : Function.Injective eO
  orderEquiv_star : ∀ b, (eO (star b)).unop = star (eO b).unop
  orderEmbedding_span : ∀ b : B, ∃ (n : ℕ) (o : D.O), 0 < n ∧ n • b = (eO o).unop
  orderEmbedding_center : ∀ z : D.Z, (eO z).unop = algebraMap k B (D.τ z : k)
  a_mem : ((D.τ D.a : k) : Qb) ∈ E₀
  twistedDisNotMemOfSplit : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → D.dis ∉ w.asIdeal
  eV : D.V ≃+ Ad k ⊗[k] B
  eV_lin : ∀ (b : D.O) y, eV (b • y) = eV y * (1 ⊗ₜ[k] (eO b).unop)
  eG : D.G ≃* TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C
  groupEquiv_smul : ∀ (δ : D.G) y, eV (δ • y) = ((eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * eV y
  χ : Ad k →+ RatModInt
  χ_rat : ∀ a : k, χ (algebraMap k (Ad k) a) = (Algebra.trace ℚ k a : ℚ)
  χ_int : ∀ z : Ad k, (∀ u : Pl k, Valued.v (z u) ≤ 1) → χ z = 0
  ξ : k
  ξ_star : star ξ = -ξ
  ξ_ne : ξ ≠ 0
  ξ_sign : ∀ φ : k →+* ℂ, φ (D.τ D.a : k) = φ₀ ((D.τ D.a : k) : Qb) → φ ≠ φ₀.comp (algebraMap k Qb) →
    (φ ξ).im * (φ₀ (ξ : Qb)).im < 0
  ψ_eq : ∀ y y', D.ψ y y' = χ (algebraMap k (Ad k) ξ * trA ((1 ⊗ₜ[k] (C.b0 : B)) * dg C (eV y) * eV y'))
  Λ_open : IsOpen (eV '' D.Λ)
  Λ_cpt : IsCompact (eV '' D.Λ)
variable {D : Dat k} {C : AdelicConjHermitianUnit k B} {E₀ : Fld} {φ₀ : Qb →+* ℂ}
def Br.IsLoc (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : Loc D w) (ψ : Spl B D.N w) : Prop :=
  (∀ δ, l.cw δ = TwistedShimuraCohomology.cw ψ (b.eG δ)) ∧ ∃ g : GL (Fin D.N) (Ew k w), ∀ Y,
    ψ (pr B w (b.eV (l.ι Y))) = Y * g.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0
def Br.K (b : Br (B := B) D C E₀ φ₀) (i : Lev D) : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) := i.K.map b.eG.toMonoidHom
def AlgebraDatumExists : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdelicConjHermitianUnit k B) (S : Finset (Pl k))
  (φ₀ : Qb →+* ℂ), UnitarySimilitudeShimura.Base k E₀ → 1 < N → PositiveInvolutionDivisionAlgebra B N S →
  ∃ (D : Dat k) (b : Br (B := B) D C E₀ φ₀), D.N = N ∧
    (∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → Nonempty (Spl B D.N w) → ∃ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ) ∧
    ∀ s ∈ S, ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
def PELDatumDictionary : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (D : Dat k) [NeZero D.N]
  (b : Br (B := B) D C E₀ φ₀), UnitarySimilitudeShimura.Base k E₀ →
  (∀ i : Lev D, IsOpen (b.K i : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) ∧ IsCompact (b.K i : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C))) ∧
  (∀ (i : Lev D) (U : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)), IsOpen (U : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) → ∃ (j : Lev D),
    b.K j ≤ b.K i ⊓ U ∧ ∀ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → ∀ x ∈ j.K, a * x * a⁻¹ ∈ j.K) ∧
  (∀ (δ : D.G) (c : ℚ), 0 < c → (D.Sim δ c ↔ ∃ ν, TwistedShimuraCohomology.Sim C (C.b0 : B) (b.eG δ).1 ν ∧
    ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = Valued.v (c : Ew k u))) ∧
  (∀ (i : Lev D) (h : D.G), ∃ R : Finset (Pl k), ∀ w ∉ R, ∀ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ →
    l.Good i ∧ IsIntegralMatrix₅ (l.cw h) ∧ IsIntegralMatrix₅ (l.cw h⁻¹)) ∧
  ∀ (w : Pl k) (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE E₀ w →
    (∀ δ, l.Triv δ ↔ ∀ u : Pl k, u ≠ w → ¬ TwistedShimuraCohomology.Opp E₀ w u → pr B u ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) ∧
    (∀ δ, l.InMirabolicUnitSubgroup δ ↔ TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ E₀ (b.eG δ)) ∧
    (∀ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → l.InP a → (∀ y, l.Et y → a • y - y ∈ D.Λ) →
      (∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) → l.InMirabolicUnitSubgroup a) ∧
    (∀ δ c (a : ℕ), TwistedShimuraCohomology.IsTwistedLocalAtPlace w (b.eG δ) → IsIntegralMatrix₅ (l.cw δ⁻¹) → Valued.v (l.cw δ).det = WithZero.exp (a : ℤ) →
      TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w (((UnitarySimilitudeShimura.qw w : ℚ) ^ a)⁻¹) (b.eG c) → l.FrT (δ * c) a ∧ l.cw (δ * c) = l.cw δ) ∧
    (∀ i : Lev D, l.Good i → TwistedShimuraCohomology.GoodAt E₀ (b.K i) ψ) ∧
    (∀ K₁ : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C), IsOpen (K₁ : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) → TwistedShimuraCohomology.GoodAt E₀ K₁ ψ →
      ∃ i : Lev D, l.Good i ∧ b.K i ≤ K₁) ∧
    ∀ ψ' : Spl B D.N w, ∃ h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C, TwistedShimuraCohomology.IsTwistedLocalAtPlace w h ∧ ∀ δ, TwistedShimuraCohomology.cw ψ' (h * δ * h⁻¹) = TwistedShimuraCohomology.cw ψ δ
def UnC (sg : ℝ) (b : Br (B := B) D C E₀ φ₀) (I : UnitarySimilitudeShimura.Inf k B D.N) {s : 𝓞 k →+* ℂ} (p : InfiniteLevelPoint₂ D s)
    (τ : TwistedShimuraCohomology.Tri C I) : Prop :=
  ∃ (Γ : Submodule ℤ (Fin D.g → ℂ)) (e : _) (d : p.X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin D.g → ℂ)) (Da : Module.End ℂ d.V)
    (j : B →+ (Fin D.g → ℂ)) (E : (Fin D.g → ℂ) →ₗ[ℝ] (Fin D.g → ℂ) →ₗ[ℝ] ℝ) (c : ℚ)
    (κ : (Fin D.N → ℂ) →ₗ[ℂ] (Fin D.g → ℂ)),
    UnitarySimilitudeShimura.Unif p.X.f p.X.L D.g Γ e ∧ IsLieDifferentialOfUniformization d Γ e ℓ ∧ Lie.IsDifferentialOf d d (End.h (p.i D.a)) Da ∧
    (∀ y, j y ∈ Γ ↔ b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[k] y)) ∈ D.Λ) ∧ (∀ z ∈ Γ, ∃ y, j y = z) ∧
    (∀ y, (p.μ.η (b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[k] y)))).1 = (e.symm (QuotientAddGroup.mk (j y))).1) ∧
    UnitarySimilitudeShimura.RForm Γ E ∧ UnitarySimilitudeShimura.HasWeilPairingOfForm sg p.X.f p.X.L Γ e p.L E ∧
    (∀ y y', E (j y) (j y') = (c * trQ k (algebraMap k B b.ξ * (star y * τ.β * y')) : ℚ)) ∧
    Function.Injective κ ∧ ∀ y, ℓ (Da (ℓ.symm (j y))) - s (D.τ D.a') • j y = κ (star τ.v ᵥ* (I.ψ τ.β * I.ψ y))
structure TwistedCommonSetting : Type 1 where
  k : Fld
  E₀ : Fld
  [nk : NumberField k]
  [cm : IsCMField k]
  B : Type
  [dr : DivisionRing B]
  [al : Algebra k B]
  [sr : StarRing B]
  [sm : StarModule k B]
  [fd : FiniteDimensional k B]
  C : AdelicConjHermitianUnit k B
  S : Finset (Pl k)
  D : Dat k
  [nz : NeZero D.N]
  I : UnitarySimilitudeShimura.Inf k B D.N
  b : Br (B := B) D C E₀ I.φ
  base : UnitarySimilitudeShimura.Base k E₀
  one_lt : 1 < D.N
  dat : PositiveInvolutionDivisionAlgebra B D.N S
  loc : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → Nonempty (Spl B D.N w) → ∃ (l : Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ
  div : ∀ s ∈ S, ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
  sg : ℝ
  hsg : sg = 1 ∨ sg = -1
  un1 : UnitarySimilitudeShimura.WeilPairingFromForm sg
  un2 : UnitarySimilitudeShimura.RiemannFormAlgebraisation sg
attribute [instance] TwistedCommonSetting.nk TwistedCommonSetting.cm TwistedCommonSetting.dr TwistedCommonSetting.al TwistedCommonSetting.sr TwistedCommonSetting.sm TwistedCommonSetting.fd TwistedCommonSetting.nz
namespace TwistedCommonSetting
open _root_.UnitaryShimuraModels.UnitaryAlgebraSetting
variable (c : TwistedCommonSetting)
abbrev ComplexTowerPoint : Type 1 := InfiniteLevelPoint₂ c.D (sC c.k c.I.φ)
abbrev Tri : Type := TwistedShimuraCohomology.Tri c.C c.I
abbrev Un (p : c.ComplexTowerPoint) (τ : c.Tri) : Prop := UnC c.sg c.b c.I p τ
end TwistedCommonSetting
def UniformisationExists : Prop := ∀ c : TwistedCommonSetting, (∀ p : c.ComplexTowerPoint, ∃ τ, c.Un p τ)
def UniformisationSurjective₂ : Prop := ∀ c : TwistedCommonSetting, (∀ τ, ∃ p : c.ComplexTowerPoint, c.Un p τ)
def UniformisationRelIffHom : Prop := ∀ c : TwistedCommonSetting,
  (∀ (p p' : c.ComplexTowerPoint) τ τ' (δ : c.D.G), c.Un p τ → c.Un p' τ' →
    (Rel δ p' p ↔ ∃ γ lam, τ.Hom τ' γ lam (c.b.eG δ).1)) ∧
  (∀ (p : c.ComplexTowerPoint) τ τ' γ lam, c.Un p τ → τ.Hom τ' γ lam 1 → c.Un p τ') ∧
  (∀ (p p' : c.ComplexTowerPoint) τ, c.Un p τ → Rel 1 p p' → c.Un p' τ) ∧
  ∀ (p : c.ComplexTowerPoint) τ γ lam (δ : c.D.G) (m : ℕ) (φ : Hom p.X p.X) (μ : ℂ), c.Un p τ →
    τ.Hom τ γ lam (c.b.eG δ).1 → (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y)) → LieScal p φ μ →
    μ * lam = m
def PerEx : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (R : Type) [CommRing R] [IsDedekindDomain R] (s₀ : 𝓞 c.k →+* R)
  (S₀ : Sh i s₀) (ρ : R →+* ℂ) (Y : SmallScheme₄) (f : Y ⟶ Sp ℂ) (a : Y ⟶ S₀.X), Function.Injective ρ →
  ρ.comp s₀ = sC c.k c.I.φ → i.Ok s₀ → IsPullback a f S₀.f (spm ρ) →
  ∃ (P : Per f c.D.N) (β : P.J → c.Bˣ) (x : P.J → UnitaryTraceComparison.FiniteAdelicUnits c.k c.B),
    (∀ j, P.Q j = -(c.I.ψ ((β j)⁻¹ : c.Bˣ))ᵀ ∧ star (β j : c.B) = β j) ∧
    (∀ j, ∀ u ∈ UnitarySimilitudeShimura.Neg (P.Q j), ∃ (τ : c.Tri) (p : c.ComplexTowerPoint) (o : NaiveModuliObject₂ i ℂ), τ.β = β j ∧ τ.x = x j ∧
      star τ.v ᵥ* c.I.ψ τ.β = u ∧ c.Un p τ ∧ IsImageAtLevel₂ i p o ∧ P.π j u ≫ a ≫ S₀.c = S₀.pt ρ o) ∧
    ∀ ω : Coc S₀.X, HodgeBundleData S₀ ω → Nonempty (P.Taut ω a)
def RealApp : Prop := ∀ (c : TwistedCommonSetting) (τ : c.Tri), ∀ u ∈ UnitarySimilitudeShimura.Neg (-(c.I.ψ (τ.β⁻¹ : c.Bˣ))ᵀ),
  UnitarySimilitudeShimura.Neg (-(c.I.ψ (τ.β⁻¹ : c.Bˣ))ᵀ) ⊆ closure {w | ∃ γ : c.Bˣ, star (γ : c.B) * τ.β * γ = τ.β ∧
    ∃ z : ℂ, z ≠ 0 ∧ w = z • ((c.I.ψ γ)ᵀ *ᵥ u)}
def GenFib : Prop := ∀ (c : TwistedCommonSetting) (K : Type) [Field K] [CharZero K] (s₀ : 𝓞 c.k →+* K), Function.Injective s₀ →
  ∀ (i : Lev c.D) (S : Sh i s₀), IsProj S.f
def GenPure : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)),
  (∀ Z ∈ irreducibleComponents S.X, ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z)
def GenSmooth : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)),
  SmoothOfRelativeDimension (c.D.N - 1) S.f
def CMPointsAlgebraic : Prop := ∀ (c : TwistedCommonSetting) (τ : c.Tri) γ lam δ, τ.Hom τ γ lam δ → (minpoly c.k (γ : c.B)).natDegree = c.D.N →
  ∃ (p : InfiniteLevelPoint₂ c.D (sQ c.k)) (p' : c.ComplexTowerPoint), InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ
end TwistedShimuraGeometry

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Kw Lev Loc IsImageAtLevel₂ OrdAff Rel Sh T1 InfiniteLevelPoint₂ cj qw sQ sW)
open AbS
structure ShimuraTowerIdentification (c : TwistedCommonSetting) (T : TwistedShimuraCohomology.Tower c.C c.I) : Type 1 where
  cls : InfiniteLevelPoint₂ c.D (sQ c.k) → T.Pt
  surj : Function.Surjective cls
  rel : ∀ p p' δ, cls p' = T.act (cls p) (c.b.eG δ) ↔ Rel δ p p'
  sm : ∀ K, T.sm K ↔ ∃ (i : Lev c.D) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C), K = cj h (c.b.K i)
  iso : ∀ (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)), ∃ e : T.S (c.b.K i) ≅ S.X,
    e.hom ≫ S.f = T.f _ ∧ ∀ p u, IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (cls p)).1 ≫ e.hom ≫ S.c = S.pt (algebraMap c.k Qb) u
  un : ∀ p τ, T.Un (cls p) τ ↔ ∃ p' : c.ComplexTowerPoint, InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ p p' ∧ c.Un p' τ
def TowerEx : Prop := ∀ c : TwistedCommonSetting, ∃ T : TwistedShimuraCohomology.Tower c.C c.I, Nonempty (ShimuraTowerIdentification c T)
def ModelEx : Prop := ∀ (c : TwistedCommonSetting) (T : TwistedShimuraCohomology.Tower c.C c.I) (_ : ShimuraTowerIdentification c T) (w : Pl c.k) (l : Loc c.D w)
  (ψ : Spl c.B c.D.N w) (i : Lev c.D) (S : Sh i (sW w)), c.b.IsLoc l ψ → UnitarySimilitudeShimura.SplitE c.E₀ w → UnitarySimilitudeShimura.Far c.S w →
  l.Good i → ∃ M : TwistedShimuraCohomology.Model T c.E₀ (c.b.K i) ψ, OrdAff l S → M.Aff
def ModelConj : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdelicConjHermitianUnit k B) (I : UnitarySimilitudeShimura.Inf k B N) (T : TwistedShimuraCohomology.Tower C I)
  (K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) (w : Pl k) (ψ ψ' : Spl B N w) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (M : TwistedShimuraCohomology.Model T E₀ K ψ),
  T.sm K → (∀ δ, TwistedShimuraCohomology.cw ψ' (h * δ * h⁻¹) = TwistedShimuraCohomology.cw ψ δ) →
  (TwistedShimuraCohomology.GoodAt E₀ K ψ → TwistedShimuraCohomology.GoodAt E₀ (cj h K) ψ') ∧ ∃ M' : TwistedShimuraCohomology.Model T E₀ (cj h K) ψ', M.Aff → M'.Aff
def AffEx : Prop := ∀ (c : TwistedCommonSetting) (i : Lev c.D), ∃ R : Finset (Pl c.k), ∀ w ∉ R, ∀ l : Loc c.D w, qw w = l.p →
  Valued.v ((l.p : ℕ) : Kw w) = WithZero.exp (-1 : ℤ) → ∃ S : Sh i (sW w), OrdAff l S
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
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
def Sat (b : Br (B := B) D C E₀ φ₀) : Prop := ∀ β : B,
  (∀ y ∈ D.Λ, b.eV.symm (b.eV y * (1 ⊗ₜ[k] β)) ∈ D.Λ) → ∃ o, (b.eO o).unop = β
def Stab (b : Br (B := B) D C E₀ φ₀) (w : Pl k) : Prop := ∀ z : Ew k w, Valued.v z ≤ 1 →
  ∀ y ∈ D.Λ, b.eV.symm (singleTerm₂ w z • b.eV y) ∈ D.Λ
def DivisionPlaceDatum : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (s : Pl k), Sat b → Stab b s → (∀ x : LocalAlgebraAt B s, x ≠ 0 → IsUnit x) →
  ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
def LocalLatticeDatum : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (ψ : Spl B D.N w) (c : Ew k w) (g₁ : (LocalAlgebraAt B w)ˣ), UnitarySimilitudeShimura.Base k E₀ → Sat b →
  (∀ u, UnitarySimilitudeShimura.SplitE E₀ u → Stab b u) → UnitarySimilitudeShimura.SplitE E₀ w → c ≠ 0 →
  (∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ (y * g₁))) → ∃ l : Loc D w, b.IsLoc l ψ
end TwistedShimuraGeometry.PELDatumTransport

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
export _root_.UnitaryShimuraModels.PELDatumExistence (IsCompactOpenSubgroup₃ Set' c_fin nsmul_inv tA tA_mul_comm tA_dag_eq_conj tA_mul_tmul_eq_repr_baseChange tA_apply_eq_trL_pr)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]


variable (C : AdelicConjHermitianUnit k B) (ξ : k)
def TwistedTraceForm (y y' : Ad k ⊗[k] B) : Ad k := algebraMap k (Ad k) ξ * tA ((1 ⊗ₜ[k] (C.b0 : B)) * dg C y * y')
theorem twistedTraceForm_smul_right (a : Ad k) (y y' : Ad k ⊗[k] B) : TwistedTraceForm C ξ y (a • y') = a * TwistedTraceForm C ξ y y' := by
  simp only [TwistedTraceForm, mul_smul_comm, map_smul, smul_eq_mul]; ring
theorem Tf_eq_dag_mul_b0_mul (y y' : Ad k ⊗[k] B) :
    TwistedTraceForm C ξ y y' = algebraMap k (Ad k) ξ * tA (dag B (adc C) y * (1 ⊗ₜ[k] (C.b0 : B)) * y') := by
  rw [TwistedTraceForm, dag_mul_b0_eq_b0_mul_dg]
theorem twistedTraceForm_smul_left (a : Ad k) (y y' : Ad k ⊗[k] B) : TwistedTraceForm C ξ (a • y) y' = C.c a * TwistedTraceForm C ξ y y' := by
  simp only [TwistedTraceForm, twistedAdjoint_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]; ring
theorem twistedTraceForm_mul_tmul_star (b : B) (y y' : Ad k ⊗[k] B) : TwistedTraceForm C ξ (y * 1 ⊗ₜ[k] b) y' = TwistedTraceForm C ξ y (y' * 1 ⊗ₜ[k] star b) := by
  rw [Tf_eq_dag_mul_b0_mul, Tf_eq_dag_mul_b0_mul, adjointInvolution_mul, dagger_one_tmul, mul_assoc, mul_assoc, tA_mul_comm]; simp only [mul_assoc]
theorem twistedTraceForm_mul_left (g y y' : Ad k ⊗[k] B) : TwistedTraceForm C ξ (g * y) y' = TwistedTraceForm C ξ y (dg C g * y') := by
  rw [TwistedTraceForm, TwistedTraceForm, twistedAdjoint_mul]; simp only [mul_assoc]
theorem continuous_twistedTraceForm : Continuous fun p : (Ad k ⊗[k] B) × (Ad k ⊗[k] B) => TwistedTraceForm C ξ p.1 p.2 := by
  simp only [Tf_eq_dag_mul_b0_mul]
  exact continuous_const.mul ((IsModuleTopology.continuous_of_linearMap tA).comp
    ((((cont_groupAlgebraAdjoint (C : AdConj k)).comp continuous_fst).mul continuous_const).mul continuous_snd))

theorem twistedTraceForm_singleAdelicAlgebra {w u : Pl k} (h : conjPlace k w = u) (x : Ad k ⊗[k] B) (y : LocalAlgebraAt B u) : TwistedTraceForm C ξ x (singleAdelicAlgebra u y) =
    singleTerm₂ u (algebraMap k _ ξ * trL (Ew k u) _ ((1 ⊗ₜ[k] (C.b0 : B)) * twistedLocalAdjoint C h (pr B w x) * y)) :=
  FiniteAdeleRing.ext _ fun v => by
  rw [TwistedTraceForm, ad_mul, tA_apply_eq_trL_pr, map_mul (pr B v), map_mul (pr B v)]
  by_cases e : v = u
  · subst e
    rw [singleAdele_apply_self, pr_singleAdelicAlgebra, pr_dag_twisted C h]; rfl
  · rw [singleAdele_apply_of_ne e, pr_singleAdelicAlgebra_ne e, mul_zero, map_zero, mul_zero]




def CharacterTraceForm (χ : Ad k →+ RatModInt) : Ad k ⊗[k] B →+ Ad k ⊗[k] B →+ RatModInt :=
  AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun y' => χ (TwistedTraceForm C ξ y y')) fun a b => by
    simp only [TwistedTraceForm, mul_add, map_add]) fun a b => AddMonoidHom.ext fun y' => by
    simp only [TwistedTraceForm, mul_add, map_add, add_mul, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
theorem Ps_apply (χ : Ad k →+ RatModInt) (y y' : Ad k ⊗[k] B) : CharacterTraceForm C ξ χ y y' = χ (TwistedTraceForm C ξ y y') := rfl
theorem Ps_smul (χ : Ad k →+ RatModInt) (a : Ad k) (y y' : Ad k ⊗[k] B) : CharacterTraceForm C ξ χ (a • y) y' = CharacterTraceForm C ξ χ y (C.c a • y') := by
  rw [Ps_apply, Ps_apply, twistedTraceForm_smul_left, twistedTraceForm_smul_right]

variable {ξ} {N : ℕ} {χ : Ad k →+ RatModInt} (H : Set' N B ξ χ)
include H
theorem Ps_skew (y y' : Ad k ⊗[k] B) : CharacterTraceForm C ξ χ y y' = -CharacterTraceForm C ξ χ y' y := by
  have := H.cen
  rw [Ps_apply, Ps_apply, ← H.chi.conj (C : AdConj k), ← map_neg, Tf_eq_dag_mul_b0_mul, Tf_eq_dag_mul_b0_mul, map_mul, ← tA_dag_eq_conj H.dim, adjointInvolution_mul,
    adjointInvolution_mul, adjointInvolution_adjointInvolution, dag_one_tmul_b0, ← mul_assoc,
    show C.c (algebraMap k _ ξ) = algebraMap k _ (star ξ) from (adc C.toAdConj).ext ξ, H.st, map_neg, neg_mul]


theorem Ps_alt (y : Ad k ⊗[k] B) : CharacterTraceForm C ξ χ y y = 0 := by
  rw [← nsmul_inv two_pos y]
  set z := ((2 : ℕ) : k)⁻¹ • y
  have := Ps_skew C H z z
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, two_smul ℕ (CharacterTraceForm C ξ χ z z), add_eq_zero_iff_eq_neg.2 this, smul_zero]
theorem Ps_bd {Y : AddSubgroup (Ad k ⊗[k] B)} (h : IsCompactOpenSubgroup₃ Y) : ∃ D : ℕ, 0 < D ∧
    (∀ x ∈ Y, ∀ y ∈ Y, CharacterTraceForm C ξ χ x (D • y) = 0) ∧ ∀ y, (∀ x ∈ Y, CharacterTraceForm C ξ χ x y = 0) → D • y ∈ Y := by
  obtain ⟨D₁, p₁, h₁⟩ := den_cpt (finiteIntegralAdeles k).toAddSubgroup isOpen_finiteIntegralAdeles den_ad ((h.cpt.prod h.cpt).image (continuous_twistedTraceForm C ξ))
  obtain ⟨D₂, p₂, h₂⟩ := H.chi.den
  let e := Module.finBasis k B
  obtain ⟨e', he⟩ := exists_dual e
  let x : _ → Ad k ⊗[k] B := fun i => 1 ⊗ₜ star ((ξ⁻¹ • e' i) * ((C.b0⁻¹ : Bˣ) : B))
  have hx : ∀ y i, TwistedTraceForm C ξ (x i) y = (e.baseChange (Ad k)).repr y i := fun y i => by
    have hb : (1 ⊗ₜ[k] ((ξ⁻¹ • e' i) * ((C.b0⁻¹ : Bˣ) : B)) : Ad k ⊗[k] B) * (1 ⊗ₜ[k] (C.b0 : B)) = 1 ⊗ₜ[k] (ξ⁻¹ • e' i) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [Tf_eq_dag_mul_b0_mul, dagger_one_tmul, star_star, hb, tA_mul_comm, TensorProduct.tmul_smul, mul_smul_comm, ← algebraMap_smul (Ad k), map_smul,
      tA_mul_tmul_eq_repr_baseChange he, smul_eq_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ H.ne, map_one, one_mul]
  obtain ⟨D₃, p₃, h₃⟩ := h.cpt_den (((hat_cpt (E := k)).prod (Set.finite_range x).isCompact).image continuous_smul)
  obtain ⟨D₄, p₄, h₄⟩ := h.cpt_den (isCompact_adelicBasisLattice e)
  refine ⟨D₁ * (D₄ * (D₂ * D₃)), by positivity, fun a ha b hb => ?_, fun y hy => ?_⟩
  · rw [mul_comm, mul_smul, map_nsmul, map_nsmul, Ps_apply, ← map_nsmul, H.chi.int _ (h₁ _ ⟨(a, b), ⟨ha, hb⟩, rfl⟩),
      smul_zero]
  · rw [mul_smul, mul_smul]
    refine nsmul_mem (h₄ _ fun i => ?_) _
    rw [mul_smul, map_nsmul, Finsupp.smul_apply]
    refine h₂ _ fun z hz => ?_
    have := hy _ (h₃ _ ⟨(C.c z, x i), ⟨c_fin H.chi C hz, i, rfl⟩, rfl⟩)
    rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, Ps_apply, twistedTraceForm_smul_left, C.invol, hx] at this
    exact this



















end TwistedShimuraGeometry.PELDatumTransport

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
export _root_.UnitaryShimuraModels.PELDatumExistence (IsCompactOpenSubgroup₃ IsChi Set' approx tA)
def DatP : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (ξ : k)
  (χ : Ad k →+ RatModInt) (Λ : AddSubgroup (Ad k ⊗[k] B)) (a : 𝓞 k) (t n : ℤ), Set' N B ξ χ → IsCompactOpenSubgroup₃ Λ →
  (∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0) → Odd t → ((a : k) : Qb) ∈ E₀ → (a : k) + star (a : k) = t →
  (a : k) * star (a : k) = n → a ≠ t - a → (∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → a - (t - a) ∉ w.asIdeal) →
  (∀ y ∈ Λ, (a : k) • y ∈ Λ) →
  (∀ φ : k →+* ℂ, φ (a : k) = φ₀ ((a : k) : Qb) → φ ≠ φ₀.comp (algebraMap k Qb) → (φ ξ).im * (φ₀ (ξ : Qb)).im < 0) →
  ∃ (D : Dat k) (b : Br (B := B) D C E₀ φ₀), D.N = N ∧ Sat b ∧ ∀ y, b.eV.symm y ∈ D.Λ ↔ y ∈ Λ
def GlobalLatticeDatum₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdelicConjHermitianUnit k B) (ξ : k) (χ : Ad k →+ RatModInt),
  Set' N B ξ χ → ∃ Λ : AddSubgroup (Ad k ⊗[k] B), IsCompactOpenSubgroup₃ Λ ∧ (∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0) ∧
    (∀ w, conjPlace k w ≠ w → ∀ z : Ew k w, Valued.v z ≤ 1 → ∀ y ∈ Λ, singleTerm₂ w z • y ∈ Λ) ∧
    (∀ w, conjPlace k w ≠ w → Nonempty (Spl B N w) → ∃ (ψ : Spl B N w) (c : Ew k w) (g₁ : (LocalAlgebraAt B w)ˣ), c ≠ 0 ∧
      ∀ y : LocalAlgebraAt B w, singleAdelicAlgebra w y ∈ Λ ↔ IsIntegralMatrix₅ (c • ψ (y * g₁))) ∧
    ∃ m : ℕ, 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ m → ∃ w, conjPlace k w = w ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      ∀ z ∈ finiteIntegralAdeles k, ∀ y ∈ Λ, m • z • y ∈ Λ
def GFullP : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdelicConjHermitianUnit k B) (ξ : k) (χ : Ad k →+ RatModInt)
  (Λ : AddSubgroup (Ad k ⊗[k] B)) (g : (Ad k ⊗[k] B)ˣ) (u : RatModInt ≃+ RatModInt), Set' N B ξ χ → IsCompactOpenSubgroup₃ Λ →
  (∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0) → (∀ y, g.val * y ∈ Λ ↔ y ∈ Λ) →
  (∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
    CharacterTraceForm C ξ χ (m • (g.val * y)) (g.val * y') = u (CharacterTraceForm C ξ χ (m • y) y')) → g ∈ TwistedShimuraCohomology.GUs B C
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
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels.PELDatumExistence hiding PELDatumProperty DivisionPlaceProperty GFullP PELLatticeProperty LocalDatumProperty CharacterTraceForm₂ Ps_alt Ps_apply Ps_bd Ps_skew Ps_smul Sat Stab TwistedAdelicTraceForm twistedAdelicTraceForm_mul_tmul_star continuous_twistedAdelicTraceForm twistedAdelicTraceForm_mul_left twistedAdelicTraceForm_smul_left twistedAdelicTraceForm_smul_right twistedAdelicTraceForm_singleAdelicAlgebra
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.AlgebraDatumGroup
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumConstruction
export _root_.UnitaryShimuraModels.PELDatumConstruction (LatticeAsOrderModule latticeRightStarOrder_finite_free O_span LatticeRightStarOrder alg_cen ex_e ex_tau orderToAlgebra fO_injective rank_B)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]
variable {C : AdelicConjHermitianUnit k B} {ξ : k} {χ : Ad k →+ RatModInt} {Λ : AddSubgroup (Ad k ⊗[k] B)}

theorem G_smul (δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (y : Ad k ⊗[k] B) : δ • y = δ.1.val * y := rfl

theorem sat (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0) {β : B} (hβ : ∀ y ∈ Λ, y * 1 ⊗ₜ[k] β ∈ Λ) :
    MulOpposite.op β ∈ LatticeRightStarOrder Λ := fun y hy => ⟨hβ y hy, (hd _).2 fun y' hy' => by
  rw [Ps_apply, twistedTraceForm_mul_tmul_star, star_star, ← Ps_apply]
  exact (hd y).1 hy _ (hβ y' hy')⟩

theorem g_sim (hχ : IsChi χ) (δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : ∃ (c : ℚ) (u : RatModInt ≃+ RatModInt), 0 < c ∧
    ∀ y y' : Ad k ⊗[k] B, CharacterTraceForm C ξ χ (δ • y) (δ • y') = u (CharacterTraceForm C ξ χ ((algebraMap ℚ k c) • y) y') := by
  obtain ⟨ν, hν⟩ := δ.2
  obtain ⟨c, u, hc, h⟩ := hχ.sim ν
  refine ⟨c, u, hc, fun y y' => ?_⟩
  replace hν := TwistedShimuraCohomology.auxiliary_characterisation.1 hν
  have e : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) * y' = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) • y' := by
    rw [Algebra.smul_def]; rfl
  rw [G_smul, G_smul, Ps_apply, twistedTraceForm_mul_left, ← mul_assoc, hν, e, twistedTraceForm_smul_right, h, Ps_apply, ← algebraMap_smul (Ad k), twistedTraceForm_smul_left, C.ext]
  simp

theorem g_end (h : IsCompactOpenSubgroup₃ Λ) (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0)
    (α : (_ ⧸ LatticeAsOrderModule Λ) →ₗ[LatticeRightStarOrder Λ] (_ ⧸ LatticeAsOrderModule Λ)) : ∃ g, ∀ y, α ((LatticeAsOrderModule Λ).mkQ y) = (LatticeAsOrderModule Λ).mkQ (g * y) :=
  h.exists_eq_mul_left_of_linear (LatticeAsOrderModule Λ).mkQ.toAddMonoidHom (α.comp (LatticeAsOrderModule Λ).mkQ).toAddMonoidHom (fun _ => Submodule.Quotient.mk_eq_zero _)
    (LatticeAsOrderModule Λ).mkQ_surjective
    (fun y hy => by
      change α ((LatticeAsOrderModule Λ).mkQ y) = 0
      rw [show (LatticeAsOrderModule Λ).mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero])
    fun β hβ y z e => by
      change α ((LatticeAsOrderModule Λ).mkQ y) = (LatticeAsOrderModule Λ).mkQ z at e
      change α ((LatticeAsOrderModule Λ).mkQ ((⟨_, sat hd hβ⟩ : LatticeRightStarOrder Λ) • y)) = (LatticeAsOrderModule Λ).mkQ ((⟨_, sat hd hβ⟩ : LatticeRightStarOrder Λ) • z)
      rw [map_smul, map_smul, map_smul, e]

theorem g_full (hG : GFullP) {N : ℕ} (H : Set' N B ξ χ) (h : IsCompactOpenSubgroup₃ Λ)
    (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0) (α : (_ ⧸ LatticeAsOrderModule Λ) ≃ₗ[LatticeRightStarOrder Λ] (_ ⧸ LatticeAsOrderModule Λ)) (u : RatModInt ≃+ RatModInt)
    (hu : ∀ (m : ℕ) (y y' z z' : Ad k ⊗[k] B), 0 < m → m • y ∈ LatticeAsOrderModule Λ → m • y' ∈ LatticeAsOrderModule Λ →
      α ((LatticeAsOrderModule Λ).mkQ y) = (LatticeAsOrderModule Λ).mkQ z → α ((LatticeAsOrderModule Λ).mkQ y') = (LatticeAsOrderModule Λ).mkQ z' →
      CharacterTraceForm C ξ χ (m • z) z' = u (CharacterTraceForm C ξ χ (m • y) y')) :
    ∃ δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C, (∀ y, δ • y ∈ LatticeAsOrderModule Λ ↔ y ∈ LatticeAsOrderModule Λ) ∧ ∀ y, (LatticeAsOrderModule Λ).mkQ (δ • y) = α ((LatticeAsOrderModule Λ).mkQ y) := by
  obtain ⟨g, hg⟩ := g_end h hd α.toLinearMap
  obtain ⟨g', hg'⟩ := g_end h hd α.symm.toLinearMap
  simp only [LinearEquiv.coe_coe] at hg hg'
  have one : ∀ a : Ad k ⊗[k] B, (∀ y, (LatticeAsOrderModule Λ).mkQ (a * y) = (LatticeAsOrderModule Λ).mkQ y) → a = 1 := fun a ha =>
    sub_eq_zero.1 (h.faith fun y => by
      rw [sub_mul, one_mul]; exact (Submodule.Quotient.eq (LatticeAsOrderModule Λ)).1 (ha y))
  let x : (Ad k ⊗[k] B)ˣ := ⟨g, g', one _ fun y => by rw [mul_assoc, ← hg, ← hg', α.apply_symm_apply],
    one _ fun y => by rw [mul_assoc, ← hg', ← hg, α.symm_apply_apply]⟩
  have hx : ∀ y, g * y ∈ LatticeAsOrderModule Λ ↔ y ∈ LatticeAsOrderModule Λ := fun y => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      ← Submodule.mkQ_apply, ← hg, α.map_eq_zero_iff]
  exact ⟨⟨x, hG k B N C ξ χ Λ x u H h hd hx fun m y y' hm h1 h2 => hu m y y' _ _ hm h1 h2 (hg y) (hg y')⟩,
    hx, fun y => (hg y).symm⟩
end TwistedShimuraGeometry.AlgebraDatumGroup
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.AlgebraDatumGroup in
open _root_.UnitaryShimuraModels.PELDatumConstruction hiding G_smul g_end g_full g_sim sat in
theorem TwistedShimuraGeometry.datumTransport_of_groupStatement (hG : TwistedShimuraGeometry.PELDatumTransport.GFullP) : TwistedShimuraGeometry.PELDatumTransport.DatP := by
  intro k E₀ _ _ B _ _ _ _ _ N C φ₀ ξ χ Λ a t n H h hd ht ha htr hnm hne hsp haΛ hsg
  have := H.cen
  obtain ⟨τ, hτ, τi, rz⟩ := ex_tau h
  obtain ⟨_, _⟩ := latticeRightStarOrder_finite_free h
  have hk : Module.finrank ℚ k * Module.finrank k B = 2 * (InfinitePlace.nrComplexPlaces k * N ^ 2) := by
    rw [H.dim, IsTotallyComplex.finrank k, mul_assoc]
  obtain ⟨e, e1, e2, e3⟩ := ex_e h hk
  have m := sat hd (β := algebraMap k B a) fun y hy => by rw [_root_.UnitaryShimuraModels.PELDatumConstruction.mul_alg]; exact haΛ y hy
  let a₀ : Subring.center (LatticeRightStarOrder Λ) := ⟨_, alg_cen Λ m⟩
  have ta : τ a₀ = a := Subtype.ext ((algebraMap k B).injective (hτ a₀).symm)
  have sa : star (algebraMap k B a) = algebraMap k B (star (a : k)) := (algebraMap_star_comm _).symm
  let D : UnitaryShimuraModels.Dat k :=
    { g := InfinitePlace.nrComplexPlaces k * N ^ 2
      N := N
      O := LatticeRightStarOrder Λ
      g_pos := by
        have := mul_pos (Module.finrank_pos (R := ℚ) (M := k)) (Module.finrank_pos (R := k) (M := B))
        omega
      rk := (rank_B (orderToAlgebra Λ) (fO_injective Λ) (O_span h)).trans hk
      rkZ := by rw [rz, ← hk, H.dim, mul_comm]
      a := a₀
      t₀ := t
      m₀ := n
      odd := ht
      a_tr := fO_injective Λ (by
        change algebraMap k B a + star (algebraMap k B a) = (t : B)
        rw [sa, ← map_add, htr, map_intCast])
      a_mul_star := fO_injective Λ (by
        change star (algebraMap k B a) * algebraMap k B a = (n : B)
        rw [sa, ← map_mul, mul_comm, hnm, map_intCast])
      τ := τ
      τ_inj := τi
      a_ne := by rw [map_sub, map_intCast, ta]; exact hne
      V := Ad k ⊗[k] B
      modQ := Module.compHom _ (algebraMap ℚ k)
      Λ := LatticeAsOrderModule Λ
      tors := h.den
      e := e
      e_mem := e1
      e_span := e2
      e_ind := e3
      ψ := CharacterTraceForm C ξ χ
      perf := hd
      ψ_skew := Ps_skew C H
      ψ_adj := fun b y y' => congrArg χ (twistedTraceForm_mul_tmul_star C ξ b.1.unop y y')
      G := TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C
      G_lin := fun δ b y => (mul_assoc _ _ _).symm
      G_commensurable := fun δ => h.mulL δ.1.val
      G_sim := g_sim H.chi
      G_full := g_full hG H h hd
      G_faith := fun δ hδ => Subtype.ext (Units.ext (sub_eq_zero.1 (h.faith fun y => by
        rw [sub_mul]; exact (congrArg (fun x => _ - x ∈ Λ) (one_mul y)).mpr (hδ y)))) }
  have im : (AddEquiv.refl (Ad k ⊗[k] B)) '' (LatticeAsOrderModule Λ) = Λ := Set.image_id _
  refine ⟨D,
    { eO := (LatticeRightStarOrder Λ).subtype.toRingHom
      twistedIntegersEquivInjective := Subtype.val_injective
      orderEquiv_star := fun _ => rfl
      orderEmbedding_span := O_span h
      orderEmbedding_center := hτ
      a_mem := by change ((τ a₀ : k) : Qb) ∈ E₀; rw [ta]; exact ha
      twistedDisNotMemOfSplit := fun w hw => by
        change τ a₀ - τ (t - a₀) ∉ _
        rw [map_sub, map_intCast, ta]; exact hsp w hw
      eV := AddEquiv.refl _
      eV_lin := fun _ _ => rfl
      eG := MulEquiv.refl _
      groupEquiv_smul := fun _ _ => rfl
      χ := χ
      χ_rat := H.chi.rat
      χ_int := H.chi.int
      ξ := ξ
      ξ_star := H.st
      ξ_ne := H.ne
      ξ_sign := by change ∀ φ : k →+* ℂ, φ (τ a₀ : k) = φ₀ ((τ a₀ : k) : Qb) → _; rw [ta]; exact hsg
      ψ_eq := fun _ _ => rfl
      Λ_open := (congrArg IsOpen im).mpr h.opn
      Λ_cpt := (congrArg IsCompact im).mpr h.cpt }, rfl, fun β hβ => ⟨⟨_, sat hd hβ⟩, rfl⟩, fun _ => Iff.rfl⟩
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.PELDatumTransport
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PELDatumExistence
export _root_.UnitaryShimuraModels.PELDatumExistence (IsCompactOpenSubgroup₃ Set' nsmul_inv)
namespace PELFormScalarApproximation
open _root_.UnitaryShimuraModels.PELDatumExistence.PELFormScalarApproximation
export _root_.UnitaryShimuraModels.PELDatumExistence.PELFormScalarApproximation (AdelicLinearFormExtension₂ Lm_tmul ex_l ratModInt_exists_int_smul_on_torsion small)
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]


variable {Λ : AddSubgroup (Ad k ⊗[k] B)}



variable {ξ : k} {N : ℕ} {χ : Ad k →+ RatModInt} {C : AdelicConjHermitianUnit k B}

theorem near (H : Set' N B ξ χ) (h : IsCompactOpenSubgroup₃ Λ) (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0)
    (g : Ad k ⊗[k] B) (u : RatModInt →+ RatModInt)
    (hg : ∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
      CharacterTraceForm C ξ χ (m • (g * y)) (g * y') = u (CharacterTraceForm C ξ χ (m • y) y')) {n : ℕ} (hn : 0 < n) :
    ∃ a : ℤ, (n : k)⁻¹ • (dg C g * g - (a : Ad k ⊗[k] B)) ∈ Λ := by
  obtain ⟨D, D0, hD⟩ := h.den 1
  have hm : 0 < n * D := by positivity
  obtain ⟨a, ha⟩ := ratModInt_exists_int_smul_on_torsion u hm
  refine ⟨a, ?_⟩
  set hh := dg C g * g
  set y' : Ad k ⊗[k] B := (n : k)⁻¹ • 1 with hy
  have hy' : (n * D) • y' ∈ Λ := by
    have : n • y' = 1 := nsmul_inv hn 1
    rw [mul_comm, mul_smul, this]
    exact hD
  have key : ∀ z ∈ Λ, CharacterTraceForm C ξ χ z ((hh - (a : Ad k ⊗[k] B)) * y') = 0 := fun z hz => by
    have my : (n * D) • (((n * D : ℕ) : k)⁻¹ • z) = z := nsmul_inv hm z
    have e := hg (n * D) (((n * D : ℕ) : k)⁻¹ • z) y' hm (my.symm ▸ hz) hy'
    rw [my, ← mul_smul_comm, my] at e
    have e1 : CharacterTraceForm C ξ χ (g * z) (g * y') = CharacterTraceForm C ξ χ z (hh * y') := by
      rw [Ps_apply, Ps_apply, twistedTraceForm_mul_left, mul_assoc]
    have tor : (n * D) • CharacterTraceForm C ξ χ z y' = 0 := by
      rw [← map_nsmul]; exact (hd z).1 hz _ hy'
    rw [e1, ha _ tor] at e
    rw [sub_mul, map_sub, e, ← zsmul_eq_mul, map_zsmul, sub_self]
  have := (hd _).2 fun z hz => by rw [Ps_skew C H, key z hz, neg_zero]
  rwa [hy, mul_smul_comm, mul_one] at this

theorem scal (H : Set' N B ξ χ) (h : IsCompactOpenSubgroup₃ Λ) (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm C ξ χ y y' = 0)
    (g : Ad k ⊗[k] B) (u : RatModInt →+ RatModInt)
    (hg : ∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
      CharacterTraceForm C ξ χ (m • (g * y)) (g * y') = u (CharacterTraceForm C ξ χ (m • y) y')) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k, dg C g * g = ν ⊗ₜ[k] (1 : B) := by
  obtain ⟨l, hl⟩ := ex_l (k := k) (B := B)
  have cL : Continuous (AdelicLinearFormExtension₂ l) := IsModuleTopology.continuous_of_linearMap _
  set hh := dg C g * g
  have L1 : ∀ a : ℤ, AdelicLinearFormExtension₂ l (a : Ad k ⊗[k] B) = a := fun a => by
    rw [← mul_one (a : Ad k ⊗[k] B), ← zsmul_eq_mul, map_zsmul, Algebra.TensorProduct.one_def, Lm_tmul, hl]
    simp
  refine ⟨AdelicLinearFormExtension₂ l hh, ?_, ?_⟩
  · refine mem_closure_iff.2 fun o ho hν => ?_
    obtain ⟨n, hn, h1⟩ := small h (U := (fun y => AdelicLinearFormExtension₂ l hh - AdelicLinearFormExtension₂ l y) ⁻¹' o)
      (ho.preimage (continuous_const.sub cL)) (by simpa using hν)
    obtain ⟨a, ha⟩ := near H h hd g u hg hn
    have := h1 _ ha
    rw [Set.mem_preimage, nsmul_inv hn, map_sub, L1, sub_sub_cancel] at this
    exact ⟨_, this, (a : ℚ), by simp⟩
  · let T : Ad k ⊗[k] B →+ Ad k ⊗[k] B := AddMonoidHom.mk' (fun y => AdelicLinearFormExtension₂ l y ⊗ₜ[k] (1 : B)) fun a b => by
      rw [map_add, TensorProduct.add_tmul]
    have cT : Continuous T := by
      have : (T : _ → _) = fun y => AdelicLinearFormExtension₂ l y • (1 : Ad k ⊗[k] B) := funext fun y => by
        change AdelicLinearFormExtension₂ l y ⊗ₜ[k] (1 : B) = _
        rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact cL.smul (continuous_const : Continuous fun _ : Ad k ⊗[k] B => (1 : Ad k ⊗[k] B))
    have Tk : ∀ (c : k) y, T (c • y) = c • T y := fun c y => by
      change AdelicLinearFormExtension₂ l (c • y) ⊗ₜ[k] (1 : B) = c • (AdelicLinearFormExtension₂ l y ⊗ₜ[k] (1 : B))
      rw [← algebraMap_smul (Ad k) c y, map_smul, smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul']
    have T1 : ∀ a : ℤ, T (a : Ad k ⊗[k] B) = a := fun a => by
      change AdelicLinearFormExtension₂ l _ ⊗ₜ[k] (1 : B) = _
      rw [L1, ← mul_one (a : Ad k ⊗[k] B), ← zsmul_eq_mul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
      simp
    obtain ⟨M, hM, h1⟩ := h.cpt_den (h.cpt.image cT)
    have hz : M • (hh - T hh) = 0 := h.inter fun n hn => by
      obtain ⟨a, ha⟩ := near H h hd g u hg hn
      have h2 := h1 _ ⟨_, ha, rfl⟩
      have h3 := sub_mem (nsmul_mem ha M) h2
      rw [Tk, map_sub, T1, ← smul_sub, ← smul_sub, sub_sub_sub_cancel_right, smul_comm] at h3
      exact h3
    have : (M : k) • (hh - T hh) = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact hz
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right (by exact_mod_cast hM.ne')).1 this)
end PELFormScalarApproximation

theorem groupStatement_holds : GFullP := by
  intro k _ _ _ B _ _ _ _ _ N C ξ χ Λ g u H h hd hΛ hg
  obtain ⟨ν, hν, e⟩ := PELFormScalarApproximation.scal H h hd g.val u.toAddMonoidHom hg
  have hg' : ∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
      CharacterTraceForm C ξ χ (m • ((g⁻¹).val * y)) ((g⁻¹).val * y') = u.symm.toAddMonoidHom (CharacterTraceForm C ξ χ (m • y) y') := by
    intro m y y' hm h1 h2
    have c : ∀ x : Ad k ⊗[k] B, g.val * ((g⁻¹).val * x) = x := fun x => by rw [← mul_assoc, g.mul_inv, one_mul]
    have mem : ∀ x : Ad k ⊗[k] B, m • x ∈ Λ → m • ((g⁻¹).val * x) ∈ Λ := fun x hx => by
      rw [← hΛ, mul_smul_comm, c]; exact hx
    have := hg m _ _ hm (mem _ h1) (mem _ h2)
    rw [c, c] at this
    change _ = u.symm _
    rw [this, u.symm_apply_apply]
  obtain ⟨ν', hν', e'⟩ := PELFormScalarApproximation.scal H h hd (g⁻¹).val u.symm.toAddMonoidHom hg'
  obtain ⟨l, hl⟩ := PELFormScalarApproximation.ex_l (k := k) (B := B)
  have d : dg C g.val * dg C (g⁻¹).val = 1 := by rw [← twistedAdjoint_mul, g.inv_mul, twistedAdjoint_one]
  have e2 : ((ν' ⊗ₜ[k] (1 : B)) : Ad k ⊗[k] B) * (ν ⊗ₜ[k] (1 : B)) = 1 := by
    rw [← e, ← mul_assoc, UnitarySimilitudeShimura.cen, ← e', ← mul_assoc, d, one_mul]
    exact g.inv_mul
  have e3 : ν' * ν = 1 := by
    have := congrArg (PELFormScalarApproximation.AdelicLinearFormExtension₂ l) e2
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, PELFormScalarApproximation.Lm_tmul, Algebra.TensorProduct.one_def,
      PELFormScalarApproximation.Lm_tmul, hl, one_smul, one_smul] at this
  let w : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext (by rw [Subring.coe_mul, mul_comm]; exact e3),
    Subtype.ext e3⟩
  exact ⟨w, TwistedShimuraCohomology.auxiliary_characterisation.2 e⟩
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B}

theorem sim_mul {β : B} {g h : UnitaryTraceComparison.FiniteAdelicUnits k B} {a b : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (ha : TwistedShimuraCohomology.Sim C β g a) (hb : TwistedShimuraCohomology.Sim C (C.b0 : B) h b) :
    TwistedShimuraCohomology.Sim C β (g * h) (a * b) := by
  exact TwistedShimuraCohomology.Sim.mul ha hb

theorem sim_inv {g : UnitaryTraceComparison.FiniteAdelicUnits k B} {a : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (ha : TwistedShimuraCohomology.Sim C (C.b0 : B) g a) : TwistedShimuraCohomology.Sim C (C.b0 : B) g⁻¹ a⁻¹ := by
  exact TwistedShimuraCohomology.Sim.inv ha

theorem sim_conj (h δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) {a : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (ha : TwistedShimuraCohomology.Sim C (C.b0 : B) δ.1 a) :
    TwistedShimuraCohomology.Sim C (C.b0 : B) (h⁻¹ * δ * h).1 a := by
  obtain ⟨b, hb⟩ := h.2
  have := sim_mul (sim_mul (sim_inv hb) ha) hb
  have e : b⁻¹ * a * b = a := by rw [mul_comm b⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rwa [e] at this

theorem pr_conj_eq_one (u : Pl k) (h δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (hδ : pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) :
    pr B u ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
  have e : ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = ((h.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val := rfl
  rw [e, map_mul, map_mul, hδ, mul_one, ← map_mul, Units.inv_mul, map_one]

theorem localAtPlace_conj {w : Pl k} (h δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (hδ : TwistedShimuraCohomology.IsTwistedLocalAtPlace w δ) : TwistedShimuraCohomology.IsTwistedLocalAtPlace w (h⁻¹ * δ * h) := by
  obtain ⟨g, hg, e⟩ := hδ
  have h1 : TwistedShimuraCohomology.Sim C (C.b0 : B) δ.1 1 := TwistedShimuraCohomology.auxiliary_characterisation.2 (by
    have h0 : dg C (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := g.2
    rw [← e]
    exact h0.trans (by simp [Algebra.TensorProduct.one_def]))
  have hU : dg C ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * ((h⁻¹ * δ * h).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
    rw [TwistedShimuraCohomology.auxiliary_characterisation.1 (sim_conj h δ h1)]
    simp [Algebra.TensorProduct.one_def]
  refine ⟨⟨(h⁻¹ * δ * h).1, hU⟩, ?_, rfl⟩
  simp only [Gvt, LocalUnitarySubgroup₂, Subgroup.mem_iInf] at hg ⊢
  intro u hu
  have := hg u hu
  rw [MonoidHom.mem_ker] at this ⊢
  apply Units.ext
  have h2 : pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1 := by
    rw [← e]; exact congrArg Units.val this
  exact pr_conj_eq_one u h δ h2

theorem oppositeCentral_mul_comm {E₀ : Fld} {w : Pl k} {a : ℚ} {δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (hδ : TwistedShimuraCohomology.IsTwistedOppositeCentral E₀ w a δ) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) :
    δ * h = h * δ := by
  obtain ⟨z, hz, -⟩ := hδ
  apply Subtype.ext; apply Units.ext
  show (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (h.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
  rw [hz, UnitarySimilitudeShimura.cen]

section
variable [NeZero N] {w : Pl k} {ψ ψ' : Spl B N w} {h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C}
  (hc : ∀ δ, TwistedShimuraCohomology.cw ψ (h⁻¹ * δ * h) = TwistedShimuraCohomology.cw ψ' δ)
include hc
theorem conj_mem_parabolic_iff (δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : TwistedShimuraCohomology.InP ψ (h⁻¹ * δ * h) ↔ TwistedShimuraCohomology.InP ψ' δ := by
  simp only [TwistedShimuraCohomology.InP, hc]
theorem slope_iff (δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : TwistedShimuraCohomology.Slope ψ (h⁻¹ * δ * h) ↔ TwistedShimuraCohomology.Slope ψ' δ := by
  simp only [TwistedShimuraCohomology.Slope, conj_mem_parabolic_iff hc, hc]
theorem actsTriviallyOnIgusa_conj₂ {E₀ : Fld} (δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (hδ : TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ' E₀ δ) : TwistedShimuraCohomology.TwistedActsTriviallyOnIgusa ψ E₀ (h⁻¹ * δ * h) := by
  obtain ⟨h1, h2, h3, h4, ν, h5, h6⟩ := hδ
  exact ⟨(conj_mem_parabolic_iff hc δ).2 h1, by rwa [hc], by simpa only [hc] using h3,
    fun u hu hu' => pr_conj_eq_one u h δ (h4 u hu hu'), ν, sim_conj h δ h5, h6⟩
end
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {I : UnitarySimilitudeShimura.Inf k B N}


theorem t_comp' (T : TwistedShimuraCohomology.Tower C I) {g h l : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} {K'' K' K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} (e : g * h = l)
    (h₀ : T.sm K'') (h₁ : T.sm K') (h₂ : T.sm K) (h₃ : ∀ a ∈ K'', g⁻¹ * a * g ∈ K')
    (h₄ : ∀ a ∈ K', h⁻¹ * a * h ∈ K) (h₅ : ∀ a ∈ K'', l⁻¹ * a * l ∈ K) :
    T.t g K'' K' h₀ h₁ h₃ ≫ T.t h K' K h₁ h₂ h₄ = T.t l K'' K h₀ h₂ h₅ := by
  subst e; exact T.t_comp _ _ _ _ _ _ _ _ _ _ _

theorem t_iso (T : TwistedShimuraCohomology.Tower C I) (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (K' K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) (h' : T.sm K') (h : T.sm K)
    (c : ∀ a ∈ K', g⁻¹ * a * g ∈ K) (c' : ∀ a ∈ K, g * a * g⁻¹ ∈ K') : IsIso (T.t g K' K h' h c) := by
  have c2 : ∀ a ∈ K, (g⁻¹)⁻¹ * a * g⁻¹ ∈ K' := by simpa using c'
  have o1 : ∀ a ∈ K', (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)⁻¹ * a * 1 ∈ K' := by simp
  have o2 : ∀ a ∈ K, (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)⁻¹ * a * 1 ∈ K := by simp
  refine ⟨T.t g⁻¹ K K' h h' c2, ?_, ?_⟩
  · rw [t_comp' T (mul_inv_cancel g) h' h h' c c2 o1, T.t_mem 1 K' h' o1 (one_mem _)]
  · rw [t_comp' T (inv_mul_cancel g) h h' h c2 c o2, T.t_mem 1 K h o2 (one_mem _)]


def shift (τ : TwistedShimuraCohomology.Tri C I) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : TwistedShimuraCohomology.Tri C I :=
  { τ with
    x := τ.x * h.1
    sim := by
      obtain ⟨a, ha⟩ := τ.sim
      obtain ⟨b, hb⟩ := h.2
      exact ⟨a * b, sim_mul ha hb⟩ }

theorem v_ne (τ : TwistedShimuraCohomology.Tri C I) : τ.v ≠ 0 := by
  intro e
  have := τ.line
  simp [e] at this

theorem twistedUniformisation_act_shift (T : TwistedShimuraCohomology.Tower C I) {p : T.Pt} {τ : TwistedShimuraCohomology.Tri C I} (hp : T.Un p τ) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) :
    T.Un (T.act p h) (shift τ h) := by
  obtain ⟨τ₂, h2⟩ := T.un_ex (T.act p h)
  have e : p = T.act (T.act p h) h⁻¹ := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
  obtain ⟨γ, lam, ⟨c, c0, hb⟩, hv, hx⟩ := (T.un_iff p τ _ τ₂ h⁻¹ hp h2).1 e
  have hl : lam ≠ 0 := by
    rintro rfl
    have h1 : I.ψ (γ : B) *ᵥ τ.v = 0 := by simpa using hv
    have h2' : I.ψ ((γ⁻¹ : Bˣ) : B) * I.ψ (γ : B) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have := congrArg (fun m => m *ᵥ τ.v) h2'
    simp only [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, Matrix.one_mulVec] at this
    exact v_ne τ this.symm
  refine T.hom_property _ τ₂ _ γ⁻¹ lam⁻¹ h2 ⟨⟨c⁻¹, inv_pos.2 c0, ?_⟩, ?_, ?_⟩
  · show (τ₂.β : B) = algebraMap k B ((c⁻¹ : ℚ) : k) * (star ((γ⁻¹ : Bˣ) : B) * τ.β * ((γ⁻¹ : Bˣ) : B))
    rw [hb]
    have s1 : star ((γ⁻¹ : Bˣ) : B) * star (γ : B) = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    have e2 : star ((γ⁻¹ : Bˣ) : B) * (algebraMap k B (c : k) * (star (γ : B) * τ₂.β * γ)) * ((γ⁻¹ : Bˣ) : B) =
        algebraMap k B (c : k) * τ₂.β := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc (algebraMap k B _), mul_assoc (algebraMap k B _)]
      rw [show star ((γ⁻¹ : Bˣ) : B) * (star (γ : B) * τ₂.β * γ) * ((γ⁻¹ : Bˣ) : B) =
        (star ((γ⁻¹ : Bˣ) : B) * star (γ : B)) * τ₂.β * ((γ : B) * ((γ⁻¹ : Bˣ) : B)) by simp only [mul_assoc]]
      rw [s1, Units.mul_inv, one_mul, mul_one]
    rw [e2, ← mul_assoc, ← map_mul]
    have : ((c⁻¹ : ℚ) : k) * (c : k) = 1 := by
      rw [← Rat.cast_mul, inv_mul_cancel₀ c0.ne', Rat.cast_one]
    rw [this, map_one, one_mul]
  · have h3 : I.ψ ((γ⁻¹ : Bˣ) : B) * I.ψ (γ : B) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have := congrArg (fun u => I.ψ ((γ⁻¹ : Bˣ) : B) *ᵥ u) hv
    simp only [Matrix.mulVec_mulVec, h3, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    show _ = lam⁻¹ • τ.v
    rw [this, smul_smul, inv_mul_cancel₀ hl, one_smul]
  · show UnitaryTraceComparison.rationalToFiniteAdelicUnits γ⁻¹ * τ₂.x = (τ.x * h.1) * 1
    have hx' : τ₂.x = UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x * h.1 := by
      rw [hx, Subgroup.coe_inv, inv_mul_cancel_right]
    rw [hx', map_inv, mul_one, mul_assoc, inv_mul_cancel_left]
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (cj spm)
namespace TwistedShimuraTower
open _root_.UnitaryShimuraModels.Tw
export _root_.UnitaryShimuraModels.Tw (conj_conj conj_inv mem_conjSubgroup_iff₉ isPullback_iso_comp₂)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {I : UnitarySimilitudeShimura.Inf k B N}


theorem goodAt_conj {E₀ : Fld} {K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C}
    (hc : ∀ δ, TwistedShimuraCohomology.cw ψ (h⁻¹ * δ * h) = TwistedShimuraCohomology.cw ψ' δ) (H : TwistedShimuraCohomology.GoodAt E₀ K ψ) : TwistedShimuraCohomology.GoodAt E₀ (cj h K) ψ' := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨fun δ hδ => ?_, fun δ hA hi hi' => mem_conjSubgroup_iff₉.2 ?_, fun a δ ha hz => mem_conjSubgroup_iff₉.2 ?_⟩
  · rw [← hc]; exact h1 _ (mem_conjSubgroup_iff₉.1 hδ)
  · refine h2 _ (localAtPlace_conj h δ hA) (by rwa [hc]) ?_
    rwa [conj_inv, hc]
  · rw [mul_assoc, oppositeCentral_mul_comm hz h, inv_mul_cancel_left]
    exact h3 a δ ha hz

variable (T : TwistedShimuraCohomology.Tower C I)
theorem act_conj (p : T.Pt) (h δ : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : T.act (T.act p δ) h = T.act (T.act p h) (h⁻¹ * δ * h) := by
  rw [← T.act_mul, ← T.act_mul]; congr 1; group
theorem act_back (p : T.Pt) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : T.act (T.act p h⁻¹) h = p := by
  rw [← T.act_mul, inv_mul_cancel, T.act_one]

variable {T} {E₀ : Fld} {K : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ ψ' : Spl B N w} {h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C}

theorem cjK (a) (ha : a ∈ cj h K) : h⁻¹ * a * h ∈ K := mem_conjSubgroup_iff₉.1 ha
theorem conj_mem_conjLevel₂ (a) (ha : a ∈ K) : h * a * h⁻¹ ∈ cj h K := mem_conjSubgroup_iff₉.2 (by rwa [conj_conj])

def conjugateLevelMapToModel (M : TwistedShimuraCohomology.Model T E₀ K ψ) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (hK : T.sm K) : T.S (cj h K) ⟶ M.X :=
  T.t h (cj h K) K (T.sm_conj K h hK) hK cjK ≫ M.j

theorem isPullback_conjLevel_model (M : TwistedShimuraCohomology.Model T E₀ K ψ) (hK : T.sm K) :
    IsPullback (conjugateLevelMapToModel M h hK) (T.f (cj h K)) M.f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) := by
  have hK' := T.sm_conj K h hK
  haveI := t_iso T h (cj h K) K hK' hK cjK conj_mem_conjLevel₂
  exact isPullback_iso_comp₂ M.pb _ (T.t_over _ _ _ hK' hK cjK)

theorem correspondence_conjLevel (M : TwistedShimuraCohomology.Model T E₀ K ψ) (hK : T.sm K) (g) (K' : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) (s' : T.sm K')
    (hK2 : T.sm (cj h K)) (hle : ∀ a ∈ K', (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)⁻¹ * a * 1 ∈ cj h K)
    (hg : ∀ a ∈ K', g⁻¹ * a * g ∈ cj h K) :
    ∃ (c : UnitarySimilitudeShimura.IntegralCorrespondence M.f) (j' : T.S K' ⟶ c.C), IsPullback j' (T.f K') c.g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) ∧
      j' ≫ c.c₂ = T.t 1 K' (cj h K) s' hK2 hle ≫ conjugateLevelMapToModel M h hK ∧
      j' ≫ c.c₁ = T.t g K' (cj h K) s' hK2 hg ≫ conjugateLevelMapToModel M h hK := by
  set K₀ := cj h⁻¹ K' with hK₀
  have s₀ : T.sm K₀ := T.sm_conj K' h⁻¹ s'
  have m₀ : ∀ a ∈ K', h⁻¹ * a * h ∈ K₀ := fun a ha => mem_conjSubgroup_iff₉.2 (by simpa [mul_assoc] using ha)
  have m₁ : ∀ a ∈ K₀, h * a * h⁻¹ ∈ K' := fun a ha => by simpa using mem_conjSubgroup_iff₉.1 ha
  have hle' : K' ≤ cj h K := fun a ha => by simpa using hle a ha
  have le₀ : K₀ ≤ K := fun a ha => by
    have := cjK _ (hle' (m₁ a ha))
    rwa [conj_conj] at this
  have c₀ : ∀ a ∈ K₀, (h⁻¹ * g * h)⁻¹ * a * (h⁻¹ * g * h) ∈ K := fun a ha => by
    have := cjK _ (hg _ (m₁ a ha))
    have e : h⁻¹ * (g⁻¹ * (h * a * h⁻¹) * g) * h = (h⁻¹ * g * h)⁻¹ * a * (h⁻¹ * g * h) := by group
    rwa [e] at this
  have c1 : ∀ a ∈ K₀, (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using le₀ ha
  obtain ⟨c, j₀, P, e2, e1⟩ := M.corr (h⁻¹ * g * h) K₀ s₀ hK c1 c₀
  haveI := t_iso T h K' K₀ s' s₀ m₀ m₁
  have d1 : ∀ a ∈ K', h⁻¹ * a * h ∈ K := fun a ha => le₀ (m₀ a ha)
  have d2 : ∀ a ∈ K', (g * h)⁻¹ * a * (g * h) ∈ K := fun a ha => by
    have := cjK _ (hg a ha)
    have e : h⁻¹ * (g⁻¹ * a * g) * h = (g * h)⁻¹ * a * (g * h) := by group
    rwa [e] at this
  refine ⟨c, T.t h K' K₀ s' s₀ m₀ ≫ j₀, isPullback_iso_comp₂ P _ (T.t_over _ _ _ s' s₀ m₀), ?_, ?_⟩
  · rw [Category.assoc, e2, conjugateLevelMapToModel, ← Category.assoc, ← Category.assoc,
      t_comp' T (mul_one h) s' s₀ hK m₀ c1 d1, t_comp' T (one_mul h) s' hK2 hK hle cjK d1]
  · rw [Category.assoc, e1, conjugateLevelMapToModel, ← Category.assoc, ← Category.assoc,
      t_comp' T (by group : h * (h⁻¹ * g * h) = g * h) s' s₀ hK m₀ c₀ d2, t_comp' T rfl s' hK2 hK hg cjK d2]
end TwistedShimuraTower
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
