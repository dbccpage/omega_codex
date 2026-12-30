import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeStatement
import Gln.Functoriality.SmallRank.Statements.VanishingBelowMiddleDegree.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
section
open NumberField MvPolynomial Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
structure SiegelLeviProjection₃ (A : Type) [CommRing A] [StarRing A] where
  pr : siegel A →* GL (Fin 2) A
  sec : GL (Fin 2) A →* siegel A
  projectionVal : ∀ g, (pr g).val = (UnitaryLift.mat g.1).toBlocks₁₁
  sec_val : ∀ a, (sec a).1 = UnitaryLift.mH a
def SiegEx : Prop := ∀ (A : Type) [CommRing A] [StarRing A], Nonempty (SiegelLeviProjection₃ A)
def ulB {A : Type} (g : Matrix (Fin 4) (Fin 4) A) : Matrix (Fin 2) (Fin 2) A := g.submatrix (Fin.castAdd 2) (Fin.castAdd 2)
def lowerRightBlock₂ {A : Type} (g : Matrix (Fin 4) (Fin 4) A) : Matrix (Fin 2) (Fin 2) A := g.submatrix (Fin.natAdd 2) (Fin.natAdd 2)
def upperRightBlock₂ {A : Type} (g : Matrix (Fin 4) (Fin 4) A) : Matrix (Fin 2) (Fin 2) A := g.submatrix (Fin.castAdd 2) (Fin.natAdd 2)
def lowerLeftBlock {A : Type} (g : Matrix (Fin 4) (Fin 4) A) : Matrix (Fin 2) (Fin 2) A := g.submatrix (Fin.natAdd 2) (Fin.castAdd 2)
variable {F : Type} [Field F] [NumberField F]
def IsIwahoriCongruenceSubgroup (w : Pl F) (s : ℕ) (J : Subgroup (TameTaylorWilesSystems.Gv w 2)) : Prop := ∀ g, g ∈ J ↔
  (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(s : ℤ))) ∧ Valued.v (g.val 1 0) ≤ WithZero.exp (-(s + 1 : ℤ))
def CongruentIntModPow (w : Pl F) (m : ℕ) (x : Fv w) (n : ℤ) : Prop := Valued.v (x - n) ≤ WithZero.exp (-(m : ℤ))
structure FintzenShinPair (w : Pl F) (l m : ℕ) (J : Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J →* Multiplicative (ZMod (l ^ m))) : Prop where
  mem : ∀ k, k ∈ J ↔ InP w (4 * m) (k.val - 1)
  val : ∀ (k : J) (n : ℤ), CongruentIntModPow w m ((k.1.val 0 2 + k.1.val 2 1 + k.1.val 1 3 + k.1.val 3 0 / l) / (l : Fv w) ^ m) n →
    Multiplicative.toAdd (lam k) = n
  fs : FSPair w (l ^ m) J lam
def DegOne (l : ℕ) (w : Pl F) : Prop := (l : 𝓞 F) ∈ w.asIdeal ∧ Nat.card (𝓞 F ⧸ w.asIdeal) = l ∧
  Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)
def FintzenShinPairExists₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (l m : ℕ), l.Prime → 0 < m → DegOne l w →
  (∃ J lam, FintzenShinPair w l m J lam) ∧ ∃ J, IsIwahoriCongruenceSubgroup w m J ∧ IsOpen (J : Set (TameTaylorWilesSystems.Gv w 2)) ∧ J ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ∧ (J.subgroupOf (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2)).Normal
def IsLocLev {S : Type} [CommRing S] {w : Pl F} {n : ℕ} (L : Level S (TameTaylorWilesSystems.Gv w n)) (e : Fin n → Fv w → S) : Prop :=
  (L.K = TameTaylorWilesSystems.Kx w n ∧ L.χ = 1) ∨ (L.K = TameTaylorWilesSystems.IwahoriSubgroup₃ w n ∧ (∀ i, TameTaylorWilesSystems.IsTameChar w (e i)) ∧ ∀ k : L.K, (L.χ k : S) = ∏ i, e i (k.1.val i i))
def IsDom {S : Type} [CommRing S] {w : Pl F} {n : ℕ} (L : Level S (TameTaylorWilesSystems.Gv w n)) (δ : TameTaylorWilesSystems.Gv w n) : Prop :=
  (∀ i j, i ≠ j → δ.val i j = 0) ∧ (L.K = TameTaylorWilesSystems.Kx w n ∨ ∀ i j, i ≤ j → Valued.v (δ.val i i) ≤ Valued.v (δ.val j j))
def LocComm : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (n : ℕ) (S : Type) [CommRing S]
  (L : Level S (TameTaylorWilesSystems.Gv w n)) e, IsLocLev L e → ∀ δ δ', IsDom L δ → IsDom L δ' →
    Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ) ∧ L.hk (MonoidHom.id _) L.K δ ∈ L.hecke ∧
    L.hk (MonoidHom.id _) L.K δ * L.hk (MonoidHom.id _) L.K δ' -
      L.hk (MonoidHom.id _) L.K δ' * L.hk (MonoidHom.id _) L.K δ ∈ L.ideal ∧
    (δ' ∈ L.K → L.hk (MonoidHom.id _) L.K (δ * δ') - L.chi δ' • L.hk (MonoidHom.id _) L.K δ ∈ L.ideal) ∧
    (δ' ∈ Subgroup.center _ → L.hk (MonoidHom.id _) L.K δ' - MonoidAlgebra.single δ' 1 ∈ L.ideal ∧
      L.hk (MonoidHom.id _) L.K (δ * δ') - L.hk (MonoidHom.id _) L.K δ * MonoidAlgebra.single δ' 1 ∈ L.ideal) ∧
    (L.K = TameTaylorWilesSystems.Kx w n → L.χ = 1 → L.hk (MonoidHom.id _) L.K δ - dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) δ ∈ L.ideal)
structure BlockParabolicLeviData (A : Type) [CommRing A] where
  P : Subgroup (GL (Fin 4) A)
  pr : P →* GL (Fin 2) A × GL (Fin 2) A
  mem : ∀ g, g ∈ P ↔ lowerLeftBlock g.val = 0 ∧ lowerLeftBlock (g⁻¹).val = 0
  val : ∀ g, (pr g).1.val = ulB g.1.val ∧ (pr g).2.val = lowerRightBlock₂ g.1.val
def LocSat : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (S : Type) [CommRing S] (Bk : BlockParabolicLeviData (Fv w))
  (L : Level S (TameTaylorWilesSystems.Gv w 4)) (M : Level S (TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2)) e (ϖ : (Fv w)ˣ) (J : Subgroup (TameTaylorWilesSystems.Gv w 2)) (i : ℕ),
  IsLocLev L e → TameTaylorWilesSystems.Unif ϖ → i ≤ 4 → J = (if L.K = TameTaylorWilesSystems.Kx w 4 then TameTaylorWilesSystems.Kx w 2 else TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) → M.K = J.prod J →
  (∀ k : Bk.P, k.1 ∈ L.K → M.chi (Bk.pr k) = L.chi k.1) → ∃ o : MonoidAlgebra S Bk.P,
    L.hk (MonoidHom.id _) L.K (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) - MonoidAlgebra.mapDomain Bk.P.subtype o ∈ L.ideal ∧
    MonoidAlgebra.mapDomain Bk.pr o - ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3,
      (if a + b = i ∧ (L.K = TameTaylorWilesSystems.Kx w 4 ∨ a = min i 2) then ((Ideal.absNorm w.asIdeal : S) ^ (a * (2 - b))) else 0) •
        (M.hk (MonoidHom.inl _ _) J (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 a)) * M.hk (MonoidHom.inr _ _) J (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 b)))
      ∈ M.ideal
variable [IsCMField F]
def IsDual (w : Pl F) {n : ℕ} (τ : TameTaylorWilesSystems.Gv w n →* TameTaylorWilesSystems.Gv (cP (E := F) w) n) : Prop :=
  ∀ d i j, (τ d).val i j = UnitaryLift.cL (E := F) rfl ((d⁻¹).val j.rev i.rev)
def LocStr : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (w : Pl F),
  (∀ n, ∃ τ : TameTaylorWilesSystems.Gv w n →* TameTaylorWilesSystems.Gv (cP (E := F) w) n, IsDual w τ ∧ Function.Bijective τ ∧
    (∀ g, τ g ∈ TameTaylorWilesSystems.Kx _ n ↔ g ∈ TameTaylorWilesSystems.Kx w n) ∧ ∀ g, τ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ n ↔ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w n) ∧
  (∀ z, Valued.v (UnitaryLift.cL (E := F) (w := w) rfl z) = Valued.v z) ∧ Function.Bijective (UnitaryLift.cL (E := F) (w := w) rfl) ∧
  (∀ τ, IsDual (n := 4) w τ → ∀ g : UUa F, unitaryComponent (cP (E := F) w) g = τ (unitaryComponent w g)) ∧ Nonempty (BlockParabolicLeviData (Fv w)) ∧
  (∀ g g' : UUa F, (∀ u, unitaryComponent u g = unitaryComponent u g') → g = g') ∧
  ∀ j, IsUnitaryLocalEmbedding w j → cP (E := F) w ≠ w → ∀ (Bk : BlockParabolicLeviData (Fv w)) (Sd : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) τ, IsDual (n := 2) w τ →
    ∀ g : Bk.P, ∃ h : j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F),
      Sd.pr ⟨_, h⟩ = localToAdelicGL w (Bk.pr g).1 * localToAdelicGL (cP (E := F) w) (τ (Bk.pr g).2)
def ChevalleySplitModuli : Prop := ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (Av : Finset (Pl F)) (n : ℕ), 0 < n →
  ∃ X : Finset (Pl F), Disjoint X Av ∧ (∀ w ∈ X, cP (E := F) w ∈ X ∧ cP (E := F) w ≠ w) ∧ ∀ u : (𝓞 F)ˣ,
    (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ n
def PsiEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (E₁ : LocalLiftingRing.Cf l) (m : ℕ)
  (X : Finset (Pl F)), FiniteDimensional ℚ_[l] E₁ → MiddleDegreeVanishing.SplitsCompletelyIn F l → (∀ w ∈ X, w ∉ UnitaryTraceFormula.ovP F l) →
  (∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1))) →
  ∃ E' : LocalLiftingRing.Cf l, E₁ ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧ ∀ (A : Type) [CommRing A] [Algebra (LocalLiftingRing.OE E') A], (l : A) ^ m = 0 →
    (∃ cyc : LocalGlobalTorsion.RC F A, (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ ∀ ϖ, TameTaylorWilesSystems.Unif ϖ → (cyc.loc w ϖ.val : A) = LocalGlobalTorsion.qw w) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (cyc.loc w y : A) * n = 1) ∧
    ∀ Js : Set (Pl F), Js ⊆ UnitaryTraceFormula.ovP F l → ∃ ψ : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : LocalLiftingRing.OE E', (ψ.η a : A) = algebraMap _ _ o) ∧
      (∀ w ∉ X, w ∉ Js → ψ.Unr w) ∧ (∀ w ∈ X, ∀ y, Valued.v (y - 1) < 1 → ψ.loc w y = 1) ∧
      ∀ w ∈ Js, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (ψ.loc w y : A) * n ^ 2 = 1
end ArithmeticGroupCohomology
end
end
section
open NumberField MvPolynomial Matrix IsLocalRing
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
section pgl
variable {F : Type} [Field F] [NumberField F]
structure SiegelHeckeSystem (S : Type) [CommRing S] (D : Finset (Pl F)) (c : ∀ w : Pl F, Fv w → S) (I : Set (Pl F))
    (ϖ : ∀ w : Pl F, (Fv w)ˣ) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) : Type where
  L : Level S (PGa F)
  hK : L.K = prodSubgroupPGL J
  hχ : ∀ g ∈ prodGL J, L.chi (ProjGenLinGroup.mk g) = ∏ w ∈ D, DerivedPatching.psi w (c w) (localComponentGL w g)
  a : L.Act (MvPolynomial I S)
  hop : ∀ w : I, a.op (X w) - L.hk (localToAdelicPGL w.1) (J w) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 2 1)) ∈ L.ideal
def IsDet1 (w : Pl F) (J : Subgroup (TameTaylorWilesSystems.Gv w 2)) : Prop := ∀ g, g ∈ J ↔ g ∈ TameTaylorWilesSystems.Kx w 2 ∧ Valued.v (g.val.det - 1) < 1
def Small (D : Finset (Pl F)) (I : Set (Pl F)) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) : Prop :=
  IsLev J ∧ (∀ w, J w ≤ DerivedPatching.IwahoriLevelOn D w) ∧ (∀ w ∈ D, J w = DerivedPatching.IwahoriLevelOn D w) ∧ ∀ w ∈ I, J w = DerivedPatching.IwahoriLevelOn D w ∨ (w ∉ D ∧ IsDet1 w (J w))
def detTwistFunction {Λ : Type} [CommRing Λ] (η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ) (f : PGa F → Λ) (g : GLa F 2) : Λ :=
  η (GeneralLinearGroup.det g) * f (ProjGenLinGroup.mk g)
end pgl
def SiegelSystemExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Type) [CommRing S] (D : Finset (Pl F)) c I ϖ J,
  DerivedPatching.Tm D c ϖ → Small D I J → Nonempty (SiegelHeckeSystem S D c I ϖ J)
def PGLCohomologyFinite : Prop := ∀ (l : ℕ) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (S T : Type) [CommRing S] [CommRing T] [Algebra S T]
  (L : Level S (PGa F)) (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ), l.Prime → PolarisedDeformation.Lrg 5 l F →
  IsLevelPGL L.K → Finite N → (∃ r, ∀ x : N, l ^ r • x = 0) →
  Finite (coh a N (rationalToAdelicPGL F) j) ∧ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) < j → Subsingleton (coh a N (rationalToAdelicPGL F) j))
def PGLLevelDescent : Prop := ∀ (l : ℕ) (F : CharactersWithLocalConditions.Fld) [NumberField F] [IsCMField F] (S Λ Λ' κ : Type) [CommRing S] [CommRing Λ]
  [CommRing Λ'] [Field κ] [Algebra S Λ] [Algebra Λ Λ'] (D : Finset (Pl F)) c I ϖ (J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2))
  (Z : DerivedPatching.PGL2IwahoriSystem S D c I ϖ) (Z' : SiegelHeckeSystem Λ' D (fun w y => algebraMap Λ Λ' (algebraMap S Λ (c w y))) I ϖ J) (e : Λ' →+* κ) (a : I → S)
  (𝔪 𝔞 : Ideal (MvPolynomial I S)), l.Prime → PolarisedDeformation.Lrg 5 l F → DerivedPatching.Tm D c ϖ → Finite Λ' → (∃ r, (l : Λ) ^ r = 0) →
  (∃ p : Λ' →ₗ[Λ] Λ, ∀ x, p (algebraMap Λ Λ' x) = x) → (∀ x, e x = 0 → IsNilpotent x) → Small D I J → Small D I J₁ → (∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn D w) →
  (∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn D w)) →
  𝔪 = RingHom.ker (eval₂Hom (e.comp ((algebraMap Λ Λ').comp (algebraMap S Λ)))
    fun w => e (algebraMap Λ Λ' (algebraMap S Λ (a w)))) →
  (∀ f ∈ 𝔞, ∀ q ≤ 3 * Fintype.card (AutomorphicRepresentationsGL.CP F), ∀ x ∈ DerivedPatching.PrimaryPart (RingHom.ker (eval₂Hom e
      fun w => e (algebraMap Λ Λ' (algebraMap S Λ (a w))))) (coh Z'.a Λ' (rationalToAdelicPGL F) q),
    MvPolynomial.map ((algebraMap Λ Λ').comp (algebraMap S Λ)) f • x = 0) →
  ∀ j, ∀ f ∈ 𝔞 ^ (3 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1), ∀ x ∈ DerivedPatching.PrimaryPart 𝔪 (Z.H Λ j), f • x = 0
def LocalHeckeRingExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (T₀ T M : Type) [CommRing T₀] [CommRing T] [Algebra (LocalLiftingRing.OE E) T₀]
  [AddCommGroup M] [Module T M] (i : T₀ →+* T) (res : T →+* AutomorphyLiftingStatement.kl l), Finite M → Nontrivial M →
  (∀ o, res (i (algebraMap _ _ o)) = LocalLiftingRing.rs E o) → (∀ t, ∃ o, res (i t) = LocalLiftingRing.rs E o) →
  (∀ t, res t = 0 → ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) →
  ∃ (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ev : T₀ →ₐ[LocalLiftingRing.OE E] A.R) (ρ : A.R →+* AddMonoid.End M), Finite A.R ∧ Function.Surjective ev ∧
    Function.Injective ρ ∧ (∀ t y, ρ (ev t) y = i t • y) ∧ ∀ t, LocalGlobalTorsion.Rsd A (ev t) (res (i t))
def Beta : Prop := ∀ (F : Type) [Field F] [NumberField F] (S Λ T T' : Type) [CommRing S] [CommRing Λ] [Algebra S Λ]
  [CommRing T] [Algebra S T] [CommRing T'] [Algebra Λ T'] (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (L' : Level Λ (PGa F))
  (a' : L'.Act T') (L : Level S (GLa F 2)) (a : L.Act T) (η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ) (q : ℕ), IsLev J → L'.K = prodSubgroupPGL J →
  L.K = prodGL J → IsUnit (2 : Λ) → (∀ x : Fˣ, η (AutomorphicRepresentationsGL.principalIdele₂ F x).2 = 1) →
  (∀ g ∈ L.K, GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g) ∈ L.K) →
  (∀ g ∈ L.K, algebraMap S Λ (L.chi g) = L'.chi (ProjGenLinGroup.mk g) * η (GeneralLinearGroup.det g)) →
  (∃ β : coh a' Λ (rationalToAdelicPGL F) q →+ coh a Λ (rationalToAdelicGL₅ F 2) q, Function.Injective β ∧ ∀ (t : T) (t' : T'),
    (∀ f ∈ L'.sub Λ, transl Λ (a.op t) (detTwistFunction η f) = detTwistFunction η (transl Λ (a'.op t') f)) → ∀ x, β (t' • x) = t • β x) ∧
  ∀ f ∈ L'.sub Λ, detTwistFunction η f ∈ L.sub Λ ∧ ∀ (w : Pl F) δ, Finite (J w ⧸ TameTaylorWilesSystems.cap (J w) (J w) δ) →
    transl Λ (L.hk (localToAdelicGL w) (J w) δ) (detTwistFunction η f) =
      (η (GeneralLinearGroup.det (localToAdelicGL w δ)) : Λ) • detTwistFunction η (transl Λ (L'.hk (localToAdelicPGL w) (J w) δ) f)
section uu
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def iwahoriFourCharacter {S : Type} (e : ∀ w : Pl F, Fin 2 → Fv w → S) (w : Pl F) : Fin 4 → Fv w → S :=
  ![e w 0, e w 1, fun z => e (cP (E := F) w) 1 (UnitaryLift.cL (E := F) rfl z)⁻¹, fun z => e (cP (E := F) w) 0 (UnitaryLift.cL (E := F) rfl z)⁻¹]
def IsTrivialAbovePrime (l : ℕ) (g : UUa F) : Prop := ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → unitaryComponent w g = 1
end uu
def UnitarySystemExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (D : Shape F) (S : Type) [CommRing S]
  (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S) e, D.Ok → IsTameDiagonalCharacter D κ e →
  (∀ w ∈ D.Z, κ w 1 = 1 ∧ ∀ x ∈ D.J w, ∀ y ∈ D.J w, κ w (x * y) = κ w x * κ w y) → Nonempty (UnitaryHeckeSystem D S κ) ∧
  ∀ (Y : UnitaryHeckeSystem D S κ) w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧
    IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter e w) ∧ ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h)
def SiegelStratumEmbedding₂ : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (l m : ℕ) (S₀ Λ T : Type) [CommRing S₀] [CommRing Λ]
  [CommRing T] [Algebra (GeometricSumRing S₀ (l ^ m)) Λ] [Algebra (GeometricSumRing S₀ (l ^ m)) T] (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4))
  (J' : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)) (L : Level (GeometricSumRing S₀ (l ^ m)) (UUa F)) (LM : Level (GeometricSumRing S₀ (l ^ m)) (GLa F 2))
  (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (w₀ : Pl F) (lam : J w₀ →* Multiplicative (ZMod (l ^ m)))
  (χ₀ : LM.K →* S₀ˣ) (Js : Finset (Pl F)) (aP : (L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).Act T) (aM : LM.Act T) (b q : ℕ),
  l.Prime → 5 ≤ l → 0 < m → (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → DegOne l w ∧ cP (E := F) w ≠ w) →
  algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.root _) = 1 →
  (∀ x : Λ, ∃ s : S₀, algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.of _ s) = x) →
  (∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1) → IsLev J → L.K = unitaryProductLevel₃ J → LM.K = prodGL J' →
  (l : 𝓞 F) ∈ w₀.asIdeal → FintzenShinPair w₀ l m (J w₀) lam → IsIwahoriCongruenceSubgroup w₀ m (J' w₀) → IsIwahoriCongruenceSubgroup (cP (E := F) w₀) m (J' (cP (E := F) w₀)) →
  (∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → w ≠ w₀ → J w = TameTaylorWilesSystems.Kx w 4 ∧ (w ≠ cP (E := F) w₀ → J' w = TameTaylorWilesSystems.Kx w 2)) →
  (∀ k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), k.1 ∈ L.K → Sa.pr k ∈ LM.K) → (∀ g ∈ LM.K, (Sa.sec g).1 ∈ L.K) →
  (∀ w, w ≠ w₀ → ∀ g ∈ TameTaylorWilesSystems.Kx w 4, ulB g.val = 1 → lowerRightBlock₂ g.val = 1 → lowerLeftBlock g.val = 0 → g ∈ J w) →
  (∀ (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (h : unitaryComponent w₀ k.1 ∈ J w₀) (h' : Sa.pr k ∈ LM.K), k.1 ∈ L.K → L.chi k.1 =
    AdjoinRoot.of _ (χ₀ ⟨_, h'⟩ : S₀) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h⟩)).val) →
  (∀ w ∈ Js, (l : 𝓞 F) ∈ w.asIdeal ∧ cP (E := F) w ∈ Js ∧ w ≠ w₀) →
  (∀ (g : LM.K) (n : Pl F → ℤ), (∀ w ∈ Js, CongruentIntModPow w m (localComponentGL w g.1).val.det (n w)) →
    algebraMap _ Λ (LM.χ g : GeometricSumRing S₀ (l ^ m)) =
      algebraMap (GeometricSumRing S₀ (l ^ m)) Λ (AdjoinRoot.of _ (χ₀ g : S₀)) * ∏ w ∈ Js, (n w : Λ) ^ 2) →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain Sa.pr (aP.op t) ∈ LM.ideal) →
  (∀ t, ∀ h ∈ (aP.op t).coeff.support, IsTrivialAbovePrime l h.1) → b ≤ 3 →
  ∃ α : coh aM Λ (rationalToAdelicGL₅ F 2) q →ₗ[T] coh aP (RingHom.ker (algebraMap (GeometricSumRing S₀ (l ^ m)) Λ)) ιP (2 * Js.card + b + q + 1),
    Function.Injective α
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
def groupRingToCoefficients (E : Cf l) (q N m : ℕ) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ] : PolarisedDeformation.DiamondGroupRing E q N →+* Λ :=
  (algebraMap (Aco E q N m) Λ).comp (AdjoinRoot.of _)
structure PGLCohomologyData (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type) [CommRing Λ]
    [Algebra (Aco E q N m) Λ] where
  Y : Finset (Pl F)
  Yu : Finset (Pl F)
  Xs : Finset (Pl F)
  Rs : Finset (Pl F)
  B : Finset (Pl F)
  Js : Finset (Pl F)
  w₀ : Pl F
  c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N
  ϖ : ∀ w : Pl F, (Fv w)ˣ
  J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)
  Z : SiegelHeckeSystem Λ Y (fun w y => groupRingToCoefficients E q N m Λ (c w y)) (LocalGlobalTorsion.opI Yu B) ϖ J
  ψ : LocalGlobalTorsion.RC F Λ
  θ : LocalGlobalTorsion.RC F (OE E)
  res : MvPolynomial (LocalGlobalTorsion.opI Yu B) Λ →+* kl l
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
def PGLCohomologyData.eta (U : PGLCohomologyData F E q N m Λ) (w : Pl F) (y : Fv w) : Λˣ :=
  U.ψ.loc w y * Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom (U.θ.loc w y)
def PGLCohomologyData.var (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ :=
  if h : w ∈ LocalGlobalTorsion.opI U.Yu U.B then X ⟨w, h⟩ else 0
def PGLCohomologyData.ch (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : Fin 2 → Fv w → Aco E q N m := fun i y =>
  AdjoinRoot.of _ (algebraMap _ _ (U.θ.loc w y : OE E) * ![U.c w y, U.c w y⁻¹] i)
structure PGLCohomologyData.Ok (U : PGLCohomologyData F E q N m Λ) : Prop where
  pos : 0 < m ∧ 5 ≤ l
  spl : ∀ w ∈ UnitaryTraceFormula.ovP F l, DegOne l w ∧ cP (E := F) w ≠ w
  root : algebraMap (Aco E q N m) Λ (AdjoinRoot.root _) = 1
  onto : Function.Surjective (groupRingToCoefficients E q N m Λ)
  sub : U.Yu ⊆ U.Y ∧ U.Y ⊆ U.B ∧ UnitaryTraceFormula.ovP F l ⊆ U.B ∧ Disjoint U.Xs U.B ∧ Disjoint U.Xs U.Rs
  cj : ∀ s ∈ ({U.Y, U.Xs, U.Rs} : Set (Finset (Pl F))), ∀ w ∈ s, cP (E := F) w ∈ s ∧ cP (E := F) w ≠ w ∧ w ∉ UnitaryTraceFormula.ovP F l
  cjB : ∀ w ∈ U.B, cP (E := F) w ∈ U.B
  tm : DerivedPatching.Tm U.Y U.c U.ϖ
  w0 : U.w₀ ∈ UnitaryTraceFormula.ovP F l ∧ IsIwahoriCongruenceSubgroup U.w₀ m (U.J U.w₀) ∧ IsIwahoriCongruenceSubgroup (cP (E := F) U.w₀) m (U.J (cP (E := F) U.w₀))
  lev : IsLev U.J ∧ (∀ w ∈ U.Xs, IsDet1 w (U.J w)) ∧
    ∀ w ∉ U.Xs, w ≠ U.w₀ → w ≠ cP (E := F) U.w₀ → U.J w = DerivedPatching.IwahoriLevelOn U.Y w
  js : ∀ w ∈ U.Js, w ∈ UnitaryTraceFormula.ovP F l ∧ cP (E := F) w ∈ U.Js ∧ w ≠ U.w₀
  psi : (∀ w ∉ U.Xs, w ∉ U.Js → U.ψ.Unr w) ∧ (∀ w ∈ U.Xs, ∀ y, Valued.v (y - 1) < 1 → U.ψ.loc w y = 1) ∧
    ∀ w ∈ U.Js, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (U.ψ.loc w y : Λ) = (n : Λ) ^ 2
  the : (∀ w y, Valued.v (y - 1) < 1 → U.θ.loc w y = 1) ∧ ∀ w ∉ U.Rs, U.θ.Unr w
  one : ∀ w ∈ U.Y, ∀ y, Valued.v y = 1 → U.res (C (groupRingToCoefficients E q N m Λ (U.c w y))) = 1
structure PGLCohomologyData.Run (U : PGLCohomologyData F E q N m Λ) (R : UnitaryCohomologyData F E q N m) (σ : R.T →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) : Prop where
  eqs : R.D.Y = U.Y ∧ R.D.Z = (U.Rs \ U.Y) ∪ U.Xs ∪ {U.w₀, cP (E := F) U.w₀} ∧ R.B = U.B ∪ U.Xs ∪ U.Rs ∧ R.D.ϖ = U.ϖ ∧
    R.w₀ = U.w₀ ∧ R.res = U.res.comp σ
  ok : (∀ s, R.res (R.cS s) = rs E (PolarisedDeformation.aug E q N s)) →
    (∀ B : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∉ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F p, w ∉ R.B ∧ ∃ α : Fin 4 → kl l, LocalGlobalTorsion.IsGenericQuadruple (p : kl l) α ∧
        (R.hp w).map R.res = ∏ j, (Polynomial.X - Polynomial.C (α j))) →
    (∀ (V : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (Pl F)), IsOpen (V : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ R.B ∪ Z,
      cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (R.D.ϖ w)).2 ∈ V) ∧ LocalGlobalTorsion.qw w ≡ 1 [MOD l] ∧
      ((R.hp w).map R.res).eval 1 ≠ 0) → R.Ok
  con : ∀ s, σ (C s) = C (algebraMap _ Λ s)
  sph : ∀ w ∉ R.B, cP (E := F) w ≠ w → ∀ η' : ∀ w : Pl F, Fv w → (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ,
    (∀ v, v = w ∨ v = cP (E := F) w → (η' v (U.ϖ v)).val = C ((LocalGlobalTorsion.qw v : Λ) ^ 2 * U.eta v (U.ϖ v))) →
    (R.hp w).map σ = LocalGlobalTorsion.P4 U.ϖ U.var η' w
  chi : ∀ w ∈ U.Y, ∀ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4, R.Y.L.chi (R.D.j w g) = ∏ i, iwahoriFourCharacter U.ch w i (g.val i i)
  u₁ : ∀ w ∈ U.Yu, (w, 1) ∈ R.D.I ∧ σ (seqAt (D := R.D) X w 1) = C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * U.eta w (U.ϖ w)) * U.var w
  u₂ : ∀ w ∈ U.Yu, cP (E := F) w ∈ U.Yu → U.θ.Unr w → U.θ.Unr (cP (E := F) w) →
    (∀ i, 1 ≤ i → i ≤ 4 → (w, i) ∈ R.D.I) ∧
    R.res (seqAt (D := R.D) X w 2) = U.res (C ((LocalGlobalTorsion.qw w : Λ) ^ 4 * U.eta w (U.ϖ w) ^ 2)) ∧
    R.res (seqAt (D := R.D) X w 3) = U.res (C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * U.eta w (U.ϖ w) ^ 2 *
      ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ)) * U.var (cP (E := F) w)) ∧
    R.res (seqAt (D := R.D) X w 4) = U.res (C ((U.eta w (U.ϖ w) : Λ) ^ 2 * ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) ^ 2))
def RunEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ) (b n : ℕ), U.Ok → b ≤ 3 →
  2 * U.Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) → ∃ (R : UnitaryCohomologyData F E q N m) (σ : R.T →+* _), U.Run R σ ∧
    letI : Module R.T (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
    IsTorsionSubquotient R.T (l : R.T) (coh U.Z.a Λ (rationalToAdelicPGL F) n) (coh R.Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ))
      ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
def ResLev2 : Prop := ∀ (S T Γ 𝒢 H : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] [Group H]
  (L : Level S 𝒢) (a : L.Act T) (j : H →* 𝒢) (ι : Γ →* H) (o : T → MonoidAlgebra S H), Function.Injective j →
  (∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ L.ideal) → ∃ a' : (L.res j).Act T, a'.op = o ∧
    ∀ (N : Type) [AddCommGroup N] [Module S N] (n : ℕ),
      ∃ (f : coh a N (j.comp ι) n →ₗ[T] coh a' N ι n) (s : coh a' N ι n →+ coh a N (j.comp ι) n), ∀ y, f (s y) = y
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.SiegelBlockRelations
section sieg
variable {A : Type} [CommRing A] [StarRing A]
theorem blk_mul (M N : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) (hN : N.toBlocks₂₁ = 0) :
    (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ := by
  ext i j
  have h : ∀ k, N (.inr k) (.inl j) = 0 := fun k => congrFun (congrFun hN k) j
  simp [toBlocks₁₁, mul_apply, Fintype.sum_sum_type, h]
theorem sieg_rel (g : UnitaryLift.EvenUnitaryGroup 2 A) (hg : (UnitaryLift.mat g).toBlocks₂₁ = 0) :
    (UnitaryLift.mat g).toBlocks₁₁ * ((UnitaryLift.mat g).toBlocks₂₂)ᴴ = 1 := by
  have h : UnitaryLift.mat g * UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat g)ᴴ = UnitaryLift.EvenFormMatrix 2 A := g.2
  have hm : UnitaryLift.mat g = fromBlocks (UnitaryLift.mat g).toBlocks₁₁ (UnitaryLift.mat g).toBlocks₁₂ 0 (UnitaryLift.mat g).toBlocks₂₂ := by
    rw [← hg]; exact (fromBlocks_toBlocks _).symm
  generalize (UnitaryLift.mat g).toBlocks₁₁ = a at hm ⊢
  generalize (UnitaryLift.mat g).toBlocks₁₂ = b at hm
  generalize (UnitaryLift.mat g).toBlocks₂₂ = d at hm ⊢
  rw [hm] at h
  simp only [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply] at h
  simpa using (fromBlocks_inj.1 h).2.1
def prS : siegel A →* GL (Fin 2) A := MonoidHom.mk' (fun g =>
  ⟨(UnitaryLift.mat g.1).toBlocks₁₁, ((UnitaryLift.mat g.1).toBlocks₂₂)ᴴ, sieg_rel g.1 g.2, mul_eq_one_comm.1 (sieg_rel g.1 g.2)⟩)
  fun a b => Units.ext (blk_mul _ _ b.2)
def siegelLeviSection₂ : GL (Fin 2) A →* siegel A := UnitaryLift.mH.codRestrict (siegel A) fun a => by
  show (fromBlocks a.val 0 0 (a⁻¹).valᴴ).toBlocks₂₁ = 0
  exact toBlocks_fromBlocks₂₁ _ _ _ _
end sieg
theorem siegEx0 : SiegEx := fun A _ _ => ⟨⟨prS, siegelLeviSection₂, fun _ => rfl, fun _ => rfl⟩⟩
section dual
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (c : R →+* R')
def antiTransposeMap (m : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R' := of fun i j => c (m j.rev i.rev)
theorem antiTransposeMap_one : antiTransposeMap c (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [antiTransposeMap]
  · have h' : ¬ j = i := fun e => h e.symm
    simp [antiTransposeMap, one_apply, h, h']
theorem antiTransposeMap_mul (a b : Matrix (Fin n) (Fin n) R) : antiTransposeMap c (a * b) = antiTransposeMap c b * antiTransposeMap c a := by
  ext i j
  simp only [antiTransposeMap, of_apply, mul_apply, map_sum, map_mul]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp [mul_comm]
def antiTransposeInv : GL (Fin n) R →* GL (Fin n) R' := MonoidHom.mk' (fun d =>
  ⟨antiTransposeMap c (d⁻¹).val, antiTransposeMap c d.val, by rw [← antiTransposeMap_mul]; simp [antiTransposeMap_one], by rw [← antiTransposeMap_mul]; simp [antiTransposeMap_one]⟩)
  fun a b => Units.ext (by simp [antiTransposeMap_mul])
theorem antiTransposeInv_val (d : GL (Fin n) R) (i j) : (antiTransposeInv c d).val i j = c ((d⁻¹).val j.rev i.rev) := rfl
theorem antiTransposeInv_inv_val (d : GL (Fin n) R) : ((antiTransposeInv c d)⁻¹).val = antiTransposeMap c d.val := rfl
theorem antiTransposeInv_antiTransposeInv (c' : R' →+* R) (h : ∀ x, c' (c x) = x) (d : GL (Fin n) R) : antiTransposeInv c' (antiTransposeInv c d) = d := by
  refine Units.ext ?_
  ext i j
  rw [antiTransposeInv_val, antiTransposeInv_inv_val]
  simp [antiTransposeMap, h]
end dual
section par
variable {F : Type} [Field F] [NumberField F] {w u : Pl F} {n : ℕ}
theorem antiTransposeInv_inv_mem_parahoric (c : Fv w →+* Fv u) (hv : ∀ z, Valued.v (c z) = Valued.v z) (b : Fin n → ℕ)
    (hb : ∀ i j, b j < b i → b i.rev < b j.rev) (x : TameTaylorWilesSystems.Gv w n) (hx : x ∈ TameTaylorWilesSystems.Par w b) :
    antiTransposeInv c x⁻¹ ∈ TameTaylorWilesSystems.Par u b := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    refine Subgroup.subset_closure ⟨fun i j => ⟨?_, ?_⟩, fun i j h => ?_⟩
    · have : (antiTransposeInv c x⁻¹).val i j = c (x.val j.rev i.rev) := by rw [antiTransposeInv_val, inv_inv]
      rw [this, hv]; exact (hx.1 _ _).1
    · have : ((antiTransposeInv c x⁻¹)⁻¹).val i j = c ((x⁻¹).val j.rev i.rev) := rfl
      rw [this, hv]; exact (hx.1 _ _).2
    · have : (antiTransposeInv c x⁻¹).val i j = c (x.val j.rev i.rev) := by rw [antiTransposeInv_val, inv_inv]
      rw [this, hv]; exact hx.2 _ _ (hb _ _ h)
  | one => simp [one_mem]
  | mul x y _ _ hx hy => rw [_root_.mul_inv_rev, map_mul]; exact mul_mem hy hx
  | inv x _ hx => rw [map_inv]; exact inv_mem hx
theorem antiTransposeInv_mem_parahoric (c : Fv w →+* Fv u) (hv : ∀ z, Valued.v (c z) = Valued.v z) (b : Fin n → ℕ)
    (hb : ∀ i j, b j < b i → b i.rev < b j.rev) (x : TameTaylorWilesSystems.Gv w n) (hx : x ∈ TameTaylorWilesSystems.Par w b) :
    antiTransposeInv c x ∈ TameTaylorWilesSystems.Par u b := by
  simpa using antiTransposeInv_inv_mem_parahoric c hv b hb x⁻¹ (inv_mem hx)
end par
section blk
variable {A : Type} [CommRing A]
theorem mul_split (a b : Matrix (Fin 4) (Fin 4) A) (i j) : (a * b) i j =
    ∑ k : Fin 2, a i (Fin.castAdd 2 k) * b (Fin.castAdd 2 k) j +
    ∑ k : Fin 2, a i (Fin.natAdd 2 k) * b (Fin.natAdd 2 k) j := by
  rw [mul_apply]; exact Fin.sum_univ_add (a := 2) (b := 2) _
theorem upperLeftBlock_mul₃ (a b : Matrix (Fin 4) (Fin 4) A) : ulB (a * b) = ulB a * ulB b + upperRightBlock₂ a * lowerLeftBlock b := by
  ext i j; simp only [ulB, upperRightBlock₂, lowerLeftBlock, submatrix_apply, Matrix.add_apply, mul_apply]; exact mul_split _ _ _ _
theorem lowerRightBlock_mul₂ (a b : Matrix (Fin 4) (Fin 4) A) : lowerRightBlock₂ (a * b) = lowerLeftBlock a * upperRightBlock₂ b + lowerRightBlock₂ a * lowerRightBlock₂ b := by
  ext i j; simp only [lowerRightBlock₂, upperRightBlock₂, lowerLeftBlock, submatrix_apply, Matrix.add_apply, mul_apply]; exact mul_split _ _ _ _
theorem lowerLeftBlock_mul (a b : Matrix (Fin 4) (Fin 4) A) : lowerLeftBlock (a * b) = lowerLeftBlock a * ulB b + lowerRightBlock₂ a * lowerLeftBlock b := by
  ext i j; simp only [ulB, lowerRightBlock₂, lowerLeftBlock, submatrix_apply, Matrix.add_apply, mul_apply]; exact mul_split _ _ _ _
theorem upperLeftBlock_one₃ : ulB (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ulB, one_apply]
theorem lowerRightBlock_one : lowerRightBlock₂ (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerRightBlock₂, one_apply]
theorem lowerLeftBlock_one : lowerLeftBlock (1 : Matrix (Fin 4) (Fin 4) A) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerLeftBlock, one_apply]
def blockParabolic (A : Type) [CommRing A] : Subgroup (GL (Fin 4) A) where
  carrier := {g | lowerLeftBlock g.val = 0 ∧ lowerLeftBlock (g⁻¹).val = 0}
  one_mem' := by simp [lowerLeftBlock_one]
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, lowerLeftBlock_mul, ha.1, hb.1]; simp
    · rw [_root_.mul_inv_rev, Units.val_mul, lowerLeftBlock_mul, ha.2, hb.2]; simp
  inv_mem' {a} ha := ⟨ha.2, by simpa using ha.1⟩
theorem upperLeftBlock_mul_inv₂ (g : blockParabolic A) : ulB g.1.val * ulB (g.1⁻¹).val = 1 := by
  have := upperLeftBlock_mul₃ g.1.val (g.1⁻¹).val
  rw [g.2.2, Units.mul_inv, upperLeftBlock_one₃] at this; simpa using this.symm
theorem upperLeftBlock_inv_mul (g : blockParabolic A) : ulB (g.1⁻¹).val * ulB g.1.val = 1 := mul_eq_one_comm.1 (upperLeftBlock_mul_inv₂ g)
theorem lr_inv (g : blockParabolic A) : lowerRightBlock₂ g.1.val * lowerRightBlock₂ (g.1⁻¹).val = 1 := by
  have := lowerRightBlock_mul₂ g.1.val (g.1⁻¹).val
  rw [g.2.1, Units.mul_inv, lowerRightBlock_one] at this; simpa using this.symm
theorem lr_inv' (g : blockParabolic A) : lowerRightBlock₂ (g.1⁻¹).val * lowerRightBlock₂ g.1.val = 1 := mul_eq_one_comm.1 (lr_inv g)
def standardBlockParabolicLeviData (A : Type) [CommRing A] : BlockParabolicLeviData A where
  P := blockParabolic A
  pr := MonoidHom.mk' (fun g => (⟨ulB g.1.val, ulB (g.1⁻¹).val, upperLeftBlock_mul_inv₂ g, upperLeftBlock_inv_mul g⟩,
      ⟨lowerRightBlock₂ g.1.val, lowerRightBlock₂ (g.1⁻¹).val, lr_inv g, lr_inv' g⟩))
    fun a b => by
      refine Prod.ext (Units.ext ?_) (Units.ext ?_)
      · show ulB (a.1.val * b.1.val) = _ * _
        rw [upperLeftBlock_mul₃, b.2.1]; simp
      · show lowerRightBlock₂ (a.1.val * b.1.val) = _ * _
        rw [lowerRightBlock_mul₂, a.2.1]; simp
  mem _ := Iff.rfl
  val _ := ⟨rfl, rfl⟩
end blk
end ArithmeticGroupCohomology.SiegelBlockRelations
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.SiegelBlockRelations
section
variable {A : Type} [CommRing A] [StarRing A]
theorem swapMatrix_conj_apply (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A) (a b) : (UnitaryLift.EvenFormMatrix 2 A * M * UnitaryLift.EvenFormMatrix 2 A) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;> simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]
theorem mat_inv (g : UnitaryLift.EvenUnitaryGroup 2 A) : UnitaryLift.mat g⁻¹ = UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat g)ᴴ * UnitaryLift.EvenFormMatrix 2 A := by
  have h : UnitaryLift.mat g * UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat g)ᴴ = UnitaryLift.EvenFormMatrix 2 A := g.2
  refine Units.inv_eq_of_mul_eq_one_right ?_
  show UnitaryLift.mat g * _ = 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
theorem mat_inv_apply (g : UnitaryLift.EvenUnitaryGroup 2 A) (a b) : UnitaryLift.mat g⁻¹ a b = star (UnitaryLift.mat g b.swap a.swap) := by
  rw [mat_inv, swapMatrix_conj_apply, conjTranspose_apply]
end
theorem index_symm_rev_swap (i : Fin 4) : (ix4.symm i.rev).swap = ix4.symm i := by revert i; decide
theorem index_inl (i : Fin 2) : ix4 (.inl i) = Fin.castAdd 2 i := by revert i; decide
theorem index_inr (i : Fin 2) : ix4 (.inr i) = Fin.natAdd 2 i.rev := by revert i; decide
theorem rev_c (i : Fin 2) : (Fin.castAdd 2 i : Fin 4).rev = Fin.natAdd 2 i.rev := by revert i; decide
theorem rev_n (i : Fin 2) : (Fin.natAdd 2 i : Fin 4).rev = Fin.castAdd 2 i.rev := by revert i; decide
theorem one_apply_natAdd_castAdd {R : Type} [CommRing R] (a b : Fin 2) :
    (1 : Matrix (Fin 4) (Fin 4) R) (Fin.natAdd 2 a) (Fin.castAdd 2 b) = 0 :=
  one_apply_ne (by revert a b; decide)
theorem one_cc {R : Type} [CommRing R] (a b : Fin 2) :
    (1 : Matrix (Fin 4) (Fin 4) R) (Fin.castAdd 2 a) (Fin.castAdd 2 b) = (1 : Matrix (Fin 2) (Fin 2) R) a b := by
  by_cases h : a = b
  · subst h; simp
  · rw [one_apply_ne h, one_apply_ne (fun e => h (by simpa [Fin.ext_iff] using e))]
variable {F : Type} [Field F] [NumberField F]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem map_eval_placeEmbedding_self (v : Pl F) (M : Matrix ι ι (Fv v)) : (AutomorphicRepresentationsGL.jM v M).map (AutomorphicRepresentationsGL.ev v) = M := by
  exact Matrix.ext fun a b => AutomorphicRepresentationsGL.ev_update_self v _ (M a b)
theorem map_eval_placeEmbedding_of_ne {u v : Pl F} (h : u ≠ v) (M : Matrix ι ι (Fv v)) : (AutomorphicRepresentationsGL.jM v M).map (AutomorphicRepresentationsGL.ev u) = 1 := by
  refine Matrix.ext fun a b => ?_
  show AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd v _ _) = _
  rw [AutomorphicRepresentationsGL.ev_update_ne h]
  simp [one_apply, apply_ite (AutomorphicRepresentationsGL.ev u)]
variable [IsCMField F]
theorem cmp_val (u : Pl F) (g : UUa F) (i j) :
    (unitaryComponent u g).val i j = AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g (ix4.symm i) (ix4.symm j)) := rfl
theorem ent (u : Pl F) (g : UUa F) (a b) : AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g a b) = (unitaryComponent u g).val (ix4 a) (ix4 b) := by
  rw [cmp_val]; simp
theorem star_ev (w : Pl F) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : AutomorphicRepresentationsGL.ev (cP w) (star x) = UnitaryLift.cL rfl (AutomorphicRepresentationsGL.ev w x) :=
  DefiniteUnitaryGroup.c_apply (UnitaryLift.cA F) rfl x
theorem cL_a (w : Pl F) (x : Fv (cP w)) : UnitaryLift.cL (E := F) (w := w) rfl (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w) x) = x :=
  DefiniteUnitaryGroup.localConj_localConj₂ _ _ _ x
theorem cL_b (w : Pl F) (x : Fv w) : UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w) (UnitaryLift.cL (E := F) (w := w) rfl x) = x :=
  DefiniteUnitaryGroup.localConj_localConj₂ _ _ _ x
theorem cmp_conj (w : Pl F) (g : UUa F) (i j) :
    (unitaryComponent (cP w) g).val i j = UnitaryLift.cL rfl (((unitaryComponent w g)⁻¹).val j.rev i.rev) := by
  rw [← map_inv, cmp_val, cmp_val, mat_inv_apply, index_symm_rev_swap, index_symm_rev_swap, ← star_ev, star_star]
theorem cL_bij (w : Pl F) : Function.Bijective (UnitaryLift.cL (E := F) (w := w) rfl) :=
  Function.bijective_iff_has_inverse.2 ⟨UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w), cL_b w, cL_a w⟩
theorem dual_ex (w : Pl F) (n : ℕ) : ∃ τ : TameTaylorWilesSystems.Gv w n →* TameTaylorWilesSystems.Gv (cP (E := F) w) n, IsDual w τ ∧ Function.Bijective τ ∧
    (∀ g, τ g ∈ TameTaylorWilesSystems.Kx _ n ↔ g ∈ TameTaylorWilesSystems.Kx w n) ∧ ∀ g, τ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ n ↔ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w n := by
  have hv : ∀ z : Fv w, Valued.v (UnitaryLift.cL (E := F) (w := w) rfl z) = Valued.v z := DefiniteUnitaryGroup.valuation_localConj _ rfl
  have hv' : ∀ z : Fv (cP w), Valued.v (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w) z) = Valued.v z := DefiniteUnitaryGroup.valuation_localConj _ _
  have e1 : ∀ d : TameTaylorWilesSystems.Gv w n, antiTransposeInv (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w)) (antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) d) = d :=
    antiTransposeInv_antiTransposeInv _ _ (cL_b w)
  have e2 : ∀ d : TameTaylorWilesSystems.Gv (cP w) n, antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) (antiTransposeInv (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w)) d) = d :=
    antiTransposeInv_antiTransposeInv _ _ (cL_a w)
  have hk : ∀ i j : Fin n, (fun _ : Fin n => 0) j < (fun _ : Fin n => 0) i →
      (fun _ : Fin n => 0) i.rev < (fun _ : Fin n => 0) j.rev := fun i j h => absurd h (lt_irrefl _)
  have hi : ∀ i j : Fin n, (fun i : Fin n => i.val) j < (fun i : Fin n => i.val) i →
      (fun i : Fin n => i.val) i.rev < (fun i : Fin n => i.val) j.rev := by
    intro i j h
    simp only [Fin.val_rev] at h ⊢
    omega
  refine ⟨antiTransposeInv (UnitaryLift.cL rfl), fun _ _ _ => rfl, Function.bijective_iff_has_inverse.2
    ⟨antiTransposeInv (UnitaryLift.cL (AutomorphyLiftingStatement.cPl_cPl w)), e1, e2⟩, fun g => ⟨fun h => ?_, antiTransposeInv_mem_parahoric _ hv _ hk g⟩,
    fun g => ⟨fun h => ?_, antiTransposeInv_mem_parahoric _ hv _ hi g⟩⟩
  · have := antiTransposeInv_mem_parahoric _ hv' _ hk _ h; rwa [e1] at this
  · have := antiTransposeInv_mem_parahoric _ hv' _ hi _ h; rwa [e1] at this
theorem cmp_ext (g g' : UUa F) (h : ∀ u, unitaryComponent u g = unitaryComponent u g') : g = g' := by
  refine Subtype.ext (Units.ext ?_)
  refine Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun u => ?_
  show AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g a b) = AutomorphicRepresentationsGL.ev u (UnitaryLift.mat g' a b)
  rw [ent, ent, h]
theorem loc_sieg (w : Pl F) (j) (hj : IsUnitaryLocalEmbedding w j) (hne : cP (E := F) w ≠ w) (Bk : BlockParabolicLeviData (Fv w))
    (Sd : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (τ) (hτ : IsDual (n := 2) w τ) (g : Bk.P) :
    ∃ h : j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F),
      Sd.pr ⟨_, h⟩ = localToAdelicGL w (Bk.pr g).1 * localToAdelicGL (cP (E := F) w) (τ (Bk.pr g).2) := by
  have ll1 : lowerLeftBlock g.1.val = 0 := ((Bk.mem g.1).1 g.2).1
  have ll2 : lowerLeftBlock (g.1⁻¹).val = 0 := ((Bk.mem g.1).1 g.2).2
  have hw : ∀ a b, (unitaryComponent w (j g.1)).val a b = g.1.val a b := fun a b => by rw [hj.self]
  have hc : ∀ a b, (unitaryComponent (cP w) (j g.1)).val a b = UnitaryLift.cL rfl ((g.1⁻¹).val b.rev a.rev) := fun a b => by
    rw [cmp_conj, hj.self]
  have hs : j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    show (UnitaryLift.mat (j g.1)).toBlocks₂₁ = 0
    refine Matrix.ext fun i k => ?_
    show UnitaryLift.mat (j g.1) (.inr i) (.inl k) = 0
    refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
    rw [map_zero, ent, index_inr, index_inl]
    rcases eq_or_ne u w with rfl | h1
    · rw [hw]; exact congrFun (congrFun ll1 i.rev) k
    rcases eq_or_ne u (cP w) with rfl | h2
    · rw [hc, rev_c, rev_n]
      have : (g.1⁻¹).val (Fin.natAdd 2 k.rev) (Fin.castAdd 2 i.rev.rev) = 0 := congrFun (congrFun ll2 k.rev) i.rev.rev
      rw [this, map_zero]
    · rw [hj.other _ _ h1 h2]; exact one_apply_natAdd_castAdd _ _
  refine ⟨hs, Units.ext ?_⟩
  rw [Sd.projectionVal]
  refine Matrix.ext fun a b => ?_
  show UnitaryLift.mat (j g.1) (.inl a) (.inl b) = (AutomorphicRepresentationsGL.jM w (Bk.pr g).1.val * AutomorphicRepresentationsGL.jM (cP w) (τ (Bk.pr g).2).val) a b
  refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
  rw [ent, index_inl, index_inl, RingHom.map_matrix_mul]
  rcases eq_or_ne u w with rfl | h1
  · rw [hw, map_eval_placeEmbedding_self, map_eval_placeEmbedding_of_ne hne.symm, Matrix.mul_one, (Bk.val g).1]; rfl
  rcases eq_or_ne u (cP w) with rfl | h2
  · have e : ((Bk.pr g).2⁻¹).val = lowerRightBlock₂ (g.1⁻¹).val := by
      have : (Bk.pr g).2⁻¹ = (Bk.pr g⁻¹).2 := by rw [map_inv]; rfl
      rw [this]; exact (Bk.val g⁻¹).2
    rw [hc, map_eval_placeEmbedding_of_ne hne, map_eval_placeEmbedding_self, Matrix.one_mul, hτ, e, rev_c, rev_c]; rfl
  · rw [hj.other _ _ h1 h2, map_eval_placeEmbedding_of_ne h1, map_eval_placeEmbedding_of_ne h2, Matrix.mul_one]
    exact one_cc _ _
end ArithmeticGroupCohomology.SiegelBlockRelations
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
theorem siegEx : SiegEx := SiegelBlockRelations.siegEx0
theorem locStr : LocStr := fun _ _ _ _ w =>
  ⟨SiegelBlockRelations.dual_ex w, DefiniteUnitaryGroup.valuation_localConj _ rfl, SiegelBlockRelations.cL_bij w,
    fun τ hτ g => Units.ext (Matrix.ext fun i j => by rw [hτ, SiegelBlockRelations.cmp_conj]), ⟨SiegelBlockRelations.standardBlockParabolicLeviData _⟩,
    SiegelBlockRelations.cmp_ext, fun j hj hne Bk Sd τ hτ g => SiegelBlockRelations.loc_sieg w j hj hne Bk Sd τ hτ g⟩
end ArithmeticGroupCohomology
end
end
section
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.SiegelCocycleIndex
variable {F : Type} [Field F] [NumberField F]

theorem det_one_rat {Λ : Type} [CommRing Λ] (η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ) (hη : ∀ x : Fˣ, η (AutomorphicRepresentationsGL.principalIdele₂ F x).2 = 1)
    (γ : GLq F 2) : η (GeneralLinearGroup.det (rationalToAdelicGL₅ F 2 γ)) = 1 := by
  have e : GeneralLinearGroup.det (rationalToAdelicGL₅ F 2 γ) = (AutomorphicRepresentationsGL.principalIdele₂ F (GeneralLinearGroup.det γ)).2 :=
    GeneralLinearGroup.map_det _ _
  rw [e, hη]

theorem cmp_loc (w : Pl F) (x : GL (Fin 2) (Fv F w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl F} (h : w' ≠ w) (x : GL (Fin 2) (Fv F w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem loc_mem (J : ∀ w : Pl F, Subgroup (GL (Fin 2) (Fv F w))) (w : Pl F) {x : GL (Fin 2) (Fv F w)} (hx : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := by
  refine Subgroup.mem_iInf.2 fun u => ?_
  show localComponentGL u (localToAdelicGL w x) ∈ J u
  by_cases h : u = w
  · subst h; rwa [cmp_loc]
  · rw [cmp_loc_ne h]; exact one_mem _

section tw
variable {S Λ : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] {L' : Level Λ (PGa F)} {L : Level S (GLa F 2)}
  {η : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* Λˣ}

theorem chi_mem {R 𝒢 : Type} [CommRing R] [Group 𝒢] (L : Level R 𝒢) (k : L.K) : L.chi k.1 = (L.χ k : R) :=
  dif_pos k.2

theorem detTwist_mem_sub (hK : L'.K = L.K.map ProjGenLinGroup.mk)
    (hc : ∀ g ∈ L.K, algebraMap S Λ (L.chi g) = L'.chi (ProjGenLinGroup.mk g) * η (GeneralLinearGroup.det g))
    {f : PGa F → Λ} (hf : f ∈ L'.sub Λ) : detTwistFunction η f ∈ L.sub Λ := by
  intro k g
  have hk : ProjGenLinGroup.mk k.1 ∈ L'.K := hK ▸ ⟨k.1, k.2, rfl⟩
  have e := hc k.1 k.2
  rw [chi_mem L k, chi_mem L' ⟨_, hk⟩] at e
  have e2 : f (ProjGenLinGroup.mk g * ProjGenLinGroup.mk k.1) = (L'.χ ⟨_, hk⟩).val • f (ProjGenLinGroup.mk g) :=
    hf ⟨_, hk⟩ _
  show detTwistFunction η f (g * k.1) = (L.χ k).val • detTwistFunction η f g
  unfold detTwistFunction
  rw [map_mul, map_mul, map_mul, Units.val_mul, e2, smul_eq_mul, Algebra.smul_def, e]
  ring

theorem transl_hk_twf_eq_smul_twf (J : ∀ w : Pl F, Subgroup (GL (Fin 2) (Fv F w))) (hL : L.K = prodGL J)
    (hc : ∀ g ∈ L.K, algebraMap S Λ (L.chi g) = L'.chi (ProjGenLinGroup.mk g) * η (GeneralLinearGroup.det g))
    (f : PGa F → Λ) (w : Pl F) (δ : GL (Fin 2) (Fv F w)) (hfin : Finite (J w ⧸ TameTaylorWilesSystems.cap (J w) (J w) δ)) :
    transl Λ (L.hk (localToAdelicGL w) (J w) δ) (detTwistFunction η f) =
      (η (GeneralLinearGroup.det (localToAdelicGL w δ)) : Λ) • detTwistFunction η (transl Λ (L'.hk (localToAdelicPGL w) (J w) δ) f) := by
  have := Fintype.ofFinite (J w ⧸ TameTaylorWilesSystems.cap (J w) (J w) δ)
  funext g
  unfold Level.hk
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [Pi.smul_apply, detTwistFunction, map_sum, LinearMap.sum_apply, Finset.sum_apply, transl_single, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ((x.out : J w)⁻¹).val ∈ J w := ((x.out : J w)⁻¹).2
  have e := hc _ (hL ▸ loc_mem J w hx)
  have e1 : (η (GeneralLinearGroup.det (localToAdelicGL w ((x.out : J w)⁻¹).val)) : Λ) *
      (η (GeneralLinearGroup.det (localToAdelicGL w (x.out : J w).val)) : Λ) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, ← map_mul]
    simp
  have e2 : ProjGenLinGroup.mk (g * localToAdelicGL w ((x.out : J w).val * δ)) =
      ProjGenLinGroup.mk g * localToAdelicPGL w ((x.out : J w).val * δ) := by
    rw [map_mul]; rfl
  have e3 : L'.chi (localToAdelicPGL w ((x.out : J w)⁻¹).val) = L'.chi (ProjGenLinGroup.mk (localToAdelicGL w ((x.out : J w)⁻¹).val)) := rfl
  have e4 : (η (GeneralLinearGroup.det (g * localToAdelicGL w ((x.out : J w).val * δ))) : Λ) =
      (η (GeneralLinearGroup.det g) : Λ) * (η (GeneralLinearGroup.det (localToAdelicGL w (x.out : J w).val)) : Λ) *
        (η (GeneralLinearGroup.det (localToAdelicGL w δ)) : Λ) := by
    simp only [map_mul, Units.val_mul, mul_assoc]
  rw [Algebra.smul_def, e, e2, e3, e4]
  linear_combination (L'.chi (ProjGenLinGroup.mk (localToAdelicGL w ((x.out : J w)⁻¹).val)) *
    (η (GeneralLinearGroup.det g) : Λ) * (η (GeneralLinearGroup.det (localToAdelicGL w δ)) : Λ) *
    f (ProjGenLinGroup.mk g * localToAdelicPGL w ((x.out : J w).val * δ))) * e1
end tw
end ArithmeticGroupCohomology.SiegelCocycleIndex
end
end
section
open Matrix NumberField
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.SiegelCocycleIndex
def IdxFin : Prop := ∀ (F : Type) [Field F] [NumberField F] (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)), IsLev J →
  (∀ k ∈ prodGL J, GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k) ∈ prodGL J) → ∀ g : GLa F 2,
  (((stabAt (rationalToAdelicGL₅ F 2) (prodGL J) g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map
    ProjGenLinGroup.mk).subgroupOf (stabAt (rationalToAdelicPGL F) (prodSubgroupPGL J) (ProjGenLinGroup.mk g))).FiniteIndex ∧
  ∃ n : ℕ, (((stabAt (rationalToAdelicGL₅ F 2) (prodGL J) g ⊓ (GeneralLinearGroup.det : GLq F 2 →* Fˣ).ker).map
    ProjGenLinGroup.mk).subgroupOf (stabAt (rationalToAdelicPGL F) (prodSubgroupPGL J) (ProjGenLinGroup.mk g))).index = 2 ^ n
end ArithmeticGroupCohomology.SiegelCocycleIndex
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
def PGLCohomologyData.Zs (U : PGLCohomologyData F E q N m Λ) : Finset (Pl F) := (U.Rs \ U.Y) ∪ U.Xs ∪ {U.w₀, cP (E := F) U.w₀}
def PGLCohomologyData.B4 (U : PGLCohomologyData F E q N m Λ) : Finset (Pl F) := U.B ∪ U.Xs ∪ U.Rs
def PGLCohomologyData.I4 (U : PGLCohomologyData F E q N m Λ) : Set (Pl F × ℕ) := {x | (x.1 ∉ U.B4 ∧ cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4) ∨
  (x.1 ∈ U.Yu ∧ (x.2 = 1 ∨ (cP (E := F) x.1 ∈ U.Yu ∧ U.θ.Unr x.1 ∧ U.θ.Unr (cP (E := F) x.1) ∧ 1 ≤ x.2 ∧ x.2 ≤ 4)))}
abbrev sgP (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 4) := TameTaylorWilesSystems.Par w ![0, 0, 1, 1]
def IsXLev (w : Pl F) (J : Subgroup (TameTaylorWilesSystems.Gv w 4)) : Prop := ∀ g, g ∈ J ↔
  g ∈ sgP w ∧ Valued.v ((ulB g.val).det - 1) < 1 ∧ Valued.v ((lowerRightBlock₂ g.val).det - 1) < 1
structure PGLCohomologyData.Lev (U : PGLCohomologyData F E q N m Λ) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) : Prop where
  w0 : ∃ lam, FintzenShinPair U.w₀ l m (J U.w₀) lam
  c0 : J (cP (E := F) U.w₀) = TameTaylorWilesSystems.Kx _ 4
  y : ∀ w ∈ U.Y, J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 4
  r : ∀ w ∈ U.Rs \ U.Y, J w = sgP w
  x : ∀ w ∈ U.Xs, IsXLev w (J w)
  o : ∀ w ∉ U.Y ∪ U.Zs, J w = TameTaylorWilesSystems.Kx w 4
structure PGLCohomologyData.Kap (U : PGLCohomologyData F E q N m Λ) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J U.w₀ →* Multiplicative (ZMod (l ^ m)))
    (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m) : Prop where
  w0 : ∀ u : J U.w₀, κ U.w₀ u = AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam u)).val
  c0 : κ (cP (E := F) U.w₀) = 1
  y : ∀ w ∈ U.Y, ∀ g, κ w g = U.ch w 0 (g.val 0 0) * U.ch w 1 (g.val 1 1)
  r : ∀ w ∈ U.Rs \ U.Y, ∀ g, κ w g = AdjoinRoot.of _ (algebraMap _ _ (U.θ.loc w (ulB g.val).det : OE E))
  x : ∀ w ∈ U.Xs, κ w = 1
def ShapeEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ), U.Ok →
  ∃ (D : Shape F) (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
    (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))), D.Ok ∧ D.Y = U.Y ∧ D.Z = U.Zs ∧ D.ϖ = U.ϖ ∧ D.I = U.I4 ∧
    U.Lev D.J ∧ U.Kap D.J lam κ ∧ FintzenShinPair U.w₀ l m (D.J U.w₀) lam ∧ FSPair U.w₀ (l ^ m) (D.J U.w₀) lam ∧
    (∀ k ∈ D.J U.w₀, ∀ i j, Valued.v (k.val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv U.w₀)) i j) < 1) ∧
    (∃ J', IsLev J' ∧ (∀ w ∉ D.Y ∪ D.Z, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧ ∀ k : Y.L.K, k.1 ∈ unitaryProductLevel₃ J' → Y.L.χ k = 1) ∧
    (∀ w ∈ U.Y, ∀ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4, Y.L.chi (D.j w g) = ∏ i, iwahoriFourCharacter U.ch w i (g.val i i)) ∧
    (∀ w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧ IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter U.ch w) ∧
      ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h))
def PGLCohomologyData.sphericalSatakeImage (U : PGLCohomologyData F E q N m Λ) (w : Pl F) (i : ℕ) : MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, if a + b = i then
    C ((LocalGlobalTorsion.qw w : Λ) ^ (a * (2 - b))) * ![1, C (U.eta w (U.ϖ w) : Λ) * U.var w, C ((U.eta w (U.ϖ w) : Λ) ^ 2)] (Fin.ofNat 3 a) *
      ![1, C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) * U.var (cP (E := F) w),
        C ((((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) ^ 2)] (Fin.ofNat 3 b) else 0
def SatAlg : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ) (w : Pl F)
  (η' : ∀ w : Pl F, Fv w → (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)ˣ),
  (∀ v, v = w ∨ v = cP (E := F) w → (η' v (U.ϖ v)).val = C ((LocalGlobalTorsion.qw v : Λ) ^ 2 * U.eta v (U.ϖ v))) →
  LocalGlobalTorsion.qw (cP (E := F) w) = LocalGlobalTorsion.qw w →
  UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (fun i => if i = 0 then 1 else U.sphericalSatakeImage w i) = LocalGlobalTorsion.P4 U.ϖ U.var η' w
structure PGLCohomologyData.Ops (U : PGLCohomologyData F E q N m Λ) {D : Shape F} {κ} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (ιP : siegel F →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (LM : Level (Aco E q N m) (GLa F 2)) (χ₀ : LM.K →* (PolarisedDeformation.DiamondGroupRing E q N)ˣ)
    (aM : LM.Act (MvPolynomial D.I (Aco E q N m))) (o : D.I → MonoidAlgebra (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))
    (sat : D.I → MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ) : Prop where
  rat : ∀ γ, (ιP γ).1 = unitaryRationalToAdelic F γ.1
  lvM : LM.K = prodGL U.J
  chr : ∀ (g : LM.K) (n : Pl F → ℤ), (∀ w ∈ U.Js, CongruentIntModPow w m (localComponentGL w g.1).val.det (n w)) →
    algebraMap _ Λ (LM.χ g : Aco E q N m) =
      algebraMap (Aco E q N m) Λ (AdjoinRoot.of _ (χ₀ g : PolarisedDeformation.DiamondGroupRing E q N)) * ∏ w ∈ U.Js, (n w : Λ) ^ 2
  lk : ∀ k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), k.1 ∈ Y.L.K → Sa.pr k ∈ LM.K
  ls : ∀ g ∈ LM.K, (Sa.sec g).1 ∈ Y.L.K
  ch₀ : ∀ (k : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (h : unitaryComponent U.w₀ k.1 ∈ D.J U.w₀) (h' : Sa.pr k ∈ LM.K) (lam), FintzenShinPair U.w₀ l m (D.J U.w₀) lam →
    k.1 ∈ Y.L.K → Y.L.chi k.1 = AdjoinRoot.of _ (χ₀ ⟨_, h'⟩ : PolarisedDeformation.DiamondGroupRing E q N) * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨_, h⟩)).val
  twistAux₂ : ∀ g ∈ LM.K, algebraMap (Aco E q N m) Λ (LM.chi g) =
    U.Z.L.chi (ProjGenLinGroup.mk g) * (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)) (GeneralLinearGroup.det g)
  opU : ∀ x : D.I, Y.a.op (X x) - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o x) ∈ Y.L.ideal
  supportTrivialAbovePrime : ∀ x, ∀ h ∈ (o x).coeff.support, IsTrivialAbovePrime l h.1
  opM : ∀ x, aM.op (X x) - MonoidAlgebra.mapDomain Sa.pr (o x) ∈ LM.ideal
  twX : ∀ x, ∀ f ∈ U.Z.L.sub Λ, transl Λ (aM.op (X x)) (detTwistFunction (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)) f) =
    detTwistFunction (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η))
      (transl Λ (U.Z.a.op (sat x)) f)
  sph : ∀ x : D.I, x.1.1 ∉ U.B4 → sat x = U.sphericalSatakeImage x.1.1 x.1.2
  u₁ : ∀ (x : D.I), x.1.1 ∈ U.Yu → x.1.2 = 1 → sat x = C ((LocalGlobalTorsion.qw x.1.1 : Λ) ^ 2 * U.eta x.1.1 (U.ϖ x.1.1)) * U.var x.1.1
  u₂ : ∀ (x : D.I), x.1.1 ∈ U.Yu → cP (E := F) x.1.1 ∈ U.Yu → U.θ.Unr x.1.1 → U.θ.Unr (cP (E := F) x.1.1) →
    (x.1.2 = 2 → U.res (sat x) = U.res (C ((LocalGlobalTorsion.qw x.1.1 : Λ) ^ 4 * U.eta x.1.1 (U.ϖ x.1.1) ^ 2))) ∧
    (x.1.2 = 3 → U.res (sat x) = U.res (C ((LocalGlobalTorsion.qw x.1.1 : Λ) ^ 2 * U.eta x.1.1 (U.ϖ x.1.1) ^ 2 *
      ((U.eta (cP (E := F) x.1.1) (U.ϖ (cP (E := F) x.1.1)))⁻¹ : Λˣ)) * U.var (cP (E := F) x.1.1))) ∧
    (x.1.2 = 4 → U.res (sat x) = U.res (C ((U.eta x.1.1 (U.ϖ x.1.1) : Λ) ^ 2 *
      ((U.eta (cP (E := F) x.1.1) (U.ϖ (cP (E := F) x.1.1)))⁻¹ : Λˣ) ^ 2)))
def OpsEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ) (D : Shape F) (κ) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
  (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))), U.Ok → D.Ok → D.Y = U.Y → D.Z = U.Zs → D.ϖ = U.ϖ → D.I = U.I4 → U.Lev D.J →
  U.Kap D.J lam κ → ∃ Sa ιP LM χ₀ aM o sat, U.Ops Y Sa ιP LM χ₀ aM o sat
def SubEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ) (Λ : Type)
  [CommRing Λ] [Algebra (Aco E q N m) Λ] (U : PGLCohomologyData F E q N m Λ) (D : Shape F) (κ) (Y : UnitaryHeckeSystem D (Aco E q N m) κ)
  (lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))) Sa ιP LM χ₀ aM o sat (b n : ℕ)
  (σ : MvPolynomial D.I (Aco E q N m) →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ), U.Ok → D.Ok → U.Lev D.J → FintzenShinPair U.w₀ l m (D.J U.w₀) lam →
  U.Ops Y Sa ιP LM χ₀ aM o sat → (∀ s, σ (C s) = C (algebraMap _ Λ s)) → (∀ x, σ (X x) = sat x) → b ≤ 3 →
  2 * U.Js.card + b + n + 1 = 4 * Fintype.card (AutomorphicRepresentationsGL.CP F) →
  letI : Module (MvPolynomial D.I (Aco E q N m)) (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
  IsTorsionSubquotient (MvPolynomial D.I (Aco E q N m)) (l : MvPolynomial D.I (Aco E q N m)) (coh U.Z.a Λ (rationalToAdelicPGL F) n)
    (coh Y.a (RingHom.ker (algebraMap (Aco E q N m) Λ)) ((unitaryRationalToAdelic F).comp (siegel F).subtype)
      (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)))
end ArithmeticGroupCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {S G : Type} [CommRing S] [Group G]

theorem chi_mem (L : Level S G) {k : G} (hk : k ∈ L.K) : L.chi k = (L.χ ⟨k, hk⟩ : S) := by
  simp [Level.chi, hk]

theorem chi_mul (L : Level S G) {x y : G} (hx : x ∈ L.K) (hy : y ∈ L.K) :
    L.chi (x * y) = L.chi x * L.chi y := by
  rw [chi_mem L hx, chi_mem L hy, chi_mem L (mul_mem hx hy)]
  rw [show (⟨x * y, mul_mem hx hy⟩ : L.K) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, Units.val_mul]

theorem chi_one (L : Level S G) : L.chi 1 = 1 := by
  rw [chi_mem L (one_mem _)]
  rw [show (⟨1, one_mem _⟩ : L.K) = 1 from rfl, map_one, Units.val_one]

theorem chi_inv_mul (L : Level S G) {x : G} (hx : x ∈ L.K) : L.chi x⁻¹ * L.chi x = 1 := by
  rw [← chi_mul L (inv_mem hx) hx, inv_mul_cancel, chi_one]

theorem single_mul_mem (L : Level S G) (g : G) {k : G} (hk : k ∈ L.K) (c : S) :
    MonoidAlgebra.single (g * k) c - MonoidAlgebra.single g (c * L.chi k) ∈ L.ideal := by
  have h : MonoidAlgebra.single g c * (MonoidAlgebra.single k (1 : S) -
      MonoidAlgebra.single 1 (L.χ ⟨k, hk⟩).val) ∈ L.ideal :=
    L.ideal.mul_mem_left _ (Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩)
  convert h using 1
  rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one,
    chi_mem L hk]

theorem term_mem (L : Level S G) (δ : G) {κ k c : G} (hκ : κ ∈ L.K) (hk : k ∈ L.K) (hc : c ∈ L.K)
    (hc' : δ⁻¹ * c * δ ∈ L.K) (hχ : L.chi (δ⁻¹ * c * δ) = L.chi c) :
    MonoidAlgebra.single (κ * c * δ) (L.chi (κ * c)⁻¹) -
      MonoidAlgebra.single (κ * δ * k) (L.chi κ⁻¹ * L.chi k⁻¹) ∈ L.ideal := by
  have e : κ * c * δ = κ * δ * k * (k⁻¹ * (δ⁻¹ * c * δ)) := by group
  have hk' : k⁻¹ * (δ⁻¹ * c * δ) ∈ L.K := mul_mem (inv_mem hk) hc'
  have h := single_mul_mem L (κ * δ * k) hk' (L.chi (κ * c)⁻¹)
  rw [← e] at h
  convert h using 3
  rw [chi_mul L (inv_mem hk) hc', hχ, mul_inv_rev, chi_mul L (inv_mem hc) (inv_mem hκ)]
  have := chi_inv_mul L hc
  linear_combination (-(L.chi κ⁻¹ * L.chi k⁻¹)) * this

theorem hecke_sub_sum_representatives_mem_ideal (L : Level S G) (δ : G) {ι : Type} [Fintype ι] (g κ k : ι → G)
    (hκ : ∀ r, κ r ∈ L.K) (hk : ∀ r, k r ∈ L.K) (hg : ∀ r, g r = κ r * δ * k r)
    (inj : ∀ r s, (g r)⁻¹ * g s ∈ L.K → r = s) (cov : ∀ x ∈ L.K, ∃ r, (g r)⁻¹ * (x * δ) ∈ L.K)
    (hχ : ∀ c ∈ L.K, δ⁻¹ * c * δ ∈ L.K → L.chi (δ⁻¹ * c * δ) = L.chi c) :
    L.hk (MonoidHom.id G) L.K δ -
      ∑ r, MonoidAlgebra.single (g r) (L.chi (κ r)⁻¹ * L.chi (k r)⁻¹) ∈ L.ideal := by
  set C := TameTaylorWilesSystems.cap L.K L.K δ
  have memC : ∀ c : L.K, c ∈ C ↔ δ⁻¹ * c.1 * δ ∈ L.K := fun c => by
    show c.1 ∈ L.K.map (MulAut.conj δ).toMonoidHom ↔ _
    constructor
    · rintro ⟨y, hy, e⟩
      rw [← e]; simpa [mul_assoc] using hy
    · intro h
      exact ⟨_, h, by simp [mul_assoc]⟩
  let f : ι → L.K ⧸ C := fun r => QuotientGroup.mk ⟨κ r, hκ r⟩
  have fi : Function.Injective f := fun r s e => by
    have e' := QuotientGroup.eq.1 e
    rw [memC] at e'
    apply inj
    rw [hg, hg]
    have : (κ r * δ * k r)⁻¹ * (κ s * δ * k s) = (k r)⁻¹ * (δ⁻¹ * ((κ r)⁻¹ * κ s) * δ) * k s := by group
    rw [this]
    exact mul_mem (mul_mem (inv_mem (hk r)) (by simpa using e')) (hk s)
  have fs : Function.Surjective f := fun x => by
    obtain ⟨r, hr⟩ := cov x.out.1 x.out.2
    refine ⟨r, ?_⟩
    rw [← QuotientGroup.out_eq' x]
    apply QuotientGroup.eq.2
    rw [memC]
    rw [hg] at hr
    have : δ⁻¹ * ((⟨κ r, hκ r⟩ : L.K)⁻¹ * x.out).1 * δ = k r * ((κ r * δ * k r)⁻¹ * (x.out.1 * δ)) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    rw [this]
    exact mul_mem (hk r) hr
  let e := Equiv.ofBijective f ⟨fi, fs⟩
  have : Finite (L.K ⧸ C) := Finite.of_surjective f fs
  unfold Level.hk
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun r _ => ?_
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul C (⟨κ r, hκ r⟩ : L.K)
  have hx : (e r).out = ⟨κ r, hκ r⟩ * c := hc
  simp only [MonoidHom.id_apply]
  rw [hx, hg]
  have hc1 : (c : L.K).1 ∈ L.K := (c : L.K).2
  have hc2 := (memC c).1 c.2
  have := term_mem L δ (hκ r) (hk r) hc1 hc2 (hχ _ hc1 hc2)
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using this

end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
variable {R : Type} [CommRing R]

def e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
@[simp] theorem finSum_symm_castAdd (i : Fin 2) : e4.symm (Fin.castAdd 2 i) = Sum.inl i := finSumFinEquiv_symm_apply_castAdd i
@[simp] theorem finSum_symm_natAdd (i : Fin 2) : e4.symm (Fin.natAdd 2 i) = Sum.inr i := finSumFinEquiv_symm_apply_natAdd i
def blk (A B C D : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  (fromBlocks A B C D).submatrix e4.symm e4.symm

@[simp] theorem blk_cc (A B C D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    blk A B C D (Fin.castAdd 2 i) (Fin.castAdd 2 j) = A i j := by simp only [blk, submatrix_apply, finSum_symm_castAdd, finSum_symm_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
@[simp] theorem blocks_apply_castAdd_natAdd (A B C D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    blk A B C D (Fin.castAdd 2 i) (Fin.natAdd 2 j) = B i j := by simp only [blk, submatrix_apply, finSum_symm_castAdd, finSum_symm_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
@[simp] theorem blocks_apply_natAdd_castAdd (A B C D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    blk A B C D (Fin.natAdd 2 i) (Fin.castAdd 2 j) = C i j := by simp only [blk, submatrix_apply, finSum_symm_castAdd, finSum_symm_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
@[simp] theorem blk_nn (A B C D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    blk A B C D (Fin.natAdd 2 i) (Fin.natAdd 2 j) = D i j := by simp only [blk, submatrix_apply, finSum_symm_castAdd, finSum_symm_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]

@[simp] theorem upperLeftBlock_blocks (A B C D : Matrix (Fin 2) (Fin 2) R) : ulB (blk A B C D) = A := by
  ext i j; simp only [ulB, submatrix_apply, blk_cc]
@[simp] theorem upperRightBlock_blocks (A B C D : Matrix (Fin 2) (Fin 2) R) : upperRightBlock₂ (blk A B C D) = B := by
  ext i j; simp only [upperRightBlock₂, submatrix_apply, blocks_apply_castAdd_natAdd]
@[simp] theorem lowerLeftBlock_blocks (A B C D : Matrix (Fin 2) (Fin 2) R) : lowerLeftBlock (blk A B C D) = C := by
  ext i j; simp only [lowerLeftBlock, submatrix_apply, blocks_apply_natAdd_castAdd]
@[simp] theorem lowerRightBlock_blocks (A B C D : Matrix (Fin 2) (Fin 2) R) : lowerRightBlock₂ (blk A B C D) = D := by
  ext i j; simp only [lowerRightBlock₂, submatrix_apply, blk_nn]

theorem fin4_cases (P : Fin 4 → Prop) (h1 : ∀ i : Fin 2, P (Fin.castAdd 2 i)) (h2 : ∀ i : Fin 2, P (Fin.natAdd 2 i))
    (i : Fin 4) : P i := Fin.addCases (m := 2) (n := 2) h1 h2 i

theorem fin4_eq (i : Fin 4) : (∃ i' : Fin 2, i = Fin.castAdd 2 i') ∨ ∃ i' : Fin 2, i = Fin.natAdd 2 i' :=
  fin4_cases (fun i => (∃ i' : Fin 2, i = Fin.castAdd 2 i') ∨ ∃ i' : Fin 2, i = Fin.natAdd 2 i')
    (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩) i

theorem blk_eta (g : Matrix (Fin 4) (Fin 4) R) : blk (ulB g) (upperRightBlock₂ g) (lowerLeftBlock g) (lowerRightBlock₂ g) = g := by
  ext i j
  rcases fin4_eq i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases fin4_eq j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [blk_cc, blocks_apply_castAdd_natAdd, blocks_apply_natAdd_castAdd, blk_nn, ulB, upperRightBlock₂, lowerLeftBlock, lowerRightBlock₂, submatrix_apply]

theorem blk_ext {g h : Matrix (Fin 4) (Fin 4) R} (e1 : ulB g = ulB h) (e2 : upperRightBlock₂ g = upperRightBlock₂ h) (e3 : lowerLeftBlock g = lowerLeftBlock h)
    (e4 : lowerRightBlock₂ g = lowerRightBlock₂ h) : g = h := by
  rw [← blk_eta g, ← blk_eta h, e1, e2, e3, e4]

theorem blk_mul (A B C D A' B' C' D' : Matrix (Fin 2) (Fin 2) R) :
    blk A B C D * blk A' B' C' D' = blk (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  simp only [blk, submatrix_mul_equiv, fromBlocks_multiply]

theorem blk_one : blk (1 : Matrix (Fin 2) (Fin 2) R) 0 0 1 = 1 := by
  rw [blk, fromBlocks_one, submatrix_one_equiv]

theorem det_blocks_upperTriangular (A B D : Matrix (Fin 2) (Fin 2) R) : (blk A B 0 D).det = A.det * D.det := by
  rw [blk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

section field
variable {K : Type} [Field K]

def bd (a d : GL (Fin 2) K) : GL (Fin 4) K :=
  ⟨blk a.val 0 0 d.val, blk (a⁻¹).val 0 0 (d⁻¹).val, by simp [blk_mul, blk_one], by simp [blk_mul, blk_one]⟩

@[simp] theorem bd_val (a d : GL (Fin 2) K) : (bd a d).val = blk a.val 0 0 d.val := rfl

theorem bd_mul (a d a' d' : GL (Fin 2) K) : bd a d * bd a' d' = bd (a * a') (d * d') :=
  Units.ext (by simp [blk_mul])

theorem bd_inv (a d : GL (Fin 2) K) : (bd a d)⁻¹ = bd a⁻¹ d⁻¹ := Units.ext rfl

def nU (Y : Matrix (Fin 2) (Fin 2) K) : GL (Fin 4) K :=
  ⟨blk 1 Y 0 1, blk 1 (-Y) 0 1, by simp [blk_mul, blk_one], by simp [blk_mul, blk_one]⟩

@[simp] theorem upperUnipotent_val₇ (Y : Matrix (Fin 2) (Fin 2) K) : (nU Y).val = blk 1 Y 0 1 := rfl

theorem upperUnipotent_mul₄ (Y Y' : Matrix (Fin 2) (Fin 2) K) : nU Y * nU Y' = nU (Y + Y') :=
  Units.ext (by simp [blk_mul, add_comm])

theorem upperUnipotent_inv₃ (Y : Matrix (Fin 2) (Fin 2) K) : (nU Y)⁻¹ = nU (-Y) := Units.ext rfl

theorem bd_conj (a d : GL (Fin 2) K) (Y : Matrix (Fin 2) (Fin 2) K) :
    (bd a d)⁻¹ * nU Y * bd a d = nU ((a⁻¹).val * Y * d.val) := by
  refine Units.ext ?_
  simp only [Units.val_mul, bd_inv, bd_val, upperUnipotent_val₇, blk_mul]
  simp [Matrix.mul_assoc]

theorem lowerLeftBlock_inv_eq_zero {g : GL (Fin 4) K} (h : lowerLeftBlock g.val = 0) : lowerLeftBlock (g⁻¹).val = 0 := by
  have e := blk_eta g.val
  rw [h] at e
  have hd : (blk (ulB g.val) (upperRightBlock₂ g.val) 0 (lowerRightBlock₂ g.val)).det ≠ 0 := by rw [e]; exact g.det_ne_zero
  rw [det_blocks_upperTriangular] at hd
  have hA : IsUnit (ulB g.val).det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul hd)
  have hD : IsUnit (lowerRightBlock₂ g.val).det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hd)
  set X := blk (ulB g.val)⁻¹ (-((ulB g.val)⁻¹ * upperRightBlock₂ g.val * (lowerRightBlock₂ g.val)⁻¹)) 0 (lowerRightBlock₂ g.val)⁻¹
  have hX : g.val * X = 1 := by
    rw [← e, blk_mul, ← blk_one]
    congr 1
    · simp [mul_nonsing_inv _ hA]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul,
        neg_add_cancel]
    · simp
    · simp [mul_nonsing_inv _ hD]
  have : (g⁻¹).val = X := calc
    (g⁻¹).val = (g⁻¹).val * (g.val * X) := by rw [hX, Matrix.mul_one]
    _ = X := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [this]; simp [X]

end field

section P
variable {K : Type} [Field K] (Bk : BlockParabolicLeviData K)

theorem mem_P {g : GL (Fin 4) K} : g ∈ Bk.P ↔ lowerLeftBlock g.val = 0 := by
  rw [Bk.mem]; exact ⟨fun h => h.1, fun h => ⟨h, lowerLeftBlock_inv_eq_zero h⟩⟩

theorem bd_mem (a d : GL (Fin 2) K) : bd a d ∈ Bk.P := (mem_P Bk).2 (by simp)
theorem upperUnipotent_mem_parabolic (Y : Matrix (Fin 2) (Fin 2) K) : nU Y ∈ Bk.P := (mem_P Bk).2 (by simp)

theorem gl_prod_ext {x y : GL (Fin 2) K × GL (Fin 2) K} (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) : x = y :=
  Prod.ext (Units.ext h1) (Units.ext h2)

theorem leviProjection_blockDiagonal₂ (a d : GL (Fin 2) K) : Bk.pr ⟨bd a d, bd_mem Bk a d⟩ = (a, d) :=
  gl_prod_ext (by rw [(Bk.val _).1]; simp) (by rw [(Bk.val _).2]; simp)

theorem pr_nU_eq_one (Y : Matrix (Fin 2) (Fin 2) K) : Bk.pr ⟨nU Y, upperUnipotent_mem_parabolic Bk Y⟩ = 1 :=
  gl_prod_ext (by rw [(Bk.val _).1]; simp) (by rw [(Bk.val _).2]; simp)

theorem P_decomp (p : Bk.P) : ∃ Z, p.1 = bd (Bk.pr p).1 (Bk.pr p).2 * nU Z := by
  set a := (Bk.pr p).1
  set d := (Bk.pr p).2
  refine ⟨(a⁻¹).val * upperRightBlock₂ p.1.val, Units.ext ?_⟩
  have ha : a.val = ulB p.1.val := (Bk.val p).1
  have hd : d.val = lowerRightBlock₂ p.1.val := (Bk.val p).2
  have hl : lowerLeftBlock p.1.val = 0 := ((Bk.mem p.1).1 p.2).1
  simp only [Units.val_mul, bd_val, upperUnipotent_val₇, blk_mul]
  conv_lhs => rw [← blk_eta p.1.val]
  rw [hl, ← ha, ← hd]
  congr 1 <;> simp [← Matrix.mul_assoc]

end P
end ArithmeticGroupCohomology.IwahoriLevelLeviDecomposition
end
end
section
open NumberField Matrix
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ReversedDiagonalTranspose
def revMat (A : Type) [CommRing A] : Matrix (Fin 4) (Fin 4) A := fun a b => if a.rev = b then 1 else 0
variable {A : Type} [CommRing A]
theorem rev_mul (M : Matrix (Fin 4) (Fin 4) A) (a b : Fin 4) : (revMat A * M) a b = M a.rev b := by
  simp [Matrix.mul_apply, revMat]
theorem mul_rev (M : Matrix (Fin 4) (Fin 4) A) (a b : Fin 4) : (M * revMat A) a b = M a b.rev := by
  have e : ∀ c : Fin 4, (c.rev = b) = (c = b.rev) := fun c => by
    apply propext; constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp [Matrix.mul_apply, revMat, e]
theorem rev_rev : revMat A * revMat A = 1 := by
  ext a b
  rw [rev_mul]
  simp only [revMat, Fin.rev_rev, Matrix.one_apply]
def reversalGL (A : Type) [CommRing A] : GL (Fin 4) A := ⟨revMat A, revMat A, rev_rev, rev_rev⟩
theorem reversalGL_mul_self : reversalGL A * reversalGL A = 1 := Units.ext rev_rev
theorem reversalGL_inv : (reversalGL A)⁻¹ = reversalGL A := inv_eq_of_mul_eq_one_left reversalGL_mul_self
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]
theorem reversalGL_mem_maximalCompact (v : Pl F) : reversalGL (Fv v) ∈ TameTaylorWilesSystems.Kx v 4 := by
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j h => absurd h (lt_irrefl _)⟩
  rw [reversalGL_inv]
  have : Valued.v ((reversalGL (Fv v)).val i j) ≤ 1 := by
    show Valued.v (revMat (Fv v) i j) ≤ 1
    unfold revMat
    split_ifs <;> simp
  exact ⟨this, this⟩
theorem diagonalPower_mul {v : Pl F} (x y : (Fv v)ˣ) (n : Fin 4 → ℤ) : TameTaylorWilesSystems.uniformiserDiagonal₂ x n * TameTaylorWilesSystems.uniformiserDiagonal₂ y n = TameTaylorWilesSystems.uniformiserDiagonal₂ (x * y) n := by
  apply Units.ext
  show Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_zpow, Units.val_mul]
theorem diagonalPower_mem_maximalCompact {v : Pl F} (u : (Fv v)ˣ) (hu : Valued.v (u : Fv v) = 1) (n : Fin 4 → ℤ) : TameTaylorWilesSystems.uniformiserDiagonal₂ u n ∈ TameTaylorWilesSystems.Kx v 4 := by
  have hz : ∀ m : ℤ, Valued.v ((u ^ m : (Fv v)ˣ) : Fv v) = 1 := fun m => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu, _root_.one_zpow]
  refine Subgroup.subset_closure ⟨fun i j => ⟨?_, ?_⟩, fun i j h => absurd h (lt_irrefl _)⟩
  · show Valued.v (Matrix.diagonal _ i j) ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (hz _).le
    · simp
  · show Valued.v (Matrix.diagonal _ i j) ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact (hz _).le
    · simp
variable [IsCMField F]
theorem dual_diagonalPower {w : Pl F} (τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4) (hτ : IsDual w τ) (x : (Fv w)ˣ) (n : Fin 4 → ℤ) :
    τ (TameTaylorWilesSystems.uniformiserDiagonal₂ x n)⁻¹ = reversalGL _ * TameTaylorWilesSystems.uniformiserDiagonal₂ (Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom x) n * reversalGL _ := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  rw [hτ, inv_inv]
  show _ = (revMat (Fv (cP (E := F) w)) * (TameTaylorWilesSystems.uniformiserDiagonal₂ (Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom x) n).val *
    revMat (Fv (cP (E := F) w))) a b
  rw [mul_rev, rev_mul]
  show UnitaryLift.cL rfl (Matrix.diagonal _ b.rev a.rev) = Matrix.diagonal _ a.rev b.rev
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    simp [Units.val_zpow_eq_zpow_val, map_zpow₀]
  · have h' : a.rev ≠ b.rev := fun e => h (Fin.rev_injective e)
    rw [Matrix.diagonal_apply_ne _ h', Matrix.diagonal_apply_ne _ h'.symm, map_zero]
theorem dual_dbl {w : Pl F} (τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4) (hτ : IsDual w τ)
    (hv : ∀ z, Valued.v (UnitaryLift.cL (E := F) (w := w) rfl z) = Valued.v z) (x : (Fv w)ˣ) (y : (Fv (cP (E := F) w))ˣ)
    (hx : TameTaylorWilesSystems.Unif x) (hy : TameTaylorWilesSystems.Unif y) (n : Fin 4 → ℤ) :
    ∃ k₁ ∈ TameTaylorWilesSystems.Kx (cP (E := F) w) 4, ∃ k₂ ∈ TameTaylorWilesSystems.Kx (cP (E := F) w) 4, TameTaylorWilesSystems.uniformiserDiagonal₂ y n = k₁ * τ (TameTaylorWilesSystems.uniformiserDiagonal₂ x n)⁻¹ * k₂ := by
  set x' := Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom x with hx'
  have hvx : Valued.v (x' : Fv (cP (E := F) w)) = Valued.v (y : Fv (cP (E := F) w)) := by
    have e1 : (x' : Fv (cP (E := F) w)) = UnitaryLift.cL (E := F) (w := w) rfl x := rfl
    rw [e1, hv, hx, hy]
  have hu : Valued.v ((x'⁻¹ * y : (Fv (cP (E := F) w))ˣ) : Fv (cP (E := F) w)) = 1 := by
    rw [Units.val_mul, map_mul, ← hvx, Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 x'.ne_zero)
  refine ⟨reversalGL _, reversalGL_mem_maximalCompact _, reversalGL _ * TameTaylorWilesSystems.uniformiserDiagonal₂ (x'⁻¹ * y) n,
    mul_mem (reversalGL_mem_maximalCompact _) (diagonalPower_mem_maximalCompact _ hu n), ?_⟩
  rw [dual_diagonalPower τ hτ, ← hx']
  have e : reversalGL (Fv (cP (E := F) w)) * (reversalGL _ * TameTaylorWilesSystems.uniformiserDiagonal₂ x' n * reversalGL _) * (reversalGL _ * TameTaylorWilesSystems.uniformiserDiagonal₂ (x'⁻¹ * y) n)
      = (reversalGL _ * reversalGL _) * TameTaylorWilesSystems.uniformiserDiagonal₂ x' n * (reversalGL _ * reversalGL _) * TameTaylorWilesSystems.uniformiserDiagonal₂ (x'⁻¹ * y) n := by
    simp only [mul_assoc]
  rw [e, reversalGL_mul_self, one_mul, mul_one, diagonalPower_mul]
  simp
theorem dual_diagonalPowerOnSet {w : Pl F} (τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4) (hτ : IsDual w τ)
    (hv : ∀ z, Valued.v (UnitaryLift.cL (E := F) (w := w) rfl z) = Valued.v z) (x : (Fv w)ˣ) (y : (Fv (cP (E := F) w))ˣ)
    (hx : TameTaylorWilesSystems.Unif x) (hy : TameTaylorWilesSystems.Unif y) (s : Finset (Fin 4)) :
    ∃ k₁ ∈ TameTaylorWilesSystems.Kx (cP (E := F) w) 4, ∃ k₂ ∈ TameTaylorWilesSystems.Kx (cP (E := F) w) 4, TameTaylorWilesSystems.diagonalPowerOnSet y s = k₁ * τ (TameTaylorWilesSystems.diagonalPowerOnSet x s)⁻¹ * k₂ :=
  dual_dbl τ hτ hv x y hx hy _
theorem diagonalPowerOnSet_apply_ne {v : Pl F} (x : (Fv v)ˣ) (s : Finset (Fin 4)) (a b : Fin 4) (h : a ≠ b) : (TameTaylorWilesSystems.diagonalPowerOnSet x s).val a b = 0 :=
  Matrix.diagonal_apply_ne _ h
end ReversedDiagonalTranspose
end ArithmeticGroupCohomology
end
end
section
open MonoidAlgebra
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelIdealQuotient
variable {S G : Type} [CommRing S] [Group G] (L : Level S G)

abbrev LevelQuotientModule₂ : Type := MonoidAlgebra S G ⧸ (L.ideal : Submodule (MonoidAlgebra S G) (MonoidAlgebra S G))

def mkQ (y : MonoidAlgebra S G) : LevelQuotientModule₂ L := Submodule.Quotient.mk y

theorem mkQ_eq_zero {y : MonoidAlgebra S G} : mkQ L y = 0 ↔ y ∈ L.ideal := Submodule.Quotient.mk_eq_zero _

theorem mkQ_sub_eq_zero {y z : MonoidAlgebra S G} : mkQ L y = mkQ L z ↔ y - z ∈ L.ideal := by
  rw [← sub_eq_zero, ← mkQ_eq_zero]; rfl

theorem mkQ_add (y z : MonoidAlgebra S G) : mkQ L (y + z) = mkQ L y + mkQ L z := rfl
theorem mkQ_smul (c : S) (y : MonoidAlgebra S G) : mkQ L (c • y) = c • mkQ L y := rfl
theorem mkQ_mul (x y : MonoidAlgebra S G) : mkQ L (x * y) = x • mkQ L y := rfl
theorem mkQ_sum {ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra S G) :
    mkQ L (∑ i ∈ s, f i) = ∑ i ∈ s, mkQ L (f i) := map_sum (Submodule.mkQ _) f s

def levelQuotientRep₄ : Representation S G (LevelQuotientModule₂ L) where
  toFun g :=
    { toFun := fun m => (single g (1 : S)) • m
      map_add' := fun m m' => smul_add _ m m'
      map_smul' := fun c m => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        show mkQ L (single g 1 * (c • y)) = c • mkQ L (single g 1 * y)
        rw [Algebra.mul_smul_comm]; rfl }
  map_one' := LinearMap.ext fun m => by
    show single (1 : G) (1 : S) • m = m
    rw [← one_def, one_smul]
  map_mul' g h := LinearMap.ext fun m => by
    show single (g * h) (1 : S) • m = single g (1 : S) • single h (1 : S) • m
    rw [← mul_smul, single_mul_single, one_mul]

theorem levelQuotientRep_mk₂ (g : G) (y : MonoidAlgebra S G) : levelQuotientRep₄ L g (mkQ L y) = mkQ L (single g 1 * y) := rfl

theorem chi_mul {a b : G} (ha : a ∈ L.K) (hb : b ∈ L.K) : L.chi (a * b) = L.chi a * L.chi b := by
  simp only [Level.chi, dif_pos ha, dif_pos hb, dif_pos (L.K.mul_mem ha hb)]
  rw [show (⟨a * b, L.K.mul_mem ha hb⟩ : L.K) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Units.val_mul]

theorem chi_one : L.chi 1 = 1 := by
  simp only [Level.chi, dif_pos L.K.one_mem]
  rw [show (⟨1, L.K.one_mem⟩ : L.K) = 1 from rfl, map_one, Units.val_one]


end LevelIdealQuotient
end ArithmeticGroupCohomology
end
end
section
open MonoidAlgebra IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LevelIdealQuotient
variable {S : Type} [CommRing S] {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {n : ℕ} (L : Level S (TameTaylorWilesSystems.Gv v n))

theorem chiI : TameTaylorWilesSystems.IwahoriCharacters.ChI L.K L.chi := ⟨chi_one L, fun _ hx _ hy => chi_mul L hx hy⟩

theorem gen_mem {u : TameTaylorWilesSystems.Gv v n} (hu : u ∈ L.K) : single u 1 - single 1 (L.chi u) ∈ L.ideal := by
  rw [Level.chi, dif_pos hu]; exact Ideal.subset_span ⟨⟨u, hu⟩, rfl⟩

theorem hecke_levelQuotientRep_mk (δ : TameTaylorWilesSystems.Gv v n) [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] (y : MonoidAlgebra S (TameTaylorWilesSystems.Gv v n)) :
    TameTaylorWilesSystems.hkR (levelQuotientRep₄ L) L.K L.K L.chi δ (mkQ L y) = mkQ L (L.hk (MonoidHom.id _) L.K δ * y) := by
  have := Fintype.ofFinite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)
  rw [TameTaylorWilesSystems.hkR, Level.hk, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    Finset.sum_mul, mkQ_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply, levelQuotientRep_mk₂, MonoidHom.id_apply, MonoidHom.id_apply, ← mkQ_smul, ← smul_mul_assoc,
    smul_single', mul_one]

theorem mkQ_hecke_eq_hecke_mkQ_one (δ : TameTaylorWilesSystems.Gv v n) [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] :
    mkQ L (L.hk (MonoidHom.id _) L.K δ) = TameTaylorWilesSystems.hkR (levelQuotientRep₄ L) L.K L.K L.chi δ (mkQ L 1) := by
  rw [hecke_levelQuotientRep_mk, mul_one]

theorem one_mem_iso : mkQ L 1 ∈ TameTaylorWilesSystems.Iso (levelQuotientRep₄ L) L.K L.chi := by
  rw [TameTaylorWilesSystems.IwahoriCharacters.mem_Iso]
  intro u hu
  rw [levelQuotientRep_mk₂, mul_one, ← mkQ_smul, mkQ_sub_eq_zero, one_def, smul_single', mul_one]
  exact gen_mem L hu

theorem rho_one (u : TameTaylorWilesSystems.Gv v n) (hu : u ∈ L.K) : levelQuotientRep₄ L u (mkQ L 1) = L.chi u • mkQ L 1 :=
  (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso _).1 (one_mem_iso L) u hu

theorem reps_ex (I : Subgroup (TameTaylorWilesSystems.Gv v n)) (t : TameTaylorWilesSystems.Gv v n) (h : Finite (I ⧸ TameTaylorWilesSystems.cap I I t)) :
    ∃ X, TameTaylorWilesSystems.IwahoriCharacters.Reps I t X := by
  obtain ⟨X, hX, -⟩ := TameTaylorWilesSystems.DoubleCosetRepresentatives₅.reps_exist (N := I) le_rfl h fun u hu => ⟨u, hu, by simp [I.one_mem]⟩
  exact ⟨X, hX⟩

theorem reps_congr {I : Subgroup (TameTaylorWilesSystems.Gv v n)} {t t' : TameTaylorWilesSystems.Gv v n} (h : ∀ z, t'⁻¹ * z * t' ∈ I ↔ t⁻¹ * z * t ∈ I)
    {X : Finset (TameTaylorWilesSystems.Gv v n)} (hX : TameTaylorWilesSystems.IwahoriCharacters.Reps I t X) : TameTaylorWilesSystems.IwahoriCharacters.Reps I t' X := by
  refine ⟨hX.1, fun u hu => ?_⟩
  have e : ∀ x, (x ∈ X ∧ t'⁻¹ * (x⁻¹ * u) * t' ∈ I) ↔ (x ∈ X ∧ t⁻¹ * (x⁻¹ * u) * t ∈ I) := fun x => by
    rw [h]
  simp only [e]; exact hX.2 u hu

theorem hk_id_mem_hecke (δ : TameTaylorWilesSystems.Gv v n) [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] (ht : TameTaylorWilesSystems.IwahoriCharacters.ChT L.K L.chi δ) :
    L.hk (MonoidHom.id _) L.K δ ∈ L.hecke := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  have hI := (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso (levelQuotientRep₄ L)).1 (TameTaylorWilesSystems.IwahoriCharacters.heckeOp_mem_isotypic (levelQuotientRep₄ L) (chiI L) ht hX (one_mem_iso L))
  rw [← mkQ_hecke_eq_hecke_mkQ_one] at hI
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [← mkQ_eq_zero, mkQ_mul, sub_smul, sub_eq_zero]
    have e1 : single (1 : TameTaylorWilesSystems.Gv v n) (L.χ k).val • mkQ L (L.hk (MonoidHom.id _) L.K δ) =
        (L.χ k).val • mkQ L (L.hk (MonoidHom.id _) L.K δ) := by
      rw [show single (1 : TameTaylorWilesSystems.Gv v n) (L.χ k).val = (L.χ k).val • (1 : MonoidAlgebra S (TameTaylorWilesSystems.Gv v n)) by
        rw [one_def, smul_single', mul_one], smul_one_smul]
    have e2 : L.chi k = (L.χ k).val := by rw [Level.chi, dif_pos k.2]
    rw [e1, ← e2, ← hI k k.2]; rfl
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

theorem hk_mul_sub_chi_smul_mem_ideal (δ δ' : TameTaylorWilesSystems.Gv v n) (hδ' : δ' ∈ L.K) [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)]
    [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K (δ * δ'))] (ht : TameTaylorWilesSystems.IwahoriCharacters.ChT L.K L.chi δ) (ht' : TameTaylorWilesSystems.IwahoriCharacters.ChT L.K L.chi (δ * δ')) :
    L.hk (MonoidHom.id _) L.K (δ * δ') - L.chi δ' • L.hk (MonoidHom.id _) L.K δ ∈ L.ideal := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  have hX' : TameTaylorWilesSystems.IwahoriCharacters.Reps L.K (δ * δ') X := reps_congr (fun z => by
    rw [show (δ * δ')⁻¹ * z * (δ * δ') = δ'⁻¹ * (δ⁻¹ * z * δ) * δ' by group]
    constructor
    · intro h
      have := L.K.mul_mem (L.K.mul_mem hδ' h) (L.K.inv_mem hδ')
      simpa [mul_assoc] using this
    · intro h; exact L.K.mul_mem (L.K.mul_mem (L.K.inv_mem hδ') h) hδ') hX
  rw [← mkQ_sub_eq_zero, mkQ_smul, mkQ_hecke_eq_hecke_mkQ_one, mkQ_hecke_eq_hecke_mkQ_one, TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps (levelQuotientRep₄ L) (chiI L) ht' hX' (one_mem_iso L),
    TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps (levelQuotientRep₄ L) (chiI L) ht hX (one_mem_iso L), Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, map_mul, Module.End.mul_apply, rho_one L _ hδ', map_smul, smul_comm]

theorem center_conj {z : TameTaylorWilesSystems.Gv v n} (hz : z ∈ Subgroup.center (TameTaylorWilesSystems.Gv v n)) (g : TameTaylorWilesSystems.Gv v n) : z⁻¹ * g * z = g := by
  have := Subgroup.mem_center_iff.1 hz g
  rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel, one_mul]

theorem hk_sub_single_mem_ideal_of_mem_center (δ' : TameTaylorWilesSystems.Gv v n) (hz : δ' ∈ Subgroup.center (TameTaylorWilesSystems.Gv v n)) [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ')] :
    L.hk (MonoidHom.id _) L.K δ' - single δ' 1 ∈ L.ideal := by
  have hX : TameTaylorWilesSystems.IwahoriCharacters.Reps L.K δ' {1} := ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact L.K.one_mem,
    fun u hu => ⟨1, ⟨Finset.mem_singleton_self _, by rw [center_conj hz]; simpa using hu⟩,
      fun y hy => Finset.mem_singleton.1 hy.1⟩⟩
  have ht : TameTaylorWilesSystems.IwahoriCharacters.ChT L.K L.chi δ' := fun u _ _ => by rw [center_conj hz]
  rw [← mkQ_sub_eq_zero, mkQ_hecke_eq_hecke_mkQ_one, TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps (levelQuotientRep₄ L) (chiI L) ht hX (one_mem_iso L), Finset.sum_singleton,
    inv_one, chi_one, one_smul, one_mul, levelQuotientRep_mk₂, mul_one]

theorem hk_mul_sub_mul_single_mem_ideal (δ δ' : TameTaylorWilesSystems.Gv v n) (hz : δ' ∈ Subgroup.center (TameTaylorWilesSystems.Gv v n))
    [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] [Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K (δ * δ'))]
    (ht : TameTaylorWilesSystems.IwahoriCharacters.ChT L.K L.chi δ) :
    L.hk (MonoidHom.id _) L.K (δ * δ') - L.hk (MonoidHom.id _) L.K δ * single δ' 1 ∈ L.ideal := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  have e : ∀ z, (δ * δ')⁻¹ * z * (δ * δ') = δ⁻¹ * z * δ := fun z => by
    rw [show (δ * δ')⁻¹ * z * (δ * δ') = δ'⁻¹ * (δ⁻¹ * z * δ) * δ' by group, center_conj hz]
  have hX' : TameTaylorWilesSystems.IwahoriCharacters.Reps L.K (δ * δ') X := reps_congr (fun z => by rw [e]) hX
  have ht' : TameTaylorWilesSystems.IwahoriCharacters.ChT L.K L.chi (δ * δ') := fun u hu h => by rw [e] at h ⊢; exact ht u hu h
  have hm : mkQ L (single δ' 1) ∈ TameTaylorWilesSystems.Iso (levelQuotientRep₄ L) L.K L.chi := by
    rw [TameTaylorWilesSystems.IwahoriCharacters.mem_Iso]; intro u hu
    have e2 : single u (1 : S) * single δ' 1 = single δ' 1 * single u 1 := by
      rw [single_mul_single, single_mul_single, Subgroup.mem_center_iff.1 hz u]
    have h1 : mkQ L (single u 1) = L.chi u • mkQ L 1 := by
      have := rho_one L u hu
      rwa [levelQuotientRep_mk₂, mul_one] at this
    rw [levelQuotientRep_mk₂, e2, ← levelQuotientRep_mk₂, h1, map_smul, levelQuotientRep_mk₂, mul_one]
  rw [← mkQ_sub_eq_zero, ← hecke_levelQuotientRep_mk, mkQ_hecke_eq_hecke_mkQ_one, TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps (levelQuotientRep₄ L) (chiI L) ht' hX' (one_mem_iso L),
    TameTaylorWilesSystems.IwahoriCharacters.heckeOp_eq_sum_reps (levelQuotientRep₄ L) (chiI L) ht hX hm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, map_mul, Module.End.mul_apply, levelQuotientRep_mk₂, mul_one]

end LevelIdealQuotient
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem resLev2 : ResLev2 := by
  intro S T Γ 𝒢 H _ _ _ _ _ _ L a j ι o _ ho
  exact ⟨CocyclesAsFunctions.actRes a j o ho, rfl, fun N _ _ n =>
    ⟨(groupCohomology.map (.id Γ) (A := coef a N (j.comp ι)) (B := coef (CocyclesAsFunctions.actRes a j o ho) N ι)
      (CocyclesAsFunctions.resHom a j o ho ι N) n).hom,
      CocycleExtensionMap.extCoh (CocyclesAsFunctions.extHom a j o ho N) (CocyclesAsFunctions.ext_eqv a j o ho ι N) n,
      CocycleExtensionMap.map_ext _ _ (CocyclesAsFunctions.res_ext a j o ho ι N) n⟩⟩

end ArithmeticGroupCohomology
end
end
