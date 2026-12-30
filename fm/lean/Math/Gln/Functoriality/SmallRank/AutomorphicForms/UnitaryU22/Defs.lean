import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable (E : Type) [Field E] [NumberField E]
abbrev GLq (n : ℕ) : Type := GL (Fin n) E
abbrev GLa (n : ℕ) : Type := GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
def rationalToAdelicGL₅ (n : ℕ) : GLq E n →* GLa E n := GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
abbrev PGq : Type := ProjGenLinGroup (Fin 2) E
abbrev PGa : Type := ProjGenLinGroup (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
def rationalToAdelicPGL : PGq E →* PGa E := ProjGenLinGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
variable {E}
def localToAdelicGL {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) : GL ι (Fv E w) →* GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := Units.map (AutomorphicRepresentationsGL.jM w)
def localComponentGL {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl E) : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GL ι (Fv E w) :=
  GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w)
def localToAdelicPGL (w : Pl E) : GL (Fin 2) (Fv E w) →* PGa E := ProjGenLinGroup.mk.comp (localToAdelicGL w)
def prodGL {ι : Type} [Fintype ι] [DecidableEq ι] (J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))) :
    Subgroup (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := ⨅ w, (J w).comap (localComponentGL w)
def prodSubgroupPGL (J : ∀ w : Pl E, Subgroup (GL (Fin 2) (Fv E w))) : Subgroup (PGa E) := (prodGL J).map ProjGenLinGroup.mk
def IsLev {ι : Type} [Fintype ι] [DecidableEq ι] (J : ∀ w : Pl E, Subgroup (GL ι (Fv E w))) : Prop :=
  (∀ w, IsOpen (J w : Set (GL ι (Fv E w))) ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w ι) ∧ Set.Finite {w | J w ≠ SymplecticTransfer.IntegralGLSubgroup w ι}
variable (E) [IsCMField E]
abbrev UUq : Type := UnitaryLift.EvenUnitaryGroup 2 E
abbrev UUa : Type := UnitaryLift.EvenUnitaryGroup 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
theorem alg_star (x : E) : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star x) = star (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) :=
  ((UnitaryLift.cA E).ext x).symm
def unitaryRationalToAdelic : UUq E →* UUa E := UnitaryLift.mapH (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (alg_star E)
variable {E}
def ix4 : UnitaryLift.EvenUnitaryIndex 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 1] ![3, 2]
  invFun := ![.inl 0, .inl 1, .inr 1, .inr 0]
  left_inv := by decide
  right_inv := by decide
def reindexGLFour {A : Type} [CommRing A] : GL (UnitaryLift.EvenUnitaryIndex 2) A ≃* GL (Fin 4) A :=
  Units.mapEquiv (reindexAlgEquiv ℤ A ix4).toMulEquiv
def unitaryComponent (w : Pl E) : UUa E →* GL (Fin 4) (Fv E w) :=
  reindexGLFour.toMonoidHom.comp ((localComponentGL w).comp (Subgroup.subtype _))
structure IsUnitaryLocalEmbedding (w : Pl E) (j : GL (Fin 4) (Fv E w) →* UUa E) : Prop where
  self : ∀ g, unitaryComponent w (j g) = g
  other : ∀ g u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryComponent u (j g) = 1
def UnitaryLocalEmbeddingExists : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), UnitaryLift.cP w ≠ w →
  ∃! j, IsUnitaryLocalEmbedding w j
def unitaryProductLevel₃ (J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w))) : Subgroup (UUa E) := ⨅ w, (J w).comap (unitaryComponent w)
def siegel (A : Type) [CommRing A] [StarRing A] : Subgroup (UnitaryLift.EvenUnitaryGroup 2 A) where
  carrier := {g | (UnitaryLift.mat g).toBlocks₂₁ = 0}
  one_mem' := by ext i j; simp [UnitaryLift.mat, toBlocks₂₁]
  mul_mem' {a b} ha hb := by
    ext i j
    have ha' : ∀ k, UnitaryLift.mat a (.inr i) (.inl k) = 0 := fun k => congrFun (congrFun ha i) k
    have hb' : ∀ k, UnitaryLift.mat b (.inr k) (.inl j) = 0 := fun k => congrFun (congrFun hb k) j
    show (UnitaryLift.mat a * UnitaryLift.mat b) (.inr i) (.inl j) = 0
    simp [mul_apply, Fintype.sum_sum_type, ha', hb']
  inv_mem' {a} ha := by
    have h : UnitaryLift.mat a * UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat a)ᴴ = UnitaryLift.EvenFormMatrix 2 A := a.2
    have e : UnitaryLift.mat a⁻¹ = UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.mat a)ᴴ * UnitaryLift.EvenFormMatrix 2 A := by
      refine (Units.inv_eq_of_mul_eq_one_right ?_)
      show UnitaryLift.mat a * _ = 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
    ext i j
    have ha' : UnitaryLift.mat a (.inr j) (.inl i) = 0 := congrFun (congrFun ha j) i
    show UnitaryLift.mat a⁻¹ (.inr i) (.inl j) = 0
    rw [e]
    simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply, ha']
abbrev resSiegel {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {L : Level S (UUa E)} (a : L.Act T)
    (N : Type) [AddCommGroup N] [Module S N] (n : ℕ) :
    coh a N (unitaryRationalToAdelic E) n ⟶ coh a N ((unitaryRationalToAdelic E).comp (siegel E).subtype) n :=
  groupCohomology.map (siegel E).subtype (CategoryTheory.CategoryStruct.id _) n
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
section par
variable (A : Type) [CommRing A] [StarRing A]
def klingen : Subgroup (UnitaryLift.EvenUnitaryGroup 2 A) where
  carrier := {g | ∀ i, i ≠ Sum.inl 0 → UnitaryLift.mat g i (Sum.inl 0) = 0 ∧ UnitaryLift.mat g⁻¹ i (Sum.inl 0) = 0}
  one_mem' i h := by simp [UnitaryLift.mat, one_apply, h]
  mul_mem' {a b} ha hb i h := by
    have key : ∀ x y : UnitaryLift.EvenUnitaryGroup 2 A, (∀ j, j ≠ Sum.inl 0 → UnitaryLift.mat x j (Sum.inl 0) = 0) →
        (∀ j, j ≠ Sum.inl 0 → UnitaryLift.mat y j (Sum.inl 0) = 0) → UnitaryLift.mat (x * y) i (Sum.inl 0) = 0 := by
      intro x y hx hy
      show (UnitaryLift.mat x * UnitaryLift.mat y) i (Sum.inl 0) = 0
      rw [mul_apply, Finset.sum_eq_single (Sum.inl 0)]
      · rw [hx i h, zero_mul]
      · intro j _ hj; rw [hy j hj, mul_zero]
      · simp
    refine ⟨key a b (fun j hj => (ha j hj).1) (fun j hj => (hb j hj).1), ?_⟩
    rw [_root_.mul_inv_rev]
    exact key b⁻¹ a⁻¹ (fun j hj => (hb j hj).2) (fun j hj => (ha j hj).2)
  inv_mem' {a} ha i h := ⟨(ha i h).2, by rw [inv_inv]; exact (ha i h).1⟩
def borelU : Subgroup (UnitaryLift.EvenUnitaryGroup 2 A) := klingen A ⊓ siegel A
end par
def borelP (A : Type) [CommRing A] : Subgroup (ProjGenLinGroup (Fin 2) A) :=
  Subgroup.map ProjGenLinGroup.mk
    { carrier := {g : GL (Fin 2) A | g.val 1 0 = 0 ∧ (g⁻¹).val 1 0 = 0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        have key : ∀ x y : GL (Fin 2) A, x.val 1 0 = 0 → y.val 1 0 = 0 → (x * y).val 1 0 = 0 := by
          intro x y hx hy
          simp [Units.val_mul, mul_apply, Fin.sum_univ_two, hx, hy]
        exact ⟨key a b ha.1 hb.1, by rw [_root_.mul_inv_rev]; exact key _ _ hb.2 ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
def MajorantSpace : Type := {Q : AutomorphicRepresentationsGL.CP E → Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ // ∀ w, (Q w).PosDef ∧ Q w * UnitaryLift.EvenFormMatrix 2 ℂ * Q w = UnitaryLift.EvenFormMatrix 2 ℂ}
def HyperbolicThreeSpaces : Type := {Q : AutomorphicRepresentationsGL.CP E → Matrix (Fin 2) (Fin 2) ℂ // ∀ w, (Q w).PosDef ∧ (Q w).det = 1}
instance : TopologicalSpace (MajorantSpace E) := instTopologicalSpaceSubtype
instance : TopologicalSpace (HyperbolicThreeSpaces E) := instTopologicalSpaceSubtype
variable {E}
def atC {ι : Type} [Fintype ι] [DecidableEq ι] (w : AutomorphicRepresentationsGL.CP E) (g : GL ι E) : GL ι ℂ := GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w) g
def majorantAction (g : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) (Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ :=
  (g⁻¹).valᴴ * Q * (g⁻¹).val
def normalizedHermitianFormAction (g : GL (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((‖g.val.det‖ : ℝ) : ℂ) • ((g⁻¹).valᴴ * Q * (g⁻¹).val)
def MajorantActionUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (γ : UUq E) (Q : MajorantSpace E) (w : AutomorphicRepresentationsGL.CP E),
  (majorantAction (atC w γ.1) (Q.1 w)).PosDef ∧ majorantAction (atC w γ.1) (Q.1 w) * UnitaryLift.EvenFormMatrix 2 ℂ * majorantAction (atC w γ.1) (Q.1 w) = UnitaryLift.EvenFormMatrix 2 ℂ
def HermitianFormActionGLTwo : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (γ : GLq E 2) (Q : HyperbolicThreeSpaces E) (w : AutomorphicRepresentationsGL.CP E),
  (normalizedHermitianFormAction (atC w γ) (Q.1 w)).PosDef ∧ (normalizedHermitianFormAction (atC w γ) (Q.1 w)).det = 1
def absF (u : Pl E) (x : Fv E u) : NNReal :=
  WithZeroMulInt.toNNReal (e := (Ideal.absNorm u.asIdeal : NNReal)) (by
    have : Ideal.absNorm u.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot
    exact_mod_cast this) (Valued.v x)
def finitePlaceMaxNorm {ι : Type} [Fintype ι] (u : Pl E) (y : ι → Fv E u) : ℝ :=
  ((Finset.univ.sup fun i => absF u (y i) : NNReal) : ℝ)
def finiteLatticeHeight {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) : ℝ :=
  ∏ᶠ u : Pl E, finitePlaceMaxNorm u fun i => AutomorphicRepresentationsGL.ev u (((g⁻¹).val *ᵥ fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v j)) i)
def archHeightUnitary (Q : MajorantSpace E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) : ℝ :=
  ∏ w, (star (fun i => AutomorphicRepresentationsGL.coE w (v i)) ⬝ᵥ (Q.1 w *ᵥ fun i => AutomorphicRepresentationsGL.coE w (v i))).re
def archHeightPGL (Q : HyperbolicThreeSpaces E) (v : Fin 2 → E) : ℝ :=
  ∏ w, (star (fun i => AutomorphicRepresentationsGL.coE w (v i)) ⬝ᵥ (Q.1 w *ᵥ fun i => AutomorphicRepresentationsGL.coE w (v i))).re
abbrev IsotropicLine (E : Type) [Field E] [NumberField E] [IsCMField E] : Type := UUq E ⧸ klingen E
abbrev IsotropicPlane (E : Type) [Field E] [NumberField E] [IsCMField E] : Type := UUq E ⧸ siegel E
abbrev ProjectiveLinePGL (E : Type) [Field E] [NumberField E] [IsCMField E] : Type := PGq E ⧸ borelP E
def isotropicLineVector (ℓ : IsotropicLine E) : UnitaryLift.EvenUnitaryIndex 2 → E := fun i => UnitaryLift.mat (Quotient.out ℓ) i (Sum.inl 0)
def liftToGL {A : Type} [CommRing A] (g : ProjGenLinGroup (Fin 2) A) : GL (Fin 2) A := Quotient.out g
def projectiveLineVector (ℓ : ProjectiveLinePGL E) : Fin 2 → E := fun i => (liftToGL (Quotient.out ℓ)).val i 0
def htU (ℓ : IsotropicLine E) (g : UUa E) (Q : MajorantSpace E) : ℝ := archHeightUnitary Q (isotropicLineVector ℓ) * finiteLatticeHeight g.1 (isotropicLineVector ℓ)
def htP (ℓ : ProjectiveLinePGL E) (g : PGa E) (Q : HyperbolicThreeSpaces E) : ℝ :=
  archHeightPGL Q (projectiveLineVector ℓ) * finiteLatticeHeight (liftToGL g) (projectiveLineVector ℓ) *
    Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (liftToGL g).val.det) : ℝ))
def lineIncidentPlane (ℓ : IsotropicLine E) (W : IsotropicPlane E) : Prop :=
  ∀ i : Fin 2, UnitaryLift.mat ((Quotient.out W)⁻¹ * Quotient.out ℓ) (Sum.inr i) (Sum.inl 0) = 0
def IsLevelUnitary (K : Subgroup (UUa E)) : Prop := K ≤ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
  ∃ J : ∀ w : Pl E, Subgroup (GL (Fin 4) (Fv E w)), IsLev J ∧ unitaryProductLevel₃ J ≤ K
def IsLevelPGL (K : Subgroup (PGa E)) : Prop := K ≤ prodSubgroupPGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) ∧
  ∃ J : ∀ w : Pl E, Subgroup (GL (Fin 2) (Fv E w)), IsLev J ∧ prodSubgroupPGL J ≤ K
def IsTorsionFreeLevel {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) : Prop :=
  ∀ (g : 𝒢) (γ : Γ), g⁻¹ * ι γ * g ∈ K → IsOfFinOrder γ → γ = 1
def Orb {Γ : Type} [Group Γ] (X : Type) [MulAction Γ X] (P : Subgroup Γ) : Prop :=
  ∃ x : X, (∀ y, ∃ γ : Γ, γ • x = y) ∧ ∀ γ, γ ∈ P ↔ γ • x = x
def GeometryUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)),
  UnitaryLift.Unr E → IsLevelUnitary K → IsTorsionFreeLevel (unitaryRationalToAdelic E) K → ∃ X : Geom (unitaryRationalToAdelic E) K (8 * Fintype.card (AutomorphicRepresentationsGL.CP E)),
    Orb X.Pln (siegel E) ∧ Orb X.Lin (klingen E) ∧ Orb X.Flag (borelU E)
def GeometryPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (PGa E)),
  IsLevelPGL K → IsTorsionFreeLevel (rationalToAdelicPGL E) K → ∃ X : Geom (rationalToAdelicPGL E) K (3 * Fintype.card (AutomorphicRepresentationsGL.CP E)), IsEmpty X.Pln ∧ Orb X.Lin (borelP E)
def DoubleCosetFiniteUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)),
  UnitaryLift.Unr E → IsLevelUnitary K → ∀ P ∈ ({⊤, siegel E, klingen E, borelU E} : Set (Subgroup (UUq E))),
    Finite (DoubleCoset.Quotient (Set.range fun p : P => unitaryRationalToAdelic E p.1) (K : Set (UUa E)))
def DoubleCosetFinitePGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (PGa E)),
  IsLevelPGL K → ∀ P ∈ ({⊤, borelP E} : Set (Subgroup (PGq E))),
    Finite (DoubleCoset.Quotient (Set.range fun p : P => rationalToAdelicPGL E p.1) (K : Set (PGa E)))
def NeatLevelUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (K : Subgroup (UUa E)) (w : Pl E) (p : ℕ),
  p.Prime → p ≠ 2 → (p : 𝓞 E) ∈ w.asIdeal → (p : 𝓞 E) ∉ w.asIdeal ^ 2 →
  (∀ k ∈ K, ∀ i j, Valued.v ((unitaryComponent w k).val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv E w)) i j) < 1) → IsTorsionFreeLevel (unitaryRationalToAdelic E) K
def NeatLevelPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (J : ∀ w : Pl E, Subgroup (GL (Fin 2) (Fv E w)))
  (w : Pl E) (p : ℕ), p.Prime → p ≠ 2 → (p : 𝓞 E) ∈ w.asIdeal → (p : 𝓞 E) ∉ w.asIdeal ^ 2 →
  (∀ k ∈ J w, ∀ i j, Valued.v (k.val i j - (1 : Matrix (Fin 2) (Fin 2) (Fv E w)) i j) < 1) →
  J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) → IsTorsionFreeLevel (rationalToAdelicPGL E) (prodSubgroupPGL J)
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def EuclideanCellUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  Nonempty (MajorantSpace E ≃ₜ (Fin (8 * Fintype.card (AutomorphicRepresentationsGL.CP E)) → ℝ))
def EuclideanCellPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  Nonempty (HyperbolicThreeSpaces E ≃ₜ (Fin (3 * Fintype.card (AutomorphicRepresentationsGL.CP E)) → ℝ))
def ProductFormulaCM : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (x : E), x ≠ 0 →
  (∏ᶠ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ)) * ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ^ 2 = 1
def splitHermitianForm₂ {A : Type} [CommRing A] [StarRing A] (v v' : UnitaryLift.EvenUnitaryIndex 2 → A) : A := star v ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 A *ᵥ v')
def HtU : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  (∀ (Q : MajorantSpace E) (g : UUa E) (v : UnitaryLift.EvenUnitaryIndex 2 → E), v ≠ 0 → 0 < archHeightUnitary Q v ∧ 0 < finiteLatticeHeight g.1 v) ∧
  (∀ (Q : MajorantSpace E) (g : UUa E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) (c : E), c ≠ 0 →
    archHeightUnitary Q (c • v) * finiteLatticeHeight g.1 (c • v) = archHeightUnitary Q v * finiteLatticeHeight g.1 v) ∧
  (∀ (g k : UUa E) (v : UnitaryLift.EvenUnitaryIndex 2 → E), k ∈ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) → finiteLatticeHeight (g * k).1 v = finiteLatticeHeight g.1 v) ∧
  (∀ h : UUa E, ∃ c : ℝ, 0 < c ∧ ∀ (g : UUa E) (v : UnitaryLift.EvenUnitaryIndex 2 → E), finiteLatticeHeight (g * h).1 v ≤ c * finiteLatticeHeight g.1 v) ∧
  (∀ v : UnitaryLift.EvenUnitaryIndex 2 → E, Continuous fun Q : MajorantSpace E => archHeightUnitary Q v) ∧
  ∀ (Q : MajorantSpace E) (g : UUa E) (v v' : UnitaryLift.EvenUnitaryIndex 2 → E), archHeightUnitary Q v * finiteLatticeHeight g.1 v < 1 → archHeightUnitary Q v' * finiteLatticeHeight g.1 v' < 1 →
    splitHermitianForm₂ v v' = 0
def HtP : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
  (∀ (Q : HyperbolicThreeSpaces E) (g : GLa E 2) (v : Fin 2 → E), v ≠ 0 → 0 < archHeightPGL Q v ∧ 0 < finiteLatticeHeight g v) ∧
  (∀ (Q : HyperbolicThreeSpaces E) (g : GLa E 2) (v : Fin 2 → E) (c : E), c ≠ 0 →
    archHeightPGL Q (c • v) * finiteLatticeHeight g (c • v) = archHeightPGL Q v * finiteLatticeHeight g v) ∧
  (∀ (g : GLa E 2) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) (v : Fin 2 → E), v ≠ 0 → finiteLatticeHeight (GeneralLinearGroup.scalar (Fin 2) z * g) v *
    Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (GeneralLinearGroup.scalar (Fin 2) z * g).val.det) : ℝ)) =
    finiteLatticeHeight g v * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ))) ∧
  (∀ (g k : GLa E 2) (v : Fin 2 → E), k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) → finiteLatticeHeight (g * k) v = finiteLatticeHeight g v) ∧
  (∀ h : GLa E 2, ∃ c : ℝ, 0 < c ∧ ∀ (g : GLa E 2) (v : Fin 2 → E), finiteLatticeHeight (g * h) v ≤ c * finiteLatticeHeight g v) ∧
  (∀ v : Fin 2 → E, Continuous fun Q : HyperbolicThreeSpaces E => archHeightPGL Q v) ∧
  ∀ (Q : HyperbolicThreeSpaces E) (g : GLa E 2) (v v' : Fin 2 → E),
    archHeightPGL Q v * finiteLatticeHeight g v * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)) < 1 →
    archHeightPGL Q v' * finiteLatticeHeight g v' * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)) < 1 →
    v 0 * v' 1 - v 1 * v' 0 = 0
def WittIsotropicPairUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (v v' : UnitaryLift.EvenUnitaryIndex 2 → E),
  LinearIndependent E ![v, v'] → splitHermitianForm₂ v v = 0 → splitHermitianForm₂ v' v' = 0 → splitHermitianForm₂ v v' = 0 →
  ∃ (γ : UUq E) (c c' : E), (fun i => UnitaryLift.mat γ i (Sum.inl 0)) = c • v ∧
    (fun i => UnitaryLift.mat γ i (Sum.inl 1)) = c' • v' + (fun i => UnitaryLift.mat γ i (Sum.inl 0)) ∧ c ≠ 0
def NorthcottUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : UUa E) (C : Set (MajorantSpace E)), IsCompact C →
  {ℓ : IsotropicLine E | ∃ Q ∈ C, htU ℓ g Q < 1}.Finite
def NorthcottPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : PGa E) (C : Set (HyperbolicThreeSpaces E)), IsCompact C →
  {ℓ : ProjectiveLinePGL E | ∃ Q ∈ C, htP ℓ g Q < 1}.Finite
def HoroballConvexUnitary : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ (r : ℕ) (φ : MajorantSpace E → Fin r → ℝ),
  Topology.IsEmbedding φ ∧ ∀ (c : ℝ), 0 < c → (∀ x : Fin 2 → E, Convex ℝ (φ '' {Q | archHeightUnitary Q (Sum.elim x (0 : Fin 2 → E)) < c})) ∧
    ∀ s : Finset (Fin 2 → E), ∃ Q, ∀ x ∈ s, archHeightUnitary Q (Sum.elim x (0 : Fin 2 → E)) < c
def HoroballConvexPGL : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], ∃ (r : ℕ) (φ : HyperbolicThreeSpaces E → Fin r → ℝ),
  Topology.IsEmbedding φ ∧ ∀ (c : ℝ), 0 < c → Convex ℝ (φ '' {Q | archHeightPGL Q (![1, 0] : Fin 2 → E) < c}) ∧ ∃ Q, archHeightPGL Q (![1, 0] : Fin 2 → E) < c
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CMEmbeddingDeterminant
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem coE_star {E : Type} [Field E] [NumberField E] [IsCMField E] (w : AutomorphicRepresentationsGL.CP E) (x : E) :
    AutomorphicRepresentationsGL.coE w (star x) = star (AutomorphicRepresentationsGL.coE w x) :=
  IsCMField.complexEmbedding_complexConj E _ x
theorem atC_val {E : Type} [Field E] [NumberField E] [IsCMField E] (w : AutomorphicRepresentationsGL.CP E) (g : GL ι E) :
    (atC w g).val = g.val.map (AutomorphicRepresentationsGL.coE w) := rfl
theorem atC_unitary {E : Type} [Field E] [NumberField E] [IsCMField E] (w : AutomorphicRepresentationsGL.CP E) (γ : UUq E) :
    (atC w γ.1).val * UnitaryLift.EvenFormMatrix 2 ℂ * (atC w γ.1).valᴴ = UnitaryLift.EvenFormMatrix 2 ℂ := by
  have h : UnitaryLift.mat γ * UnitaryLift.EvenFormMatrix 2 E * (UnitaryLift.mat γ)ᴴ = UnitaryLift.EvenFormMatrix 2 E := γ.2
  have hc : ((UnitaryLift.mat γ)ᴴ).map (AutomorphicRepresentationsGL.coE w) = ((UnitaryLift.mat γ).map (AutomorphicRepresentationsGL.coE w))ᴴ := by
    ext i j
    simp [conjTranspose_apply, coE_star]
  have := congrArg (fun M => M.map (AutomorphicRepresentationsGL.coE w)) h
  simp only [Matrix.map_mul, UnitaryLift.evenFormMatrix_map, hc] at this
  exact this
theorem inv_unitary {S : Matrix ι ι ℂ} (hS : S * S = 1) (g : GL ι ℂ) (h : g.val * S * g.valᴴ = S) :
    (g⁻¹).val * S * (g⁻¹).valᴴ = S ∧ (g⁻¹).valᴴ * S * (g⁻¹).val = S := by
  have gi : g.val * (g⁻¹).val = 1 := Units.mul_inv g
  have ig : (g⁻¹).val * g.val = 1 := Units.inv_mul g
  have gih : (g⁻¹).valᴴ * g.valᴴ = 1 := by rw [← conjTranspose_mul, gi, conjTranspose_one]
  have igh : g.valᴴ * (g⁻¹).valᴴ = 1 := by rw [← conjTranspose_mul, ig, conjTranspose_one]
  have a : (g.val * S) * (g.valᴴ * S) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc g.val, ← Matrix.mul_assoc g.val, h, hS]
  have b : (g.valᴴ * S) * (g.val * S) = 1 := mul_eq_one_comm.1 a
  have c : g.valᴴ * S * g.val = S := by
    calc g.valᴴ * S * g.val = (g.valᴴ * S) * (g.val * S) * S := by
          simp only [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = S := by rw [b, Matrix.one_mul]
  constructor
  · calc (g⁻¹).val * S * (g⁻¹).valᴴ = (g⁻¹).val * (g.val * S * g.valᴴ) * (g⁻¹).valᴴ := by rw [h]
      _ = ((g⁻¹).val * g.val) * S * (g.valᴴ * (g⁻¹).valᴴ) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [ig, igh, Matrix.one_mul, Matrix.mul_one]
  · calc (g⁻¹).valᴴ * S * (g⁻¹).val = (g⁻¹).valᴴ * (g.valᴴ * S * g.val) * (g⁻¹).val := by rw [c]
      _ = ((g⁻¹).valᴴ * g.valᴴ) * S * (g.val * (g⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [gi, gih, Matrix.one_mul, Matrix.mul_one]
theorem posDef_conj {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) (g : GL ι ℂ) :
    ((g⁻¹).valᴴ * Q * (g⁻¹).val).PosDef :=
  hQ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (Units.isUnit g⁻¹))
theorem norm_det_pos {n : Type} [Fintype n] [DecidableEq n] (g : GL n ℂ) : 0 < ‖g.val.det‖ := by
  refine norm_pos_iff.2 ?_
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit g)).ne_zero
theorem det_cancel (g : GL (Fin 2) ℂ) :
    ((‖g.val.det‖ : ℝ) : ℂ) ^ 2 * (star (g⁻¹).val.det * (g⁻¹).val.det) = 1 := by
  have e : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, show g.val * (g⁻¹).val = 1 from Units.mul_inv g, Matrix.det_one]
  have hn : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by rw [← norm_mul, e, norm_one]
  have s : star (g⁻¹).val.det * (g⁻¹).val.det = ((‖(g⁻¹).val.det‖ : ℝ) : ℂ) ^ 2 := by
    rw [mul_comm]
    exact Complex.mul_conj' _
  rw [s, ← mul_pow, ← Complex.ofReal_mul, hn]
  simp
end CMEmbeddingDeterminant
open CMEmbeddingDeterminant
def atCHom {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] (w : AutomorphicRepresentationsGL.CP E) :
    GL ι E →* GL ι ℂ := GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE w)
theorem atCHom_apply {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AutomorphicRepresentationsGL.CP E) (g : GL ι E) : atCHom w g = atC w g := rfl
theorem atC_one {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AutomorphicRepresentationsGL.CP E) : atC w (1 : GL ι E) = 1 := map_one (atCHom w)
theorem atC_mul {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : AutomorphicRepresentationsGL.CP E) (g h : GL ι E) : atC w (g * h) = atC w g * atC w h := map_mul (atCHom w) g h
theorem majorantAction_one (Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) : majorantAction 1 Q = Q := by
  simp [majorantAction]
theorem majorantAction_mul (g h : GL (UnitaryLift.EvenUnitaryIndex 2) ℂ) (Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) :
    majorantAction (g * h) Q = majorantAction g (majorantAction h Q) := by
  simp only [majorantAction, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
theorem normalizedHermitianFormAction_one (Q : Matrix (Fin 2) (Fin 2) ℂ) : normalizedHermitianFormAction 1 Q = Q := by
  simp [normalizedHermitianFormAction]
theorem normalizedHermitianFormAction_mul (g h : GL (Fin 2) ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    normalizedHermitianFormAction (g * h) Q = normalizedHermitianFormAction g (normalizedHermitianFormAction h Q) := by
  simp only [normalizedHermitianFormAction, _root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, Matrix.det_mul, norm_mul,
    Complex.ofReal_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
theorem normalizedHermitianFormAction_scalar (z : ℂˣ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    normalizedHermitianFormAction (GeneralLinearGroup.scalar (Fin 2) z) Q = Q := by
  have hi : ((GeneralLinearGroup.scalar (Fin 2) z)⁻¹).val = ((z⁻¹ : ℂˣ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← map_inv, GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hd : ‖(GeneralLinearGroup.scalar (Fin 2) z).val.det‖ = ‖(z : ℂ)‖ ^ 2 := by
    rw [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal]
    simp [sq]
  have hz : ‖(z : ℂ)‖ * ‖((z⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  have hc : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * (star ((z⁻¹ : ℂˣ) : ℂ) * ((z⁻¹ : ℂˣ) : ℂ)) = 1 := by
    have s : star ((z⁻¹ : ℂˣ) : ℂ) * ((z⁻¹ : ℂˣ) : ℂ) = ((‖((z⁻¹ : ℂˣ) : ℂ)‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm]
      exact Complex.mul_conj' _
    rw [s, Complex.ofReal_pow, ← mul_pow, ← Complex.ofReal_mul, hz]
    simp
  rw [normalizedHermitianFormAction, hi, hd, conjTranspose_smul, conjTranspose_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [show ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) * (((z⁻¹ : ℂˣ) : ℂ) * star ((z⁻¹ : ℂˣ) : ℂ)) = 1 by rw [mul_comm ((z⁻¹ : ℂˣ) : ℂ)]; exact hc]
  exact one_smul _ Q
theorem majorantActionUnitary₂ : MajorantActionUnitary := by
  intro E _ _ _ γ Q w
  obtain ⟨hp, hq⟩ := Q.2 w
  set g := atC w γ.1 with hg
  obtain ⟨h1, h2⟩ := inv_unitary UnitaryLift.evenFormMatrix_mul_self g (atC_unitary w γ)
  refine ⟨posDef_conj hp g, ?_⟩
  show ((g⁻¹).valᴴ * Q.1 w * (g⁻¹).val) * UnitaryLift.EvenFormMatrix 2 ℂ * ((g⁻¹).valᴴ * Q.1 w * (g⁻¹).val) = UnitaryLift.EvenFormMatrix 2 ℂ
  calc _ = (g⁻¹).valᴴ * Q.1 w * ((g⁻¹).val * UnitaryLift.EvenFormMatrix 2 ℂ * (g⁻¹).valᴴ) * Q.1 w * (g⁻¹).val := by
        simp only [Matrix.mul_assoc]
    _ = (g⁻¹).valᴴ * (Q.1 w * UnitaryLift.EvenFormMatrix 2 ℂ * Q.1 w) * (g⁻¹).val := by
        rw [h1]; simp only [Matrix.mul_assoc]
    _ = UnitaryLift.EvenFormMatrix 2 ℂ := by rw [hq, h2]
theorem hermitianFormActionGLTwo₂ : HermitianFormActionGLTwo := by
  intro E _ _ _ γ Q w
  obtain ⟨hp, hd⟩ := Q.2 w
  set g := atC w γ with hg
  refine ⟨?_, ?_⟩
  · exact (posDef_conj hp g).smul (Complex.zero_lt_real.2 (norm_det_pos g))
  · show (((‖g.val.det‖ : ℝ) : ℂ) • ((g⁻¹).valᴴ * Q.1 w * (g⁻¹).val)).det = 1
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, hd, Matrix.det_conjTranspose, mul_one]
    exact det_cancel g
end ArithmeticGroupCohomology
end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeHeightProductFormula
section fin
variable {E : Type} [Field E] [NumberField E]

theorem absF_eq_norm (u : Pl E) (x : Fv E u) : (absF u x : ℝ) = ‖x‖ := by
  rw [FinitePlace.norm_def]; rfl

theorem norm_le_one_of {u : Pl E} {x : Fv E u} (h : Valued.v x ≤ 1) : ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal u)).2 h

theorem int_ae (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ∀ᶠ u in Filter.cofinite, ‖AutomorphicRepresentationsGL.ev u a‖ ≤ 1 := by
  filter_upwards [a.2] with u hu
  exact norm_le_one_of hu

theorem unit_ae (x : E) (hx : x ≠ 0) : ∀ᶠ u in Filter.cofinite, ‖algebraMap E (Fv E u) x‖ = 1 := by
  filter_upwards [int_ae (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x), int_ae (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x⁻¹)] with u h1 h2
  have e1 : AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) = algebraMap E (Fv E u) x := rfl
  have e2 : AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x⁻¹) = (algebraMap E (Fv E u) x)⁻¹ := by
    rw [← map_inv₀]; rfl
  rw [e1] at h1; rw [e2, norm_inv] at h2
  have hp : 0 < ‖algebraMap E (Fv E u) x‖ := norm_pos_iff.2 (by simpa using hx)
  have := (inv_le_one₀ hp).1 h2
  linarith

variable {ι : Type} [Fintype ι]

theorem le_finitePlaceMaxNorm (u : Pl E) (y : ι → Fv E u) (i : ι) : ‖y i‖ ≤ finitePlaceMaxNorm u y := by
  rw [← absF_eq_norm]; unfold finitePlaceMaxNorm
  exact_mod_cast Finset.le_sup (f := fun i => absF u (y i)) (Finset.mem_univ i)

theorem finitePlaceMaxNorm_le {u : Pl E} {y : ι → Fv E u} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖y i‖ ≤ c) : finitePlaceMaxNorm u y ≤ c := by
  unfold finitePlaceMaxNorm
  have : (Finset.univ.sup fun i => absF u (y i)) ≤ c.toNNReal :=
    Finset.sup_le fun i _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc, absF_eq_norm]; exact h i
  exact (NNReal.coe_le_coe.2 this).trans (by rw [Real.coe_toNNReal _ hc])

theorem finitePlaceMaxNorm_nonneg (u : Pl E) (y : ι → Fv E u) : 0 ≤ finitePlaceMaxNorm u y := NNReal.coe_nonneg _

theorem finitePlaceMaxNorm_pos {u : Pl E} {y : ι → Fv E u} (h : y ≠ 0) : 0 < finitePlaceMaxNorm u y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact (norm_pos_iff.2 hi).trans_le (le_finitePlaceMaxNorm u y i)

theorem finitePlaceMaxNorm_smul (u : Pl E) (c : Fv E u) (y : ι → Fv E u) : finitePlaceMaxNorm u (c • y) = ‖c‖ * finitePlaceMaxNorm u y := by
  refine le_antisymm (finitePlaceMaxNorm_le (mul_nonneg (norm_nonneg _) (finitePlaceMaxNorm_nonneg u y)) fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_finitePlaceMaxNorm u y i) (norm_nonneg _)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [finitePlaceMaxNorm_nonneg]
    have hp : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [← le_div_iff₀' hp]
    refine finitePlaceMaxNorm_le (by have := finitePlaceMaxNorm_nonneg u (c • y); positivity) fun i => ?_
    rw [le_div_iff₀' hp, ← norm_mul, ← smul_eq_mul, ← Pi.smul_apply]
    exact le_finitePlaceMaxNorm u _ i

theorem finitePlaceMaxNorm_mulVec_le {u : Pl E} (A : Matrix ι ι (Fv E u)) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C)
    (y : ι → Fv E u) : finitePlaceMaxNorm u (A *ᵥ y) ≤ C * finitePlaceMaxNorm u y := by
  refine finitePlaceMaxNorm_le (mul_nonneg hC (finitePlaceMaxNorm_nonneg u y)) fun i => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC (finitePlaceMaxNorm_nonneg u y)) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i j) (le_finitePlaceMaxNorm u y j) (norm_nonneg _) hC

theorem finitePlaceMaxNorm_comp_equiv {κ : Type} [Fintype κ] (u : Pl E) (e : κ ≃ ι) (y : ι → Fv E u) : finitePlaceMaxNorm u (y ∘ e) = finitePlaceMaxNorm u y := by
  refine le_antisymm (finitePlaceMaxNorm_le (finitePlaceMaxNorm_nonneg u y) fun i => le_finitePlaceMaxNorm u y _) (finitePlaceMaxNorm_le (finitePlaceMaxNorm_nonneg _ _) fun i => ?_)
  have := le_finitePlaceMaxNorm u (y ∘ e) (e.symm i)
  simpa using this

variable [DecidableEq ι]

def kSub (u : Pl E) (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (GL ι (Fv E u)) where
  carrier := {g | ∀ y, finitePlaceMaxNorm u (g.val *ᵥ y) ≤ finitePlaceMaxNorm u y ∧ finitePlaceMaxNorm u ((g⁻¹).val *ᵥ y) ≤ finitePlaceMaxNorm u y}
  one_mem' y := by simp
  mul_mem' {a b} ha hb y := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec]; exact ((ha _).1).trans (hb y).1
    · rw [_root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec]; exact ((hb _).2).trans (ha y).2
  inv_mem' {a} ha y := by
    refine ⟨(ha y).2, ?_⟩
    rw [inv_inv]; exact (ha y).1

theorem integralGL_le_kSub (u : Pl E) : SymplecticTransfer.IntegralGLSubgroup u ι ≤ kSub u ι := by
  refine Subgroup.closure_le _ |>.2 fun g hg y => ?_
  exact ⟨by simpa using finitePlaceMaxNorm_mulVec_le _ zero_le_one hg.1 y, by simpa using finitePlaceMaxNorm_mulVec_le _ zero_le_one hg.2 y⟩

theorem finitePlaceMaxNorm_mulVec_of_integral {u : Pl E} {k : GL ι (Fv E u)} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup u ι) (y : ι → Fv E u) :
    finitePlaceMaxNorm u (k.val *ᵥ y) = finitePlaceMaxNorm u y := by
  refine le_antisymm ((integralGL_le_kSub u hk y).1) ?_
  have := (integralGL_le_kSub u hk (k.val *ᵥ y)).2
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this
end fin

section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem absNorm_cPl (w : Pl E) : Ideal.absNorm (AutomorphyLiftingStatement.conjPlace E w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj E).toRingEquiv ?_).toEquiv
  exact (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj E).surjective _).symm

theorem norm_c (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) {w u : Pl E} (h : AutomorphyLiftingStatement.conjPlace E w = u) : ‖(UnitaryLift.cA E).c a u‖ = ‖a w‖ := by
  subst h
  have := (UnitaryLift.cA E).val a w
  rw [FinitePlace.norm_def, FinitePlace.norm_def]
  rw [← this]
  have hN : (Ideal.absNorm (AutomorphyLiftingStatement.conjPlace E w).asIdeal : NNReal) = Ideal.absNorm w.asIdeal := by exact_mod_cast absNorm_cPl w
  have key : ∀ {e1 e2 : NNReal} (h : e1 = e2) (h1 : e1 ≠ 0) (h2 : e2 ≠ 0),
      WithZeroMulInt.toNNReal h1 = WithZeroMulInt.toNNReal h2 := by
    intro e1 e2 h h1 h2; subst h; rfl
  congr 2
  exact key hN _ _

theorem norm_star (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (u : Pl E) : ‖AutomorphicRepresentationsGL.ev u (star a)‖ = ‖AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) a‖ :=
  norm_c a (AutomorphyLiftingStatement.cPl_cPl u)

theorem prodF : ProductFormulaCM := by
  intro E _ _ _ x hx
  have h1 := NumberField.prod_abs_eq_one hx
  have hfin : ∏ᶠ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) = ∏ᶠ w : FinitePlace E, w x := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun u => ?_
    rw [absF_eq_norm, FinitePlace.equivHeightOneSpectrum_symm_apply]; rfl
  have hinf : ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ^ 2 = ∏ w : InfinitePlace E, w x ^ w.mult := by
    refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w) _ _ fun w => ?_
    rw [Equiv.subtypeUnivEquiv_apply, InfinitePlace.mult_isComplex w, AutomorphicRepresentationsGL.coE, InfinitePlace.norm_embedding_eq]
  rw [hfin, hinf, mul_comm]; exact h1
end cm
end ArithmeticGroupCohomology.LatticeHeightProductFormula
end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeHeightProductFormula
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]

def localTranslatedVector (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) (u : Pl E) : ι → Fv E u :=
  fun i => AutomorphicRepresentationsGL.ev u (((g⁻¹).val *ᵥ fun j => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v j)) i)

theorem finiteLatticeHeight_eq (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) : finiteLatticeHeight g v = ∏ᶠ u, finitePlaceMaxNorm u (localTranslatedVector g v u) := rfl

def localVector (v : ι → E) (u : Pl E) : ι → Fv E u := fun j => algebraMap E (Fv E u) (v j)

theorem localTranslatedVector_eq (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) (u : Pl E) :
    localTranslatedVector g v u = (g⁻¹).val.map (AutomorphicRepresentationsGL.ev u) *ᵥ localVector v u := by
  funext i; rw [localTranslatedVector, RingHom.map_mulVec]; rfl

theorem localTranslatedVector_zero (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (u : Pl E) : localTranslatedVector g 0 u = 0 := by
  rw [localTranslatedVector_eq]
  have : localVector (0 : ι → E) u = 0 := by funext j; simp [localVector]
  rw [this, mulVec_zero]

theorem map_inv_mul (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (u : Pl E) :
    g.val.map (AutomorphicRepresentationsGL.ev u) * (g⁻¹).val.map (AutomorphicRepresentationsGL.ev u) = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem localTranslatedVector_ne_zero (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {v : ι → E} (hv : v ≠ 0) (u : Pl E) : localTranslatedVector g v u ≠ 0 := by
  intro h
  have e := congrArg (fun y => g.val.map (AutomorphicRepresentationsGL.ev u) *ᵥ y) h
  simp only [localTranslatedVector_eq, mulVec_mulVec, map_inv_mul, one_mulVec, mulVec_zero] at e
  apply hv; funext j
  have := congrFun e j
  simpa [localVector] using this

theorem supp_ae (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {v : ι → E} (hv : v ≠ 0) :
    ∀ᶠ u in Filter.cofinite, finitePlaceMaxNorm u (localTranslatedVector g v u) = 1 := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  have hg : ∀ᶠ u in Filter.cofinite, ∀ i j, ‖AutomorphicRepresentationsGL.ev u (g.val i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => int_ae _
  have hg' : ∀ᶠ u in Filter.cofinite, ∀ i j, ‖AutomorphicRepresentationsGL.ev u ((g⁻¹).val i j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => int_ae _
  have hz : ∀ᶠ u in Filter.cofinite, ∀ j, ‖algebraMap E (Fv E u) (v j)‖ ≤ 1 :=
    Filter.eventually_all.2 fun j => int_ae (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v j))
  filter_upwards [hg, hg', hz, unit_ae _ hi0] with u h1 h2 h3 h4
  have hz1 : finitePlaceMaxNorm u (localVector v u) = 1 := by
    refine le_antisymm (finitePlaceMaxNorm_le zero_le_one h3) ?_
    have := le_finitePlaceMaxNorm u (localVector v u) i0
    rw [show localVector v u i0 = algebraMap E (Fv E u) (v i0) from rfl, h4] at this
    exact this
  have a1 := finitePlaceMaxNorm_mulVec_le ((g⁻¹).val.map (AutomorphicRepresentationsGL.ev u)) zero_le_one (fun i j => h2 i j) (localVector v u)
  have a2 := finitePlaceMaxNorm_mulVec_le (g.val.map (AutomorphicRepresentationsGL.ev u)) zero_le_one (fun i j => h1 i j)
    ((g⁻¹).val.map (AutomorphicRepresentationsGL.ev u) *ᵥ localVector v u)
  rw [mulVec_mulVec, map_inv_mul, one_mulVec, hz1, one_mul] at a2
  rw [hz1, one_mul] at a1
  rw [localTranslatedVector_eq]
  exact le_antisymm a1 a2

theorem fin_supp (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {v : ι → E} (hv : v ≠ 0) :
    (Function.mulSupport fun u => finitePlaceMaxNorm u (localTranslatedVector g v u)).Finite :=
  Filter.eventually_cofinite.1 (supp_ae g hv)

theorem finiteLatticeHeight_nonneg (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E) : 0 ≤ finiteLatticeHeight g v :=
  finprod_nonneg fun u => finitePlaceMaxNorm_nonneg u _

theorem finiteLatticeHeight_pos (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {v : ι → E} (hv : v ≠ 0) : 0 < finiteLatticeHeight g v := by
  rw [finiteLatticeHeight_eq, finprod_eq_prod _ (fin_supp g hv)]
  exact Finset.prod_pos fun u _ => finitePlaceMaxNorm_pos (localTranslatedVector_ne_zero g hv u)

theorem fin_c {c : E} (hc : c ≠ 0) : (Function.mulSupport fun u : Pl E => ‖algebraMap E (Fv E u) c‖).Finite :=
  Filter.eventually_cofinite.1 (unit_ae c hc)

theorem finiteLatticeHeight_smul (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {v : ι → E} (hv : v ≠ 0) {c : E} (hc : c ≠ 0) :
    finiteLatticeHeight g (c • v) = (∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) c‖) * finiteLatticeHeight g v := by
  have e : ∀ u, localTranslatedVector g (c • v) u = algebraMap E (Fv E u) c • localTranslatedVector g v u := fun u => by
    rw [localTranslatedVector_eq, localTranslatedVector_eq, ← mulVec_smul]; congr 1; funext j; simp [localVector]
  rw [finiteLatticeHeight_eq, finiteLatticeHeight_eq, ← finprod_mul_distrib (fin_c hc) (fin_supp g hv)]
  exact finprod_congr fun u => by rw [e, finitePlaceMaxNorm_smul]

theorem finiteLatticeHeight_mul_inv (g k : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hk : ∀ u y, finitePlaceMaxNorm u ((k⁻¹).val.map (AutomorphicRepresentationsGL.ev u) *ᵥ y) = finitePlaceMaxNorm u y)
    (v : ι → E) : finiteLatticeHeight (g * k) v = finiteLatticeHeight g v := by
  rw [finiteLatticeHeight_eq, finiteLatticeHeight_eq]
  refine finprod_congr fun u => ?_
  rw [localTranslatedVector_eq, localTranslatedVector_eq, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, ← mulVec_mulVec, hk]

theorem finiteLatticeHeight_shift (h : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : ∃ c : ℝ, 0 < c ∧ ∀ (g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : ι → E),
    finiteLatticeHeight (g * h) v ≤ c * finiteLatticeHeight g v := by
  let cst : Pl E → ℝ := fun u =>
    max 1 ((Finset.univ.sup fun p : ι × ι => ‖AutomorphicRepresentationsGL.ev u ((h⁻¹).val p.1 p.2)‖₊ : NNReal) : ℝ)
  have hc1 : ∀ u, 1 ≤ cst u := fun u => le_max_left _ _
  have hce : ∀ u i j, ‖AutomorphicRepresentationsGL.ev u ((h⁻¹).val i j)‖ ≤ cst u := fun u i j => by
    refine le_trans ?_ (le_max_right _ _)
    exact_mod_cast Finset.le_sup (f := fun p : ι × ι => ‖AutomorphicRepresentationsGL.ev u ((h⁻¹).val p.1 p.2)‖₊) (Finset.mem_univ (i, j))
  have hcf : (Function.mulSupport cst).Finite := by
    refine Filter.eventually_cofinite.1 ?_
    filter_upwards [Filter.eventually_all.2 fun p : ι × ι => int_ae (E := E) ((h⁻¹).val p.1 p.2)] with u hu
    refine max_eq_left ?_
    exact_mod_cast Finset.sup_le fun (p : ι × ι) _ => (by exact_mod_cast hu p : ‖AutomorphicRepresentationsGL.ev u ((h⁻¹).val p.1 p.2)‖₊ ≤ 1)
  have hC : 1 ≤ ∏ᶠ u, cst u := by
    rw [finprod_eq_prod _ hcf]; exact Finset.one_le_prod₀ fun u _ => hc1 u
  refine ⟨∏ᶠ u, cst u, by linarith, fun g v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have : finiteLatticeHeight (g * h) 0 = finiteLatticeHeight g 0 := by
      rw [finiteLatticeHeight_eq, finiteLatticeHeight_eq]; refine finprod_congr fun u => ?_; rw [localTranslatedVector_zero, localTranslatedVector_zero]
    rw [this]; exact le_mul_of_one_le_left (finiteLatticeHeight_nonneg g 0) hC
  have hl : ∀ u, finitePlaceMaxNorm u (localTranslatedVector (g * h) v u) ≤ cst u * finitePlaceMaxNorm u (localTranslatedVector g v u) := fun u => by
    rw [localTranslatedVector_eq, localTranslatedVector_eq, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, ← mulVec_mulVec]
    exact finitePlaceMaxNorm_mulVec_le _ (by linarith [hc1 u]) (fun i j => hce u i j) _
  set s := ((fin_supp (g * h) hv).union ((fin_supp g hv).union hcf)).toFinset
  rw [finiteLatticeHeight_eq, finiteLatticeHeight_eq, finprod_eq_prod_of_mulSupport_subset _ (s := s) (by intro u hu; simp [s, hu]),
    finprod_eq_prod_of_mulSupport_subset _ (s := s) (by intro u hu; simp [s, hu]),
    finprod_eq_prod_of_mulSupport_subset _ (s := s) (by intro u hu; simp [s, hu]), ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun u _ => finitePlaceMaxNorm_nonneg u _) fun u _ => hl u
end ArithmeticGroupCohomology.LatticeHeightProductFormula
end
end
section
open NumberField Matrix
open scoped ComplexOrder
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeHeightProductFormula
section mat
variable {n : Type} [Fintype n]

def matrixQuadraticForm (M : Matrix n n ℂ) (x : n → ℂ) : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re

theorem matrixQuadraticForm_pos {M : Matrix n n ℂ} (hM : M.PosDef) {x : n → ℂ} (hx : x ≠ 0) : 0 < matrixQuadraticForm M x := by
  have := hM.re_dotProduct_pos hx
  simpa [matrixQuadraticForm] using this

theorem matrixQuadraticForm_smul (M : Matrix n n ℂ) (a : ℂ) (x : n → ℂ) : matrixQuadraticForm M (a • x) = ‖a‖ ^ 2 * matrixQuadraticForm M x := by
  unfold matrixQuadraticForm
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul']; rfl
  rw [this, Complex.re_ofReal_mul]

theorem cauchyS (M : Matrix n n ℂ) (hM : M.PosDef) (x y : n → ℂ) :
    ‖star x ⬝ᵥ (M *ᵥ y)‖ ^ 2 ≤ matrixQuadraticForm M x * matrixQuadraticForm M y := by
  have h1 := @inner_mul_inner_self_le ℂ (n → ℂ) _ (M.toSeminormedAddCommGroup hM.posSemidef)
    (M.toInnerProductSpace hM.posSemidef) x y
  have h2 := @norm_inner_symm ℂ (n → ℂ) _ (M.toSeminormedAddCommGroup hM.posSemidef)
    (M.toInnerProductSpace hM.posSemidef) x y
  rw [← h2] at h1
  have e : ∀ a b : n → ℂ, (@inner ℂ (n → ℂ) (M.toInnerProductSpace hM.posSemidef).toInner a b) =
      star a ⬝ᵥ (M *ᵥ b) := fun a b => dotProduct_comm _ _
  rw [e, e, e] at h1
  rw [sq]; exact h1
end mat

theorem bound_U (Q : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (hQ : Q.PosDef) (hS : Q * UnitaryLift.EvenFormMatrix 2 ℂ * Q = UnitaryLift.EvenFormMatrix 2 ℂ)
    (a b : UnitaryLift.EvenUnitaryIndex 2 → ℂ) : ‖splitHermitianForm₂ a b‖ ^ 2 ≤ matrixQuadraticForm Q a * matrixQuadraticForm Q b := by
  have hH : Qᴴ = Q := hQ.isHermitian
  have e1 : splitHermitianForm₂ a b = star a ⬝ᵥ (Q *ᵥ ((UnitaryLift.EvenFormMatrix 2 ℂ * Q) *ᵥ b)) := by
    rw [splitHermitianForm₂, mulVec_mulVec, ← Matrix.mul_assoc, hS]
  have sdot : ∀ (M : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) ℂ) (x z : UnitaryLift.EvenUnitaryIndex 2 → ℂ),
      star (M *ᵥ x) ⬝ᵥ z = star x ⬝ᵥ (Mᴴ *ᵥ z) := fun M x z => by
    rw [star_mulVec, ← dotProduct_mulVec]
  have h5 : (UnitaryLift.EvenFormMatrix 2 ℂ * Q)ᴴ * (Q * (UnitaryLift.EvenFormMatrix 2 ℂ * Q)) = Q := by
    rw [conjTranspose_mul, hH, UnitaryLift.evenFormMatrix_conjTranspose, ← Matrix.mul_assoc, hS, ← Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
  have e2 : matrixQuadraticForm Q ((UnitaryLift.EvenFormMatrix 2 ℂ * Q) *ᵥ b) = matrixQuadraticForm Q b := by
    unfold matrixQuadraticForm
    rw [sdot, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h5]
  rw [e1, ← e2]
  exact cauchyS Q hQ a _

theorem bound_P (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.PosDef) (hd : Q.det = 1) (a b : Fin 2 → ℂ) :
    ‖a 0 * b 1 - a 1 * b 0‖ ^ 2 ≤ matrixQuadraticForm Q a * matrixQuadraticForm Q b := by
  have hH : Qᴴ = Q := hQ.isHermitian
  have hs : ∀ i j, star (Q i j) = Q j i := fun i j => by
    have := congrFun (congrFun hH j) i
    simpa [conjTranspose_apply] using this
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← hd, det_fin_two]
  let c : Fin 2 → ℂ := ![-(Q 1 1) * star (a 1) - Q 0 1 * star (a 0), Q 1 0 * star (a 1) + Q 0 0 * star (a 0)]
  have key : ∀ z : Fin 2 → ℂ, star c ⬝ᵥ (Q *ᵥ z) = a 0 * z 1 - a 1 * z 0 := fun z => by
    simp only [c, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_add, star_sub, star_neg, neg_mul, star_mul', star_star, hs]
    linear_combination (a 0 * z 1 - a 1 * z 0) * hdet
  have hc : matrixQuadraticForm Q c = matrixQuadraticForm Q a := by
    unfold matrixQuadraticForm
    rw [key]
    congr 1
    simp only [c, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [← key b, ← hc]
  exact cauchyS Q hQ c b

theorem splitHermitianForm_eq {A : Type} [CommRing A] [StarRing A] (v v' : UnitaryLift.EvenUnitaryIndex 2 → A) :
    splitHermitianForm₂ v v' = star (v (.inl 0)) * v' (.inr 0) + star (v (.inl 1)) * v' (.inr 1) +
      (star (v (.inr 0)) * v' (.inl 0) + star (v (.inr 1)) * v' (.inl 1)) := by
  simp [splitHermitianForm₂, UnitaryLift.EvenFormMatrix, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

section arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def vectorAtComplexPlace {ι : Type} (w : AutomorphicRepresentationsGL.CP E) (v : ι → E) : ι → ℂ := fun i => AutomorphicRepresentationsGL.coE w (v i)

theorem coE_star (w : AutomorphicRepresentationsGL.CP E) (x : E) : AutomorphicRepresentationsGL.coE w (star x) = star (AutomorphicRepresentationsGL.coE w x) :=
  IsCMField.complexEmbedding_complexConj E _ x

theorem coE_splitHermitianForm (w : AutomorphicRepresentationsGL.CP E) (v v' : UnitaryLift.EvenUnitaryIndex 2 → E) : AutomorphicRepresentationsGL.coE w (splitHermitianForm₂ v v') = splitHermitianForm₂ (vectorAtComplexPlace w v) (vectorAtComplexPlace w v') := by
  rw [splitHermitianForm_eq, splitHermitianForm_eq]; simp only [map_add, map_mul, coE_star, vectorAtComplexPlace]

theorem vectorAtComplexPlace_ne_zero (w : AutomorphicRepresentationsGL.CP E) {ι : Type} {v : ι → E} (hv : v ≠ 0) : vectorAtComplexPlace w v ≠ 0 := by
  intro h; apply hv; funext i
  have := congrFun h i
  simpa [vectorAtComplexPlace] using this

theorem vectorAtComplexPlace_smul (w : AutomorphicRepresentationsGL.CP E) {ι : Type} (c : E) (v : ι → E) : vectorAtComplexPlace w (c • v) = AutomorphicRepresentationsGL.coE w c • vectorAtComplexPlace w v := by
  funext i; simp [vectorAtComplexPlace]

theorem archHeightUnitary_eq (Q : MajorantSpace E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) : archHeightUnitary Q v = ∏ w, matrixQuadraticForm (Q.1 w) (vectorAtComplexPlace w v) := rfl
theorem archHeightPGL_eq (Q : HyperbolicThreeSpaces E) (v : Fin 2 → E) : archHeightPGL Q v = ∏ w, matrixQuadraticForm (Q.1 w) (vectorAtComplexPlace w v) := rfl

theorem archHeightUnitary_pos (Q : MajorantSpace E) {v : UnitaryLift.EvenUnitaryIndex 2 → E} (hv : v ≠ 0) : 0 < archHeightUnitary Q v :=
  Finset.prod_pos fun w _ => matrixQuadraticForm_pos (Q.2 w).1 (vectorAtComplexPlace_ne_zero w hv)
theorem archHeightPGL_pos (Q : HyperbolicThreeSpaces E) {v : Fin 2 → E} (hv : v ≠ 0) : 0 < archHeightPGL Q v :=
  Finset.prod_pos fun w _ => matrixQuadraticForm_pos (Q.2 w).1 (vectorAtComplexPlace_ne_zero w hv)

theorem archHeightUnitary_smul (Q : MajorantSpace E) (v : UnitaryLift.EvenUnitaryIndex 2 → E) (c : E) :
    archHeightUnitary Q (c • v) = (∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * archHeightUnitary Q v := by
  rw [archHeightUnitary_eq, archHeightUnitary_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [vectorAtComplexPlace_smul, matrixQuadraticForm_smul]
theorem archHeightPGL_smul (Q : HyperbolicThreeSpaces E) (v : Fin 2 → E) (c : E) :
    archHeightPGL Q (c • v) = (∏ w, ‖AutomorphicRepresentationsGL.coE w c‖ ^ 2) * archHeightPGL Q v := by
  rw [archHeightPGL_eq, archHeightPGL_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [vectorAtComplexPlace_smul, matrixQuadraticForm_smul]

theorem continuous_matrixQuadraticForm {X : Type} [TopologicalSpace X] {n : Type} [Fintype n] {M : X → Matrix n n ℂ} (hM : Continuous M)
    (x : n → ℂ) : Continuous fun t => matrixQuadraticForm (M t) x :=
  Complex.continuous_re.comp (continuous_const.dotProduct (hM.matrix_mulVec continuous_const))

theorem archHeightUnitary_cont (v : UnitaryLift.EvenUnitaryIndex 2 → E) : Continuous fun Q : MajorantSpace E => archHeightUnitary Q v :=
  continuous_finsetProd _ fun w _ => continuous_matrixQuadraticForm ((continuous_apply w).comp continuous_subtype_val) _
theorem archHeightPGL_cont (v : Fin 2 → E) : Continuous fun Q : HyperbolicThreeSpaces E => archHeightPGL Q v :=
  continuous_finsetProd _ fun w _ => continuous_matrixQuadraticForm ((continuous_apply w).comp continuous_subtype_val) _

theorem arch_U (Q : MajorantSpace E) (v v' : UnitaryLift.EvenUnitaryIndex 2 → E) :
    ∏ w, ‖AutomorphicRepresentationsGL.coE w (splitHermitianForm₂ v v')‖ ^ 2 ≤ archHeightUnitary Q v * archHeightUnitary Q v' := by
  rw [archHeightUnitary_eq, archHeightUnitary_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
  rw [coE_splitHermitianForm]; exact bound_U _ (Q.2 w).1 (Q.2 w).2 _ _

theorem arch_P (Q : HyperbolicThreeSpaces E) (v v' : Fin 2 → E) :
    ∏ w, ‖AutomorphicRepresentationsGL.coE w (v 0 * v' 1 - v 1 * v' 0)‖ ^ 2 ≤ archHeightPGL Q v * archHeightPGL Q v' := by
  rw [archHeightPGL_eq, archHeightPGL_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
  have := bound_P _ (Q.2 w).1 (Q.2 w).2 (vectorAtComplexPlace w v) (vectorAtComplexPlace w v')
  simpa [vectorAtComplexPlace] using this
end arch
end ArithmeticGroupCohomology.LatticeHeightProductFormula
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeHeightProductFormula

theorem finprod_le_finprod_mul_finprod_mul_finprod {α : Type} (f a b c : α → ℝ) (h0 : ∀ u, 0 ≤ f u) (hle : ∀ u, f u ≤ a u * b u * c u)
    (hf : (Function.mulSupport f).Finite) (ha : (Function.mulSupport a).Finite)
    (hb : (Function.mulSupport b).Finite) (hc : (Function.mulSupport c).Finite) :
    ∏ᶠ u, f u ≤ (∏ᶠ u, a u) * (∏ᶠ u, b u) * ∏ᶠ u, c u := by
  classical
  set s := (hf.union (ha.union (hb.union hc))).toFinset
  rw [finprod_eq_prod_of_mulSupport_subset f (s := s) (by intro u hu; simp [s, hu]),
    finprod_eq_prod_of_mulSupport_subset a (s := s) (by intro u hu; simp [s, hu]),
    finprod_eq_prod_of_mulSupport_subset b (s := s) (by intro u hu; simp [s, hu]),
    finprod_eq_prod_of_mulSupport_subset c (s := s) (by intro u hu; simp [s, hu]),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun u _ => h0 u) fun u _ => hle u

theorem fin_le2 {α : Type} (f a b : α → ℝ) (h0 : ∀ u, 0 ≤ f u) (hle : ∀ u, f u ≤ a u * b u)
    (hf : (Function.mulSupport f).Finite) (ha : (Function.mulSupport a).Finite)
    (hb : (Function.mulSupport b).Finite) : ∏ᶠ u, f u ≤ (∏ᶠ u, a u) * ∏ᶠ u, b u := by
  have := finprod_le_finprod_mul_finprod_mul_finprod f a b (fun _ => 1) h0 (fun u => by simpa using hle u) hf ha hb (by simp)
  simpa using this

theorem herm_inv {A : Type} [CommRing A] [StarRing A] (g : UnitaryLift.EvenUnitaryGroup 2 A) (x y : UnitaryLift.EvenUnitaryIndex 2 → A) :
    splitHermitianForm₂ (UnitaryLift.mat g *ᵥ x) (UnitaryLift.mat g *ᵥ y) = splitHermitianForm₂ x y := by
  set M := UnitaryLift.mat g
  have hg : M * UnitaryLift.EvenFormMatrix 2 A * Mᴴ = UnitaryLift.EvenFormMatrix 2 A := g.2
  have h1 : M * (UnitaryLift.EvenFormMatrix 2 A * Mᴴ * UnitaryLift.EvenFormMatrix 2 A) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, UnitaryLift.evenFormMatrix_mul_self]
  have h2 : UnitaryLift.EvenFormMatrix 2 A * Mᴴ * UnitaryLift.EvenFormMatrix 2 A * M = 1 := _root_.mul_eq_one_comm.1 h1
  have h3 : Mᴴ * UnitaryLift.EvenFormMatrix 2 A * M = UnitaryLift.EvenFormMatrix 2 A := by
    calc Mᴴ * UnitaryLift.EvenFormMatrix 2 A * M = (UnitaryLift.EvenFormMatrix 2 A * UnitaryLift.EvenFormMatrix 2 A) * (Mᴴ * UnitaryLift.EvenFormMatrix 2 A * M) := by rw [UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]
      _ = UnitaryLift.EvenFormMatrix 2 A * (UnitaryLift.EvenFormMatrix 2 A * Mᴴ * UnitaryLift.EvenFormMatrix 2 A * M) := by simp only [Matrix.mul_assoc]
      _ = UnitaryLift.EvenFormMatrix 2 A := by rw [h2, Matrix.mul_one]
  unfold splitHermitianForm₂
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h3]

section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem alg_herm (v v' : UnitaryLift.EvenUnitaryIndex 2 → E) : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (splitHermitianForm₂ v v') =
    splitHermitianForm₂ (fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v i)) (fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v' i)) := by
  rw [splitHermitianForm_eq, splitHermitianForm_eq]; simp only [map_add, map_mul, alg_star]

theorem loc_herm (a b : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ E) (u : Pl E) :
    ‖AutomorphicRepresentationsGL.ev u (splitHermitianForm₂ a b)‖ ≤ finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) := by
  have hC : 0 ≤ finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) :=
    mul_nonneg (finitePlaceMaxNorm_nonneg _ _) (finitePlaceMaxNorm_nonneg _ _)
  have t : ∀ i j, ‖AutomorphicRepresentationsGL.ev u (star (a i) * b j)‖ ≤
      finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) := fun i j => by
    rw [map_mul, norm_mul, norm_star]
    exact mul_le_mul (le_finitePlaceMaxNorm _ (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) i) (le_finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) j)
      (norm_nonneg _) (finitePlaceMaxNorm_nonneg _ _)
  have add : ∀ x y : Fv E u, ‖x‖ ≤ _ → ‖y‖ ≤ _ → ‖x + y‖ ≤
      finitePlaceMaxNorm (UnitaryLift.cP u) (fun i => AutomorphicRepresentationsGL.ev (UnitaryLift.cP u) (a i)) * finitePlaceMaxNorm u (fun i => AutomorphicRepresentationsGL.ev u (b i)) := fun x y hx hy =>
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  rw [splitHermitianForm_eq, map_add, map_add, map_add]
  exact add _ _ (add _ _ (t _ _) (t _ _)) (add _ _ (t _ _) (t _ _))

def cPerm : Equiv.Perm (Pl E) := Function.Involutive.toPerm (AutomorphyLiftingStatement.conjPlace E) AutomorphyLiftingStatement.cPl_cPl

theorem fin_of_ne {x : E} (hx : x ≠ 0) : (∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) x‖) * ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ^ 2 = 1 := by
  have := prodF E x hx
  rwa [finprod_congr fun u => absF_eq_norm u _] at this

theorem finprod_norm_splitHermitianForm_le (g : UUa E) {v v' : UnitaryLift.EvenUnitaryIndex 2 → E} (hv : v ≠ 0) (hv' : v' ≠ 0) (h0 : splitHermitianForm₂ v v' ≠ 0) :
    ∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) (splitHermitianForm₂ v v')‖ ≤ finiteLatticeHeight g.1 v * finiteLatticeHeight g.1 v' := by
  have hx : ∀ u, ‖algebraMap E (Fv E u) (splitHermitianForm₂ v v')‖ ≤
      finitePlaceMaxNorm (cPerm u) (localTranslatedVector g.1 v (cPerm u)) * finitePlaceMaxNorm u (localTranslatedVector g.1 v' u) := fun u => by
    have e : algebraMap E (Fv E u) (splitHermitianForm₂ v v') = AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (splitHermitianForm₂ v v')) := rfl
    rw [e, alg_herm, ← herm_inv g⁻¹]
    exact loc_herm _ _ u
  have hA : finiteLatticeHeight g.1 v = ∏ᶠ u, finitePlaceMaxNorm (cPerm u) (localTranslatedVector g.1 v (cPerm u)) := by
    rw [finiteLatticeHeight_eq]; exact (finprod_comp_equiv cPerm (f := fun u => finitePlaceMaxNorm u (localTranslatedVector g.1 v u))).symm
  rw [hA, finiteLatticeHeight_eq]
  refine fin_le2 _ _ _ (fun u => norm_nonneg _) hx ?_ ?_ (fin_supp g.1 hv')
  · exact fin_c h0
  · have := (fin_supp g.1 hv).preimage (f := cPerm) cPerm.injective.injOn
    exact this

theorem splitHermitianForm_eq_zero_of_height_lt_one (Q : MajorantSpace E) (g : UUa E) (v v' : UnitaryLift.EvenUnitaryIndex 2 → E) (h1 : archHeightUnitary Q v * finiteLatticeHeight g.1 v < 1)
    (h2 : archHeightUnitary Q v' * finiteLatticeHeight g.1 v' < 1) : splitHermitianForm₂ v v' = 0 := by
  by_contra hx
  have hv : v ≠ 0 := by rintro rfl; apply hx; simp [splitHermitianForm₂]
  have hv' : v' ≠ 0 := by rintro rfl; apply hx; simp [splitHermitianForm₂]
  have e := fin_of_ne hx
  have hF := finprod_norm_splitHermitianForm_le g hv hv' hx
  have hR := arch_U Q v v'
  have hF0 : 0 ≤ ∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) (splitHermitianForm₂ v v')‖ := finprod_nonneg fun u => norm_nonneg _
  have hR0 : 0 ≤ ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (splitHermitianForm₂ v v')‖ ^ 2 := by positivity
  have a0 : 0 ≤ archHeightUnitary Q v * finiteLatticeHeight g.1 v :=
    mul_nonneg (archHeightUnitary_pos Q hv).le (finiteLatticeHeight_nonneg _ _)
  have b0 : 0 ≤ archHeightUnitary Q v' := (archHeightUnitary_pos Q hv').le
  have key : 1 ≤ (archHeightUnitary Q v * finiteLatticeHeight g.1 v) * (archHeightUnitary Q v' * finiteLatticeHeight g.1 v') := by
    rw [← e]
    calc _ ≤ (finiteLatticeHeight g.1 v * finiteLatticeHeight g.1 v') * (archHeightUnitary Q v * archHeightUnitary Q v') :=
          mul_le_mul hF hR hR0 (mul_nonneg (finiteLatticeHeight_nonneg _ _) (finiteLatticeHeight_nonneg _ _))
      _ = _ := by ring
  have := mul_lt_one_of_nonneg_of_lt_one_left a0 h1 h2.le
  linarith
end cm
end ArithmeticGroupCohomology.LatticeHeightProductFormula
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.LatticeHeightProductFormula
variable {E : Type} [Field E] [NumberField E]

theorem eventually_cofinite_norm_ev_unit_eq_one (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : ∀ᶠ u in Filter.cofinite, ‖AutomorphicRepresentationsGL.ev u z.1‖ = 1 := by
  filter_upwards [int_ae z.1, int_ae (z⁻¹).1] with u h1 h2
  have e : ‖AutomorphicRepresentationsGL.ev u z.1‖ * ‖AutomorphicRepresentationsGL.ev u (z⁻¹).1‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev u z.1), norm_nonneg (AutomorphicRepresentationsGL.ev u (z⁻¹).1)]

theorem finite_mulSupport_norm_ev_unit (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) : (Function.mulSupport fun u : Pl E => ‖AutomorphicRepresentationsGL.ev u z.1‖).Finite :=
  Filter.eventually_cofinite.1 (eventually_cofinite_norm_ev_unit_eq_one z)

theorem mulVec_wedge_eq_det_mul {A : Type} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A) (x y : Fin 2 → A) :
    (M *ᵥ x) 0 * (M *ᵥ y) 1 - (M *ᵥ x) 1 * (M *ᵥ y) 0 = M.det * (x 0 * y 1 - x 1 * y 0) := by
  simp [mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]; ring

theorem finprod_norm_wedge_le (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) {v v' : Fin 2 → E} (hv : v ≠ 0) (hv' : v' ≠ 0)
    (h0 : v 0 * v' 1 - v 1 * v' 0 ≠ 0) :
    ∏ᶠ u : Pl E, ‖algebraMap E (Fv E u) (v 0 * v' 1 - v 1 * v' 0)‖ ≤
      (∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u g.val.det‖) * finiteLatticeHeight g v * finiteLatticeHeight g v' := by
  set za : Fin 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v i)
  set zb : Fin 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun i => algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v' i)
  have hdd : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
  have key : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v 0 * v' 1 - v 1 * v' 0) =
      g.val.det * (((g⁻¹).val *ᵥ za) 0 * ((g⁻¹).val *ᵥ zb) 1 - ((g⁻¹).val *ᵥ za) 1 * ((g⁻¹).val *ᵥ zb) 0) := by
    rw [mulVec_wedge_eq_det_mul, ← mul_assoc, hdd, one_mul]; simp [za, zb]
  have hx : ∀ u, ‖algebraMap E (Fv E u) (v 0 * v' 1 - v 1 * v' 0)‖ ≤
      ‖AutomorphicRepresentationsGL.ev u g.val.det‖ * finitePlaceMaxNorm u (localTranslatedVector g v u) * finitePlaceMaxNorm u (localTranslatedVector g v' u) := fun u => by
    have e : algebraMap E (Fv E u) (v 0 * v' 1 - v 1 * v' 0) =
        AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (v 0 * v' 1 - v 1 * v' 0)) := rfl
    rw [e, key, map_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [map_sub, map_mul, map_mul]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [← norm_neg] at * <;>
      simp only [neg_neg, norm_neg, norm_mul] <;>
      exact mul_le_mul (le_finitePlaceMaxNorm u (localTranslatedVector g v u) _) (le_finitePlaceMaxNorm u (localTranslatedVector g v' u) _) (norm_nonneg _) (finitePlaceMaxNorm_nonneg _ _)
  rw [finiteLatticeHeight_eq, finiteLatticeHeight_eq]
  refine finprod_le_finprod_mul_finprod_mul_finprod _ _ _ _ (fun u => norm_nonneg _) hx ?_ (finite_mulSupport_norm_ev_unit (Matrix.GeneralLinearGroup.det g))
    (fin_supp g hv) (fin_supp g hv')
  exact fin_c h0

section cm
variable [IsCMField E]

theorem orthP (Q : HyperbolicThreeSpaces E) (g : GLa E 2) (v v' : Fin 2 → E)
    (h1 : archHeightPGL Q v * finiteLatticeHeight g v * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)) < 1)
    (h2 : archHeightPGL Q v' * finiteLatticeHeight g v' * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)) < 1) :
    v 0 * v' 1 - v 1 * v' 0 = 0 := by
  by_contra hx
  have hv : v ≠ 0 := by rintro rfl; apply hx; simp
  have hv' : v' ≠ 0 := by rintro rfl; apply hx; simp
  rw [finprod_congr fun u => absF_eq_norm u _] at h1 h2
  set D := ∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u g.val.det‖
  have hD : 0 ≤ D := finprod_nonneg fun u => norm_nonneg _
  have e := fin_of_ne hx
  have hF := finprod_norm_wedge_le g hv hv' hx
  have hR := arch_P Q v v'
  have hR0 : 0 ≤ ∏ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w (v 0 * v' 1 - v 1 * v' 0)‖ ^ 2 := by positivity
  have a0 : 0 ≤ archHeightPGL Q v * finiteLatticeHeight g v * Real.sqrt D :=
    mul_nonneg (mul_nonneg (archHeightPGL_pos Q hv).le (finiteLatticeHeight_nonneg _ _)) (Real.sqrt_nonneg _)
  have hs : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD
  have key : 1 ≤ (archHeightPGL Q v * finiteLatticeHeight g v * Real.sqrt D) * (archHeightPGL Q v' * finiteLatticeHeight g v' * Real.sqrt D) := by
    rw [← e]
    calc _ ≤ (D * finiteLatticeHeight g v * finiteLatticeHeight g v') * (archHeightPGL Q v * archHeightPGL Q v') :=
          mul_le_mul hF hR hR0 (mul_nonneg (mul_nonneg hD (finiteLatticeHeight_nonneg _ _)) (finiteLatticeHeight_nonneg _ _))
      _ = _ := by linear_combination (-(finiteLatticeHeight g v * finiteLatticeHeight g v' * archHeightPGL Q v * archHeightPGL Q v')) * hs
  have := mul_lt_one_of_nonneg_of_lt_one_left a0 h1 h2.le
  linarith
end cm

theorem localTranslatedVector_scalar_mul (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : Fin 2 → E) (u : Pl E) :
    localTranslatedVector (GeneralLinearGroup.scalar (Fin 2) z * g) v u = AutomorphicRepresentationsGL.ev u (z⁻¹).1 • localTranslatedVector g v u := by
  rw [GeneralLinearGroup.scalar_commute, localTranslatedVector_eq, localTranslatedVector_eq, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul,
    ← mulVec_mulVec, ← map_inv, GeneralLinearGroup.coe_scalar]
  funext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem scaleP (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) {v : Fin 2 → E} (hv : v ≠ 0) :
    finiteLatticeHeight (GeneralLinearGroup.scalar (Fin 2) z * g) v *
      Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u (GeneralLinearGroup.scalar (Fin 2) z * g).val.det) : ℝ)) =
    finiteLatticeHeight g v * Real.sqrt (∏ᶠ u : Pl E, (absF u (AutomorphicRepresentationsGL.ev u g.val.det) : ℝ)) := by
  rw [finprod_congr fun u => absF_eq_norm u _, finprod_congr fun u => absF_eq_norm u _]
  set P := ∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u z.1‖
  set D := ∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u g.val.det‖
  have hP : (∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u (z⁻¹).1‖) * P = 1 := by
    rw [← finprod_mul_distrib (finite_mulSupport_norm_ev_unit z⁻¹) (finite_mulSupport_norm_ev_unit z)]
    refine finprod_eq_one_of_forall_eq_one fun u => ?_
    rw [← norm_mul, ← map_mul, Units.inv_mul, map_one, norm_one]
  have hP0 : 0 ≤ P := finprod_nonneg fun u => norm_nonneg _
  have h1 : finiteLatticeHeight (GeneralLinearGroup.scalar (Fin 2) z * g) v = (∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u (z⁻¹).1‖) * finiteLatticeHeight g v := by
    rw [finiteLatticeHeight_eq, finiteLatticeHeight_eq, ← finprod_mul_distrib (finite_mulSupport_norm_ev_unit z⁻¹) (fin_supp g hv)]
    exact finprod_congr fun u => by rw [localTranslatedVector_scalar_mul, finitePlaceMaxNorm_smul]
  have h2 : ∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u (GeneralLinearGroup.scalar (Fin 2) z * g).val.det‖ = P ^ 2 * D := by
    have e : ∀ u : Pl E, ‖AutomorphicRepresentationsGL.ev u (GeneralLinearGroup.scalar (Fin 2) z * g).val.det‖ =
        ‖AutomorphicRepresentationsGL.ev u z.1‖ ^ 2 * ‖AutomorphicRepresentationsGL.ev u g.val.det‖ := fun u => by
      rw [Units.val_mul, det_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, det_diagonal, Fin.prod_const,
        map_mul, map_pow, norm_mul, norm_pow]
    have f1 : (Function.mulSupport fun u : Pl E => ‖AutomorphicRepresentationsGL.ev u z.1‖ ^ 2).Finite :=
      (finite_mulSupport_norm_ev_unit z).subset fun u hu => by
        simp only [Function.mem_mulSupport] at hu ⊢; intro h; apply hu; rw [h, one_pow]
    have f2 : (Function.mulSupport fun u : Pl E => ‖AutomorphicRepresentationsGL.ev u g.val.det‖).Finite :=
      finite_mulSupport_norm_ev_unit (Matrix.GeneralLinearGroup.det g)
    rw [finprod_congr e, finprod_mul_distrib f1 f2, finprod_pow (finite_mulSupport_norm_ev_unit z)]
  rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq hP0]
  calc _ = ((∏ᶠ u : Pl E, ‖AutomorphicRepresentationsGL.ev u (z⁻¹).1‖) * P) * finiteLatticeHeight g v * Real.sqrt D := by ring
    _ = _ := by rw [hP, one_mul]

theorem finiteHeight_mul_compact_gl (g k : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (hk : k ∈ prodGL (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2))) (v : Fin 2 → E) :
    finiteLatticeHeight (g * k) v = finiteLatticeHeight g v := by
  refine finiteLatticeHeight_mul_inv g k (fun u y => ?_) v
  have h := (Subgroup.mem_iInf.1 hk u)
  rw [Subgroup.mem_comap] at h
  have h' := (SymplecticTransfer.IntegralGLSubgroup u (Fin 2)).inv_mem h
  rw [← map_inv] at h'
  exact finitePlaceMaxNorm_mulVec_of_integral h' y

section cm2
variable [IsCMField E]

theorem finiteHeight_mul_compact_unitary (g k : UUa E) (hk : k ∈ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4))) (v : UnitaryLift.EvenUnitaryIndex 2 → E) :
    finiteLatticeHeight (g * k).1 v = finiteLatticeHeight g.1 v := by
  refine finiteLatticeHeight_mul_inv g.1 k.1 (fun u y => ?_) v
  have h := (Subgroup.mem_iInf.1 hk u)
  rw [Subgroup.mem_comap] at h
  have h' := (SymplecticTransfer.IntegralGLSubgroup u (Fin 4)).inv_mem h
  rw [← map_inv] at h'
  have e := finitePlaceMaxNorm_mulVec_of_integral h' (y ∘ ix4.symm)
  have hv : (unitaryComponent u k⁻¹).val = ((k.1⁻¹).val.map (AutomorphicRepresentationsGL.ev u)).submatrix ix4.symm ix4.symm := rfl
  rw [hv, submatrix_mulVec_equiv, finitePlaceMaxNorm_comp_equiv, finitePlaceMaxNorm_comp_equiv, Function.comp_assoc, Equiv.symm_symm, Equiv.symm_comp_self,
    Function.comp_id] at e
  exact e
end cm2
end ArithmeticGroupCohomology.LatticeHeightProductFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HermitianWittTheorem
variable {K : Type} [Field K] [StarRing K]

theorem herm_add_right (v w w' : UnitaryLift.EvenUnitaryIndex 2 → K) : splitHermitianForm₂ v (w + w') = splitHermitianForm₂ v w + splitHermitianForm₂ v w' := by
  simp [splitHermitianForm₂, mulVec_add, dotProduct_add]

theorem herm_add_left (v v' w : UnitaryLift.EvenUnitaryIndex 2 → K) : splitHermitianForm₂ (v + v') w = splitHermitianForm₂ v w + splitHermitianForm₂ v' w := by
  simp [splitHermitianForm₂, star_add, add_dotProduct]

theorem herm_symm (v w : UnitaryLift.EvenUnitaryIndex 2 → K) : splitHermitianForm₂ w v = star (splitHermitianForm₂ v w) := by
  unfold splitHermitianForm₂
  rw [star_dotProduct, star_mulVec, UnitaryLift.evenFormMatrix_conjTranspose, ← dotProduct_mulVec]

theorem herm_eq_vecMul (v w : UnitaryLift.EvenUnitaryIndex 2 → K) : splitHermitianForm₂ v w = (star v ᵥ* UnitaryLift.EvenFormMatrix 2 K) ⬝ᵥ w := by
  rw [splitHermitianForm₂, dotProduct_mulVec]

def hermitianRowMatrix (v v' : UnitaryLift.EvenUnitaryIndex 2 → K) : Matrix (Fin 2) (UnitaryLift.EvenUnitaryIndex 2) K := Matrix.of ![star v ᵥ* UnitaryLift.EvenFormMatrix 2 K, star v' ᵥ* UnitaryLift.EvenFormMatrix 2 K]

theorem linearIndependent_hermitianRowMatrix {v v' : UnitaryLift.EvenUnitaryIndex 2 → K} (h : LinearIndependent K ![v, v']) :
    LinearIndependent K (fun i => hermitianRowMatrix v v' i) := by
  have e : (fun i => hermitianRowMatrix v v' i) = ![star v ᵥ* UnitaryLift.EvenFormMatrix 2 K, star v' ᵥ* UnitaryLift.EvenFormMatrix 2 K] := by
    funext i; fin_cases i <;> rfl
  rw [e, LinearIndependent.pair_iff]
  intro s t hst
  have h1 : (s • star v + t • star v') ᵥ* UnitaryLift.EvenFormMatrix 2 K = 0 := by
    rw [add_vecMul, smul_vecMul, smul_vecMul]; exact hst
  have h2 : s • star v + t • star v' = 0 := by
    have := congrArg (· ᵥ* UnitaryLift.EvenFormMatrix 2 K) h1
    simpa [vecMul_vecMul, UnitaryLift.evenFormMatrix_mul_self] using this
  have h3 : star s • v + star t • v' = 0 := by
    have := congrArg star h2
    simpa [star_add, star_smul] using this
  obtain ⟨a, b⟩ := (LinearIndependent.pair_iff.1 h) _ _ h3
  exact ⟨star_eq_zero.1 a, star_eq_zero.1 b⟩

theorem herm_onto {v v' : UnitaryLift.EvenUnitaryIndex 2 → K} (h : LinearIndependent K ![v, v']) (a b : K) :
    ∃ y, splitHermitianForm₂ v y = a ∧ splitHermitianForm₂ v' y = b := by
  have hr : (hermitianRowMatrix v v').rank = 2 := by
    rw [rank_eq_finrank_span_row]; exact (finrank_span_eq_card (linearIndependent_hermitianRowMatrix h)).trans (by simp)
  have htop : LinearMap.range (hermitianRowMatrix v v').mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; exact hr
  obtain ⟨y, hy⟩ : ∃ y, (hermitianRowMatrix v v').mulVecLin y = ![a, b] := by
    have : ![a, b] ∈ LinearMap.range (hermitianRowMatrix v v').mulVecLin := by rw [htop]; trivial
    exact this
  refine ⟨y, ?_, ?_⟩
  · have := congrFun hy 0
    simpa [hermitianRowMatrix, mulVec, herm_eq_vecMul] using this
  · have := congrFun hy 1
    simpa [hermitianRowMatrix, mulVec, herm_eq_vecMul] using this

end ArithmeticGroupCohomology.HermitianWittTheorem
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HermitianWittTheorem
variable {K : Type} [Field K] [StarRing K]

def columnsMatrixOfVectors (v v' y0 y1 : UnitaryLift.EvenUnitaryIndex 2 → K) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) K :=
  Matrix.of fun i b => Sum.elim (fun j => ![v, v + v'] j i) (fun j => ![y0, y1] j i) b

def hermitianGramMatrix (y0 y1 : UnitaryLift.EvenUnitaryIndex 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => splitHermitianForm₂ (![y0, y1] i) (![y0, y1] j)

theorem gram_apply (Y : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) K) (a b : UnitaryLift.EvenUnitaryIndex 2) :
    (Yᴴ * UnitaryLift.EvenFormMatrix 2 K * Y) a b = splitHermitianForm₂ (fun i => Y i a) (fun i => Y i b) := by
  rw [Matrix.mul_assoc, mul_apply, splitHermitianForm₂]
  simp only [dotProduct, mulVec, mul_apply, conjTranspose_apply, Pi.star_apply]

theorem hermitianGramMatrix_conjTranspose (y0 y1 : UnitaryLift.EvenUnitaryIndex 2 → K) : (hermitianGramMatrix y0 y1)ᴴ = hermitianGramMatrix y0 y1 := by
  ext i j
  simp only [conjTranspose_apply, hermitianGramMatrix, of_apply]
  rw [← herm_symm]

end ArithmeticGroupCohomology.HermitianWittTheorem
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.HermitianWittTheorem
variable {K : Type} [Field K] [StarRing K]

theorem gram_blocks {v v' y0 y1 : UnitaryLift.EvenUnitaryIndex 2 → K} (h1 : splitHermitianForm₂ v v = 0) (h2 : splitHermitianForm₂ v' v' = 0)
    (h3 : splitHermitianForm₂ v v' = 0) (a0 : splitHermitianForm₂ v y0 = 1) (a1 : splitHermitianForm₂ v' y0 = -1) (b0 : splitHermitianForm₂ v y1 = 0)
    (b1 : splitHermitianForm₂ v' y1 = 1) :
    (columnsMatrixOfVectors v v' y0 y1)ᴴ * UnitaryLift.EvenFormMatrix 2 K * columnsMatrixOfVectors v v' y0 y1 = fromBlocks 0 1 1 (hermitianGramMatrix y0 y1) := by
  have h4 : splitHermitianForm₂ v' v = 0 := by rw [herm_symm, h3, star_zero]
  have c0 : splitHermitianForm₂ y0 v = 1 := by rw [herm_symm, a0, star_one]
  have c1 : splitHermitianForm₂ y0 v' = -1 := by rw [herm_symm, a1, star_neg, star_one]
  have d0 : splitHermitianForm₂ y1 v = 0 := by rw [herm_symm, b0, star_zero]
  have d1 : splitHermitianForm₂ y1 v' = 1 := by rw [herm_symm, b1, star_one]
  have hv : (fun i => v i + v' i) = v + v' := rfl
  ext a b
  rw [gram_apply]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [columnsMatrixOfVectors, hermitianGramMatrix, hv, herm_add_left, herm_add_right, h1, h2, h3, h4, a0, a1, b0, b1, c0, c1, d0, d1]

end ArithmeticGroupCohomology.HermitianWittTheorem
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HermitianWittTheorem
variable {K : Type} [Field K] [StarRing K]

theorem unit_of_col (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) K) (h : gᴴ * UnitaryLift.EvenFormMatrix 2 K * g = UnitaryLift.EvenFormMatrix 2 K) :
    g * UnitaryLift.EvenFormMatrix 2 K * gᴴ = UnitaryLift.EvenFormMatrix 2 K := by
  have e : (gᴴ * UnitaryLift.EvenFormMatrix 2 K) * (g * UnitaryLift.EvenFormMatrix 2 K) = 1 := by
    rw [← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  have e' : (g * UnitaryLift.EvenFormMatrix 2 K) * (gᴴ * UnitaryLift.EvenFormMatrix 2 K) = 1 := mul_eq_one_comm.1 e
  calc g * UnitaryLift.EvenFormMatrix 2 K * gᴴ = (g * UnitaryLift.EvenFormMatrix 2 K * (gᴴ * UnitaryLift.EvenFormMatrix 2 K)) * UnitaryLift.EvenFormMatrix 2 K := by
        simp only [Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one]
    _ = UnitaryLift.EvenFormMatrix 2 K := by rw [e', Matrix.one_mul]

def corr (B : Matrix (Fin 2) (Fin 2) K) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) K :=
  fromBlocks 1 (-((2 : K)⁻¹ • B)) 0 1

theorem conjTranspose_mul_corr_preserves_form [CharZero K] (Y : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) K) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : Bᴴ = B) (hY : Yᴴ * UnitaryLift.EvenFormMatrix 2 K * Y = fromBlocks 0 1 1 B) :
    (Y * corr B)ᴴ * UnitaryLift.EvenFormMatrix 2 K * (Y * corr B) = UnitaryLift.EvenFormMatrix 2 K := by
  have e : (Y * corr B)ᴴ * UnitaryLift.EvenFormMatrix 2 K * (Y * corr B) = (corr B)ᴴ * (Yᴴ * UnitaryLift.EvenFormMatrix 2 K * Y) * corr B := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, hY, corr, UnitaryLift.EvenFormMatrix]
  simp only [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg, conjTranspose_smul, hB,
    conjTranspose_one, conjTranspose_zero]
  have s2 : star ((2 : K)⁻¹) = (2 : K)⁻¹ := by rw [star_inv₀, star_ofNat]
  rw [s2]
  have hh : B + (-((2 : K)⁻¹ • B) + -((2 : K)⁻¹ • B)) = 0 := by
    rw [← neg_add, ← add_smul, ← two_mul, mul_inv_cancel₀ (two_ne_zero), one_smul, add_neg_cancel]
  congr 1 <;> try simp
  exact (show -((2 : K)⁻¹ • B) + (-((2 : K)⁻¹ • B) + B) = B + (-((2 : K)⁻¹ • B) + -((2 : K)⁻¹ • B)) by abel).trans hh

theorem mul_corr_apply_inl (Y : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) K) (B : Matrix (Fin 2) (Fin 2) K) (i : UnitaryLift.EvenUnitaryIndex 2) (k : Fin 2) :
    (Y * corr B) i (Sum.inl k) = Y i (Sum.inl k) := by
  simp [corr, mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁, one_apply]

end ArithmeticGroupCohomology.HermitianWittTheorem
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HermitianWittTheorem
variable {K : Type} [Field K] [StarRing K]

theorem witt_gen [CharZero K] {v v' : UnitaryLift.EvenUnitaryIndex 2 → K} (hli : LinearIndependent K ![v, v'])
    (h1 : splitHermitianForm₂ v v = 0) (h2 : splitHermitianForm₂ v' v' = 0) (h3 : splitHermitianForm₂ v v' = 0) :
    ∃ γ : UnitaryLift.EvenUnitaryGroup 2 K, (fun i => UnitaryLift.mat γ i (Sum.inl 0)) = v ∧
      (fun i => UnitaryLift.mat γ i (Sum.inl 1)) = v + v' := by
  obtain ⟨y0, a0, a1⟩ := herm_onto hli 1 (-1)
  obtain ⟨y1, b0, b1⟩ := herm_onto hli 0 1
  have hu := conjTranspose_mul_corr_preserves_form (columnsMatrixOfVectors v v' y0 y1) (hermitianGramMatrix y0 y1) (hermitianGramMatrix_conjTranspose y0 y1)
    (gram_blocks h1 h2 h3 a0 a1 b0 b1)
  refine ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (columnsMatrixOfVectors v v' y0 y1 * corr (hermitianGramMatrix y0 y1)) (unit_of_col _ hu), ?_, ?_⟩
  · funext i
    show (columnsMatrixOfVectors v v' y0 y1 * corr (hermitianGramMatrix y0 y1)) i (Sum.inl 0) = v i
    rw [mul_corr_apply_inl]; rfl
  · funext i
    show (columnsMatrixOfVectors v v' y0 y1 * corr (hermitianGramMatrix y0 y1)) i (Sum.inl 1) = (v + v') i
    rw [mul_corr_apply_inl]; rfl

end ArithmeticGroupCohomology.HermitianWittTheorem

namespace ArithmeticGroupCohomology

theorem wittIsotropicPairUnitary₂ : WittIsotropicPairUnitary := by
  intro E _ _ _ v v' hli h1 h2 h3
  obtain ⟨γ, e0, e1⟩ := HermitianWittTheorem.witt_gen hli h1 h2 h3
  exact ⟨γ, 1, 1, by rw [e0, one_smul], by rw [e1, e0, one_smul, add_comm], one_ne_zero⟩

end ArithmeticGroupCohomology

end
end
section
open NumberField Matrix IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightQuadraticForm
variable {E : Type} [Field E] [NumberField E]

theorem nrm_gt (u : Pl E) : (1 : NNReal) < (Ideal.absNorm u.asIdeal : NNReal) := by
  have h0 : Ideal.absNorm u.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 u.ne_bot
  have h1 : Ideal.absNorm u.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact u.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm u.asIdeal by omega)

theorem absF_le_one_iff (u : Pl E) (y : Fv E u) : absF u y ≤ 1 ↔ Valued.v y ≤ 1 :=
  WithZeroMulInt.toNNReal_le_one_iff (nrm_gt u)

theorem absF_lt_one_iff (u : Pl E) (y : Fv E u) : absF u y < 1 ↔ Valued.v y < 1 :=
  WithZeroMulInt.toNNReal_lt_one_iff (nrm_gt u)

theorem absF_mul (u : Pl E) (x y : Fv E u) : absF u (x * y) = absF u x * absF u y := by
  simp [absF, map_mul]

theorem absF_pow (u : Pl E) (x : Fv E u) (n : ℕ) : absF u (x ^ n) = absF u x ^ n := by
  simp [absF, map_pow]

theorem exists_absF_eq_absNorm_zpow (u : Pl E) (y : Fv E u) (hy : y ≠ 0) :
    ∃ k : ℤ, absF u y = (Ideal.absNorm u.asIdeal : NNReal) ^ k := by
  have hv : Valued.v y ≠ 0 := by simpa using hy
  exact ⟨_, WithZeroMulInt.toNNReal_neg_apply _ hv⟩

theorem v_alg (u : Pl E) (k : E) : Valued.v (algebraMap E (Fv E u) k) = u.valuation E k := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := E) u k

theorem v_nat (u : Pl E) (m : ℕ) : Valued.v (m : Fv E u) = u.valuation E (algebraMap (𝓞 E) E (m : 𝓞 E)) := by
  have h : (m : Fv E u) = algebraMap E (Fv E u) (algebraMap (𝓞 E) E (m : 𝓞 E)) := by simp
  rw [h, v_alg]

theorem absF_natCast_le_one (u : Pl E) (m : ℕ) : absF u (m : Fv E u) ≤ 1 := by
  rw [absF_le_one_iff]
  rw [v_nat]; exact u.valuation_le_one _

theorem absF_absNorm_le_inv (u : Pl E) :
    absF u ((Ideal.absNorm u.asIdeal : ℕ) : Fv E u) ≤ (Ideal.absNorm u.asIdeal : NNReal)⁻¹ := by
  have hlt : absF u ((Ideal.absNorm u.asIdeal : ℕ) : Fv E u) < 1 := by
    rw [absF_lt_one_iff]
    rw [v_nat, u.valuation_lt_one_iff_mem]; exact Ideal.absNorm_mem _
  by_cases h0 : ((Ideal.absNorm u.asIdeal : ℕ) : Fv E u) = 0
  · rw [h0]; simp [absF]
  obtain ⟨k, hk⟩ := exists_absF_eq_absNorm_zpow u _ h0
  rw [hk] at hlt ⊢
  have hk' : k < 0 := by
    by_contra h; push Not at h
    exact absurd hlt (not_lt.2 (one_le_zpow₀ (nrm_gt u).le h))
  rw [← _root_.zpow_neg_one]
  exact zpow_le_zpow_right₀ (nrm_gt u).le (by omega)

theorem absF_factorial_mul_le_one (u : Pl E) (x : E) (B : ℝ) (hB : (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ B) :
    absF u (algebraMap E (Fv E u) ((⌊B⌋₊.factorial : E) * x)) ≤ 1 := by
  rw [map_mul, map_natCast, absF_mul]
  set y := algebraMap E (Fv E u) x
  by_cases h1 : absF u y ≤ 1
  · simpa using mul_le_mul' (absF_natCast_le_one u _) h1
  have hy : y ≠ 0 := by rintro h; rw [h] at h1; simp [absF] at h1
  obtain ⟨k, hk⟩ := exists_absF_eq_absNorm_zpow u y hy
  set N := Ideal.absNorm u.asIdeal
  have hN : (1 : NNReal) < N := nrm_gt u
  have hk0 : 0 ≤ k := by
    by_contra h; push Not at h
    exact h1 (hk ▸ zpow_le_one_of_nonpos₀ hN.le h.le)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  rw [zpow_natCast] at hk
  have hle : N ^ n ≤ ⌊B⌋₊ := by
    apply Nat.le_floor
    have : ((N : NNReal) : ℝ) ^ n ≤ B := by rw [hk] at hB; exact_mod_cast hB
    exact_mod_cast this
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (pow_pos (by exact_mod_cast (zero_lt_one.trans hN)) n) hle
  rw [hq, Nat.cast_mul, Nat.cast_pow, absF_mul, absF_pow, hk]
  calc absF u (N : Fv E u) ^ n * absF u (q : Fv E u) * (N : NNReal) ^ n
      ≤ ((N : NNReal)⁻¹) ^ n * 1 * (N : NNReal) ^ n := by
        gcongr
        · exact absF_absNorm_le_inv u
        · exact absF_natCast_le_one u q
    _ = 1 := by rw [mul_one, ← mul_pow, inv_mul_cancel₀ (zero_lt_one.trans hN).ne', one_pow]

variable [IsCMField E]

theorem finite_setOf_bounded_at_all_places (B : ℝ) :
    {x : E | (∀ u : Pl E, (absF u (algebraMap E (Fv E u) x) : ℝ) ≤ B) ∧ ∀ w : AutomorphicRepresentationsGL.CP E, ‖AutomorphicRepresentationsGL.coE w x‖ ≤ B}.Finite := by
  set d := ⌊B⌋₊.factorial
  have hd : (d : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  refine ((NumberField.Embeddings.finite_of_norm_le E ℂ (d * B)).image (fun y : E => y / (d : E))).subset ?_
  rintro x ⟨hf, hi⟩
  refine ⟨d * x, ⟨?_, fun φ => ?_⟩, by field_simp⟩
  · obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) (K := E) ((d : E) * x)
      (fun u => by rw [← v_alg, ← absF_le_one_iff]; exact absF_factorial_mul_le_one u x B (hf u))
    rw [← hr]; exact RingOfIntegers.isIntegral_coe r
  · have hw : ‖φ x‖ ≤ B := by
      have := hi ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩
      rwa [AutomorphicRepresentationsGL.coE, InfinitePlace.norm_embedding_eq, InfinitePlace.apply] at this
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)

end ArithmeticGroupCohomology.HeightQuadraticForm
end
end
section
open NumberField Matrix IsDedekindDomain Function
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightQuadraticForm
variable {E : Type} [Field E] [NumberField E]

theorem ev_alg (u : Pl E) (x : E) : AutomorphicRepresentationsGL.ev u (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x) = algebraMap E (Fv E u) x := rfl

theorem fin_gt (x : E) : {u : Pl E | 1 < absF u (algebraMap E (Fv E u) x)}.Finite := by
  have h := (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x).2
  refine (Filter.eventually_cofinite.1 h).subset fun u hu => ?_
  intro hm
  have : Valued.v (algebraMap E (Fv E u) x) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hm
  exact (not_le.2 hu) ((absF_le_one_iff u _).2 this)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def localHeightFactor (v : ι → E) (u : Pl E) : NNReal := Finset.univ.sup fun i => absF u (algebraMap E (Fv E u) (v i))

theorem finiteLatticeHeight_one (v : ι → E) : finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v = ∏ᶠ u, (localHeightFactor v u : ℝ) := by
  unfold finiteLatticeHeight
  congr 1; ext u
  simp [finitePlaceMaxNorm, localHeightFactor, ev_alg]

theorem one_le_localHeightFactor (v : ι → E) (i0 : ι) (h0 : v i0 = 1) (u : Pl E) : 1 ≤ localHeightFactor v u := by
  have : absF u (algebraMap E (Fv E u) (v i0)) = 1 := by rw [h0, map_one]; simp [absF]
  exact this ▸ Finset.le_sup (f := fun i => absF u (algebraMap E (Fv E u) (v i))) (Finset.mem_univ i0)

theorem finite_mulSupport_localHeightFactor (v : ι → E) (i0 : ι) (h0 : v i0 = 1) : (mulSupport (localHeightFactor v)).Finite := by
  refine (Set.finite_iUnion fun i => fin_gt (v i)).subset fun u hu => ?_
  have h1 : 1 < localHeightFactor v u := lt_of_le_of_ne (one_le_localHeightFactor v i0 h0 u) (Ne.symm hu)
  obtain ⟨i, -, hi⟩ := (Finset.lt_sup_iff).1 h1
  exact Set.mem_iUnion.2 ⟨i, hi⟩

theorem finiteLatticeHeight_eq (v : ι → E) : finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v = ((∏ᶠ u, localHeightFactor v u : NNReal) : ℝ) := by
  rw [finiteLatticeHeight_one]
  exact (MonoidHom.map_finprod_of_injective NNReal.toRealHom.toMonoidHom NNReal.coe_injective _).symm

theorem absF_le_finiteLatticeHeight (v : ι → E) (i0 : ι) (h0 : v i0 = 1) (j : ι) (u : Pl E) :
    (absF u (algebraMap E (Fv E u) (v j)) : ℝ) ≤ finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v := by
  rw [finiteLatticeHeight_eq]
  have h1 : absF u (algebraMap E (Fv E u) (v j)) ≤ localHeightFactor v u :=
    Finset.le_sup (f := fun i => absF u (algebraMap E (Fv E u) (v i))) (Finset.mem_univ j)
  exact_mod_cast h1.trans (single_le_finprod u (finite_mulSupport_localHeightFactor v i0 h0) (one_le_localHeightFactor v i0 h0))

theorem one_le_finiteLatticeHeight (v : ι → E) (i0 : ι) (h0 : v i0 = 1) : 1 ≤ finiteLatticeHeight (1 : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) v := by
  rw [finiteLatticeHeight_eq]
  exact_mod_cast one_le_finprod' (one_le_localHeightFactor v i0 h0)

end ArithmeticGroupCohomology.HeightQuadraticForm
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.HeightQuadraticForm

theorem col_inv {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (a b : GL ι K) (j : ι) (c : K)
    (h : ∀ k, b.val k j = c * a.val k j) (i : ι) : (a⁻¹ * b).val i j = if i = j then c else 0 := by
  have e := congrFun (congrFun (show (a⁻¹ : GL ι K).val * a.val = 1 by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) i) j
  rw [Units.val_mul, mul_apply]
  simp_rw [h]
  rw [mul_apply] at e
  calc ∑ k, (a⁻¹).val i k * (c * a.val k j) = c * ∑ k, (a⁻¹).val i k * a.val k j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [e, one_apply]; split_ifs <;> simp

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem isotropicLine_eq_of_vector_eq_smul (ℓ ℓ' : IsotropicLine E) (c : E) (hc : c ≠ 0) (h : isotropicLineVector ℓ = c • isotropicLineVector ℓ') : ℓ = ℓ' := by
  set a := Quotient.out ℓ
  set b := Quotient.out ℓ'
  have ha : (a : IsotropicLine E) = ℓ := QuotientGroup.out_eq' ℓ
  have hb : (b : IsotropicLine E) = ℓ' := QuotientGroup.out_eq' ℓ'
  have h1 : ∀ k, a.1.val k (Sum.inl 0) = c * b.1.val k (Sum.inl 0) := fun k => congrFun h k
  have h2 : ∀ k, b.1.val k (Sum.inl 0) = c⁻¹ * a.1.val k (Sum.inl 0) := fun k => by
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [← ha, ← hb, QuotientGroup.eq]
  intro i hi
  constructor
  · show (a.1⁻¹ * b.1).val i (Sum.inl 0) = 0
    rw [col_inv a.1 b.1 _ c⁻¹ h2, if_neg hi]
  · show ((a⁻¹ * b)⁻¹).1.val i (Sum.inl 0) = 0
    rw [_root_.mul_inv_rev, inv_inv]
    show (b.1⁻¹ * a.1).val i (Sum.inl 0) = 0
    rw [col_inv b.1 a.1 _ c h1, if_neg hi]

theorem projectiveLine_eq_of_vector_eq_smul (ℓ ℓ' : ProjectiveLinePGL E) (c : E) (hc : c ≠ 0) (h : projectiveLineVector ℓ = c • projectiveLineVector ℓ') : ℓ = ℓ' := by
  set a := liftToGL (Quotient.out ℓ)
  set b := liftToGL (Quotient.out ℓ')
  have ma : ProjGenLinGroup.mk a = Quotient.out ℓ := Quotient.out_eq _
  have mb : ProjGenLinGroup.mk b = Quotient.out ℓ' := Quotient.out_eq _
  have ha : ((Quotient.out ℓ : PGq E) : ProjectiveLinePGL E) = ℓ := QuotientGroup.out_eq' ℓ
  have hb : ((Quotient.out ℓ' : PGq E) : ProjectiveLinePGL E) = ℓ' := QuotientGroup.out_eq' ℓ'
  have h1 : ∀ k, a.val k 0 = c * b.val k 0 := fun k => congrFun h k
  have h2 : ∀ k, b.val k 0 = c⁻¹ * a.val k 0 := fun k => by
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [← ha, ← hb, QuotientGroup.eq]
  refine ⟨a⁻¹ * b, ⟨?_, ?_⟩, by rw [map_mul, map_inv, ma, mb]⟩
  · rw [col_inv a b _ c⁻¹ h2]; simp
  · rw [_root_.mul_inv_rev, inv_inv, col_inv b a _ c h1]; simp

end ArithmeticGroupCohomology.HeightQuadraticForm
end
end
