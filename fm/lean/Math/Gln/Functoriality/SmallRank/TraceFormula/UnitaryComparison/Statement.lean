import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.KernelTraces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

def IsAlgebraicStarRepresentation {n d : ℕ} (R : GL (Fin n) ℂ →* Mat d ℂ) : Prop :=
  (∃ (N : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ), ∀ g i j,
    R g i j * g.val.det ^ N = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j)) ∧
  ∀ g, R (dgI g) = (R g)ᴴ
def TWt : Prop :=
  (∀ n N : ℕ, ∃ (d : ℕ) (R : GL (Fin n) ℂ →* Mat d ℂ), IsAlgebraicStarRepresentation R ∧ (∀ g, (R g).trace = (1 + g.val).det ^ N) ∧
    ∃ v ≠ 0, ∀ g, R g *ᵥ v = v) ∧
  (∀ (n d : ℕ) (R : GL (Fin n) ℂ →* Mat d ℂ), IsAlgebraicStarRepresentation R → ∃ (r : ℕ) (a : Fin r → Fin n → ℤ) (e : Fin r → ℕ)
    (ξ : ∀ j, GL (Fin n) ℂ →* Mat (e j) ℂ) (p : ∀ j, Matrix (Fin (e j)) (Fin d) ℂ),
    (∀ j, Antitone (a j) ∧ IsHighestWeightRep (a j) (ξ j) ∧ ∀ g, p j * R g = ξ j g * p j) ∧
    ∀ v, (∀ j, p j *ᵥ v = 0) → v = 0) ∧
  ∀ (n d : ℕ) (ξ : GL (Fin n) ℂ →* Mat d ℂ), IsHighestWeightRep 0 ξ → d = 1 ∧ ∀ g, ξ g = 1

def SplitStrongMultiplicityOne : Prop := AutomorphicRepresentationsGL.All → AutomorphicRepresentationsGL.BoundTowardsRamanujanFinitePlaces → ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ), 0 < n →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.IsRegularAlgebraicConjSelfDual → Pi.Unitary ∧ ∀ ρ : AutomorphicRepresentationsGL.Cusp k (Fin n), ρ.Unitary →
    (∀ᶠ w in cofinite, conjPlace k w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.loc w) (Pi.loc w)) → ρ = Pi

section
variable {k : Fld} [NumberField k] [IsCMField k]
  {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B] {n : ℕ}
  {C : AdConj k} {S : Finset (Pl k)} (Z : Setup n B C S) (A : Arch n (E := k) B)
def Full (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) (L : Lev k) (hf : Half k) (w : ℕ → Pl k) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) : Prop :=
  IsAdmissibleHeckeSequence L hf (S := S) w s ∧
  (∀ i (hi : w i ∉ S), (Pi.loc (w i)).Sph ∧ (Pi.loc (conjPlace k (w i))).Sph ∧
    ∀ y, (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n), (Pi.loc (w i)).π u y = y) →
      av (SymplecticTransfer.IntegralGLSubgroup (w i) (Fin n)) (splitPlaceProjection C (Z.F.ψ (w i) hi) (s.g i)) (fun x => (Pi.loc (w i)).π x y) = s.ξ i • y) ∧
  ∀ᶠ u in cofinite, u ∈ hf.W → (∃ i, w i = u) ∧ ∀ g ∈ LocalUnitarySubgroup₂ B C u, ∃ i, w i = u ∧
    ∃ a ∈ Z.F.K, ∃ a' ∈ Z.F.K, g = a * s.g i * a'
variable {l : ℕ} [Fact l.Prime] (c : Coef B n C S l) (ι : Ql l ≃+* ℂ)
def tyS : FiniteAdelicUnitaryGroup₄ B C →* Matrix (∀ u : c.St, Fin (c.dρ u)) (∀ u : c.St, Fin (c.dρ u)) ℂ :=
  piHom fun u : c.St => c.ρC ι u
def wtR {d : ℕ} (R : GL (Fin n) ℂ →* Mat d ℂ) :
    unitary B →* Matrix (A.I → Fin d) (A.I → Fin d) ℂ :=
  piHom (d := fun _ => d) fun i => R.comp ((Units.map (A.ψ i).toMonoidHom).comp Unitary.toUnits)
def Link : Prop := Set.range A.φ = {φ | c.pl (ι.symm.toRingHom.comp φ) ∈ c.Sl}
def MatchesAtSplitPlaces (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (∀ j, Fin (c.d j)) → ℂ)) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)) : Prop :=
  ∀ w ∉ S, conjPlace k w ≠ w → ∀ ψ : Spl B n w, ∃ σ, Comp (c.τ ι) π ψ σ ∧ Pi.IsLoc w σ
def UnitaryDescentAndBaseChange (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
    (n : ℕ) (C : AdConj k) (S : Finset (Pl k)) : Prop := ∀ c : Coef B n C S l,
  SmoothAlgebraicForms (RationalPoints B C) (c.τ ι) ≤ sSup {π | Const (RationalPoints B C) (c.τ ι) π} ∧
  ∀ π, Const (RationalPoints B C) (c.τ ι) π → (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) →
    (∃ Pi, IsCuspidalBaseChange c ι π Pi) ∨ ∃ m n', 1 < m ∧ n = m * n' ∧ ∃ Pi, C3more c ι π m n' Pi
def SeqAt : Prop := Nonempty (Half k) ∧ ∀ Pi L hf, ∃ w s, Full Z Pi L hf w s
def IsoAt : Prop := ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.IsRegularAlgebraicConjSelfDual → ∀ L hf w s, Full Z Pi L hf w s →
  ∀ (d : Dom A) w₀ (hw : w₀ ∉ S), Iso Z L A d w s (Z.F.ψ w₀ hw) (Pi.loc w₀)
def InAt : Prop := c.wt ι = 0 → ∀ π Pi, Const (RationalPoints B C) (c.τ ι) π →
  (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) → MatchesAtSplitPlaces c ι π Pi → ∃ L, IsAdmissibleType Z L (tyS c ι) ∧
    ∀ (d : ℕ) (R : GL (Fin n) ℂ →* Mat d ℂ), (∃ v ≠ 0, ∀ g, R g *ᵥ v = v) → ∀ hf w s, Full Z Pi L hf w s →
      HasForm Z L (wtR A R) (tyS c ι) s
def OutAt : Prop := c.wt ι = 0 → Link A c ι → UnitaryDescentAndBaseChange ι B n C S → ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n),
  Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual → Pi.Wt 0 →
  ∀ (d : ℕ) (R : GL (Fin n) ℂ →* Mat d ℂ), IsAlgebraicStarRepresentation R → ∀ L hf w s, IsAdmissibleType Z L (tyS c ι) → Full Z Pi L hf w s →
  HasForm Z L (wtR A R) (tyS c ι) s →
    ∃ π, Const (RationalPoints B C) (c.τ ι) π ∧ (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) ∧ MatchesAtSplitPlaces c ι π Pi ∧
      ∀ w, conjPlace k w = w → L.M w = 1 → HasNonzeroFixedVector (c.τ ι) π (Z.F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup (FiniteAdelicUnitaryGroup₄ B C))
end

def All' (P : ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k]
    (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
    (C : AdConj k) (S : Finset (Pl k)), Setup n B C S → Coef B n C S l → (Ql l ≃+* ℂ) → Prop) : Prop :=
  ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k]
    (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
    (C : AdConj k) (S : Finset (Pl k)) (Z : Setup n B C S) (c : Coef B n C S l) (ι : Ql l ≃+* ℂ),
    n.Prime → n ≠ 2 → (∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) → P n l k B C S Z c ι
def ArchimedeanDatumExists : Prop := All' fun n _ _ k _ _ B _ _ _ _ _ _ _ _ c ι => ∃ A : Arch n (E := k) B, Link A c ι
def SplitPlaceSequenceHolds : Prop := AutomorphicRepresentationsGL.All → All' fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z _ _ => SeqAt Z
def TIso : Prop := AutomorphicRepresentationsGL.All → AutomorphicRepresentationsGL.BoundTowardsRamanujanFinitePlaces → SplitStrongMultiplicityOne → BadulescuGlobalJacquetLanglands → MoeglinWaldspurgerDiscrete →
  All' fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z _ _ => ∀ A, Soft Z A → IsoAt Z A
def TIn : Prop := AutomorphicRepresentationsGL.All → TWt → All' fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z c ι => ∀ A, Soft Z A → InAt Z A c ι
def TOut : Prop := AutomorphicRepresentationsGL.All → AutomorphicRepresentationsGL.BoundTowardsRamanujanFinitePlaces → SplitStrongMultiplicityOne → TWt →
  All' fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z c ι => ∀ A, Soft Z A → OutAt Z A c ι
def SphericalVectorMultiplicityOne : Prop := AutomorphicRepresentationsGL.All → ∀ (k : Fld) [NumberField k] (n : ℕ) (w : Pl k) (ρ : Rp (AutomorphicComparison.GLv (Fin n) w)),
  ρ.Good → SymplecticTransfer.Admis ρ.π ∧ ∀ y y' : ρ.Y, y ≠ 0 → (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), ρ.π u y = y) →
    (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), ρ.π u y' = y') → ∃ a : ℂ, y' = a • y

def Four : Prop := All' fun n l _ k _ _ B _ _ _ _ _ C _ _ c ι => n < l → HasSplitImaginaryQuadratic k l → c.wt ι = 0 →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual → Pi.Wt (c.wt ι) →
    (∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∃ θ σ σ', c.IsCh ι u w θ ∧ IsJacquetLanglandsTransfer₂ θ σ' ∧ Pi.IsLoc w σ ∧ IsUnramifiedTwist σ σ') →
    ∃ π, Const (RationalPoints B C) (c.τ ι) π ∧ (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) ∧ MatchesAtSplitPlaces c ι π Pi ∧
      ∀ w, conjPlace k w = w → IsUnramifiedOverRat w → (∃ σ, Pi.IsLoc w σ ∧ σ.Sph) → ∃ H, Hyp B n C w H ∧ HasNonzeroFixedVector (c.τ ι) π H
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Gl
section av
variable {G H X Y : Type} [Group G] [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {U : Subgroup G} {g : G}

theorem finite_doubleCoset_of_compact_open [TopologicalSpace G] [IsTopologicalGroup G] (ho : IsOpen (U : Set G))
    (hc : IsCompact (U : Set G)) (g : G) : (dc U g).Finite := by
  have := QuotientGroup.discreteTopology ho
  have h : dc U g = (fun u => ((u * g : G) : G ⧸ U)) '' U := by
    ext c; simp [dc, eq_comm]
  rw [h]
  exact (hc.image (QuotientGroup.continuous_mk.comp (continuous_mul_const g))).finite_of_discrete
theorem exists_out_eq_of_mem_doubleCoset {c} (hc : c ∈ dc U g) : ∃ u ∈ U, ∃ v ∈ U, c.out = u * g * v := by
  obtain ⟨u, hu, rfl⟩ := hc
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul U (u * g)
  exact ⟨u, hu, v, v.2, e⟩
theorem doubleCoset_mul_mul {a b : G} (ha : a ∈ U) (hb : b ∈ U) : dc U (a * g * b) = dc U g := by
  ext c
  refine ⟨fun ⟨u, hu, e⟩ => ⟨u * a, mul_mem hu ha, e.trans ?_⟩,
    fun ⟨u, hu, e⟩ => ⟨u * a⁻¹, mul_mem hu (inv_mem ha), e.trans ?_⟩⟩ <;>
  · rw [QuotientGroup.eq]; simp [mul_assoc, hb]
theorem doubleCosetAverage_mul_mul {a b : G} (ha : a ∈ U) (hb : b ∈ U) (F : G → X) : av U (a * g * b) F = av U g F := by
  rw [av, av, doubleCoset_mul_mul ha hb]
theorem doubleCosetAverage_congr_on {F F' : G → X} (h : ∀ u ∈ U, ∀ v ∈ U, F (u * g * v) = F' (u * g * v)) :
    av U g F = av U g F' := by
  rw [av, av, finsum_mem_congr rfl fun c hc => ?_]
  obtain ⟨u, hu, v, hv, e⟩ := exists_out_eq_of_mem_doubleCoset hc
  rw [e, h u hu v hv]
theorem linearMap_doubleCosetAverage (hf : (dc U g).Finite) (L : X →ₗ[ℂ] Y) (F : G → X) :
    L (av U g F) = av U g fun x => L (F x) := by
  rw [av, av, map_smul, finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
theorem doubleCosetAverage_const_eq (hf : (dc U g).Finite) (x : X) : av U g (fun _ => x) = x := by
  have : (dc U g).ncard ≠ 0 := ((Set.ncard_pos hf).2 ⟨_, 1, one_mem _, rfl⟩).ne'
  rw [av, finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 this), one_smul]
theorem out_inv {F : G → X} (hF : ∀ x, ∀ u ∈ U, F (x * u) = F x) (x : G) : F (x : G ⧸ U).out = F x := by
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul U x
  rw [e, hF _ _ v.2]

theorem average_eq_average_of_transfer (A : Subgroup G) (i : G →* H) (K : Subgroup H) (hg : g ∈ A)
    (h1 : ∀ u ∈ U, ∃ a ∈ A, a ∈ U ∧ ∃ b ∈ U, u * g = a * g * b)
    (h2 : ∀ a ∈ A, a ∈ U ↔ i a ∈ K) (h3 : ∀ κ ∈ K, ∃ a ∈ A, i a = κ) (F : G → X) (F' : H → X)
    (hF : ∀ x, ∀ u ∈ U, F (x * u) = F x) (hF' : ∀ x, ∀ u ∈ K, F' (x * u) = F' x)
    (e : ∀ a ∈ A, F a = F' (i a)) : av U g F = av K (i g) F' := by
  have : ∀ c : G ⧸ U, ∃ a, c ∈ dc U g → a ∈ A ∧ a ∈ U ∧ c = ((a * g : G) : G ⧸ U) := fun c => by
    by_cases h : c ∈ dc U g
    · obtain ⟨u, hu, rfl⟩ := h
      obtain ⟨a, x, y, b, hb, z⟩ := h1 u hu
      exact ⟨a, fun _ => ⟨x, y, by rw [z, QuotientGroup.mk_mul_of_mem _ hb]⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose a ha using this
  have key : ∀ x ∈ A, ∀ y ∈ A, ((x * g : G) : G ⧸ U) = (y * g : G) ↔
      ((i x * i g : H) : H ⧸ K) = (i y * i g : H) := fun x hx y hy => by
    rw [QuotientGroup.eq, QuotientGroup.eq, h2 _ (mul_mem (inv_mem (mul_mem hx hg)) (mul_mem hy hg))]
    simp
  have bij : Set.BijOn (fun c => ((i (a c) * i g : H) : H ⧸ K)) (dc U g) (dc K (i g)) := by
    refine ⟨fun c hc => ⟨_, (h2 _ (ha c hc).1).1 (ha c hc).2.1, rfl⟩, fun c hc c' hc' h => ?_, ?_⟩
    · rw [(ha c hc).2.2, (ha c' hc').2.2]
      exact (key _ (ha c hc).1 _ (ha c' hc').1).2 h
    · rintro _ ⟨κ, hκ, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h3 κ hκ
      have m : ((x * g : G) : G ⧸ U) ∈ dc U g := ⟨x, (h2 x hx).2 hκ, rfl⟩
      exact ⟨_, m, (key _ (ha _ m).1 _ hx).1 (ha _ m).2.2.symm⟩
  rw [av, av, bij.ncard_eq, finsum_mem_eq_of_bijOn _ bij fun c hc => ?_]
  rw [out_inv hF', ← map_mul, ← e _ (mul_mem (ha c hc).1 hg), ← out_inv hF (a c * g), ← (ha c hc).2.2]

theorem fin_transfer (A : Subgroup G) (i : G →* H) (K : Subgroup H) (hg : g ∈ A)
    (h1 : ∀ u ∈ U, ∃ a ∈ A, a ∈ U ∧ ∃ b ∈ U, u * g = a * g * b)
    (h2 : ∀ a ∈ A, a ∈ U ↔ i a ∈ K) (h3 : ∀ κ ∈ K, ∃ a ∈ A, i a = κ) (hf : (dc K (i g)).Finite) :
    (dc U g).Finite := by
  have := average_eq_average_of_transfer A i K hg h1 h2 h3 (fun _ => (1 : ℂ)) (fun _ => 1) (by simp) (by simp) (by simp)
  rw [doubleCosetAverage_const_eq hf] at this
  by_contra h
  simp [av, Set.Infinite.ncard h] at this

variable {ρ : Representation ℂ G X}
theorem rinv {y : X} (hy : ∀ u ∈ U, ρ u y = y) : ∀ x, ∀ u ∈ U, ρ (x * u) y = ρ x y := fun x u hu => by
  rw [map_mul, Module.End.mul_apply, hy u hu]
theorem invariant_map_doubleCosetAverage (hf : (dc U g).Finite) (L : X →ₗ[ℂ] Y) (hL : ∀ u ∈ U, ∀ x, L (ρ u x) = L x) {y : X}
    (hy : ∀ u ∈ U, ρ u y = y) : L (av U g fun x => ρ x y) = L (ρ g y) := by
  rw [linearMap_doubleCosetAverage hf, ← doubleCosetAverage_const_eq hf (L (ρ g y))]
  exact doubleCosetAverage_congr_on fun u hu v hv => by rw [rinv hy _ v hv, map_mul, Module.End.mul_apply, hL u hu]
theorem doubleCosetAverage_fixed (hf : (dc U g).Finite) {y : X} (hy : ∀ u ∈ U, ρ u y = y) {u} (hu : u ∈ U) :
    ρ u (av U g fun x => ρ x y) = av U g fun x => ρ x y := by
  rw [linearMap_doubleCosetAverage hf, av, av]
  congr 1
  refine finsum_mem_eq_of_bijOn (fun c => u • c) ⟨?_, (MulAction.injective u).injOn, ?_⟩ fun c _ => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨u * v, mul_mem hu hv, by rw [mul_assoc]; rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, ⟨u⁻¹ * v, mul_mem (inv_mem hu) hv, rfl⟩, ?_⟩
    change ((u * (u⁻¹ * v * g) : G) : G ⧸ U) = _
    simp [mul_assoc]
  · have : u • c = ((u * c.out : G) : G ⧸ U) := by
      conv_lhs => rw [← c.out_eq]
      rfl
    rw [this, out_inv (F := fun x => ρ x y) (rinv hy), map_mul, Module.End.mul_apply]
end av

section iso
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G}
def HeckeActsByScalar (ρ : Rp G) (K : Subgroup G) (g : G) (t : ℂ) : Prop :=
  ∀ y, (∀ u ∈ K, ρ.π u y = y) → av K g (fun x => ρ.π x y) = t • y
theorem HeckeActsByScalar.iso (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {ρ ρ' : Rp G} (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {g t}
    (h : HeckeActsByScalar ρ K g t) : HeckeActsByScalar ρ' K g t := fun y hy => by
  obtain ⟨e, he⟩ := e
  obtain ⟨y, rfl⟩ := e.surjective y
  have := congrArg e (h y fun u hu => e.injective (by rw [he, hy u hu]))
  rw [map_smul] at this
  rw [← this]
  exact ((linearMap_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g) e.toLinearMap _).trans (congrArg _ (funext fun x => he x y))).symm
open LocalHarmonicAnalysis.Jac in
theorem sph_aux (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {ρ ρ' : Rp G} (h : ρ.Good) (h' : ρ'.Good)
    {y y'} (y0 : y ≠ 0) (y0' : y' ≠ 0) (hy : ∀ u ∈ K, ρ.π u y = y) (hy' : ∀ u ∈ K, ρ'.π u y' = y')
    (e : ∀ g, ∃ t : ℂ, av K g (fun x => ρ.π x y) = t • y ∧ av K g (fun x => ρ'.π x y') = t • y')
    (c : G →₀ ℂ) (hc0 : Finsupp.linearCombination ℂ (fun g => ρ.π g y) c = 0) :
    Finsupp.linearCombination ℂ (fun g => ρ'.π g y') c = 0 := by
  let T := Finsupp.linearCombination ℂ fun g => ρ.π g y
  let T' := Finsupp.linearCombination ℂ fun g => ρ'.π g y'
  have eq : ∀ (σ : Rp G) (z : σ.Y) g c, Finsupp.linearCombination ℂ (fun g => σ.π g z) (c.mapDomain (g * ·)) =
      σ.π g (Finsupp.linearCombination ℂ (fun g => σ.π g z) c) := fun σ z g c => by
    rw [Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    congr 2; ext x; simp
  choose t ht ht' using e
  have ev : ∀ (σ : Rp G) (hσ : σ.Good) (z : σ.Y), (∀ u ∈ K, σ.π u z = z) →
      (∀ g, av K g (fun x => σ.π x z) = t g • z) → ∀ c,
      ej hσ.1 hc (Finsupp.linearCombination ℂ (fun g => σ.π g z) c) =
        Finsupp.linearCombination ℂ t c • z := fun σ hσ z hz hz' c => by
    have : ∀ g, ej hσ.1 hc (σ.π g z) = t g • z := fun g => by
      rw [← invariant_map_doubleCosetAverage (finite_doubleCoset_of_compact_open ho hc g) _ (fun u hu x => ej_apply_translate hσ.1 hc hu x) hz, hz', map_smul,
        ej_eq_self_of_mem_fx hσ.1 hc hz]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, this, Finset.sum_smul, smul_smul]
  rcases h'.2.2 ((LinearMap.ker T).map T') (by
    rintro g _ ⟨c, hc, rfl⟩
    exact ⟨c.mapDomain (g * ·), by
      change T _ = 0
      rw [eq ρ y g c]; exact (congrArg _ hc).trans (map_zero _), eq ρ' y' g c⟩) with z | z
  · exact (Submodule.eq_bot_iff _).1 z _ ⟨c, hc0, rfl⟩
  · obtain ⟨d, d0, d1⟩ : y' ∈ (LinearMap.ker T).map T' := z ▸ trivial
    have a := ev ρ h y hy ht d
    have b := ev ρ' h' y' hy' ht' d
    rw [show Finsupp.linearCombination ℂ (fun g => ρ.π g y) d = 0 from d0, map_zero, eq_comm, smul_eq_zero] at a
    rw [show Finsupp.linearCombination ℂ (fun g => ρ'.π g y') d = y' from d1, ej_eq_self_of_mem_fx h'.1 hc hy',
      a.resolve_right y0, zero_smul] at b
    exact absurd b y0'
theorem sph_iso (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) {ρ ρ' : Rp G} (h : ρ.Good) (h' : ρ'.Good)
    {y y'} (y0 : y ≠ 0) (y0' : y' ≠ 0) (hy : ∀ u ∈ K, ρ.π u y = y) (hy' : ∀ u ∈ K, ρ'.π u y' = y')
    (e : ∀ g, ∃ t : ℂ, av K g (fun x => ρ.π x y) = t • y ∧ av K g (fun x => ρ'.π x y') = t • y') :
    AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  let T := Finsupp.linearCombination ℂ fun g => ρ.π g y
  let T' := Finsupp.linearCombination ℂ fun g => ρ'.π g y'
  have sj : ∀ (σ : Rp G), σ.Good → ∀ z : σ.Y, z ≠ 0 →
      Function.Surjective (Finsupp.linearCombination ℂ fun g => σ.π g z) := fun σ hσ z z0 => by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← LocalHarmonicAnalysis.Jac.irr_gen hσ.2 z0]
    exact congrArg _ (Set.ext fun x => ⟨fun ⟨g, e⟩ => ⟨g, z, rfl, e.symm⟩, fun ⟨g, _, rfl, e⟩ => ⟨g, e.symm⟩⟩)
  have ker : LinearMap.ker T = LinearMap.ker T' := le_antisymm (sph_aux ho hc h h' y0 y0' hy hy' e)
    (sph_aux ho hc h' h y0' y0 hy' hy fun g => let ⟨t, a, b⟩ := e g; ⟨t, b, a⟩)
  let f := (T.quotKerEquivOfSurjective (sj ρ h y y0)).symm.trans ((Submodule.quotEquivOfEq _ _ ker).trans
    (T'.quotKerEquivOfSurjective (sj ρ' h' y' y0')))
  have hf : ∀ c, f (T c) = T' c := fun c => by
    have : (T.quotKerEquivOfSurjective (sj ρ h y y0)).symm (T c) = Submodule.Quotient.mk c :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [f, LinearEquiv.trans_apply, this]; rfl
  have hg : ∀ g, f (ρ.π g y) = ρ'.π g y' := fun g => by simpa [T, T'] using hf (Finsupp.single g 1)
  refine ⟨f, fun g z => ?_⟩
  obtain ⟨c, rfl⟩ := sj ρ h y y0 z
  simp [Finsupp.linearCombination_apply, Finsupp.sum, ← Module.End.mul_apply, ← map_mul, hg]
end iso

theorem eig_pick {V I : Type} [AddCommGroup V] [Module ℂ V] (T : I → V →ₗ[ℂ] V) (X : Set V)
    (hX : ∀ u ∈ X, ∃ t : I → ℂ, ∀ i, T i u = t i • u) (ξ : I → ℂ) {f : V} (f0 : f ≠ 0)
    (hf0 : f ∈ Submodule.span ℂ X) (he : ∀ i, T i f = ξ i • f) : ∃ u ∈ X, u ≠ 0 ∧ ∀ i, T i u = ξ i • u := by
  obtain ⟨s, hs, hf⟩ := Submodule.mem_span_finite_of_mem_span hf0
  clear hf0
  induction s using Finset.induction_on generalizing f with
  | empty => exact absurd (by simpa using hf) f0
  | insert u s _ ih =>
    by_contra hn
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨t, ht⟩ := hX u hs.1
    rw [Finset.coe_insert, Submodule.mem_span_insert] at hf
    obtain ⟨a, z, hz, e⟩ := hf
    by_cases u0 : u = 0
    · exact hn (ih f0 he hs.2 (by simpa [e, u0] using hz))
    obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ t i := by
      by_contra! h
      exact hn ⟨u, hs.1, u0, fun i => h i ▸ ht i⟩
    refine hn (ih (smul_ne_zero (sub_ne_zero.2 hi) f0) (fun j => by rw [map_smul, he, smul_comm]) hs.2 ?_)
    have : (ξ i - t i) • f = T i z - t i • z := by
      rw [sub_smul, ← he, e, map_add, map_smul, ht, smul_add, smul_comm]; abel
    rw [this]
    refine sub_mem ((Submodule.span_le (p := (Submodule.span ℂ (s : Set V)).comap (T i))).2 (fun x hx => ?_) hz)
      (Submodule.smul_mem _ _ hz)
    obtain ⟨t', h'⟩ := hX x (hs.2 hx)
    rw [SetLike.mem_coe, Submodule.mem_comap, h']; exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
end UnitaryTraceComparison.Gl
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

theorem Seq.Van.congr {G : Type} [Group G] {s : Seq G} {U : Subgroup G} {T T' : (G → ℂ) → ℂ} {f} (P : (G → ℂ) → Prop)
    (hf : P f) (hP : ∀ m g, P g → P (s.A U m g)) {c : ℂ} (h : ∀ g, P g → T g = c * T' g) (v : s.Van U T' f) :
    s.Van U T f := by
  obtain ⟨t, a, b⟩ := v
  refine ⟨fun m => c * t m, fun m => ((a m).const_mul c).congr fun r => (h _ ?_).symm, by simpa using b.const_mul c⟩
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact hP _ _ ih

theorem piHom_tr {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ} (τ : ∀ j, Γ →* Mat (d j) ℂ) (g) :
    (piHom τ g).trace = ∏ j, (τ j g).trace := by
  simp only [Matrix.trace, Matrix.diag, piHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem piHom_adj {Γ J : Type} [Group Γ] [Fintype J] [DecidableEq J] {d : J → ℕ} (τ : ∀ j, Γ →* Mat (d j) ℂ) (g g')
    (h : ∀ j, (τ j g)ᴴ = τ j g') : (piHom τ g)ᴴ = piHom τ g' := by
  ext a b
  simp only [piHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod, ← h]

structure ComparisonHypotheses : Prop where
  soft : UnitaryAdelicPropertiesHold
  cpt : UnitaryCompactnessHolds
  locH : HermitianCongruenceNormsHold
  fl : FundamentalLemmaHolds
  land : LandherrTheoremHolds
  idx : CMIndexAndReciprocityHold
  g1 : ClassOrbitalIntegralStatement
  g2 : GeometricSideComparisonStatement
  an : TAn
  test : TestFunctionPropertiesHold
  spec : UnitarySpectralSideHolds
  fin : TFin
  wt : TWt
  smo : SplitStrongMultiplicityOne
  sph : SphericalVectorMultiplicityOne
  arch : ArchimedeanDatumExists
  seq : SplitPlaceSequenceHolds
  iso : TIso
  inn : TIn
  out : TOut

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

theorem IsAdmissibleType.erase {κ : Type} [Fintype κ] [DecidableEq κ] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ} {L : Lev E}
    (h : IsAdmissibleType Z L τ) {w} (hw : conjPlace E w = w) : IsAdmissibleType Z (L.erase w hw) τ := ⟨h.1, fun u hu => by
  obtain ⟨a, h1, h2⟩ := Z.H.dec {w} (by rintro _ rfl; exact hw) u
  have e : τ a = 1 := h.1 a fun v hv => h2 v fun e => Z.nS hw (e ▸ hv)
  have : τ (u * a⁻¹) = 1 := h.2 _ (Subgroup.mem_iInf.2 fun v => by
    by_cases e : v = w
    · subst e; rw [Subgroup.mem_comap, map_mul, map_inv, h1 v rfl, mul_inv_cancel]; exact one_mem _
    · have := Subgroup.mem_iInf.1 hu v
      rw [Subgroup.mem_comap, map_mul, map_inv, h2 v e, inv_one, mul_one]
      simpa [LocalCongruenceUnits, Lev.erase, Function.update_of_ne e] using this)
  rw [← inv_mul_cancel_right u a, map_mul, this, e, one_mul]⟩
theorem IsAdmissibleHeckeSequence.erase {L : Lev E} {hf w s} (h : IsAdmissibleHeckeSequence (B := B) (C := C) L hf (S := S) w s) {u} (hu : conjPlace E u = u) :
    IsAdmissibleHeckeSequence (L.erase u hu) hf (S := S) w s := fun i => ⟨(h i).1, (h i).2.1, by
  by_cases e : w i = u <;> simp [Lev.erase, e, Function.update_of_ne, (h i).2.2.1], (h i).2.2.2⟩

theorem ident (T : ComparisonHypotheses) (hn : n.Prime) (h2 : n ≠ 2) (b : Bump n) : ∃ N₀, ∀ N ≥ N₀, ∀ i₀ L hf (d : Dom A) X,
    IsCl Z L X → ∃ c : ℂ, c ≠ 0 ∧ ∀ f, Test Z L f → Fac (Gam A) d.μ (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) ∧
      twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) = c * gTr Z L X (chi A N) f := by
  have so := T.soft n E B C S Z A hn h2
  have cp := T.cpt n E B C S Z A hn h2 so
  have lh := T.locH n E B C S Z A hn h2 so
  obtain ⟨N₀, an⟩ := T.an.2 n E B C S Z A hn h2 so cp b
  refine ⟨N₀ + 1, fun N hN i₀ L hf d X hX => ?_⟩
  obtain ⟨c, c0, hc⟩ := T.g2 n E B C S Z A hn h2 so cp lh (T.land n E B C S Z A hn h2 so cp) b N L hf d X hX
  refine ⟨2 * c, mul_ne_zero two_ne_zero c0, fun f tf => ?_⟩
  obtain ⟨t1, t2⟩ := (T.test n E B C S Z A hn h2 so L hf).1 f tf
  have F := an N (by omega) i₀ L d.μ d.haar _ t1 t2
  obtain ⟨a1, a2⟩ := T.g1 n E B C S Z A hn h2 so cp lh (T.fl n E B C S Z A hn h2 so) (T.idx E C Z.unr).1
    (T.idx E C Z.unr).2 b N (by omega) i₀ L hf d f tf F.1 F.2.1
  exact ⟨F, by rw [a2, hc f tf a1, mul_assoc]⟩
end

theorem four (T : ComparisonHypotheses) (P : AutomorphicRepresentationsGL.All) (ms : AutomorphicRepresentationsGL.BoundTowardsRamanujanFinitePlaces) (bad : BadulescuGlobalJacquetLanglands) (mw : MoeglinWaldspurgerDiscrete) (c4 : ClozelHarrisTaylorOddRank)
    (c13 : All' fun n l _ k _ _ B _ _ _ _ _ C S _ _ ι => n < l → HasSplitImaginaryQuadratic k l → UnitaryDescentAndBaseChange ι B n C S) : Four := by
  intro n l _ k _ _ B _ _ _ _ _ C S Z c ι hn h2 hS nl hl wt Pi p1 p2 p3
  obtain ⟨π, a1, a2, a3⟩ := c4 n l k B C S c ι hn.two_le nl (hn.odd_of_ne_two h2) hl hS Z.D Pi p1 p2 p3
  obtain ⟨A, lk⟩ := T.arch n l k B C S Z c ι hn h2 hS
  have so := T.soft n k B C S Z A hn h2
  obtain ⟨d⟩ := (T.cpt n k B C S Z A hn h2 so).dom
  obtain ⟨b⟩ := T.an.1 n
  obtain ⟨N, id⟩ := ident Z A T hn h2 b
  obtain ⟨e, R, r1, r2, r3⟩ := T.wt.1 n N
  obtain ⟨⟨hf⟩, sq⟩ := T.seq P n l k B C S Z c ι hn h2 hS
  obtain ⟨L₀, ty, inn⟩ := T.inn P T.wt n l k B C S Z c ι hn h2 hS A so wt π Pi a1 a2 a3
  obtain ⟨w, s, fu⟩ := sq Pi L₀ hf
  have te := T.test n k B C S Z A hn h2 so
  obtain ⟨i₀, -⟩ := A.bij.2 (Classical.arbitrary _)
  have ra : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, p2⟩, p1⟩
  have un : ∀ γ, (wtR A R γ)ᴴ * wtR A R γ = 1 := fun γ => by
    rw [wtR, piHom_adj _ γ γ⁻¹ fun i => ?_, ← map_mul, inv_mul_cancel, map_one]
    exact (r1.2 _).symm.trans (congrArg R (Units.ext (A.adj i γ.1).symm))
  have tr : (fun γ => (wtR A R γ).trace) = chi A N := funext fun γ => by
    rw [wtR, piHom_tr]; exact Finset.prod_congr rfl fun i _ => r2 _
  have eqv : ∀ L, IsAdmissibleType Z L (tyS c ι) → IsAdmissibleHeckeSequence L hf (S := S) w s →
      Fac (Gam A) d.μ (phi A b N i₀ (finiteAdelicTestFunction Z L hf (f0 Z L (tyS c ι)))) ∧
      (s.Van (UL Z L) (fun f => twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L hf f))) (f0 Z L (tyS c ι)) ↔
        ¬ HasForm Z L (wtR A R) (tyS c ι) s) := fun L ty ok => by
    obtain ⟨X, hX⟩ := so.cl L
    obtain ⟨c', c0, hc⟩ := id N le_rfl i₀ L hf d X hX
    have t0 := (te L hf).2.2 _ _ ty
    refine ⟨(hc _ t0).1, ?_⟩
    rw [← T.fin n k B C S Z A hn h2 so te L hf _ _ _ _ X w s un ty hX ok, tr]
    exact ⟨Seq.Van.congr (c := c'⁻¹) _ t0 (fun m g => (te L hf).2.1 w s m g ok) fun g h => by
        simp only [(hc g h).2, inv_mul_cancel_left₀ c0],
      Seq.Van.congr _ t0 (fun m g => (te L hf).2.1 w s m g ok) fun g h => (hc g h).2⟩
  have key : ∀ (m : ℕ) (L : Lev k), {u | conjPlace k u = u ∧ (Pi.loc u).Sph ∧ L.M u ≠ 1}.ncard = m →
      IsAdmissibleType Z L (tyS c ι) → Full Z Pi L hf w s → HasForm Z L (wtR A R) (tyS c ι) s →
      ∃ L : Lev k, (∀ u, conjPlace k u = u → (Pi.loc u).Sph → L.M u = 1) ∧ IsAdmissibleType Z L (tyS c ι) ∧ Full Z Pi L hf w s ∧
        HasForm Z L (wtR A R) (tyS c ι) s := fun m => by
    induction m with
    | zero =>
      intro L h ty fu hF
      refine ⟨L, fun u a b => by_contra fun e => ?_, ty, fu, hF⟩
      rw [Set.ncard_eq_zero (L.fin.subset fun _ h => h.2.2)] at h
      exact (h ▸ show u ∈ {u | conjPlace k u = u ∧ (Pi.loc u).Sph ∧ L.M u ≠ 1} from ⟨a, b, e⟩ : u ∈ (∅ : Set _))
    | succ m ih =>
      intro L h ty fu hF
      obtain ⟨u, hu, sp, ne⟩ := Set.nonempty_of_ncard_ne_zero (h.trans_ne m.succ_ne_zero)
      have g := (P.B.locF _ _ Pi u).1.1
      obtain ⟨ad, m1⟩ := T.sph P k n u _ g
      have E1 := eqv L ty fu.1
      have E2 := eqv _ (ty.erase Z hu) (fu.1.erase hu)
      refine ih (L.erase u hu) ?_ (ty.erase Z hu) ⟨fu.1.erase hu, fu.2⟩ (by_contra fun no => E1.2.1
        (T.spec n k B C S Z A hn h2 so (T.cpt n k B C S Z A hn h2 so) te b N i₀ L hf d u hu _ ad sp m1 _ _ w s ty
          fu.1 (T.iso P ms T.smo bad mw n l k B C S Z c ι hn h2 hS A so Pi ra L hf w s fu d u _) E1.1 E2.1
          (E2.2.2 no)) hF)
      have : {v | conjPlace k v = v ∧ (Pi.loc v).Sph ∧ (L.erase u hu).M v ≠ 1} =
          {v | conjPlace k v = v ∧ (Pi.loc v).Sph ∧ L.M v ≠ 1} \ {u} := by
        ext v; by_cases e : v = u <;> simp [Lev.erase, e, Function.update_of_ne]
      rw [this, Set.ncard_sdiff_singleton_of_mem (by exact ⟨hu, sp, ne⟩), h]; rfl
  obtain ⟨L, l1, l2, l3, l4⟩ := key _ L₀ rfl ty fu (inn e R r3 hf w s fu)
  obtain ⟨π', b1, b2, b3, b4⟩ := T.out P ms T.smo T.wt n l k B C S Z c ι hn h2 hS A so wt lk
    (c13 n l k B C S Z c ι hn h2 hS nl hl) Pi p1 (wt ▸ p2) e R r1 L hf w s l2 l3 l4
  refine ⟨π', b1, b2, b3, fun u hu _ ⟨σ, s1, y, y0, s2⟩ => ⟨_, Z.hyperspecial_level_inf_localUnitarySubgroup hu, b4 u hu (l1 u hu ?_)⟩⟩
  obtain ⟨f, hf⟩ := (P.B.locF _ _ Pi u).2.2.1 σ s1
  exact ⟨f y, by simpa using y0, fun g hg => by rw [← hf, s2 g hg]⟩
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison
section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)
variable {A} in
def IsLevelHeckeEigenvector (L : Lev E) (w : ℕ → Pl E) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) (v : AdelicAlgebraUnits A → ℂ) : Prop :=
  (∀ j ∈ FiniteAdelicCongruenceUnits Z L, ∀ x, v (x * (1, j)) = v x) ∧
  (∀ i x, av (FiniteAdelicCongruenceUnits Z L) (up C (w i) (s.g i)) (fun y => v (x * (1, y))) = s.ξ i * v x) ∧
  ∀ i x, av (FiniteAdelicCongruenceUnits Z L) (dgF C (up C (w i) (s.g i)))⁻¹ (fun y => v (x * (1, y))) = s.ξ i * v x
variable {A} in
def Uniq (L : Lev E) (d : Dom A) (w : ℕ → Pl E) (s : Seq (FiniteAdelicUnitaryGroup₄ B C)) (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)) : Prop :=
  SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ ∧
  ∀ σ', SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ' → ∀ v ∈ σ', v ≠ 0 → IsLevelHeckeEigenvector Z L w s v → σ' = σ
def Sup (L : Lev E) (T : Finset (Pl E)) : Prop :=
  S ⊆ T ∧ (∀ u ∈ T, conjPlace E u ≠ u ∧ conjPlace E u ∈ T) ∧ ∀ u ∉ T, L.M u = 1
variable {A} in
def One (T : Finset (Pl E)) (σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)) : Prop := ∀ u ∉ T, ∀ hu : u ∉ S, ∃ ρ,
  IsLocalComponentSplitPlace σ (Z.F.ψ u hu) ρ ∧ ∀ y y' : ρ.Y, y ≠ 0 → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), ρ.π k y = y) →
    (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n), ρ.π k y' = y') → ∃ a : ℂ, y' = a • y
variable {A} in
def opF (L : Lev E) (φf : FiniteAdelicUnits E B → ℂ) (v : AdelicAlgebraUnits A → ℂ) (x : AdelicAlgebraUnits A) : ℂ :=
  ∑ᶠ c : FiniteAdelicUnits E B ⧸ FiniteAdelicCongruenceUnits Z L, φf c.out * v (x * (1, c.out))
variable (b : Bump n) (N : ℕ) (i₀ : A.I) (hf : Half E) (d : Dom A)
def Spec2At : Prop := (∀ (L : Lev E) (φf : FiniteAdelicUnits E B → ℂ), (∀ j ∈ FiniteAdelicCongruenceUnits Z L, ∀ y, φf (j * y) = φf y ∧ φf (y * j) = φf y) →
    (∃ X : Finset (FiniteAdelicUnits E B), ∀ y, φf y ≠ 0 → ∃ x ∈ X, x⁻¹ * y ∈ FiniteAdelicCongruenceUnits Z L) → Fac (Gam A) d.μ (phi A b N i₀ φf)) →
  ∀ (X : SymplecticTransfer.URep (A.I → GL (Fin n) ℂ)) (σ₀ σ : Submodule ℂ (AdelicAlgebraUnits A → ℂ)), IsArchimedeanComponent d.μ d.D σ₀ X → IsArchimedeanComponent d.μ d.D σ X →
  ∀ (L₀ : Lev E) w₀ s₀ f₀, IsAdmissibleHeckeSequence L₀ hf (S := S) w₀ s₀ → Uniq Z L₀ d w₀ s₀ σ₀ → Test Z L₀ f₀ →
  (∀ i, ∀ g ∈ LocalUnitarySubgroup₂ B C (w₀ i), ∀ y, (∀ u, u = w₀ i ∨ u = conjPlace E (w₀ i) → prG C u y = 1) →
    f₀ (g * y) = if g ∈ Z.F.K then f₀ y else 0) →
  ¬ s₀.Van (UL Z L₀) (fun f => twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L₀ hf f))) f₀ →
  ∀ (L : Lev E) T w s (κ : Type) [Fintype κ] [DecidableEq κ] (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ), IsAdmissibleType Z L τ →
  Sup (S := S) L T → IsAdmissibleHeckeSequence L hf (S := S) w s → (∀ i, w i ∉ T) → Uniq Z L d w s σ → One Z T σ →
  (∃ v ∈ σ, IsLevelHeckeEigenvector Z L w s v ∧ opF Z L (finiteAdelicTestFunction Z L hf (f0 Z L τ)) v ≠ 0) →
  ∃ g ∈ TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ,
    ¬ s.Van (UL Z L) (fun f => twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L hf f))) (hk (UL Z L) g (f0 Z L τ))
def Fin2At : Prop := ∀ (L : Lev E) T (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  (ρ : unitary B →* Matrix κ κ ℂ) (τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix κ' κ' ℂ) X w s, IsAdmissibleType Z L τ →
  (∀ i, ∀ g ∈ LocalUnitarySubgroup₂ B C (w i), ∀ y, IsAdmissibleHeckeSequence L hf (S := S) w s → (∀ u, u = w i ∨ u = conjPlace E (w i) → prG C u y = 1) →
    f0 Z L τ (g * y) = if g ∈ Z.F.K then f0 Z L τ y else 0) ∧
  ((∀ γ, (ρ γ)ᴴ * ρ γ = 1) → IsCl Z L X → Sup (S := S) L T → IsAdmissibleHeckeSequence L hf (S := S) w s → (∀ i, w i ∉ T) →
    ∀ g ∈ TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ, Test Z L (hk (UL Z L) g (f0 Z L τ)) ∧ (¬ HasForm Z L ρ τ s →
      s.Van (UL Z L) (gTr Z L X fun γ => (ρ γ).trace) (hk (UL Z L) g (f0 Z L τ))))
end
def TSpec2 : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A →
  (∀ L hf, TestAt Z L hf) → ∀ b N i₀ hf d, Spec2At Z A b N i₀ hf d
def TFin2 : Prop := All fun _ _ _ _ _ _ _ _ _ _ _ _ _ Z A => Soft Z A → (∀ L hf, TestAt Z L hf) →
  ∀ hf, Fin2At Z hf

def TArchEq : Prop := AutomorphicRepresentationsGL.All → ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (B : Type) [DivisionRing B]
  [Algebra k B] [StarRing B] [StarModule k B] (A : Arch n (E := k) B), 0 < n → Odd n →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.IsRegularAlgebraicConjSelfDual → Pi.Wt 0 → AutomorphicRepresentationsGL.Cen Pi.1 0 ∧
    ∀ Pi' : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi'.IsRegularAlgebraicConjSelfDual → Pi'.Wt 0 → ∀ X X', ArchGL A Pi X → ArchGL A Pi' X' →
      ∃ e : X.E ≃ₗᵢ[ℂ] X'.E, ∀ g x, e (X.ρ g x) = X'.ρ g (e x)
def WeightZeroFormCuspidalBaseChange : Prop := AutomorphicRepresentationsGL.All → LocalJacquetLanglands → All' fun n l _ k _ _ B _ _ _ _ _ C S _ _ ι => HasSplitImaginaryQuadratic k l → UnitaryDescentAndBaseChange ι B n C S →
  ∃ (c₀ : Coef B n C S l) (π : _) (Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)), c₀.wt ι = 0 ∧ Const (RationalPoints B C) (c₀.τ ι) π ∧
    (∀ u ∈ c₀.St, HasNonzeroFixedVector (c₀.τ ι) π (LocalReducedNormUnitSet B n C u)) ∧ IsCuspidalBaseChange c₀ ι π Pi ∧ ∀ w ∈ S, ∃ ρ, Pi.IsLoc w ρ ∧ EssSq ρ
def JacquetLanglandsLevelVectorExists : Prop := AutomorphicRepresentationsGL.All → LocalJacquetLanglands → All' fun n _ _ k _ _ B _ _ _ _ _ C S Z c ι => ∀ A : Arch n (E := k) B, Soft Z A →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual →
  (∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∃ θ σ σ', c.IsCh ι u w θ ∧ IsJacquetLanglandsTransfer₂ θ σ' ∧ Pi.IsLoc w σ ∧ IsUnramifiedTwist σ σ') →
  (∀ w, conjPlace k w = w → (Pi.loc w).Sph) → (∀ w ∈ S, ∃ ρ, Pi.IsLoc w ρ ∧ EssSq ρ) ∧
  ∀ (d : Dom A), Cpt (C := C) A → ∀ σ, SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ →
    (∀ (w : Pl k) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplitPlace σ ψ ρ ∧ Pi.IsLoc w ρ) →
    (∀ w ∈ S, ∃ (e : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat e ℂ), IsFiniteDimLocalComponent σ w r ∧ ∃ ρ, Pi.IsLoc w ρ ∧ IsJacquetLanglandsTransfer₂ (fun g => (r g).trace) ρ) →
    ∀ hf, ∃ L T, IsAdmissibleType Z L (tyS c ι) ∧ Sup (S := S) L T ∧ One Z T σ ∧ ∀ w s, Full Z Pi L hf w s → (∀ i, w i ∉ T) →
      ∃ v ∈ σ, IsLevelHeckeEigenvector Z L w s v ∧ opF Z L (finiteAdelicTestFunction Z L hf (f0 Z L (tyS c ι))) v ≠ 0

def Four' : Prop := All' fun n l _ k _ _ B _ _ _ _ _ C _ _ c ι => n < l → HasSplitImaginaryQuadratic k l → c.wt ι = 0 →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual → Pi.Wt (c.wt ι) →
    (∀ u ∈ c.St, ∀ w, w = u ∨ w = conjPlace k u → ∃ θ σ σ', c.IsCh ι u w θ ∧ IsJacquetLanglandsTransfer₂ θ σ' ∧ Pi.IsLoc w σ ∧ IsUnramifiedTwist σ σ') →
    (∀ w, conjPlace k w = w → (Pi.loc w).Sph) →
    ∃ π, Const (RationalPoints B C) (c.τ ι) π ∧ (∀ u ∈ c.St, HasNonzeroFixedVector (c.τ ι) π (LocalReducedNormUnitSet B n C u)) ∧ MatchesAtSplitPlaces c ι π Pi ∧
      ∀ w, conjPlace k w = w → IsUnramifiedOverRat w → (∃ σ, Pi.IsLoc w σ ∧ σ.Sph) → ∃ H, Hyp B n C w H ∧ HasNonzeroFixedVector (c.τ ι) π H
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison
def BadulescuRigidityHolds : Prop := BadulescuMultiplicityOne → BadulescuStrongMultiplicityOne → All fun n E _ _ _ B _ _ _ _ _ C _ Z A => Soft Z A → Cpt (C := C) A →
  ∀ (d : Dom A) σ σ', SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ → SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ' →
    (∀ᶠ w : Pl E in cofinite, ∃ (ψ : Spl B n w) (ρ : Rp (AutomorphicComparison.GLv (Fin n) w)), IsLocalComponentSplitPlace σ ψ ρ ∧ IsLocalComponentSplitPlace σ' ψ ρ) → σ = σ'
def LanglandsResidualConstantTerm : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)),
  0 < n → DiscGL V → ¬ AutomorphicRepresentationsGL.IsCusp V → ∃ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (ρ : ∀ j, AutomorphicRepresentationsGL.Cusp K (Fin (m j)))
    (e : ∀ j, β.B j ≃ Fin (m j)) (s : Fin β.r → ℂ), 1 < β.r ∧ (∀ j, (ρ j).Unitary) ∧
    ∀ᶠ v : Pl K in cofinite, ∀ σ, IsLocalComponentGL V v σ →
      AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β (fun j => AutomorphicRepresentationsGL.reidx (e j) ((ρ j).loc v)) s) σ
def RACSDCNotSubquotientAtSplitPlaces : Prop := AutomorphicRepresentationsGL.All → ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ), 0 < n →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.IsRegularAlgebraicConjSelfDual → ∀ (β : SymplecticTransfer.Blocks n) (m : Fin β.r → ℕ) (ρ : ∀ j, AutomorphicRepresentationsGL.Cusp k (Fin (m j)))
    (e : ∀ j, β.B j ≃ Fin (m j)) (s : Fin β.r → ℂ), 1 < β.r → (∀ j, (ρ j).Unitary) →
    ¬ ∀ᶠ w in cofinite, conjPlace k w ≠ w →
      AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace β (fun j => AutomorphicRepresentationsGL.reidx (e j) ((ρ j).loc w)) s) (Pi.loc w)
def ConjSelfDualStrongMultiplicityOne : Prop := AutomorphicRepresentationsGL.All → ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ), 0 < n →
  ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n), Pi.IsRegularAlgebraicConjSelfDual → Pi.Unitary ∧ ∀ ρ : AutomorphicRepresentationsGL.Cusp k (Fin n), ρ.Unitary →
    (∀ᶠ w in cofinite, conjPlace k w ≠ w → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.loc w) (Pi.loc w)) → ρ = Pi
def DiscEq : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ), 0 < n → ∀ Pi : AutomorphicRepresentationsGL.Cusp k (Fin n),
  Pi.IsRegularAlgebraicConjSelfDual → ∀ V, DiscGL V → (∀ᶠ w in cofinite, conjPlace k w ≠ w → ∃ σ, IsLocalComponentGL V w σ ∧ AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w)) →
    ∀ w σ, IsLocalComponentGL V w σ → AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w)
def TIso0 : Prop := AutomorphicRepresentationsGL.All → DiscEq → BadulescuGlobalJacquetLanglands →
  All' fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z _ _ => ∀ A, Soft Z A → IsoAt Z A
def TOut0 : Prop := AutomorphicRepresentationsGL.All → ConjSelfDualStrongMultiplicityOne → TWt →
  All' fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z c ι => ∀ A, Soft Z A → OutAt Z A c ι
end UnitaryTraceComparison
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison

structure TraceFormulaInputs : Prop where
  soft : UnitaryAdelicPropertiesHold
  cpt : UnitaryCompactnessHolds
  locH : HermitianCongruenceNormsHold
  fl : FundamentalLemmaHolds
  land : LandherrTheoremHolds
  idx : CMIndexAndReciprocityHold
  g1 : ClassOrbitalIntegralStatement
  g2 : GeometricSideComparisonStatement
  an : TAn
  test : TestFunctionPropertiesHold
  fin : TFin
  wt : TWt
  smo : SplitStrongMultiplicityOne
  arch : ArchimedeanDatumExists
  seq : SplitPlaceSequenceHolds
  iso : TIso
  inn : TIn
  out : TOut
  spec2 : TSpec2
  fin2 : TFin2
  archEq : TArchEq
  seed : WeightZeroFormCuspidalBaseChange
  vec : JacquetLanglandsLevelVectorExists

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)
theorem ident2 (T : TraceFormulaInputs) (hn : n.Prime) (h2 : n ≠ 2) (b : Bump n) : ∃ N, ∀ i₀ (d : Dom A),
    (∀ (L : Lev E) (φf : FiniteAdelicUnits E B → ℂ), (∀ j ∈ FiniteAdelicCongruenceUnits Z L, ∀ y, φf (j * y) = φf y ∧ φf (y * j) = φf y) →
      (∃ X : Finset (FiniteAdelicUnits E B), ∀ y, φf y ≠ 0 → ∃ x ∈ X, x⁻¹ * y ∈ FiniteAdelicCongruenceUnits Z L) → Fac (Gam A) d.μ (phi A b N i₀ φf)) ∧
    ∀ L hf X, IsCl Z L X → ∃ c : ℂ, c ≠ 0 ∧ ∀ f, Test Z L f →
      twTr C d.μ d.D (phi A b N i₀ (finiteAdelicTestFunction Z L hf f)) = c * gTr Z L X (chi A N) f := by
  have so := T.soft n E B C S Z A hn h2
  have cp := T.cpt n E B C S Z A hn h2 so
  have lh := T.locH n E B C S Z A hn h2 so
  obtain ⟨N₀, an⟩ := T.an.2 n E B C S Z A hn h2 so cp b
  refine ⟨N₀ + 1, fun i₀ d => ⟨fun L => an _ (by omega) i₀ L d.μ d.haar, fun L hf X hX => ?_⟩⟩
  obtain ⟨c, c0, hc⟩ := T.g2 n E B C S Z A hn h2 so cp lh (T.land n E B C S Z A hn h2 so cp) b (N₀ + 1) L hf d X hX
  refine ⟨2 * c, mul_ne_zero two_ne_zero c0, fun f tf => ?_⟩
  obtain ⟨t1, t2⟩ := (T.test n E B C S Z A hn h2 so L hf).1 f tf
  have F := an (N₀ + 1) (by omega) i₀ L d.μ d.haar _ t1 t2
  obtain ⟨a1, a2⟩ := T.g1 n E B C S Z A hn h2 so cp lh (T.fl n E B C S Z A hn h2 so) (T.idx E C Z.unr).1
    (T.idx E C Z.unr).2 b (N₀ + 1) (by omega) i₀ L hf d f tf F.1 F.2.1
  rw [a2, hc f tf a1, mul_assoc]
def levelTwoOn (T : Finset (Pl E)) (h : ∀ u ∈ T, conjPlace E u ∈ T) : Lev E where
  M u := if u ∈ T then 2 else 1
  pos u := by split_ifs <;> simp
  cj u := by
    have : conjPlace E u ∈ T ↔ u ∈ T := ⟨fun e => cPl_cPl u ▸ h _ e, h u⟩
    simp only [this]
  fin := T.finite_toSet.subset fun u h => by by_contra e; simp_all
theorem OccursIn.iso {G H : Type} [Group G] [TopologicalSpace G] [Group H] {X X' : SymplecticTransfer.URep G} {i : G → H} {V nrm}
    (h : OccursIn X' i V nrm) (e : X.E ≃ₗᵢ[ℂ] X'.E) (he : ∀ g x, e (X.ρ g x) = X'.ρ g (e x)) : OccursIn X i V nrm := by
  obtain ⟨X₀, j, a, b⟩ := h
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 a
  refine ⟨X₀.comap e.toLinearEquiv.toLinearMap, j ∘ₗ e.toLinearEquiv.toLinearMap,
    (Submodule.ne_bot_iff _).2 ⟨e.symm y, by simpa using hy, by simpa using y0⟩, fun x hx => ?_⟩
  obtain ⟨b1, b2, b3⟩ := b (e x) hx
  refine ⟨b1, b2.trans (by simp), fun g => ⟨?_, ?_⟩⟩
  · change e (X.ρ g x) ∈ X₀; rw [he]; exact (b3 g).1
  · change j (e (X.ρ g x)) = _; rw [he]; exact (b3 g).2
end

theorem four' (T : TraceFormulaInputs) (P : AutomorphicRepresentationsGL.All) (ms : AutomorphicRepresentationsGL.BoundTowardsRamanujanFinitePlaces) (bad : Bad) (mw : MoeglinWaldspurgerDiscrete) (dkv : LocalJacquetLanglands)
    (c13 : All' fun n l _ k _ _ B _ _ _ _ _ C S _ _ ι => n < l → HasSplitImaginaryQuadratic k l → UnitaryDescentAndBaseChange ι B n C S) : Four' := by
  intro n l _ k _ _ B _ _ _ _ _ C S Z c ι hn h2 hS nl hl wt Pi p1 p2 p3 p4
  have c3 := c13 n l k B C S Z c ι hn h2 hS nl hl
  obtain ⟨A, lk⟩ := T.arch n l k B C S Z c ι hn h2 hS
  have so := T.soft n k B C S Z A hn h2
  have cp := T.cpt n k B C S Z A hn h2 so
  obtain ⟨d⟩ := cp.dom
  obtain ⟨b⟩ := T.an.1 n
  obtain ⟨i₀, -⟩ := A.bij.2 (Classical.arbitrary _)
  obtain ⟨N, id⟩ := ident2 Z A T hn h2 b
  obtain ⟨fac, id⟩ := id i₀ d
  obtain ⟨e, R, r1, r2, r3⟩ := T.wt.1 n N
  obtain ⟨⟨hf⟩, sq⟩ := T.seq P n l k B C S Z c ι hn h2 hS
  have te := T.test n k B C S Z A hn h2 so
  have un : ∀ γ, (wtR A R γ)ᴴ * wtR A R γ = 1 := fun γ => by
    rw [wtR, piHom_adj _ γ γ⁻¹ fun i => ?_, ← map_mul, inv_mul_cancel, map_one]
    exact (r1.2 _).symm.trans (congrArg R (Units.ext (A.adj i γ.1).symm))
  have tr : (fun γ => (wtR A R γ).trace) = chi A N := funext fun γ => by
    rw [wtR, piHom_tr]; exact Finset.prod_congr rfl fun i _ => r2 _
  have ae := T.archEq P k n B A hn.pos (hn.odd_of_ne_two h2)
  have jl : ∀ Q : AutomorphicRepresentationsGL.Cusp k (Fin n), Q.IsRegularAlgebraicConjSelfDual → Q.Wt 0 → (∀ w ∈ S, ∃ ρ, Q.IsLoc w ρ ∧ EssSq ρ) → ∃ σ,
      SymplecticTransfer.CuspRep (Gam A) ∅ d.μ d.D σ ∧ (∀ (w : Pl k) (ψ : Spl B n w), ∃ ρ, IsLocalComponentSplitPlace σ ψ ρ ∧ Q.IsLoc w ρ) ∧
      (∀ w ∈ S, ∃ (e : ℕ) (r : (LocalAlgebraAt B w)ˣ →* Mat e ℂ), IsFiniteDimLocalComponent σ w r ∧ ∃ ρ, Q.IsLoc w ρ ∧ IsJacquetLanglandsTransfer₂ (fun g => (r g).trace) ρ) ∧
      (∃ X, IsArchimedeanComponent d.μ d.D σ X ∧ ArchGL A Q X) ∧ ∀ L w s, Full Z Q L hf w s → Uniq Z L d w s σ := fun Q q1 q2 q3 => by
    obtain ⟨σ, a1, a2, a3, a4⟩ := bad.2.1 n k B hn.pos Z.D.central Z.D.dim A Q (ae Q q1 q2).1
      (fun w h => q3 w (by_contra fun e => h.elim (Z.F.ψ w e))) d.μ d.D d.haar d.fd
    refine ⟨σ, a1, a2, fun w hw => a3 w (Z.D.div w hw), a4, fun L w s fu => ⟨a1, fun σ' b1 v hv v0 ev => ?_⟩⟩
    refine bad.2.2 n k B hn.pos Z.D.central Z.D.dim A d.μ d.D d.haar d.fd σ' σ b1 a1
      (S.eventually_cofinite_notMem.mono fun u hu => ⟨Z.F.ψ u hu, Q.loc u,
        T.iso P ms T.smo bad.1 mw n l k B C S Z c ι hn h2 hS A so Q q1 L hf w s fu d u hu σ' b1 v hv v0
          ev.1 ev.2.1 ev.2.2, ?_⟩)
    obtain ⟨ρ, ⟨-, j, j0, j1, j2⟩, m⟩ := a2 u (Z.F.ψ u hu)
    obtain ⟨f, hf⟩ := (P.B.locF _ _ Q u).2.2.1 ρ m
    refine ⟨(P.B.locF _ _ Q u).1.1, j ∘ₗ f.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => by
      simpa using LinearMap.congr_fun z (f y)), fun y => j1 _, fun x hx y => ?_⟩
    obtain ⟨y, rfl⟩ := f.surjective y
    rw [← hf]; simpa using j2 x hx y
  have ra : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, p2⟩, p1⟩
  have w0 : Pi.Wt 0 := wt ▸ p2
  obtain ⟨c₀, π₀, Q, s1, s2, s3, s4, s5⟩ := T.seed P dkv n l k B C S Z c ι hn h2 hS hl c3
  have ra₀ : Q.IsRegularAlgebraicConjSelfDual := ⟨⟨_, s4.2.2.1⟩, s4.1⟩
  obtain ⟨L₀, ty₀, inn⟩ := T.inn P T.wt n l k B C S Z c₀ ι hn h2 hS A so s1 π₀ Q s2 s3 s4.2.1
  obtain ⟨w₀, s₀, fu₀⟩ := sq Q L₀ hf
  obtain ⟨σ₀, -, -, -, ⟨X₀, x1, x2⟩, u₀⟩ := jl Q ra₀ (s1 ▸ s4.2.2.1) s5
  obtain ⟨v1, vec⟩ := T.vec P dkv n l k B C S Z c ι hn h2 hS A so Pi p1 p3 p4
  obtain ⟨σ, a1, a2, a3, ⟨X, y1, y2⟩, u⟩ := jl Pi ra w0 v1
  obtain ⟨eq, he⟩ := (ae Pi ra w0).2 Q ra₀ (s1 ▸ s4.2.2.1) X X₀ y2 x2
  obtain ⟨L, T', ty, su, on, vec⟩ := vec d cp σ a1 a2 a3 hf
  obtain ⟨w, s, fu'⟩ := sq Pi (levelTwoOn T' fun u h => (su.2.1 u h).2) hf
  have nT : ∀ i, w i ∉ T' := fun i h => by simpa [levelTwoOn, h] using (fu'.1 i).2.2.1
  have fu : Full Z Pi L hf w s := ⟨fun i => ⟨(fu'.1 i).1, (fu'.1 i).2.1, su.2.2 _ (nT i), (fu'.1 i).2.2.2⟩, fu'.2⟩
  have f2 := T.fin2 n k B C S Z A hn h2 so te hf
  obtain ⟨X₁, hX₁⟩ := so.cl L₀
  obtain ⟨c₁, c10, hc₁⟩ := id L₀ hf X₁ hX₁
  obtain ⟨X₂, hX₂⟩ := so.cl L
  obtain ⟨c₂, -, hc₂⟩ := id L hf X₂ hX₂
  have t0 := (te L₀ hf).2.2 _ _ ty₀
  obtain ⟨g, hg, nv⟩ := T.spec2 n k B C S Z A hn h2 so cp te b N i₀ hf d fac X σ₀ σ (OccursIn.iso x1 eq he) y1
    L₀ w₀ s₀ _ fu₀.1 (u₀ _ _ _ fu₀) t0
    (fun i g hg y => (f2 L₀ ∅ _ _ (wtR A R) _ X₁ w₀ s₀ ty₀).1 i g hg y fu₀.1)
    (fun v => (T.fin n k B C S Z A hn h2 so te L₀ hf _ _ _ _ X₁ w₀ s₀ un ty₀ hX₁ fu₀.1).1
      (tr ▸ Seq.Van.congr (c := c₁⁻¹) _ t0 (fun m g => (te L₀ hf).2.1 w₀ s₀ m g fu₀.1)
        (fun g h => by simp only [hc₁ g h, inv_mul_cancel_left₀ c10]) v) (inn e R r3 hf w₀ s₀ fu₀))
    L T' w s _ _ ty su fu.1 nT (u _ _ _ fu) on (vec w s fu nT)
  obtain ⟨t1, vn⟩ := (f2 L T' _ _ (wtR A R) _ X₂ w s ty).2 un hX₂ su fu.1 nT g hg
  have hF : HasForm Z L (wtR A R) (tyS c ι) s := by_contra fun no => nv
    (Seq.Van.congr _ t1 (fun m g => (te L hf).2.1 w s m g fu.1) hc₂ (tr ▸ vn no))
  obtain ⟨π', b1, b2, b3, b4⟩ := T.out P ms T.smo T.wt n l k B C S Z c ι hn h2 hS A so wt lk c3 Pi p1 w0
    e R r1 L hf w s ty fu hF
  exact ⟨π', b1, b2, b3, fun u hu _ _ => ⟨_, Z.hyperspecial_level_inf_localUnitarySubgroup hu, b4 u hu (su.2.2 u fun h => (su.2.1 u h).1 hu)⟩⟩
end UnitaryTraceComparison
end
end
