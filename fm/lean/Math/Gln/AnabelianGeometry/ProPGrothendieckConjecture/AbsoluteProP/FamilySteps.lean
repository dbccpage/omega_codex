import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial IntermediateField Filter Topology
open ProPGrothendieck.NodalCurveReduction (IsResidueMap₂)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint PreservesValuationSubring₃)
section
variable (p : ℕ) [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] [TopologicalSpace E]
def IsFinitelyGeneratedProP (Q : Subgroup E) : Prop := ProPResidual₃ p Q = ⊥ ∧ IsOpen ((CharacterKernelMod p Q).subgroupOf Q : Set Q)
def IsCenterFreeProPSubgroup (Q : Subgroup E) : Prop := IsFinitelyGeneratedProP p Q ∧ Q ⊓ centralizer Q = ⊥
def ProPTowerField (t : Ω) (f : K[X]) : Set Ω := {z | ∀ s ∈ PuncturedLineProPKernel p t f, s z = z}
def pb (B : Finset K) : K[X] := ∏ b ∈ B, (X - C b)
abbrev Au (K : Type) [Field K] : Type := RatFuncAlgebraicClosure₃ K ≃ₐ[K⟮tt K⟯] RatFuncAlgebraicClosure₃ K
abbrev mq (f : K[X]) : Au K →* GeometricProPGroup p f := QuotientGroup.mk' _
variable {p} (e : K →+* Qb p) (ι : Qb p →+* Ω) (j : (Ω ≃ₐ[L] Ω) →* E) (q : E →* G0 p)
def EmbeddedFieldGaloisGroup : Subgroup (G0 p) := fixingSubgroup _ (Set.range e)
def IsActionOnConstants : Prop := Continuous q ∧ (∀ x, x ∈ Set.range ι ↔ IsAlgebraic K x) ∧ (∀ c, ι (e c) = algebraMap K Ω c) ∧ (∀ s z, ι (q (j s) z) = s (ι z)) ∧ q.ker = (Ge L).map j ∧ q.range = EmbeddedFieldGaloisGroup e
def PlaceLiesOver₇ (K : Type) [Field K] [Algebra K Ω] (t : Ω) (x : Qb p) (V : ValuationSubring Ω) : Prop := IsPlaceTrivialOnConstants K V ∧ V.valuation (t - ι x) < 1
def IsPlaceSection {G : Subgroup (G0 p)} (V : ValuationSubring Ω) (s : G →* E) : Prop := Continuous s ∧ ∀ g, q (s g) = g ∧ ∃ a : Ω ≃ₐ[L] Ω, PreservesValuationSubring₃ a V ∧ j a = s g
def CarriesOuterAction {G : Subgroup (G0 p)} {M E' : Type} [Group M] [Group E'] (r : M →* E) (Q : Subgroup M) (s : G →* E) (q' : E' →* G0 p) (i : Q → q'.ker) : Prop :=
  ∀ g, ∃ y y', r y = s g ∧ q' y' = g ∧ ∀ u v : Q, v.1 = y * u * y⁻¹ → (i v).1 = y' * i u * y'⁻¹
end
def HyperbolicCurveGaloisComparison : Prop := ForAllHyperbolicCurves fun p _ K _ E _ _ _ _ _ _ _ j => ∀ e : K →ₐ[ℚ_[p]] Qb p, CompactSpace E ∧ TotallyDisconnectedSpace E ∧ IsOpen (EmbeddedFieldGaloisGroup e.toRingHom : Set (G0 p)) ∧ ∃ ι q, IsActionOnConstants e.toRingHom ι j q
def GaloisGroupStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  (j : (Ω ≃ₐ[L] Ω) →* E), p ≠ 2 → Nonempty (K →+* Qb p) → IsHyperbolicCurveProPGroup p j → IsCenterFreeProPSubgroup p ((Ge L).map j)
def OpenSubgroupGeneration : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ Q : Subgroup E, IsClosed (Q : Set E) → IsFinitelyGeneratedProP p Q → ∀ V ≤ Q, IsOpen (V.subgroupOf Q : Set Q) → ∀ n ≠ 0, IsOpen ((CharacterKernelMod n V).subgroupOf Q : Set Q)
def HallAutomorphismTheorem : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P] (H : Subgroup (MulAut P)), IsPGroup p P → (∀ h ∈ H, ∀ (f : P →* Multiplicative (ZMod p)) u, f (h u) = f u) → IsPGroup p H
def TrivialOnFrattiniQuotient : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ Q H : Subgroup E, Q.Normal → IsClosed (Q : Set E) → IsFinitelyGeneratedProP p Q → (∀ h ∈ H, ∀ u ∈ Q, h * u * h⁻¹ * u⁻¹ ∈ CharacterKernelMod p Q) → ProPResidual₃ p H ≤ centralizer Q
def EqualOuterActions : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [Pf E'] (G : Subgroup (G0 p)) (q : E →* G0 p) (q' : E' →* G0 p) (β : G ≃ₜ* G) (i : q.ker ≃ₜ* q'.ker), Continuous q → Continuous q' →
  q.range = G → q'.range = G → q.ker ⊓ centralizer q.ker = ⊥ → (∀ g : G, ∃ y y', q y = g ∧ q' y' = β g ∧ ∀ u v : q.ker, v.1 = y * u * y⁻¹ → (i v).1 = y' * i u * y'⁻¹) →
  ∃ z : E ≃ₜ* E', (∀ u : q.ker, z u = i u) ∧ ∀ y (g : G), q y = g → q' (z y) = β g
def RingHomPreservesConstants : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K], (∀ (F L : Type) [Field F] [Field L] [Algebra F L] (θ : K →+* L) c, (⊤ : IntermediateField F L).FG → IsAlgebraic F (θ c)) ∧
  ∀ (F : Type) [Field F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (θ : K →+* F) c, θ (algebraMap ℚ_[p] K c) = algebraMap ℚ_[p] F c
def AutomorphismFamilyExists : Prop := ForAllProfiniteGroups fun p _ E _ _ _ => ∀ q : E →* G0 p, Continuous q → IsOpen (q.range : Set (G0 p)) → IsCenterFreeProPSubgroup p q.ker → ∃ (Z : Set (E ≃ₜ* E)) (H : Subgroup E), ¬ Z.Countable ∧ IsClosed (H : Set E) ∧ q.ker ≤ H ∧
  (∀ z ∈ Z, ∀ u ∈ q.ker, z u = u) ∧ Z.Pairwise fun z z' => ∀ σ, (H.map (z : E →* E)).map q ≠ ((H.map (z' : E →* E)).map q).map (MulAut.conj σ).toMonoidHom
def ForAllPuncturedLines (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω], Ω → Finset K → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (t : Ω)
  (B : Finset K), p ≠ 2 → Nonempty (K →+* Qb p) → Transcendental K t → Algebra.IsAlgebraic K⟮t⟯ Ω → T p K Ω t B
def NormalClosedSubgroupCover : Prop := ForAllPuncturedLines fun p _ K _ _ _ _ t _ => ∀ f : K[X], f ≠ 0 → (PuncturedLineProPKernel p t f).Normal ∧ IsClosed (PuncturedLineProPKernel p t f).carrier ∧ ∃ C, Cv K⟮t⟯ C ∧ PuncturedLineProPKernel p t f = (MaxProPUnramifiedKernel K⟮t⟯ C p).map (Ge _).subtype
def ConstantBaseChange₂ : Prop := ForAllPuncturedLines fun p _ K Ω _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra K F] [Algebra F Ω] [IsScalarTower K F Ω] [Algebra.IsAlgebraic K F] f, ProPTowerField p t f = ProPTowerField p t (f.map (algebraMap K F))
def PuncturedLineFreeProP : Prop := ForAllPuncturedLines fun p _ K _ _ _ _ t B => ∃ a : B → Ge K⟮t⟯, ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : B → P,
  ∃! h : Ge K⟮t⟯ →* P, IsLocallyConstant h ∧ (PuncturedLineProPKernel p t (pb B)).subgroupOf _ ≤ h.ker ∧ h ∘ a = α
def LinearFactorRootsInTower : Prop := ForAllPuncturedLines fun p _ K Ω _ _ _ t B => ∀ n (ρ : B → Ω), (∀ b, ρ b ^ p ^ n = t - algebraMap K Ω b) → (∀ b, ρ b ∈ ProPTowerField p t (pb B)) ∧ ∀ h : Ge K⟮t⟯ →* Ω, IsLocallyConstant h → (PuncturedLineProPKernel p t (pb B)).subgroupOf _ ≤ h.ker →
  (∀ u, h u ^ p ^ n = 1) → ∃! i : B → ZMod (p ^ n), ∀ u, h u = ∏ b, (u.1 (ρ b) / ρ b) ^ (i b).val
def ForAllLineReductions (T : ∀ (K Ω K₀ Ω₀ : Type) [Field K] [Field Ω] [Algebra K Ω] [Field K₀] [Field Ω₀] [Algebra K₀ Ω₀], Ω → Ω₀ → ValuationSubring K → (K → K₀) → Set Ω → Set Ω₀ → Prop) : Prop :=
  ForAllPuncturedLines fun p _ K Ω _ _ _ t B => ForAllPuncturedLines fun p' _ K₀ Ω₀ _ _ _ t₀ B₀ => ∀ O π, p = p' → IsAlgClosed K → IsAlgClosed K₀ → IsResidueMap₂ O π → (∀ b ∈ B, b ∈ O) → Set.BijOn π B B₀ → B.Nonempty → T K Ω K₀ Ω₀ t t₀ O π (ProPTowerField p t (pb B)) (ProPTowerField p t₀ (pb B₀))
def G1 : Prop := ForAllLineReductions fun K Ω K₀ Ω₀ _ _ _ _ _ _ t t₀ O π _ _ => ∃ R r, LiesOverGaussPoint O t R ∧ IsResidueMap₂ R r ∧ r t = t₀ ∧ ∀ a ∈ O, r (algebraMap K Ω a) = algebraMap K₀ Ω₀ (π a)
def G2 : Prop := ForAllLineReductions fun K Ω _ _ _ _ _ _ _ _ t _ O _ M _ => ∀ R, LiesOverGaussPoint O t R → (∀ R', LiesOverGaussPoint O t R' → ∀ z ∈ M, z ∈ R ↔ z ∈ R') ∧ ∀ s : Ω ≃ₐ[K⟮t⟯] Ω, (∀ z ∈ M, z ∈ R → R.valuation (s z - z) < 1) → ∀ z ∈ M, s z = z
def ForAllGaussReductions (T : ∀ Ω₀ : Type, Set Ω₀ → Set Ω₀ → Prop) : Prop := ForAllLineReductions fun K Ω K₀ Ω₀ _ _ _ _ _ _ t t₀ O π M M₀ => ∀ R r, LiesOverGaussPoint O t R → IsResidueMap₂ R r → r t = t₀ → (∀ a ∈ O, r (algebraMap K Ω a) = algebraMap K₀ Ω₀ (π a)) → T Ω₀ (r '' (M ∩ R)) M₀
def G3 : Prop := ForAllGaussReductions fun _ A B => A ⊆ B
def G4 : Prop := ForAllGaussReductions fun _ A B => A = B
def ForAllPuncturedBaseLines (T : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (S : Finset k), (k →+* Qb p) → (Qb p →+* RatFuncAlgebraicClosure₃ k) → (GeometricProPGroup p (pb S) →* G0 p) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] (S : Finset k) (e : k →ₐ[ℚ_[p]] Qb p) ι q, p ≠ 2 → 2 ≤ S.card → IsActionOnConstants e.toRingHom ι (mq p (pb S)) q → T p k S e.toRingHom ι q
def PlaceSectionsExist : Prop := ForAllPuncturedBaseLines fun p _ k _ S e ι q => ∀ x, (∃ V, PlaceLiesOver₇ ι k (tt k) x V) ∧ ∀ V, ∀ G ≤ EmbeddedFieldGaloisGroup e, x ∉ e '' S → PlaceLiesOver₇ ι k (tt k) x V → IsFixedBySubgroup₅ G x → ∃ s : G →* _, IsPlaceSection (mq p _) q V s ∧ ∀ (a : Au k) (g : G), PreservesValuationSubring₃ a V → q (mq p _ a) = g → mq p _ a = s g
def KummerCocyclesExist : Prop := ForAllPuncturedBaseLines fun p _ k _ S e ι q => ProjectiveWithCharacterBasis q.ker p ∧ ∃ κ : S → ℕ → _, Ba q.ker κ ∧ ∀ a n, IsCrossedMap₂ q (κ a n) ∧ (∀ y, κ a n y ^ p ^ n = 1) ∧ ∀ x V (G : Subgroup (G0 p)) (s : G →* _), x ∉ e '' S → PlaceLiesOver₇ ι k (tt k) x V → IsPlaceSection (G := G) (mq p _) q V s →
  ∃ α : (Qb p)ˣ, α.1 ^ p ^ n = x - e a ∧ ∀ g, κ a n (s g) = g • α / α
def SectionsWithEqualNorms : Prop := ForAllGeneratedOvergroups fun p _ G D _ => ∀ (E S : Type) [Group E] [TopologicalSpace E] [Pf E] [Fintype S] (q : E →* G0 p) (κ : S → ℕ → E → (Qb p)ˣ) (R : (G →* E) → (S → Qb p) → Prop) s x, Continuous q → q.range = D → IsCenterFreeProPSubgroup p q.ker →
  ProjectiveWithCharacterBasis q.ker p → Ba q.ker κ → (∀ a n, IsCrossedMap₂ q (κ a n) ∧ ∀ y, κ a n y ^ p ^ n = 1) → (∀ s x, R s x ↔ Continuous s ∧ (∀ g, q (s g) = g) ∧ ∀ a n, ∃ α : (Qb p)ˣ, α.1 ^ p ^ n = x a ∧ ∀ g, κ a n (s g) = g • α / α) → R s x →
  (∀ (i : S → ℕ) y r, IsFixedBySubgroup₅ G y → IsFixedBySubgroup₅ D r → ∏ a, x a ^ i a = y ^ p * r → ∀ a, p ∣ i a) → ∃ U : OpenNormalSubgroup E, ∀ s' x', R s' x' → (∀ g, s' g * (s g)⁻¹ ∈ U) → (∀ a, nm G D (x' a) = nm G D (x a)) →
    ∃ β : G ≃ₜ* G, ∀ g, s (β g) * (s' g)⁻¹ ∈ ProPResidual₃ p ((RootsOfUnityFixer p p).comap q)
def NearbyPointSections : Prop := ForAllPuncturedBaseLines fun p _ k _ _ e ι q => ∀ G ≤ EmbeddedFieldGaloisGroup e, IsOpen (G : Set (G0 p)) → ∀ x V (H : Subgroup (Au k)), IsFixedBySubgroup₅ G x → PlaceLiesOver₇ ι k (tt k) x V → IsOpen (H : Set (Au k)) → (∀ a : Au k, PreservesValuationSubring₃ a V → q (mq p _ a) ∈ G → a ∈ H) →
  ∀ᶠ x' in 𝓝 x, IsFixedBySubgroup₅ G x' → ∃ V', PlaceLiesOver₇ ι k (tt k) x' V' ∧ ∀ a : Au k, PreservesValuationSubring₃ a V' → q (mq p _ a) ∈ G → a ∈ H
def GenericCurveFibreStatement {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {S : Finset k} (e : k →+* Qb p) (ι : Qb p →+* RatFuncAlgebraicClosure₃ k) {M : Type} [Group M] [TopologicalSpace M] (Q : Subgroup M)
    (T : ∀ (E : Type) [Group E] (q' : E →* G0 p), ValuationSubring (RatFuncAlgebraicClosure₃ k) → (Q → q'.ker) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (e' : K →+* Qb p) x V ι' q', e'.comp (algebraMap k K) = e → e' x ∉ e '' S → PlaceLiesOver₇ ι k (tt k) (e' x) V → IsActionOnConstants e' ι' (mq p (cv S x)) q' → ∃ i : Q ≃ₜ* q'.ker, T _ q' V i
def GenericCurveGroupExists : Prop := ForAllPuncturedBaseLines fun p _ k _ S e ι q => ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (_ : Pf M) (π : M →* Au k), Continuous π ∧ Function.Surjective π ∧ IsCenterFreeProPSubgroup p π.ker ∧
  (∀ h, q (mq p _ (π h)) ∈ RootsOfUnityFixer p p → ∀ u ∈ π.ker, h * u * h⁻¹ * u⁻¹ ∈ CharacterKernelMod p π.ker) ∧ GenericCurveFibreStatement (S := S) e ι π.ker fun _ _ q' V i => ∀ y, PreservesValuationSubring₃ (π y) V → q (mq p _ (π y)) ∈ q'.range →
    ∃ y', q' y' = q (mq p _ (π y)) ∧ ∀ u v : π.ker, v.1 = y * u * y⁻¹ → (i v).1 = y' * i u * y'⁻¹
def CurveFamilyGroupExists : Prop := ForAllPuncturedBaseLines fun p _ _ _ S e ι q => ∃ (M : Type) (_ : Group M) (_ : TopologicalSpace M) (r : M →* GeometricProPGroup p (pb S)) (Q : Subgroup M), Q.Normal ∧
  (ProPResidual₃ p ((RootsOfUnityFixer p p).comap q)).comap r ≤ Q ⊔ centralizer Q ∧ GenericCurveFibreStatement (S := S) e ι Q fun _ _ q' V i => ∀ (G : Subgroup (G0 p)) (s : G →* _), G = q'.range → IsPlaceSection (G := G) (mq p _) q V s → CarriesOuterAction r Q s q' i
def DisjointFieldsAndGroups : Prop := ForAllPadicFields fun p _ K _ _ => ∀ (k : Type) [Field k] [Algebra ℚ_[p] k] [Algebra k K] [IsScalarTower ℚ_[p] k K] (e : K →ₐ[ℚ_[p]] Qb p) G D, G = EmbeddedFieldGaloisGroup e.toRingHom → D = EmbeddedFieldGaloisGroup (e.toRingHom.comp (algebraMap k K)) →
  Continuous e ∧ (∀ z, (IsFixedBySubgroup₅ G z ↔ z ∈ Set.range e) ∧ (IsFixedBySubgroup₅ D z ↔ ∃ r, e (algebraMap k K r) = z)) ∧ (∀ y, nm G D (e y) = e (algebraMap k K (Algebra.norm k y))) ∧ (IsCyclotomicDisjointPrimeToP p K k → G ⊔ ProPResidual₃ p (D ⊓ RootsOfUnityFixer p p) = D)
def UnitPointExistsUnder (T : ∀ (_ : ℕ) (K : Type) [NormedField K], Prop) : Prop := ForAllPadicFields fun p _ K _ _ => ¬ p ∣ Module.finrank ℚ_[p] K → 3 ≤ Module.finrank ℚ_[p] K → T p K →
  ∃ x : K, ‖x‖ = 1 ∧ ‖x - 1‖ = 1 ∧ ∀ (i j : ℕ) (y : K) (r : ℚ_[p]), ‖r‖ = 1 → x ^ i * (x - 1) ^ j = y ^ p * algebraMap _ K r → p ∣ i ∧ p ∣ j
def E1 : Prop := UnitPointExistsUnder fun p K _ => ∃ z : K, ‖(p : K)‖ < ‖z‖ ∧ ‖z‖ < 1
def E2 : Prop := UnitPointExistsUnder fun p K _ => ¬ ∃ z : K, ‖(p : K)‖ < ‖z‖ ∧ ‖z‖ < 1
open scoped Classical in
def FullPointExists : Prop := ForAllPadicFields fun p _ K _ _ => ¬ p ∣ Module.finrank ℚ_[p] K → 3 ≤ Module.finrank ℚ_[p] K → ∃ x : K, IsFullPoint p ({0, 1} : Finset ℚ_[p]) x
def NormFibreNearPoint : Prop := ForAllPadicFields fun p _ K _ _ => 3 ≤ Module.finrank ℚ_[p] K → ∀ x ∉ Set.range (algebraMap ℚ_[p] K), ∀ U ∈ 𝓝 x,
  ¬ {y ∈ U | Algebra.norm ℚ_[p] y = Algebra.norm ℚ_[p] x ∧ Algebra.norm ℚ_[p] (y - 1) = Algebra.norm ℚ_[p] (x - 1)}.Countable
def IsomorphicPuncturedLines : Prop := ForAllPadicFields fun _ _ K _ _ => ∀ x : K, {y : K | Nonempty (Localization.Away (X * (X - 1) * (X - C x)) ≃+* Localization.Away (X * (X - 1) * (X - C y)))}.Countable
def M1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] (f : K[X]) (a b : K), p ≠ 2 → Nonempty (K →+* Qb p) → f ≠ 0 → a ≠ b → f.IsRoot a → f.IsRoot b → Pf (GeometricProPGroup p f) ∧ IsHyperbolicCurveProPGroup p (mq p f)
def OfG : Prop := (BU → OpenSubgroupGeneration ∧ (OpenSubgroupGeneration → HallAutomorphismTheorem → TrivialOnFrattiniQuotient) ∧ GaloisGroupStatement) ∧ (L2 → L5 → RingHomPreservesConstants) ∧ (L1 → BU → ScalingAutomorphismsExist → TrivialOnFrattiniQuotient → EqualOuterActions → AutomorphismFamilyExists) ∧ (HyperbolicCurveGaloisComparison → GaloisGroupStatement → RingHomPreservesConstants → AutomorphismFamilyExists → A1 ∧ GroupDeterminesNeitherField) ∧ (NormalClosedSubgroupCover → ConstantBaseChange₂ ∧ PuncturedLineFreeProP ∧ PlaceSectionsExist) ∧ (NormalClosedSubgroupCover → PuncturedLineFreeProP → LinearFactorRootsInTower) ∧ (NormalClosedSubgroupCover → PuncturedLineFreeProP → M1) ∧ (NormalClosedSubgroupCover → G2 ∧ (G2 → G3) ∧ (PuncturedLineFreeProP → G2 → G3 → G4)) ∧
  (NormalClosedSubgroupCover → PuncturedLineFreeProP → LinearFactorRootsInTower → KummerCocyclesExist) ∧ (L1 → BU → O2 → LiftingObstruction → OpenSubgroupGeneration → TrivialOnFrattiniQuotient → SectionsWithEqualNorms) ∧ (NormalClosedSubgroupCover → M1 → GaloisGroupStatement → ConstantBaseChange₂ → LinearFactorRootsInTower → G1 → G2 → G4 → GenericCurveGroupExists) ∧ (L1 → BU → NormalClosedSubgroupCover → M1 → HyperbolicCurveGaloisComparison → TrivialOnFrattiniQuotient → GenericCurveGroupExists → CurveFamilyGroupExists) ∧ (BU → DisjointFieldsAndGroups) ∧
  (M1 → HyperbolicCurveGaloisComparison → GaloisGroupStatement → EqualOuterActions → PlaceSectionsExist → KummerCocyclesExist → SectionsWithEqualNorms → NearbyPointSections → CurveFamilyGroupExists → DisjointFieldsAndGroups → IsomorphicGroupsOfEqualNorms) ∧ (E1 → E2 → FullPointExists) ∧ (RingHomPreservesConstants → IsomorphicPuncturedLines) ∧ (IsomorphicGroupsOfEqualNorms → FullPointExists → NormFibreNearPoint → IsomorphicPuncturedLines → UncountableFourPuncturedLines) ∧ (L3 → M1 → FullPointExists → MM)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
