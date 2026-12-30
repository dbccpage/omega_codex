import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.Main
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.OrdinaryFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.HidaParabolicFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Finiteness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K k : Type} [Field K] [NumberField K] [Field k] [CharP k p] [Algebra ℤ_[p] k] (X : Side p K) {A : Set (Pos K)}
  (hA : A = ∅ ∨ A = .univ)
include hA

theorem finite_homology_compactInduction {R : Type} [CommRing R] [IsNoetherianRing R] {S} (lev : IsLev p S) {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) {W : Rep.{0} R J} (sm : IsSmoothRep W)
    [Module.Finite R W] (i) : Module.Finite R (((chains X S (idRel N R S) A).obj ((compactInductionFunctor R S J).obj W)).homology i) :=
  ArtinAllFieldsProofs.NeatLevelResolution.finite_homology_chains_compactInduction X hA lev h i

theorem high_null (N s : ℕ) : ∃ b : ℕ, ∀ (R : Type) [CommRing R] [IsSt p R] S, IsLev p S → S.ncard ≤ s → ∀ V, IsMod S V → ∀ i < -(b : ℤ),
    ArtinAllFields.OperatorCalculus.RankAt (.id R) ((p : R) ^ b • 𝟙 ((chains X S (idRel N R S) A).obj V)) i 0 :=
  ArtinAllFieldsProofs.NeatLevelResolution.high_null_of X hA N s

theorem finite_par {B : Blk N M K} (le : B.V ⊆ wild p K) {J} (h : IsCompactOpenSubgroupAt B.V J) (i) :
    Module.Finite k (((chains X (wild p K) (parRel X (wild p K) 1 B) A).obj ((compactInductionFunctor k B.V J).obj (.trivial k J k))).homology i) := by
  have newPlaces_finite : (wild p K).Finite := by
    have hI : Ideal.span {((p : ℕ) : NumberField.RingOfIntegers K)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact (Ideal.finite_factors hI).subset fun v hv => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)
  have lev : IsLev p (wild p K) := ⟨newPlaces_finite, subset_rfl⟩
  exact ArtinAllFieldsProofs.NeatLevelResolution.finite_par_of' X hA (fun {J} hJ {W} sm fin i => by have := fin; exact finite_homology_compactInduction X hA lev hJ sm i) le h i

theorem finite_ord (i) : Module.Finite k ((functionChainComplex X (wild p K) (X.principalSeriesAt k (wild p K) (1 : Fin N → _ →* kˣ)) A).homology i) :=
  ArtinAllFieldsProofs.NeatLevelResolution.finite_ord_of X hA (fun hJ i => finite_par X hA (B := Par.noBlk N K) (Set.empty_subset _) hJ i) i

end ArtinAllFields.EF.Sh
