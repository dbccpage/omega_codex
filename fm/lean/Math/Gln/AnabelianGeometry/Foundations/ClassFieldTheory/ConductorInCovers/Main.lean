import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ConductorInCovers.Descent
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius TwistingFormula IntegralDerivations FinitelyManyRamifiedPlaces Characters₂ SeparableExtension NormOfDivisor ConductorAscent ConductorDescent
theorem conductorInCovers_of_reciprocity (h1 : E1) (hI : FieldOfCoverExists) (hR : Rec) (hF : DifferentInCovers) : TameCoverNormBound := by
  intro l p _ ka K _ _ _ hB H U χ χ' s e n hl hU hs hχ hχ' hw he
  have E : LocalFrobeniusFacts p K := fun H hH => (h1 l p ka K hB H hH).2
  have R := rk hI hR hB E
  have A := ak hI hB E
  obtain ⟨hp, -, _, _, hK⟩ := id hB
  have k : LocalValuationFacts p K := ⟨lk hI hB, hF l p ka K hB, E, pk hK, fun s hs => by
    obtain ⟨v, hv⟩ := exists_place_eq_below (ka := ka) hs
    exact hv ▸ FunctionFieldResidues₂.fin (FunctionFieldLFunctionRoots.base_holds ka K hK) v⟩
  have := Fact.mk hp
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have hH : IsOpenGaloisSubgroup₂ H := Subgroup.isOpen_mono hl hU
  obtain ⟨V, oV, -, -, rV, -⟩ := ker hχ
  obtain ⟨V', oV', lV', -, rV', -⟩ := ker hχ'
  have oW : IsOpenGaloisSubgroup₂ (V ⊓ V') := oV.inter oV'
  obtain ⟨Y, hY, hr⟩ := ram k.P _ oW (k.L _ oW).1
  have r : ∀ Z, InertiaOff₂ (Z ∪ Y) ⊆ (V ⊓ V' : Subgroup (GK K)) := fun Z => (iz_antitone Set.subset_union_right).trans hr
  have r1 : ∀ Z, IsOpenKernelRepresentation H (InertiaOff₂ (Z ∪ Y)) (o1 χ) := fun Z => ⟨hχ.1, hχ.2.1, fun g _ h => rV.2 g (r Z h).1⟩
  have r2 : ∀ Z, IsOpenKernelRepresentation U (InertiaOff₂ (Z ∪ Y)) (o1 χ') := fun Z => ⟨hχ'.1, hχ'.2.1, fun g _ h => rV'.2 g (r Z h).2⟩
  have r3 : ∀ Z, H.carrier ∩ InertiaOff₂ (Z ∪ Y) ⊆ U := fun Z g h => lV' (r Z h.2).2
  have T := fun Z (hZ : Set.Finite Z) => ConductorAscent.tw k hU R hs (hZ.union hY) (isOpenKernelRepresentation_mono (r1 Z) hU hl le_rfl) (r2 Z) fun g a b => (hw g (hl a) b).2
  constructor
  · rintro ⟨-, Z, N, hZ, sZ, -, h⟩
    obtain ⟨M, hM⟩ := T Z hZ
    have := symbolTrivialNearOne_ascent k hH hU hl hs he (r3 Z) (r1 Z) (n := n) (N := N) fun y c a o b => h y c a o.1 fun s' t u v => ⟨o.2 s' t u v, fun w => b s' t u v (Or.inl w)⟩
    refine ⟨by omega, Z ∪ Y, M + U.index * (n + N), hZ.union hY, Or.inl sZ, r2 Z, fun y c a c0 b => ?_⟩
    have o : IsOrderFunction U y c := ⟨c0, fun s' t u v => (b s' t u v).1⟩
    have b' : IsNearOneOver U (Z ∪ Y) s _ _ y := fun s' t u v => (b s' t u v).2
    rw [hM y c a o (isNearOneOver_mono b' (by omega) (by omega)), this y c a o (isNearOneOver_mono b' le_rfl (by omega))]
  · rintro ⟨n1, Z, N, hZ, sZ, -, h⟩
    obtain ⟨M, hM⟩ := T Z hZ
    obtain ⟨N', h'⟩ := down k A hH hU hl (hZ.union hY) hs (Or.inl sZ) he (r3 Z) (r1 Z) (fun g a => (hw g a.1 a.2).1) (n := n) (N' := M + N)
      (fun y c a o b => (hM y c a o (isNearOneOver_mono b n1 (by omega))).symm.trans (h y c a o.1 fun s' t u v =>
        ⟨o.2 s' t u v, fun w => isNearOneOver_mono b le_rfl (Nat.le_add_left N M) s' t u v (Or.inl w)⟩)) R
    exact ⟨by omega, Z ∪ Y, N', hZ.union hY, Or.inl sZ, r1 Z, fun y c a c0 b => h' y c a ⟨c0, fun s' t u v => (b s' t u v).1⟩ fun s' t u v => (b s' t u v).2⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
