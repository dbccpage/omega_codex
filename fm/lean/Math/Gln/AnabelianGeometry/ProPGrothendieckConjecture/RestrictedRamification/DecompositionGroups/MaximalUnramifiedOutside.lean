import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.InfinitelyManyConjugates

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem isoPreservesDecompositionGroups_of (jb : GroupTheoreticComparison) (tp : TransportAlongIsomorphism) (km : KummerRootsAndCocycles) (h1 : B1) (h0 : B0) (ro : FirstPlaceConditionHolds) (sx : SecondPlaceConditionHolds) (vs : ThirdPlaceConditionHolds) (lf : LF) (lp : FourthPlaceConditionHolds) (ox : DivisibleKernelConditionHolds) (ux : FifthPlaceConditionHolds) (tu : SixthPlaceConditionHolds) (cx : SeventhPlaceConditionHolds) : IsoPreservesDecompositionGroups := by
  have k : AA fun p m _ K M _ _ _ _ _ _ _ => (∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → IsPlaceWithInfiniteOrbit m K x) → DivisibleClassesConditions (cy p K M) {x : Ideal (𝓞 M) | IsPlaceOver₃ m x} {x | (p : 𝓞 M) ∈ x} := fun p m _ K M N _ _ _ _ _ _ _ _ _ _ a b c d e =>
    ⟨(km p m K M N a b c d).1, fun U u => ⟨h1 p m K M N a b c d e U u, h0 p m K M N a b c d e U u, ro p m K M N a b c d e U u, sx p m K M N a b c d e U u, vs p m K M N a b c d e U u, lf p m K M N a b c d e U u,
      lp p m K M N a b c d e U u, ox p m K M N a b c d e U u, ux p m K M N a b c d e U u, tu p m K M N a b c d e U u, cx p m K M N a b c d e U u⟩⟩
  rintro p m _ K M N _ _ _ _ _ _ _ _ _ _ a b c d _ m' _ L M' N' _ _ _ _ _ _ _ _ _ _ a' b' c' d' rfl e e' σ
  have : Pf (M ≃ₐ[K] M) := {}
  have : Pf (M' ≃ₐ[L] M') := {}
  let _ := MulAction.compHom (Ideal (𝓞 M)) σ.toMulEquiv.toMonoidHom
  obtain ⟨h, s, t⟩ := jb _ _ a _ _ _ _ _ _ _ _ (tp _ _ a _ _ σ _ _ _ (fun _ _ => rfl) (k _ m K M N a b c d e)) (k _ m' L M' N' a' b' c' d' e')
  exact ⟨DFunLike.congr_fun h, s, fun y => ⟨(t y).1, fun x => ((t y).2 x).trans Subgroup.ext_iff⟩⟩
def MaximalUnramifiedComparison : Prop := ForallUnramifiedSubfields fun p m _ K _ _ _ _ M => ForallUnramifiedSubfields fun q m' _ L _ _ _ _ M' => q = p → ∀ σ : (M' ≃ₐ[L] M') ≃ₜ* (M ≃ₐ[K] M),
  (∀ g, cy p K M (σ g) = cy p L M' g) ∧ ∃ s : {y : Ideal (𝓞 M') // IsPlaceOver₃ m' y} ≃ {x : Ideal (𝓞 M) // IsPlaceOver₃ m x}, ∀ y, ((p : 𝓞 M) ∈ (s y).1 ↔ (p : 𝓞 M') ∈ y.1) ∧
    ∀ x, x = s y ↔ ∀ g, σ g • x.1 = x.1 ↔ g • y.1 = y.1
variable (st : ST) (uc : MaximalUnramifiedClosed) (hc : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → NumberFieldCase₂.SolubleExtensionThreePlaces p)
include st uc hc
theorem maximalUnramifiedComparison_of_iso (tb : IsoPreservesDecompositionGroups) : MaximalUnramifiedComparison := by
  intro p m _ K N _ _ _ _ _ a b c M i q m' _ L N' _ _ _ _ _ a' b' c' M' i' e
  obtain ⟨_, d, f⟩ := uc p m K N a b c M i
  obtain ⟨_, d', f'⟩ := uc q m' L N' a' b' c' M' i'
  exact tb p m K M N a b c d q m' L M' N' a' b' c' d' e (fun x h => st p m K M N a b c d x h (.inr (f (hc p a)))) fun x h => st q m' L M' N' a' b' c' d' x h (.inr (f' (hc q a')))
theorem maximalUnramifiedClaim_holds : MM := fun q h a n => by
  have := Fact.mk h
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨_, d, f⟩ := uc q q ℚ (AlgebraicClosure ℚ) a dvd_rfl h.ne_zero _ (.inl rfl)
  obtain ⟨x, b, c⟩ := n q q ℚ _ (AlgebraicClosure ℚ) a dvd_rfl h.ne_zero d rfl
  exact c (st q q ℚ _ _ a dvd_rfl h.ne_zero d x b (.inr (f (hc q a))))
end ProPGrothendieck.RestrictedRamification.B
