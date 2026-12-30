import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.PoincareDuality
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
theorem FiniteEtaleTraceDatum.nonempty' (Λ : Type) [CommRing Λ] {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)}
    (c : UnitarySimilitudeShimura.IntegralCorrespondence f) : Nonempty (FiniteEtaleTraceDatum Λ c) := by
  have := c.fe.1; have := c.fe.2
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (done Λ _)
  obtain ⟨τ, hτ, -⟩ := exists_isTr _ hφ
  exact ⟨⟨P, φ, τ, hφ, hτ⟩⟩
theorem wdU_levelCohomologyEquiv {X C : SmallScheme₂} (c a : C ⟶ X) [IsFinite c] [Etale c] (γ : X ⟶ X) (n i : ℕ) {P : D (ZMod (l ^ n)) X}
    {φ : DerivedArrowOver c 0 (done _ C) P} (hφ : φ.IsPush) {τ : DerivedArrowOver (𝟙 X) 0 (done _ X) P} (hτ : IsTr φ τ) (x : IntegralAdicCohomology l X i) :
    levelCohomologyEquiv X n i ((wdU c a γ i x).1 n) = ((trL hφ τ i ∘ₗ puL _ a i) ∘ₗ puL _ γ i) (levelCohomologyEquiv X n i (x.1 n)) := by
  rw [wdU, LinearMap.comp_apply, LinearMap.comp_apply, IntegralAdicCohomology.tr_apply, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply,
    levelCohomologyEquiv_tr _ _ _ hφ hτ, levelCohomologyEquiv_pull, levelCohomologyEquiv_pull, LinearMap.comp_apply, LinearMap.comp_apply]
theorem weilCohomology_lefschetz_trace_formula (k : Fld) [FiniteDimensional ℚ k] (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) {X : SmallScheme₂}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d : ℕ) (c : UnitarySimilitudeShimura.IntegralCorrespondence f) (s : UnitarySimilitudeShimura.Pts f v.toRes → UnitarySimilitudeShimura.Pts f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (φ : G)
    (hf : UnitarySimilitudeShimura.SP d f) (hl : (l : Zb) ∉ v.P) (hφ : IsFrob k v.P φ) (hs : ∀ z, v.Red (s z) z) : ∀ᶠ r in Filter.atTop,
      {z | c.cnt v (s z) (fun z' => v.Fr r z' z) ≠ 0}.Finite ∧
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i *
        LinearMap.trace ℚ_[l] _ ((W l).op c i * (W l).gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) i (φ⁻¹ ^ r)) =
      ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : ℚ_[l]) := by
  have := c.fe.1; have := c.fe.2
  filter_upwards [finiteLevel_lefschetz l k w v f d hf hl c s φ hφ hs] with r ⟨hfin, H⟩
  refine ⟨hfin, ?_⟩
  have cast : ∀ (R : Type) [CommRing R], ∑ᶠ z, (c.cnt v (s z) (fun z' => v.Fr r z' z) : R) =
      ((∑ᶠ z, c.cnt v (s z) (fun z' => v.Fr r z' z) : ℕ) : R) := fun R _ =>
    ((Nat.castAddMonoidHom R).map_finsum hfin).symm
  have T := fun n => (FiniteEtaleTraceDatum.nonempty' (ZMod (l ^ (n + 1))) c).some
  have key := trace_of_levels (l := l) (sp_pullback_snd_spm hf (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    (wdU (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₂ c.h₂) (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) c.c₁ c.h₁)
      (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)))
    (fun n i => (T n).op i ∘ₗ puL _ (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) ((φ⁻¹ ^ r : G) : Qb →+* Qb)) i)
    (fun n i x => wdU_levelCohomologyEquiv _ _ _ (n + 1) i (T n).push (T n).tr x)
    (4 * d + 4) (∑ᶠ z, c.cnt v (s z) (fun z' => v.Fr r z' z)) (fun n t ht ι _ a b σ h₁ h₂ =>
      (H _ (n + 1) (T n) t ht ι a b σ h₁ h₂).trans (by rw [cast]))
  refine Eq.trans ?_ (key.trans (cast _).symm)
  exact Finset.sum_congr rfl fun i _ => congrArg _ (wdU_trace _ _ _ i _ _ rfl rfl)
end EtaleCohomologyTheory
