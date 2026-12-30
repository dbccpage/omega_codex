import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.CovectorKernel
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.WeightVectorSpan
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coordCombination_sum {X I : Type} [Fintype I] {n : ℕ} (t : Fin n → ℂ_[p]) (c : Fin n → I → ℂ_[p])
    (ν : X → I → ℤ_[p]) : co p (∑ l, t l • c l) ν = ∑ l, t l • co p (c l) ν := by
  funext y
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_zero_of_coordCombination_eq_zero {X : Type} {m : ℕ} (ν : X → Fin m → ℤ_[p])
    (hs : Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν y l)) = ⊤)
    (e : Fin m → ℂ_[p]) (he : co p e ν = 0) : e = 0 := by
  let φ : (Fin m → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ l, e l • LinearMap.proj l
  have hφ : ∀ v, φ v = ∑ l, e l * v l := fun v => by simp [φ]
  have hle : Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν y l)) ≤
      LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    simpa [co] using congrFun he y
  rw [hs] at hle
  funext l
  have := hle (Submodule.mem_top (x := Pi.single l 1))
  rw [LinearMap.mem_ker, hφ] at this
  simpa [Pi.single_apply] using this

theorem co_wt {X I : Type} [Fintype I] [DecidableEq I] (a : padicInertiaSubgroup p → X → X)
    (H1 : Subgroup (padicInertiaSubgroup p)) (ν : X → I → ℤ_[p]) (B : padicInertiaSubgroup p → Matrix I I ℤ_[p])
    (hD : Dat p a H1 ν B) (k : ℤ) (c : I → ℂ_[p]) (σ : padicInertiaSubgroup p) (hσ : σ ∈ H1)
    (hc : ∀ j, ∑ i, c i * repMatrixComplexPadic p B σ i j = cyclotomicCharPow p σ k * (σ • c j)) (y : X) :
    co p c ν (a σ y) = cyclotomicCharPow p σ k * (σ • co p c ν y) := by
  have hf : ∀ x : ℤ_[p], σ • padicIntToComplexPadic p x = padicIntToComplexPadic p x := fun x =>
    AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) σ x
  calc co p c ν (a σ y) = ∑ i', (∑ i, c i * repMatrixComplexPadic p B σ i i') * padicIntToComplexPadic p (ν y i') := by
        simp only [co, hD.2.2 σ hσ y, padicIntToComplexPadic, repMatrixComplexPadic, map_sum, map_mul, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i', cyclotomicCharPow p σ k * (σ • c i') * padicIntToComplexPadic p (ν y i') := by simp only [hc]
    _ = cyclotomicCharPow p σ k * (σ • co p c ν y) := by
        have hs : ∀ x : ℂ_[p], σ • x = MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ x :=
          fun _ => rfl
        have hf' : ∀ x : ℤ_[p], MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (padicIntToComplexPadic p x) =
            padicIntToComplexPadic p x := hf
        simp only [co, hs, map_sum, map_mul, hf', Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_spanning_coordinates (hR : ReductionProperty p) {X : Type} (a : padicInertiaSubgroup p → X → X) (g : X → ℂ_[p])
    (hg : g ∈ Fn p a) :
    ∃ (m : ℕ) (H1 : Subgroup (padicInertiaSubgroup p)) (ν : X → Fin m → ℤ_[p])
      (B : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℤ_[p]) (d : Fin m → ℂ_[p]),
      Dat p a H1 ν B ∧
      Submodule.span ℂ_[p] (Set.range fun (y : X) (l : Fin m) => padicIntToComplexPadic p (ν y l)) = ⊤ ∧
      g = co p d ν := by
  obtain ⟨I, _, _, H1, ν0, B0, d0, hD0, rfl⟩ := hg
  obtain ⟨m, ν, B, L, hD, hL, -, hs⟩ := hR X I a H1 ν0 B0 hD0
  refine ⟨m, H1, ν, B, fun l => ∑ i, d0 i * padicIntToComplexPadic p (L i l), hD, hs, ?_⟩
  funext y
  simp only [co, hL, padicIntToComplexPadic, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
