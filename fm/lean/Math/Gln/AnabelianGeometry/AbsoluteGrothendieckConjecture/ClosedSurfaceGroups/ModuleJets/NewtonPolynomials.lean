import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.PolynomialDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.NewtonExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightFrames.AlgebraicIndependence

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions.Top
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem polynomial_of_commutative_of_dif_eq_zero {V : Subgroup F} (hVo : IsOpen (V : Set F)) (hP : ProP p V) {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
    {μ : V → List (Fin R) → ℤ_[p]} (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) :
    ∃ x : Fin R → V → ℂ_[p], (∀ i, isContinuousHomToCp p V (x i)) ∧ ∀ (j : ℕ) (g : V → ℂ_[p]), Continuous g →
      (∀ u v w : V, g (w * (u * v)) = g (w * (v * u))) → (∀ l : List V, l.length = j + 1 → dif l g = 0) →
      g ∈ polynomialFunctions₂ x (j + 1) := by
  classical
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  have hexp := fun j => ((MagnusCoordinates.magnusExpansion_holds₂ p V R b hP hb).2.2 μ hμ j).1
  let x : Fin R → V → ℂ_[p] := fun r v => padicIntToComplexPadic p (μ v [r])
  have hli : LinearIndependent ℂ_[p] x := by
    refine Fintype.linearIndependent_iff.2 fun t ht r => ?_
    have := congrFun ht (b r : V)
    simpa [x, Finset.sum_apply, hμ.2.2.2 r, wordSeriesOnePlusX, apply_ite] using this
  have hx : ∀ i, isContinuousHomToCp p V (x i) := fun r =>
    ⟨((AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont).comp (hμ.1 _), fun u v => by
      simp [x, hμ.2.2.1, wordSeriesMul, Finset.sum_range_succ, hμ.2.1, add_comm]⟩
  have hind := WeightFrameBasis.frame_alg_indep p x hx hli
  refine ⟨x, hx, fun j g hg hab hd => ?_⟩
  let P : Submodule ℂ_[p] (V → ℂ_[p]) :=
    { carrier := {g | Continuous g ∧ (∀ u v w : V, g (w * (u * v)) = g (w * (v * u))) ∧
        ∀ l : List V, l.length = j + 1 → dif l g = 0}
      zero_mem' := ⟨continuous_const, fun _ _ _ => rfl, fun l _ => by
        have := top_dif_smul p 0 l 0
        simp only [zero_mul] at this
        exact this⟩
      add_mem' := fun {f f'} h h' => ⟨h.1.add h'.1, fun u v w => by
        simp only [Pi.add_apply, h.2.1 u v w, h'.2.1 u v w], fun l hl => by
        have := top_dif_sub l f fun z => (-1) * f' z
        rw [top_dif_smul, h.2.2 l hl, h'.2.2 l hl, mul_zero, sub_zero] at this
        rw [← this]; congr 1; funext z; simp⟩
      smul_mem' := fun c f h => ⟨h.1.const_smul c, fun u v w => by
        simp only [Pi.smul_apply, h.2.1 u v w], fun l hl => by
        have := top_dif_smul p c l f
        rw [h.2.2 l hl, mul_zero] at this
        exact this⟩ }
  let I : ℕ → Type := fun R => {s : Fin R →₀ ℕ // s.degree < j + 1}
  have hfin : ∀ R, Finite (I R) := fun R => (Finsupp.finite_of_degree_lt (σ := Fin R) (j + 1)).to_subtype
  let wd : I R → List V := fun s => (Finsupp.toMultiset s.1).toList.map fun r => (b r : V)
  let E : P →ₗ[ℂ_[p]] (I R → ℂ_[p]) :=
    { toFun := fun f s => dif (wd s) f.1
      map_add' := fun f f' => funext fun s => by
        have := top_dif_sub (wd s) f.1 fun z => (-1) * f'.1 z
        rw [top_dif_smul] at this
        simp only [Pi.add_apply]
        rw [show dif (wd s) f.1 + dif (wd s) f'.1 = dif (wd s) f.1 - -1 * dif (wd s) f'.1 by ring, ← this]
        congr 1; funext z; simp
      map_smul' := fun c f => funext fun s => top_dif_smul p c (wd s) f.1 }
  have hE : Function.Injective E := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (funext fun v => ?_)
    have hab2 : ∀ a u v z, f.1 (a * (u * v) * z) = f.1 (a * (v * u) * z) := fun a u v z => by
      have h1 := f.2.2.1 (a * (u * v)) z 1
      have h2 := f.2.2.1 (a * (v * u)) z 1
      have h3 := f.2.2.1 u v (z * a)
      simp only [one_mul, mul_assoc] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    · rw [hexp j f.1 f.2.1 f.2.2.2 v]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hs : (Multiset.toFinsupp (s.1 : Multiset (Fin R))).degree < j + 1 := by
        rw [Finsupp.degree_eq_sum]
        simp only [Multiset.toFinsupp_apply]
        rw [Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), Multiset.coe_card]
        exact Nat.lt_succ_of_le s.2
      have h1 := congrFun hf ⟨_, hs⟩
      have h2 : (s.1.map fun r => (b r : V)).Perm (wd ⟨_, hs⟩) := List.Perm.map _ (by
        rw [← Multiset.coe_eq_coe]; simp)
      rw [top_dif_perm h2 f.1 hab2]
      exact mul_eq_zero_of_left h1 _
  let W := MvPolynomial.restrictSupport ℂ_[p] {s : Fin R →₀ ℕ | s.degree < j + 1}
  have hWQ : ∀ Φ : W, (fun v : V => MvPolynomial.eval (fun i => x i v) Φ.1) ∈ polynomialFunctions₂ x (j + 1) :=
    fun Φ => ⟨Φ.1, fun s hs => (MvPolynomial.mem_restrictSupport_iff _).1 Φ.2 hs, fun _ => rfl⟩
  let A : W →ₗ[ℂ_[p]] P :=
    { toFun := fun Φ => ⟨fun v : V => MvPolynomial.eval (fun i => x i v) Φ.1, continuous_of_mem_polynomialFunctions hx (hWQ Φ),
        fun u v w => by
          have : (fun i => x i (w * (u * v))) = fun i => x i (w * (v * u)) := funext fun i => by
            simp only [(hx i).2, add_comm (x i u)]
          simp only [this], Q_dif (fun i => (hx i).2) _ _ (hWQ Φ)⟩
      map_add' := fun Φ Φ' => Subtype.ext (funext fun v => by simp)
      map_smul' := fun c Φ => Subtype.ext (funext fun v => by simp) }
  have hA : Function.Injective A := (injective_iff_map_eq_zero _).2 fun Φ h =>
    Subtype.ext (hind _ fun v => congrFun (congrArg Subtype.val h) v)
  have := hfin R
  have hPf : FiniteDimensional ℂ_[p] P := Module.Finite.of_injective E hE
  have h1 : Module.finrank ℂ_[p] P ≤ Nat.card (I R) := by
    have := Fintype.ofFinite (I R)
    simpa using LinearMap.finrank_le_finrank_of_injective hE
  have h3 : Module.finrank ℂ_[p] W = Nat.card (I R) :=
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℂ_[p] _)
  have hWf : FiniteDimensional ℂ_[p] W := Module.Finite.of_injective A hA
  have hs : Function.Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hA) (by omega))).1 hA
  obtain ⟨Φ, hΦ⟩ := hs ⟨g, hg, hab, hd⟩
  have : g = fun v : V => MvPolynomial.eval (fun i => x i v) Φ.1 := (congrArg Subtype.val hΦ).symm
  rw [this]; exact hWQ Φ

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
