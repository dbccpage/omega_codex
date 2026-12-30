import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Lefschetz
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula

namespace AbsoluteGrothendieck.UniformWeights.CapU
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem finiteDimensional_continuousHom_of_free (V : Subgroup F) (hV : IsOpen (V : Set F)) {h : ℕ} (a : Fin h → V)
    (ha : FreeSys p V h a) : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p V) := by
  let L : ContinuousPadicComplexHoms p V →ₗ[ℂ_[p]] (Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : V → ℂ_[p]) (a i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free V hV a ha _ f.2 (fun i => congrFun hf i)
  exact Module.Finite.of_injective L hinj

theorem trace_pow_coprime_eq_of_free (N : Subgroup F) (hN : IsOpen (N : Set F)) {h : ℕ} (a : Fin h → N)
    (ha : FreeSys p N h a) (d : F) (hd : ∀ x ∈ N, d * x * d⁻¹ ∈ N)
    (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hc : CSpecC p N d c) (n k : ℕ) (hcn : c ^ p ^ n = 1)
    (hk : k.Coprime p) :
    LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (c ^ k) = LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) c := by
  classical
  let L : ContinuousPadicComplexHoms p N →ₗ[ℂ_[p]] (Fin h → ℂ_[p]) :=
    { toFun := fun f i => (f : N → ℂ_[p]) (a i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    exact AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_zero_of_free N hN a ha _ f.2 (fun i => congrFun hf i)
  choose l hl hlv using fun j : Fin h => AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p
    (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_free p ha) (fun i => if i = j then (1 : ℤ_[p]) else 0)
  let fj : Fin h → ContinuousPadicComplexHoms p N := fun j =>
    ⟨fun z => AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (l j z), AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.isHom_padicIntToPadicComplex_comp p N (l j) (hl j)⟩
  have hLf : ∀ j, L (fj j) = Pi.single j 1 := by
    intro j
    funext s
    show AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.padicIntToPadicComplex₅ p (l j ((a s : N) : F)) = (Pi.single j (1 : ℂ_[p]) : Fin h → ℂ_[p]) s
    rw [hlv j s, Pi.single_apply]
    split_ifs <;> simp
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin h)).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨fj j, by rw [hLf j, Pi.basisFun_apply]⟩
  let Le := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  refine trace_pow_eq_trace_of_coprime p Le c (fun i j => ?_) n k hcn hk
  refine ⟨((l j (d * ((a i : N) : F) * d⁻¹) : ℤ_[p]) : ℚ_[p]), ?_⟩
  have hfj : Le.symm (Pi.single j 1) = fj j := by
    rw [LinearEquiv.symm_apply_eq]
    exact (hLf j).symm
  rw [hfj]
  show (c (fj j) : N → ℂ_[p]) (a i) = _
  rw [hc (fj j) (a i) ⟨d * ((a i : N) : F) * d⁻¹, hd _ (a i).2⟩ rfl]
  rfl

end
end
end AbsoluteGrothendieck.UniformWeights.CapU
