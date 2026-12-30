import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.TangentSpace

noncomputable section
namespace ArtinAllFieldsProofs.PrimeContainmentHeight
open PolarisedDeformation

variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

theorem kill [FiniteDimensional ℚ_[p] E] (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : FramedDeformation.OPt R) (J 𝔮 𝔮' : Ideal R.R) (D : ℕ)
    (hJ : FramedDeformation.TanLe J (D + 1) y) (h𝔮 : 𝔮.IsPrime) (h𝔮' : 𝔮'.IsPrime) (hJ𝔮 : J ≤ 𝔮) (hJ𝔮' : J ≤ 𝔮')
    (hy : 𝔮 ≤ RingHom.ker (FramedDeformation.OPt.pt y)) (hy' : 𝔮' ≤ RingHom.ker (FramedDeformation.OPt.pt y))
    (hh : ((D + 1 : ℕ) : ℕ∞) ≤ ((RingHom.ker (FramedDeformation.OPt.pt y)).map (Ideal.Quotient.mk 𝔮)).height) : 𝔮 ≤ 𝔮' := by
  have hk : ((D + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R 𝔮 :=
    (FramedDeformation.htPt_holds p E R 𝔮 (FramedDeformation.OPt.pt y) (D + 1) inferInstance h𝔮 hy).2 hh
  have hker : RingHom.ker (FramedDeformation.OPt.pt y) = RingHom.ker y := FramedDeformation.PointKernel.ker_pt y
  have hy0 : 𝔮 ≤ RingHom.ker y := hker ▸ hy
  have : IsNoetherianRing R.R := R.noeth
  set P : Ideal R.R := RingHom.ker (FramedDeformation.OPt.pt y) with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  intro a ha
  let L := Localization.AtPrime P
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  have hq0 : 𝔮'.map (algebraMap R.R L) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint P.primeCompl L _).2
      (Set.disjoint_left.2 fun x hx hx' => hx (hy' hx'))
  set Q := 𝔮'.map (algebraMap R.R L) with hQ
  suffices h : algebraMap R.R L a ∈ Q by
    have hc : Q.comap (algebraMap R.R L) = 𝔮' := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl L
      h𝔮' (Set.disjoint_left.2 fun x hx hx' => hx (hy' hx'))
    exact hc ▸ h
  have : Nontrivial (L ⧸ Q) := Ideal.Quotient.nontrivial_iff.2 hq0
  have : IsLocalRing (L ⧸ Q) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal (L ⧸ Q)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top, Ideal.mem_iInf]
  intro n
  let M : Ideal L := Q ⊔ IsLocalRing.maximalIdeal L ^ (n + 1)
  have hM : M ≤ IsLocalRing.maximalIdeal L :=
    sup_le (IsLocalRing.le_maximalIdeal hq0) (Ideal.pow_le_self n.succ_ne_zero)
  have hu : ∀ s : P.primeCompl, IsUnit (FramedDeformation.OPt.pt y (s : R.R)) := fun s =>
    IsUnit.mk0 _ fun h => s.2 h
  let φ : L →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p := IsLocalization.liftAlgHom (f := FramedDeformation.OPt.pt y) hu
  have hφ : RingHom.ker φ = IsLocalRing.maximalIdeal L := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)) ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    show φ (algebraMap R.R L x) = 0
    simpa [φ, hP, RingHom.mem_ker, IsLocalization.liftAlgHom_apply] using hx
  let π : L ⧸ M →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p := Ideal.Quotient.liftₐ M φ fun x hx => (hφ ▸ hM hx : x ∈ RingHom.ker φ)
  let ψ : R.R →ₐ[LocalLiftingRing.OE E] L ⧸ M := (Ideal.Quotient.mkₐ (LocalLiftingRing.OE E) M).comp (IsScalarTower.toAlgHom (LocalLiftingRing.OE E) R.R L)
  have hψ : π.comp ψ = FramedDeformation.OPt.pt y := by
    ext x
    show φ (algebraMap R.R L x) = _
    simp [φ, IsLocalization.liftAlgHom_apply]
  have hnil : IsNilpotent (RingHom.ker π) := by
    refine ⟨n + 1, ?_⟩
    have : RingHom.ker π ≤ (IsLocalRing.maximalIdeal L).map (Ideal.Quotient.mk M) := by
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ (hφ ▸ (hx : φ x = 0) : x ∈ IsLocalRing.maximalIdeal L)
    rw [Ideal.zero_eq_bot, eq_bot_iff]
    refine (Ideal.pow_right_mono this _).trans ?_
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro x hx
    exact Ideal.mem_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right hx))
  have hpu : IsUnit ((p : L ⧸ M)) := by
    have : IsUnit (algebraMap R.R L (p : R.R)) :=
      IsLocalization.map_units L (⟨(p : R.R), fun h => by
        have : (p : AutomorphyLiftingStatement.Ql p) = 0 := by simpa [hP, RingHom.mem_ker] using h
        exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this⟩ : P.primeCompl)
    simpa using this.map (Ideal.Quotient.mk M)
  have hJψ : J ≤ RingHom.ker ψ := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (hJ𝔮' hx)))
  have h0 := (FramedDeformation.smoothPointLift_holds FramedDeformation.htPt_holds p E R R J (AlgHom.id _ _) y 𝔮 J (D + 1) inferInstance h𝔮 hJ𝔮
    (le_of_eq (Ideal.map_id J)) hy0 hk (by simpa using hJ) (fun δ _ h => LinearMap.ext fun t => h t)
    (L ⧸ M) π hpu hnil).1 ψ hψ hJψ ha
  have h1 : algebraMap R.R L a ∈ M := Ideal.Quotient.eq_zero_iff_mem.1 h0
  have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk Q) h1
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at h2
  refine Ideal.pow_le_pow_right n.le_succ (Ideal.pow_right_mono ?_ _ h2)
  refine IsLocalRing.le_maximalIdeal fun h => ?_
  have := Ideal.comap_map_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal L)
  rw [h, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (IsLocalRing.le_maximalIdeal hq0)] at this
  exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top this.symm

end ArtinAllFieldsProofs.PrimeContainmentHeight
