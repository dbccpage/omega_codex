import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.CurryingRingHom

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open MvPowerSeries MvPowerSeries.WithPiTopology

noncomputable section

theorem hom_ext_cont {R ι T : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    [CommRing T] [TopologicalSpace T] [T2Space T] (φ ψ : MvPowerSeries ι R →+* T)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hC : ∀ r : R, φ (C r) = ψ (C r))
    (hX : ∀ i : ι, φ (X i) = ψ (X i)) : φ = ψ := by
  have hP : φ.comp (MvPolynomial.coeToMvPowerSeries.ringHom) =
      ψ.comp (MvPolynomial.coeToMvPowerSeries.ringHom) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simpa using hC r
    · intro i; simpa using hX i
  have hEq := (denseRange_toMvPowerSeries (R := R) (σ := ι)).equalizer hφ hψ
    (funext fun P => by simpa using congrArg (fun h => h P) hP)
  ext1 f
  exact congrFun hEq f

theorem degree_le_order_prod_pow₂ {S τ : Type} [CommRing S] (b : τ → MvPowerSeries τ S)
    (hb : ∀ t : τ, constantCoeff (b t) = 0) (d : τ →₀ ℕ) :
    ((Finsupp.degree d : ℕ) : ℕ∞) ≤ (d.prod fun s n => b s ^ n).order := by
  classical
  refine le_trans ?_ (le_order_prod (fun s => b s ^ d s) d.support)
  show ((∑ i ∈ d.support, d i : ℕ) : ℕ∞) ≤ _
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun s _ => le_order_pow_of_constantCoeff_eq_zero _ (hb s)

theorem continuous_subst_of_constantCoeff_zero {S τ : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [Fintype τ] [DecidableEq τ] (b : τ → MvPowerSeries τ S)
    (hb : ∀ t : τ, constantCoeff (b t) = 0) :
    Continuous (subst b : MvPowerSeries τ S → MvPowerSeries τ S) := by
  have ha : HasSubst b := hasSubst_of_constantCoeff_zero hb
  apply continuous_pi
  intro e
  let N : τ →₀ ℕ := ∑ t : τ, Finsupp.single t (Finsupp.degree e)
  have hN : ∀ t : τ, N t = Finsupp.degree e := by
    intro t
    simp [N, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have key : ∀ F : MvPowerSeries τ S, subst b F e =
      ∑ d ∈ Finset.Iic N, coeff d F • coeff e (d.prod fun s n => b s ^ n) := by
    intro F
    have h1 := coeff_subst ha F e
    rw [show subst b F e = coeff e (subst b F) from rfl, h1]
    apply finsum_eq_sum_of_support_subset
    intro d hd
    simp only [Finset.coe_Iic, Set.mem_Iic]
    by_contra hdN
    apply hd
    show coeff d F • coeff e (d.prod fun s n => b s ^ n) = 0
    have : coeff e (d.prod fun s n => b s ^ n) = 0 := by
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ (degree_le_order_prod_pow₂ b hb d)
      rw [Finsupp.le_def] at hdN
      push Not at hdN
      obtain ⟨t, ht⟩ := hdN
      rw [hN] at ht
      have : d t ≤ Finsupp.degree d := by
        show d t ≤ ∑ i ∈ d.support, d i
        by_cases hts : t ∈ d.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hts
        · simp [Finsupp.notMem_support_iff.1 hts]
      exact_mod_cast lt_of_lt_of_le ht this
    rw [this, smul_zero]
  simp_rw [key]
  refine continuous_finsetSum _ fun d _ => ?_
  exact ((continuous_coeff S d).mul continuous_const)

end

end AbsoluteGrothendieck.TiltCurvesLeaf
