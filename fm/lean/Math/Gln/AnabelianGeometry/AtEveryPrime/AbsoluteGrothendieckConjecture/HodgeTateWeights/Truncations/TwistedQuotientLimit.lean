import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.TwistedQuotientLimit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.Truncations.TwistedDifferenceQuotients

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {G : GaussField₂ p g} {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
  {hL : GaussFieldAbelConverse.GenOver G.FF L x0 F}

theorem twisted_difference_quotient_limit_eq_zero_atEveryPrime (hp3 : 2 ≤ p) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (G.ext hL)) (res : isometricAutFixing A.H →* A.U) (hio : A.io = G.io)
    (hres : GaussFieldAbelConverse.IsRes A res) (V : Subgroup (padicInertiaSubgroup p)) (hV : IsOpen (V : Set (padicInertiaSubgroup p))) (lam μ : G.CC)
    (hfix : ∀ σ : isometricAutFixing A.H, ((res σ : A.U) : padicInertiaSubgroup p) ∈ V → inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) = 1 →
      σ.1 lam = lam)
    (hlim : Tendsto (fun σ : isometricAutFixing A.H =>
      (G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p))) - 1)⁻¹ * (σ.1 lam - lam)) (twistedQuotientFilter A res V) (𝓝 μ)) :
    μ = 0 := by
  classical
  obtain ⟨-, -, -, -, hR⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p G.CC (G.ext hL) A
  obtain ⟨hkeep, hker, -, -, -, -⟩ := hR res hres
  obtain ⟨hAx1, -, -⟩ := GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂_atEveryPrime p G.CC (G.ext hL) A res hp3 hres
  obtain ⟨I, b, co, M, hb, hco, huniq⟩ := GaussFieldAbelConverse.completedExtensionIsCZero_holds₂ p G.CC (G.ext hL) A
  have := twistedQuotientFilter_neBot_atEveryPrime hp3 A res hres V hV
  have hC' : ∀ z, G.io z ∈ (G.ext hL).C' := fun z => (G.memIffMemRangeEmbedding _).2 ⟨z, rfl⟩
  have hCF : ∀ z, G.io z ∈ (G.ext hL).FF := fun z => by
    have h1 : G.io z ∈ (G.FF : Set G.CC) := by
      rw [G.FF_eq]; exact subset_closure (Subfield.subset_closure (Or.inl (hC' z)))
    show G.io z ∈ L
    rw [hL.2.2.2.2]
    exact Subfield.subset_closure (Or.inl h1)
  have hcont : ∀ σ : isometricAutFixing A.H, Continuous (σ.1 : G.CC → G.CC) := fun σ =>
    (AddMonoidHomClass.isometry_of_norm σ.1 σ.2.1).continuous
  have hres1 : ∀ τ : isometricAutFixing (G.ext hL).FF, res (GaussFieldAbelConverse.inc A τ) = 1 := fun τ =>
    (hker _).2 fun a ha => τ.2.2 a ha
  have hlamF : lam ∈ (G.ext hL).FF := hAx1 lam fun τ => by
    have := hfix (GaussFieldAbelConverse.inc A τ) (by rw [hres1 τ]; exact V.one_mem) (by rw [hres1 τ]; simp)
    exact this
  set q : isometricAutFixing A.H → G.CC := fun σ =>
    (G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p))) - 1)⁻¹ * (σ.1 lam - lam) with hq
  have hqF : ∀ σ, q σ ∈ (G.ext hL).FF := fun σ =>
    Subfield.mul_mem _ (Subfield.inv_mem _ (Subfield.sub_mem _ (hCF _) (Subfield.one_mem _)))
      (Subfield.sub_mem _ (hkeep σ lam hlamF) hlamF)
  have hμF : μ ∈ (G.ext hL).FF := hAx1 μ fun τ => by
    have hc : Continuous (τ.1 : G.CC → G.CC) := (AddMonoidHomClass.isometry_of_norm τ.1 τ.2.1).continuous
    have h1 : Tendsto (fun σ => τ.1 (q σ)) (twistedQuotientFilter A res V) (𝓝 (τ.1 μ)) := (hc.tendsto μ).comp hlim
    have h2 : (fun σ => τ.1 (q σ)) = q := funext fun σ => τ.2.2 _ (hqF σ)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hlim
  have hz : ∀ i, ∃ z, G.io z = co i lam := fun i => (G.memIffMemRangeEmbedding _).1 ((hco lam hlamF).1 i).1
  choose z hz using hz
  have hdd : ∀ i, ∃ d, G.io d = co i μ := fun i => (G.memIffMemRangeEmbedding _).1 ((hco μ hμF).1 i).1
  choose dd hdd using hdd
  have hσio : ∀ (σ : isometricAutFixing A.H) (a : ℂ_[p]), σ.1 (G.io a) = G.io ((res σ : padicInertiaSubgroup p) • a) :=
    fun σ a => by have := hres σ a; rwa [hio] at this
  have hsum : ∀ σ : isometricAutFixing A.H, HasSum (fun i => G.io ((res σ : padicInertiaSubgroup p) • z i) * b i) (σ.1 lam) := by
    intro σ
    have h1 := ((hco lam hlamF).2.1).map (σ.1 : G.CC ≃+* G.CC).toAddMonoidHom (hcont σ)
    have e : (fun i => G.io ((res σ : padicInertiaSubgroup p) • z i) * b i) =
        ((σ.1 : G.CC ≃+* G.CC).toAddMonoidHom ∘ fun i => co i lam * b i) := by
      funext i
      show _ = σ.1 (co i lam * b i)
      rw [map_mul, ← hz i, hσio, σ.2.2 _ (hb i).1]
    rw [e]
    exact h1
  have hcoσ : ∀ σ i, co i (σ.1 lam) = G.io ((res σ : padicInertiaSubgroup p) • z i) := fun σ i =>
    (huniq (σ.1 lam) _ (fun i => hC' _) (hsum σ) i).symm
  have hιsub : ∀ u : padicInertiaSubgroup p,
      G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p u)) - 1 = G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p u - 1)) := by
    intro u; rw [map_sub, map_sub, map_one, map_one]
  have hsumq : ∀ σ : isometricAutFixing A.H, HasSum (fun i => G.io (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) - 1))⁻¹ *
      ((res σ : padicInertiaSubgroup p) • z i - z i) - dd i) * b i) (q σ - μ) := by
    intro σ
    have h1 := ((hsum σ).sub (hco lam hlamF).2.1).mul_left
      (G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p))) - 1)⁻¹
    have h2 := h1.sub (hco μ hμF).2.1
    have e : (fun i => G.io (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) - 1))⁻¹ *
        ((res σ : padicInertiaSubgroup p) • z i - z i) - dd i) * b i) = fun i =>
        (G.io ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p))) - 1)⁻¹ *
          (G.io ((res σ : padicInertiaSubgroup p) • z i) * b i - co i lam * b i) - co i μ * b i := by
      funext i
      rw [← hz i, ← hdd i, hιsub, map_sub, map_mul, map_inv₀, map_sub G.io ((res σ : padicInertiaSubgroup p) • z i)]
      ring
    rw [e]
    exact h2
  have hcoq : ∀ σ i, co i (q σ - μ) = G.io (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) - 1))⁻¹ *
      ((res σ : padicInertiaSubgroup p) • z i - z i) - dd i) :=
    fun σ i => (huniq _ _ (fun i => hC' _) (hsumq σ) i).symm
  have hbd : ∀ σ i, ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (res σ : padicInertiaSubgroup p) - 1))⁻¹ *
      ((res σ : padicInertiaSubgroup p) • z i - z i) - dd i‖ ≤ M * ‖q σ - μ‖ := by
    intro σ i
    rw [← G.io_norm, ← hcoq σ i]
    exact ((hco _ (Subfield.sub_mem _ (hqF σ) hμF)).1 i).2
  have hHc : IsOpen ((V ⊓ restrictionRange A res : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hV.inter (restrictionRange_open A res hres)
  have hd0 : ∀ i, dd i = 0 := by
    intro i
    have hp : 2 ≤ p := by omega
    refine AbsoluteGrothendieck.DeterminantFactorization.SenWeights.diffQuotientLimitZero_of_two_le_atEveryPrime hp (V ⊓ restrictionRange A res) (z i) (dd i) hHc ?_ ?_
    · intro u hu hχ
      obtain ⟨σ, hσ⟩ := hu.2
      have hσ' : ((res σ : A.U) : padicInertiaSubgroup p) = u := hσ
      subst hσ'
      have h2 := hcoσ σ i
      rw [hfix σ hu.1 hχ, ← hz i] at h2
      exact (G.io.injective h2).symm
    · rw [Metric.tendsto_nhds] at hlim ⊢
      intro ε hε
      have hM1 : 0 < |M| + 1 := by positivity
      have h1 := hlim _ (div_pos hε hM1)
      simp only [twistedQuotientFilter] at h1
      rw [Filter.eventually_comap] at h1
      have hsub : {u | u ∈ V ⊓ restrictionRange A res ∧ inertiaCyclotomicCharVal p u ≠ 1} ⊆ {u | u ∈ V ∧ inertiaCyclotomicCharVal p u ≠ 1} :=
        fun u hu => ⟨hu.1.1, hu.2⟩
      have h2 := nhdsWithin_mono _ hsub h1
      filter_upwards [h2, self_mem_nhdsWithin] with u hu1 hu2
      obtain ⟨σ, hσ⟩ := hu2.1.2
      have hσ' : ((res σ : A.U) : padicInertiaSubgroup p) = u := hσ
      have h3 := hu1 σ hσ'
      rw [dist_eq_norm] at h3
      rw [dist_zero_right, norm_norm]
      subst hσ'
      have h4 := hbd σ i
      have h5 : M * ‖q σ - μ‖ ≤ |M| * ‖q σ - μ‖ := mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
      have h6 : |M| * ‖q σ - μ‖ ≤ |M| * (ε / (|M| + 1)) := mul_le_mul_of_nonneg_left h3.le (abs_nonneg M)
      have h7 : |M| * (ε / (|M| + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hM1]; nlinarith [abs_nonneg M]
      linarith
  have hco0 : ∀ i, co i μ = 0 := fun i => by rw [← hdd i, hd0 i, map_zero]
  have h1 := (hco μ hμF).2.1
  simp only [hco0, zero_mul] at h1
  exact h1.unique hasSum_zero

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
