import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.RankinSelberg.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankHypotheses

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2 GeneralLinearForms.Proofs₂.ForcedZerosRankinSelberg

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_char → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → MirabolicExpansion.CoefficientFourierRelation →
    MirabolicExpansion.CoefficientSatakeParameters → MirabolicExpansion.ProductOfCoefficientTowers → MirabolicExpansion.St_half → MirabolicExpansion.TowerCharacterTwist → RankinSelbergIntegrals.TranslateMeanProperties → RankinSelbergIntegrals.St_con3 → RankinSelbergIntegrals.PairIntegrandLocalFactors → ForcedZeros.St_gCh → ForcedZeros.St_gSupp → ForcedZeros.St_gLow → ForcedZeros.St_gGa →
    ForcedZeros.FirstFactorSphericalWhittaker → ForcedZeros.St_gFac → ForcedZeros.St_gTop → ForcedZeros.ContinuationOfFactoredIntegral → ForcedZeros.St_rs3 := by
  intro _ _ hbas hcmp hpsi _ _ hmat hco1 hco2 hco3 hco4 _ htowP hhalf htowM _ hcon3 hLocP hgCh hgSupp hgLow hgGa hgWhi hgFac hgTop hendV
    k _ _ _ m n d η' B φ' C₀ Ev hmn hd h2 hF hRL
  obtain ⟨J, iJ, κ, Bc, r₁, ϖ, hJ, hκ, hCv, hϖ, hsum⟩ := hRL.ex
  have pos := hd.pos
  have hκ0 : (0 : ℝ) ≤ ((n : ℝ) - m) / 2 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
    linarith
  have hmem' := h2.mem.1
  have hlev' : Lev Set.univ (d.M₁ * d.Mv) φ' := lev_univ' hcmp hd φ' h2.mem.2.1 h2.mem.2.2
  refine ⟨0, ((n : ℝ) - m) / 2 + m, by have : (1 : ℝ) ≤ m := by exact_mod_cast pos
                                       linarith, fun R hR => ?_⟩
  obtain ⟨εe, hεe0, _, hE⟩ := hendV k m (((n : ℝ) - m) / 2) R pos hκ0 hR
  have hW' := h2.w0
  obtain ⟨εc, hεc0, hC⟩ := PairIntegralEqualRank.close (hcmp k m) (co (-1) 0 φ') (PairIntegralEqualRank.co_cont hco1 _ _ _) (d.M₁ * d.Mv) (PairIntegralEqualRank.co_lev hco1 _ _ _ hlev') (dg d.t)
    (‖co (-1) 0 φ' (dg d.t)‖ / 4) (by have := norm_pos_iff.2 hW'; positivity)
  obtain ⟨c, hcε, hcc⟩ := hgCh k m n d (min εe εc) hd (lt_min hεe0 hεc0)
  have hSupp := hgSupp k m n d c hd hcc
  obtain ⟨ε', hε', hlow⟩ := hgLow k m n d c hd hcc
  obtain ⟨hgall, M₀, K, hga⟩ := hgGa k m n d c hd hcc
  obtain ⟨hkin, hWhi⟩ := hgWhi k m n d c hd hcc
  have hfac := hgFac k m n d c (co (-1) 0 φ') C₀ hd hcc hF
  obtain ⟨w, hwCu, hkey, CB, hdec⟩ := hgTop k m n d c hd hcc hmn
  have hvS : ({d.v} : Set (Pl k)) ⊆ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := fun x hx => by
    simp only [GivenVectorRankinSelbergData.PlacesWithChosenPlace, Finset.coe_insert]; exact Set.mem_insert_iff.2 (Or.inl hx)
  have h1c : IsChar (1 : (Ad k)ˣ →* ℂ) := isChar_one
  have hT := PairIntegralUnequalRank.tow hmat hco3 htowP hhalf htowM d.h w φ' 1 hwCu hmem'.1 h1c
  have hAA : ∀ p < m, PairIntegralUnequalRank.AA d.h w φ' 1 p = fun g => c.a d p g * co (-1) p φ' g := fun p hp => by
    funext g; unfold PairIntegralUnequalRank.AA; rw [hkey p hp g]; simp
  have hz0 : ∀ y : G k m, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ (0 + 1) y := fun y hy => ((hmat _ m).z0 y).2.2.1.1 (((hmat _ m).z0 y).2.1.2 hy)
  obtain ⟨hCB, hbd⟩ := PairIntegralUnequalRank.th_bd d.h w φ' 1 h1c CB 0 (fun g => by simpa using hdec g)
  obtain ⟨C3, hC3⟩ := hcon3 k m pos
  have hGw : HasAllGauges fun p (g : G k m) => co 1 p w (up d.h g) := fun p hp N => by
    obtain ⟨M', K', h⟩ := hgall p hp N
    have e : (fun g : G k m => co 1 p w (up d.h g)) = c.a d p := funext (hkey p hp)
    exact ⟨M', K', by show Ga p N M' K' (fun g : G k m => co 1 p w (up d.h g)); rw [e]; exact h⟩
  have hCont := hC3 (PairIntegralUnequalRank.AA d.h w φ' 1) (PairIntegralUnequalRank.RestrictedProductIntegrand d.h w φ' 1) _ _ (1 + (0 : ℝ) * I) hT
    (PairIntegralUnequalRank.hasAllGauges_mul_of_norm_le (Kb := ‖φ'‖) hGw fun p g => by rw [norm_mul, h1c.abs, mul_one]; exact PairIntegralUnequalRank.co_le hco1 _ _ _ _)
    (PairIntegralUnequalRank.rel hmat hco1 hco4 hmn pos w φ' 1 hwCu hmem'.1 h1c) (PairIntegralUnequalRank.th_meas hco1 d.h w φ' 1 h1c)
    (PairIntegralUnequalRank.th_inv hmat hco2 d.h w φ' 1 hwCu hmem'.1 h1c) (by positivity) hbd
  rw [hAA 0 pos] at hCont
  have hW0 : co 1 0 d.φ (dg d.t') ≠ 0 := hd.w0
  have hnz : c.a d 0 (dg d.t) ≠ 0 := by
    have := hlow 1 (L_c69.near_one _ hε'.le _)
    rw [mul_one] at this
    intro h0
    rw [h0, norm_zero] at this
    have h2 : 0 < ‖co 1 0 d.φ (dg d.t')‖ := norm_pos_iff.2 hW0
    linarith
  have hLoc := hLocP k m n d.h d.X d.η η' 1 d.PlacesWithChosenPlace d.A B d.t d.t' d.D (fun _ => 1) _ φ' pos hd.id hd.dif hWhi hmem'
    (by rw [hd.c1]; exact hd.base) (PairIntegralUnequalRank.base_res d.h hd.base) (fun x hx => ⟨characterAt_one x, hd.prod x hx, h2.prod x hx⟩) hnz hW'
  simp only [MonoidHom.one_apply, mul_one, one_mul] at hLoc
  have hbase := base_placesOver hd
  have hvSv : d.v ∈ placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := by rw [L_c69.placesOver_self₂]; simp [GivenVectorRankinSelbergData.PlacesWithChosenPlace]
  have hFm : FactoredIntegrandData d.v d.S d.t (min εe εc) ε' c.M (c.M ^ c.e) M₀ K (co 1 0 d.φ (dg d.t')) (c.a d 0) :=
    ⟨fun i => (hbase _).2.1 d.v hvSv, hga, hkin, hcε ▸ hSupp, hlow⟩
  have hm0 := hT.meas 0 pos
  have hi0 := hT.invariantZ 0 pos
  rw [hAA 0 pos] at hm0 hi0
  obtain ⟨B', hG⟩ := hE d.v d.S d.t (min εe εc) ε' ‖φ'‖ c.M (c.M ^ c.e) M₀ K (co 1 0 d.φ (dg d.t')) (1 + (0 : ℝ) * I) (c.a d 0) (co (-1) 0 φ')
    (co (-1) 0 φ' (dg d.t)) J κ C₀ Bc r₁ (fun x Y => eulerFactorPolynomial (ten (d.A x) (B x)) Y) Ev ϖ 0 _ hd.nv (min_le_left _ _) hε' hW0 hW' (by simp)
    (L_c69.isModulus_pow₂ hcc.compatibleChoice.md c.e) hFm (fun g => PairIntegralEqualRank.co_bd hco1 _ _ _ _)
    (fun σ hσ => hC d.S _ c.M σ (min_le_right _ _) (fun x hx => by
      rw [Units.val_mul, map_mul, norm_mul, hd.mdv.2.2 x (fun h => hd.nv (by rw [Set.mem_singleton_iff] at h; exact h ▸ hx)), mul_one]
      exact mle hcc x) hσ)
    (fun y g hy => PairIntegralEqualRank.co_lev hco1 (-1) 0 φ' hlev' y g (L_c69.near_univ hy fun x hx => by
      rw [Units.val_mul, map_mul, norm_mul, hd.md.2.2 x (fun h => hx (places_subset_enlarged_places h)), hd.mdv.2.2 x (fun h => hx (hvS h))]; simp))
    hm0 (fun y g hy => hi0 y g (hz0 y hy))
    (by
      intro y g hy
      show ‖c.a d 0 (y * g)‖ = ‖c.a d 0 g‖
      rw [← hkey 0 pos, ← hkey 0 pos]
      have := (PairIntegralUnequalRank.half_coefficients_cusp_upperBlock hhalf d.h w hwCu).unipotentEquivariant 0 pos y g (hz0 y hy)
      rw [this, norm_mul, (hpsi k).2.1, one_mul])
    hJ hκ hfac hCv hLoc hϖ hsum hCont
  exact ⟨B', PairIntegralEqualRank.good_mono hG le_rfl fun h => h rfl⟩

end GeneralLinearForms.Proofs₂.ForcedZeroRankinSelberg
