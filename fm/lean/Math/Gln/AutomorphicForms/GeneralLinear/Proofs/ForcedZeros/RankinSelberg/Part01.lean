import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.VectorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.WhittakerFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.EqualRankCore
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.EqualRankLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.PairingIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZerosRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2 GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem isChar_one : IsChar (1 : (Ad k)ˣ →* ℂ) := ⟨continuous_const, fun z => by simp, fun x => rfl⟩
theorem characterAt_one (v : Pl k) : IsUnramifiedWithValueAt (1 : (Ad k)ˣ →* ℂ) v 1 := fun t j _ => by simp

theorem lev_univ' (hC : St_cmp) {m : ℕ} {d : GivenVectorRankinSelbergData k m n} (hd : d.Ok) (w : AdelicBoundedContinuous k m) (h1 : Lev {d.v}ᶜ d.M₁ w) (h2 : Lev {d.v} d.Mv w) :
    Lev Set.univ (d.M₁ * d.Mv) w := by
  refine (hC k m).lev Set.univ _ w w.continuous fun u _ => ?_
  intro y g hy
  by_cases hu : u = d.v
  · subst hu
    exact h2 y g (ForcedZeros_Lib_g2.near_mono hy subset_rfl (nmul_le_right _ _ hd.md.2.1))
  · exact h1 y g (ForcedZeros_Lib_g2.near_mono hy (fun x hx => by
      rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hu) (nmul_le_left _ _ hd.mdv.2.1))

theorem main : ReductionTheory.St_sl → NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_char → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero →
    MirabolicExpansion.CoefficientSatakeParameters → MirabolicExpansion.ProductOfCoefficientTowers → MirabolicExpansion.St_half → MirabolicExpansion.TowerCharacterTwist → RankinSelbergIntegrals.TranslateMeanProperties → RankinSelbergIntegrals.St_con1 → RankinSelbergIntegrals.PairIntegrandLocalFactors → ForcedZeros.St_gCh → ForcedZeros.St_gSupp → ForcedZeros.St_gLow → ForcedZeros.St_gGa →
    ForcedZeros.FirstFactorSphericalWhittaker → ForcedZeros.St_gFac → ForcedZeros.ContinuationOfFactoredIntegral → ForcedZeros.St_rs1 := by
  intro hsl _ _ hbas hcmp hpsi hchar hln hmat hco1 _ hco3 _ htowP hhalf _ hfmT hcon1 hLocP hgCh hgSupp hgLow hgGa hgWhi hgFac hendV
    k _ _ _ n d η' B φ' C₀ Ev hd h2 hF hRL
  obtain ⟨J, iJ, κ, Bc, r₁, ϖ, hJ, hκ, hCv, hϖ, hsum⟩ := hRL.ex
  have pos := hd.pos
  have hXι := hd.id
  have hXc := hd.c1
  have htt : d.t = d.t' := funext fun i => rfl
  have hmem' := h2.mem.1
  have hlev' : Lev Set.univ (d.M₁ * d.Mv) φ' := lev_univ' hcmp hd φ' h2.mem.2.1 h2.mem.2.2
  obtain ⟨u1, hu1⟩ := (hchar k).2 d.η hd.ch
  obtain ⟨u2, hu2⟩ := (hchar k).2 η' h2.ch
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have hu : ∀ y : ℝ, d.η (zr k y) * η' (zr k y) = exp (-(n * ((u1 + u2) / n : ℝ) * y) * I) := by
    intro y
    rw [hu1, hu2, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  refine ⟨(u1 + u2) / n, 0 + n, by have : (1 : ℝ) ≤ n := by exact_mod_cast pos
                                   linarith, fun R hR => ?_⟩
  set u : ℝ := (u1 + u2) / n with hudef
  obtain ⟨εe, hεe0, _, hE⟩ := hendV k n 0 R pos le_rfl hR
  have hW' := h2.w0
  obtain ⟨εc, hεc0, hC⟩ := PairIntegralEqualRank.close (hcmp k n) (co (-1) 0 φ') (PairIntegralEqualRank.co_cont hco1 _ _ _) (d.M₁ * d.Mv) (PairIntegralEqualRank.co_lev hco1 _ _ _ hlev') (dg d.t)
    (‖co (-1) 0 φ' (dg d.t)‖ / 4) (by have := norm_pos_iff.2 hW'; positivity)
  obtain ⟨c, hcε, hcc⟩ := hgCh k n n d (min εe εc) hd (lt_min hεe0 hεc0)
  have hSupp := hgSupp k n n d c hd hcc
  obtain ⟨ε', hε', hlow⟩ := hgLow k n n d c hd hcc
  obtain ⟨hgall, M₀, K, hga⟩ := hgGa k n n d c hd hcc
  obtain ⟨hkin, hWhi⟩ := hgWhi k n n d c hd hcc
  have hfac := hgFac k n n d c (co (-1) 0 φ') C₀ hd hcc hF
  have hP : c.P = cut (c.M ^ c.e * d.Mv) := by
    rcases hcc.cs with ⟨_, _, h, _⟩ | ⟨h, _⟩
    · exact h
    · omega
  have hvS : ({d.v} : Set (Pl k)) ⊆ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := fun w hw => by
    simp only [GivenVectorRankinSelbergData.PlacesWithChosenPlace, Finset.coe_insert]; exact Set.mem_insert_iff.2 (Or.inl hw)
  have hMe : IsModulus₂ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) (c.M ^ c.e * d.Mv) :=
    isModulus_mul (SphericalWhittakerFactor.modulus_mono₅ (isModulus_pow₂ hcc.compatibleChoice.md c.e) places_subset_enlarged_places) (SphericalWhittakerFactor.modulus_mono₅ hd.mdv hvS)
  have FT := hfmT k k n d.X.toExt d.PlacesWithChosenPlace (c.M ^ c.e) c.T (SphericalWhittakerFactor.mean_mono hcc.kf.1 places_subset_enlarged_places)
  have hcard : ∀ w ∉ placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)), (d.A w).card = n := fun w hw =>
    ((hd.mem _ hd.phi.1).1.2.2 w (by rwa [placesOver_self₂] at hw)).1
  have hTin : ∀ w ∈ d.V, In d.η ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) d.A (c.T w) := fun w hw => by
    have := FT.2.2.2.2.1 d.η d.A w hcard (by rw [placesOver_self₂]; exact (hd.mem _ hw).1)
    rwa [placesOver_self₂] at this
  set Φ : (Fin n → Ad k) → AdelicBoundedContinuous k n := fun x => if cut (c.M ^ c.e * d.Mv) x then c.T (c.vv (pinf ∘ x)) else 0 with hΦdef
  have ha : c.a d = fun p g => co 1 p (Φ (lastRow₄ g)) g := by
    funext p g
    show cutoffFirstFactor d.X d.h c.T c.vv (tau n d.t') c.P p g = _
    unfold cutoffFirstFactor
    rw [EqualRankTestFamily.tau_n (hmat _ n), mul_one, hP, hXc, j_id hmat d.X.toExt hXι, hΦdef]
    by_cases hc : cut (c.M ^ c.e * d.Mv) (lastRow₄ g)
    · simp only [if_pos hc]
    · simp only [if_neg hc]; rw [EqualRankTestFamily.co_zero (hco1 k n 1)]; rfl
  have ha0 : c.a d 0 = fun g => co 1 0 (Φ (lastRow₄ g)) g := congrFun ha 0
  have hΦc : Continuous Φ := by
    have hc0 := EqualRankTestFamily.cut_clopen (n := n) (hbas k) (c.M ^ c.e * d.Mv)
    refine continuous_if (fun a ha' => by rw [hc0.frontier_eq] at ha'; exact absurd ha' (Set.notMem_empty a)) ?_
      continuousOn_const
    exact (c.T.continuous.comp (hcc.ki.diff.continuous.comp (continuous_pi fun i => (hbas k).cont.1.comp (continuous_apply i)))).continuousOn
  have hΦcu : ∀ x, IsCuspidalFunction₂ (Φ x) := fun x => by
    rw [hΦdef]
    show IsCuspidalFunction₂ ((if cut (c.M ^ c.e * d.Mv) x then c.T (c.vv (pinf ∘ x)) else 0 : AdelicBoundedContinuous k n) : G k n → ℂ)
    split_ifs
    · exact (hTin _ (hcc.ki.mem _).1).1
    · exact EqualRankTestFamily.cuspidal_zero
  have hHa : Half 1 fun (p : ℕ) (g : G k n) => co 1 p (Φ (lastRow₄ g)) g := by
    have := hhalf k n n le_rfl 1 Φ hΦc (fun x => (hΦcu x).1)
    simpa only [(hmat _ n).reductionTheoryField1.1] using this
  have hHb : Half (-1) fun (p : ℕ) (g : G k n) => co (-1) p φ' g := by
    have := hhalf k n n le_rfl (-1) (fun _ => φ') continuous_const (fun _ => hmem'.1.1)
    simpa only [(hmat _ n).reductionTheoryField1.1] using this
  have hTow : Tow fun (p : ℕ) (g : G k n) => co 1 p (Φ (lastRow₄ g)) g * co (-1) p φ' g :=
    htowP k n _ _ hHa hHb fun p hp hp0 g => hco3 k n (-1) φ' hmem'.1 p g hp0 hp
  have hbb : ∀ (p : ℕ) (g : G k n), ‖co (-1) p φ' g‖ ≤ ‖φ'‖ := fun p g => PairIntegralEqualRank.co_bd hco1 _ _ _ _
  have hHasAllGauges := PairIntegralEqualRank.hasAllGauges_mul_bounded (ha ▸ hgall) (fun p g => co (-1) p φ' g) ‖φ'‖ hbb
  obtain ⟨C1, hC1⟩ := hcon1 k n (AdelicBoundedContinuous k n) c.vv pos hcc.ki.diff hcc.ki.cpt hcc.ki.zero
  obtain ⟨P, hCont, hPer⟩ := hC1 (c.M ^ c.e * d.Mv) (PairIntegralEqualRank.Lop c.T φ' 1 isChar_one) u _ (isModulus_univ hMe)
    (fun x => ⟨PairIntegralEqualRank.Lop_inv c.T φ' 1 isChar_one _ (hTin _ (hcc.ki.mem x).1).1.1 hmem'.1.1, fun y g => by
      rw [PairIntegralEqualRank.Lop_cen hmat c.T φ' 1 isChar_one _ d.η η' (hTin _ (hcc.ki.mem x).1).2.1 hmem'.2.1 _ rfl, hu]⟩) hTow hHasAllGauges
    (fun g => by
      show co 1 (n - 1) (Φ (lastRow₄ g)) g * co (-1) (n - 1) φ' g = _
      rw [(hco1 k n 1).top (n - 1) _ (by omega), (hco1 k n (-1)).top (n - 1) _ (by omega)]
      by_cases hc : cut (c.M ^ c.e * d.Mv) (lastRow₄ g)
      · rw [if_pos hc, PairIntegralEqualRank.Lop_apply, hΦdef]; simp only [if_pos hc, MonoidHom.one_apply, mul_one]
      · rw [if_neg hc, hΦdef]; simp only [if_neg hc]; simp)
  have hW0 : co 1 0 d.φ (dg d.t') ≠ 0 := hd.w0
  have hnz : c.a d 0 (dg d.t) ≠ 0 := by
    have := hlow 1 (near_one _ hε'.le _)
    rw [mul_one] at this
    intro h0
    rw [h0, norm_zero] at this
    have h2 : 0 < ‖co 1 0 d.φ (dg d.t')‖ := norm_pos_iff.2 hW0
    linarith
  have hLoc := hLocP k n n d.h d.X d.η η' 1 d.PlacesWithChosenPlace d.A B d.t d.t' d.D (fun _ => 1) _ φ' pos hXι hd.dif hWhi hmem'
    (by rw [hXc]; exact hd.base) (PairIntegralEqualRank.base_neg (htt ▸ hd.base)) (fun w hw => ⟨characterAt_one w, hd.prod w hw, h2.prod w hw⟩) hnz hW'
  rw [sub_self, zero_div] at hLoc
  simp only [MonoidHom.one_apply, mul_one, one_mul] at hLoc
  have hbase := base_placesOver hd
  have hvSv : d.v ∈ placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := by rw [placesOver_self₂]; simp [GivenVectorRankinSelbergData.PlacesWithChosenPlace]
  have hFm : FactoredIntegrandData d.v d.S d.t (min εe εc) ε' c.M (c.M ^ c.e) M₀ K (co 1 0 d.φ (dg d.t')) (c.a d 0) :=
    ⟨fun i => (hbase _).2.1 d.v hvSv, hga, hkin, hcε ▸ hSupp, hlow⟩
  have hz0 : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ (0 + 1) y := fun y hy => ((hmat _ n).z0 y).2.2.1.1 (((hmat _ n).z0 y).2.1.2 hy)
  obtain ⟨B', hG⟩ := hE d.v d.S d.t (min εe εc) ε' ‖φ'‖ c.M (c.M ^ c.e) M₀ K (co 1 0 d.φ (dg d.t')) (1 + u * I) (c.a d 0) (co (-1) 0 φ')
    (co (-1) 0 φ' (dg d.t)) J κ C₀ Bc r₁ (fun w Y => eulerFactorPolynomial (ten (d.A w) (B w)) Y) Ev ϖ P _ hd.nv (min_le_left _ _) hε' hW0 hW' (by simp)
    (isModulus_pow₂ hcc.compatibleChoice.md c.e) hFm (hbb 0)
    (fun σ hσ => hC d.S _ c.M σ (min_le_right _ _) (fun w hw => by
      rw [Units.val_mul, map_mul, norm_mul, hd.mdv.2.2 w (fun h => hd.nv (by rw [Set.mem_singleton_iff] at h; exact h ▸ hw)), mul_one]
      exact mle hcc w) hσ)
    (fun y g hy => PairIntegralEqualRank.co_lev hco1 (-1) 0 φ' hlev' y g (near_univ hy fun w hw => by
      rw [Units.val_mul, map_mul, norm_mul, hd.md.2.2 w (fun h => hw (places_subset_enlarged_places h)), hd.mdv.2.2 w (fun h => hw (hvS h))]; simp))
    (by rw [ha0]; exact hTow.meas 0 pos)
    (by rw [ha0]; exact fun y g hy => hTow.invariantZ 0 pos y g (hz0 y hy))
    (by
      rw [ha0]; intro y g hy
      show ‖co 1 0 (Φ (lastRow₄ (y * g))) (y * g)‖ = ‖co 1 0 (Φ (lastRow₄ g)) g‖
      rw [hHa.unipotentEquivariant 0 pos y g (hz0 y hy), norm_mul, (hpsi k).2.1, one_mul])
    hJ hκ hfac hCv hLoc hϖ hsum (by rw [ha0]; exact hCont)
  refine ⟨B', PairIntegralEqualRank.good_mono hG le_rfl fun hP0 => ?_⟩
  have hper := hPer hP0
  by_contra hno
  push Not at hno
  apply hper
  have hwV : ∫ x, c.vv x ∈ d.V := EqualRankTestFamily.int_mem d.V hd.cl fun x => (hcc.ki.mem x).1
  set w : AdelicBoundedContinuous k n := ∫ x, c.vv x with hw
  obtain ⟨J', iJ', yy, a, hT, -, hyy⟩ := hcc.kf.1
  obtain ⟨Bs, hBs⟩ := hsl k n pos
  have hlnd : Continuous (lnd : G k n → ℝ) := (hln k).cont.comp Matrix.GeneralLinearGroup.continuous_det
  have hwI := (hd.mem w hwV).1
  have e2 : (⇑(PairIntegralEqualRank.Lop c.T φ' 1 isChar_one w) : G k n → ℂ) = fun g => ∑ j, a j * (w (g * yy j) * φ' g) := by
    funext g
    rw [PairIntegralEqualRank.Lop_apply, hT]
    simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply,
      BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, smul_eq_mul, MonoidHom.one_apply, mul_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]; rfl
  have hint : ∀ j, IntegrableOn (fun g => w (g * yy j) * φ' g) {g | lnd g ∈ Set.Icc (0 : ℝ) 1} (qm k n n) := fun j =>
    (hBs u (‖w‖ * ‖φ'‖) (fun g => w (g * yy j) * φ' g)
      ((w.continuous.comp (continuous_id.mul continuous_const)).mul φ'.continuous).measurable
      (fun γ g hγ => by
        show w (rat γ * g * yy j) * φ' (rat γ * g) = _
        rw [mul_assoc, hwI.1.1 γ _ hγ, hmem'.1.1 γ _ hγ])
      (fun g => by rw [norm_mul]; exact mul_le_mul (w.norm_coe_le_norm _) (φ'.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
      (fun x g => by
        show w (blockScalarDiagonal n (zr k x) * g * yy j) * φ' (blockScalarDiagonal n (zr k x) * g) = _
        rw [mul_assoc, hwI.2.1, hmem'.2.1, ← hu]; ring)).2.1
  rw [e2, PairingPeriod.per_sum hlnd u Finset.univ _ fun j _ => (hint j).const_mul (a j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [PairingPeriod.per_smul, hno w hwV (yy j) ⟨(hyy j).1, by have := (hyy j).2.1; rwa [placesOver_self₂] at this⟩, mul_zero]

end GeneralLinearForms.Proofs₂.ForcedZerosRankinSelberg
