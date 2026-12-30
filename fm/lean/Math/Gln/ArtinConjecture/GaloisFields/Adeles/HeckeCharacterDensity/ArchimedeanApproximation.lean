import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology
namespace ArtinGaloisProofs.e_dens
variable {K : Type} [Field K] [NumberField K]

def pr (s : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) (x : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) : ℝ :=
  (∑ w : AutomorphicRepresentationsGL.RP K, s.1 w * ((w.1.mult : ℝ) * Real.log |((x.1 w : ℝˣ) : ℝ)|)) +
    ∑ w : AutomorphicRepresentationsGL.CP K, s.2 w * ((w.1.mult : ℝ) * Real.log ‖((x.2 w : ℂˣ) : ℂ)‖)

theorem archimedeanPairing_mul (s : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) (x y : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) :
    pr s (x * y) = pr s x + pr s y := by
  have h1 : ∀ w : AutomorphicRepresentationsGL.RP K, Real.log |(((x * y).1 w : ℝˣ) : ℝ)| = Real.log |((x.1 w : ℝˣ) : ℝ)| + Real.log |((y.1 w : ℝˣ) : ℝ)| :=
    fun w => by
      rw [Prod.fst_mul, Pi.mul_apply, Units.val_mul, abs_mul]
      exact Real.log_mul (abs_ne_zero.2 (Units.ne_zero _)) (abs_ne_zero.2 (Units.ne_zero _))
  have h2 : ∀ w : AutomorphicRepresentationsGL.CP K, Real.log ‖(((x * y).2 w : ℂˣ) : ℂ)‖ = Real.log ‖((x.2 w : ℂˣ) : ℂ)‖ + Real.log ‖((y.2 w : ℂˣ) : ℂ)‖ :=
    fun w => by
      rw [Prod.snd_mul, Pi.mul_apply, Units.val_mul, norm_mul]
      exact Real.log_mul (norm_ne_zero_iff.2 (Units.ne_zero _)) (norm_ne_zero_iff.2 (Units.ne_zero _))
  simp only [pr, h1, h2, mul_add, Finset.sum_add_distrib]
  ring

def ψ (s : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ) →* ℂˣ :=
  MonoidHom.mk' (fun x => Units.mk0 (Complex.exp ((pr s x : ℂ) * Complex.I)) (Complex.exp_ne_zero _)) fun x y =>
    Units.ext (by
      simp only [Units.val_mk0, Units.val_mul, archimedeanPairing_mul]
      push_cast
      rw [add_mul, Complex.exp_add])

theorem ψ_val (s : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) (x : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) :
    ((ψ s x : ℂˣ) : ℂ) = Complex.exp ((pr s x : ℂ) * Complex.I) := rfl

theorem ψ_norm (s : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) (x : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) :
    ‖((ψ s x : ℂˣ) : ℂ)‖ = 1 := by
  rw [ψ_val]; exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_archimedeanPairing : Continuous fun p : ((AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) × ((AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) =>
    pr p.1 p.2 := by
  unfold pr
  refine Continuous.add (continuous_finsetSum _ fun w _ => ?_) (continuous_finsetSum _ fun w _ => ?_)
  · refine ((continuous_apply w).comp (continuous_fst.comp continuous_fst)).mul (continuous_const.mul ?_)
    exact (continuous_abs.comp (Units.continuous_val.comp ((continuous_apply w).comp
      (continuous_fst.comp continuous_snd)))).log fun p => abs_ne_zero.2 (Units.ne_zero _)
  · refine ((continuous_apply w).comp (continuous_snd.comp continuous_fst)).mul (continuous_const.mul ?_)
    exact (continuous_norm.comp (Units.continuous_val.comp ((continuous_apply w).comp
      (continuous_snd.comp continuous_snd)))).log fun p => norm_ne_zero_iff.2 (Units.ne_zero _)

theorem archimedeanPairing_zero_left (x : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) : pr 0 x = 0 := by
  simp [pr]

theorem pr_ratU_eq_ph (s : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) (u : (𝓞 K)ˣ) :
    pr s (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K u).1 = ArchimedeanWhittakerTheory.HeckeCharacterDensity.ph s u := by
  unfold pr ArchimedeanWhittakerTheory.HeckeCharacterDensity.ph
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [ArchimedeanWhittakerTheory.HeckeCharacterDensity.abs_globalUnit_real_place]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [RankinSelbergTheory.HeckeCharacterWeights₂.norm_integerUnitsToIdeles_complex]

theorem unit_fin (g : (𝓞 K)ˣ →* ℂˣ) {D : ℕ} (hD : ∀ j, g (Units.fundSystem K j) ^ D = 1) :
    ∀ u, g u ^ (Nat.card (Units.torsion K) * D) = 1 := fun u => by
  obtain ⟨⟨ζ, x⟩, hu, -⟩ := Units.exist_unique_eq_mul_prod K u
  have hz : g (ζ : (𝓞 K)ˣ) ^ Nat.card (Units.torsion K) = 1 := by
    rw [← map_pow]
    have : ζ ^ Nat.card (Units.torsion K) = 1 := pow_card_eq_one'
    rw [show (ζ : (𝓞 K)ˣ) ^ Nat.card (Units.torsion K) = 1 from congrArg Subtype.val this, map_one]
  have hu' : u = ζ * ∏ i, Units.fundSystem K i ^ x i := hu
  rw [hu', map_mul, map_prod, mul_pow, pow_mul, hz, one_pow, one_mul, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_mul', hD]
  simp


theorem arch (c : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ) →* ℂˣ) (hc : Continuous c) (hn : ∀ x, ‖(c x : ℂ)‖ = 1)
    (C : Set ((AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ))) (hC : IsCompact C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : AutomorphicRepresentationsGL.Hecke K, ArchimedeanWhittakerTheory.UHe χ ∧ ∀ x ∈ C, ‖((χ.χ (x, 1) : ℂˣ) : ℂ) - c x‖ < δ := by
  have hcont : Continuous fun p : ((AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)) × ((AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) =>
      Complex.exp ((pr p.1 p.2 : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_archimedeanPairing).mul continuous_const)
  have hev : ∀ᶠ s in 𝓝 (0 : (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℝ)), ∀ x ∈ C,
      ‖Complex.exp ((pr s x : ℂ) * Complex.I) - 1‖ < δ := by
    refine hC.eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 := hcont.tendsto (0, x)
    have e0 : Complex.exp ((pr (0, x).1 (0, x).2 : ℂ) * Complex.I) = 1 := by
      simp [archimedeanPairing_zero_left]
    rw [e0] at h0
    exact Filter.mem_of_superset (h0 (Metric.ball_mem_nhds 1 hδ)) fun p hp => by
      simpa [Metric.mem_ball, dist_eq_norm] using hp
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (ArchimedeanWhittakerTheory.HeckeCharacterDensity.Lam (K := K))
    (LinearMap.range_eq_top.2 ArchimedeanWhittakerTheory.HeckeCharacterDensity.Lam_surj)
  have hRc : Continuous R := LinearMap.continuous_of_finiteDimensional R
  have hev2 : ∀ᶠ y in 𝓝 (0 : Fin (Units.rank K) → ℝ), ∀ x ∈ C,
      ‖Complex.exp ((pr (R y) x : ℂ) * Complex.I) - 1‖ < δ := by
    have ht : Tendsto R (𝓝 0) (𝓝 0) := by simpa using hRc.tendsto 0
    exact ht hev
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 hev2
  let θ : Fin (Units.rank K) → ℝ := fun j => Complex.arg (c (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K (Units.fundSystem K j)).1 : ℂ)
  have hθ : ∀ j, (c (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K (Units.fundSystem K j)).1 : ℂ) = Complex.exp ((θ j : ℂ) * Complex.I) := fun j => by
    have h := Complex.norm_mul_exp_arg_mul_I (c (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K (Units.fundSystem K j)).1 : ℂ)
    rw [hn, Complex.ofReal_one, one_mul] at h
    exact h.symm
  obtain ⟨z, hzV, hzD⟩ := ArchimedeanWhittakerTheory.HeckeCharacterDensity.dense_rat.inter_open_nonempty {z | z - θ ∈ U}
    (hUo.preimage (continuous_id.sub continuous_const)) ⟨θ, by simpa using hU0⟩
  choose q hq using fun j => hzD j (Set.mem_univ j)
  set s := R (z - θ) with hs
  have hLs : ∀ j, ArchimedeanWhittakerTheory.HeckeCharacterDensity.ph s (Units.fundSystem K j) = z j - θ j := fun j => by
    have h1 : ArchimedeanWhittakerTheory.HeckeCharacterDensity.Lam s = z - θ := by
      have := LinearMap.congr_fun hR (z - θ)
      simpa [hs] using this
    have h2 := congrFun h1 j
    rw [ArchimedeanWhittakerTheory.HeckeCharacterDensity.Lam_apply] at h2
    simpa using h2
  have ψc : Continuous (ψ (K := K) s) := by
    have hv : Continuous fun x : (AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ) => Complex.exp ((pr s x : ℂ) * Complex.I) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    exact Units.continuous_iff.2 ⟨hv, hv.inv₀ fun x => Complex.exp_ne_zero _⟩
  let cI : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ := (c * ψ s).comp (MonoidHom.fst _ _)
  have archimedeanCharacter_eq_prod : ∀ x, ((cI x : ℂˣ) : ℂ) = (c x.1 : ℂ) * Complex.exp ((pr s x.1 : ℂ) * Complex.I) := fun x => rfl
  have cIc : Continuous cI := (hc.mul ψc).comp continuous_fst
  have cIn : ∀ x, ‖((cI x : ℂˣ) : ℂ)‖ = 1 := fun x => by
    rw [archimedeanCharacter_eq_prod, norm_mul, hn, Complex.norm_exp_ofReal_mul_I, one_mul]
  let g : (𝓞 K)ˣ →* ℂˣ := cI.comp (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K)
  have hj : ∀ j, g (Units.fundSystem K j) ^ (q j).den = 1 := fun j => Units.ext (by
    have e1 : ((g (Units.fundSystem K j) : ℂˣ) : ℂ) = Complex.exp (((2 * Real.pi * (q j : ℝ) : ℝ) : ℂ) * Complex.I) := by
      show ((cI (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K (Units.fundSystem K j)) : ℂˣ) : ℂ) = _
      rw [archimedeanCharacter_eq_prod, hθ, pr_ratU_eq_ph, hLs, ← Complex.exp_add, show 2 * Real.pi * (q j : ℝ) = z j from hq j]
      congr 1; push_cast; ring
    have e2 : ((q j : ℚ) : ℂ) * ((q j).den : ℂ) = ((q j).num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num (q j)
    rw [Units.val_pow_eq_pow_val, e1, ← Complex.exp_nat_mul, Units.val_one,
      show (((q j).den : ℕ) : ℂ) * (((2 * Real.pi * (q j : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((q j).num : ℂ) * (2 * Real.pi * Complex.I) by
        rw [← e2]; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _)
  let D := ∏ j, (q j).den
  have hD : ∀ j, g (Units.fundSystem K j) ^ D = 1 := fun j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ j)
    rw [show D = (q j).den * m from hm, pow_mul, hj, one_pow]
  have n0 : 0 < Nat.card (Units.torsion K) * D :=
    Nat.mul_pos Nat.card_pos (Finset.prod_pos fun j _ => (q j).den_pos)
  obtain ⟨χ, hχu, hχ⟩ := ArchimedeanWhittakerTheory.HeckeCharacterDensity.hecke_of cI cIc cIn n0 (unit_fin g hD)
  refine ⟨χ, hχu, fun x hx => ?_⟩
  rw [hχ, archimedeanCharacter_eq_prod]
  have h3 := hU (z - θ) hzV x hx
  calc ‖(c x : ℂ) * Complex.exp ((pr s x : ℂ) * Complex.I) - (c x : ℂ)‖
      = ‖(c x : ℂ)‖ * ‖Complex.exp ((pr s x : ℂ) * Complex.I) - 1‖ := by
        rw [← norm_mul, mul_sub, mul_one]
    _ < δ := by rw [hn, one_mul]; exact h3

end ArtinGaloisProofs.e_dens
