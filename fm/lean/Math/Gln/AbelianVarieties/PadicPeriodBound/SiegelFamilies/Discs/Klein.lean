import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.RelationAmongRatios
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.NullValues
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.Separation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.CoordinateDependence
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.ChowMembership
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace C
open B
variable {g : ℕ} {Ω : Mat ℂ g}

theorem thetaChar_add_lattice (hF : Facts g) (s : Sieg Ω) (β) (l : Fin (g + g) → ℤ) : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ((∀ a, 8 ∣ l a) → ε = 1) ∧
    ∀ x, X0 Ω β (x + zr l) = ε * ee (RealAlternatingForm x (zr l) / 2) * X0 Ω β x := by
  by_cases h : ∀ a, 8 ∣ l a
  · choose m hm using h
    obtain rfl : l = 4 • 2 • m := funext fun a => by simp [hm]; ring
    exact ⟨1, norm_one, fun _ => rfl, fun x => by rw [one_mul, per4 hF s]⟩
  refine ⟨ee (RealAlternatingForm (ch β) (zr l)) * (-1) ^ (fs l ⬝ᵥ sn l), by rw [norm_mul, norm_expTwoPiI₂, norm_neg_one_zpow_complex, one_mul], fun k => absurd k h, fun x => ?_⟩
  have e := congrFun (hF.per Ω s l) (x + ch β)
  simp only [X0, tr, Pi.smul_apply, smul_eq_mul] at e ⊢
  have k : ee (RealAlternatingForm (ch β) (x + zr l) / 2) = ee (RealAlternatingForm (ch β) (zr l)) * ee (RealAlternatingForm x (zr l) / 2) * ee (RealAlternatingForm (ch β) x / 2) * ee (RealAlternatingForm (zr l) (x + ch β) / 2) := by
    simp only [← expTwoPiI_add₂]
    rw [symplecticForm_antisymm₃ (zr l), symplecticForm_antisymm₃ (ch β) (x + zr l), symplecticForm_add_left₂, symplecticForm_add_left₂, symplecticForm_antisymm₃ x (ch β), symplecticForm_antisymm₃ (zr l)]
    congr 1; ring
  rw [k, add_right_comm, mul_assoc, e]; ring

theorem X0_rie (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) {K : IntermediateField ℚ ℂ} (hK : ee (1 / 8) ∈ K) (i j) :
    ∃ (p q : _) (κ : (Fin (g + g) → Fin 2) → K) (μ : _ → Fin 4 → CharacteristicVector₂ (g + g)), X0 Ω p 0 ≠ 0 ∧ X0 Ω q 0 ≠ 0 ∧ ∀ x w u,
      X0 Ω i (x + w) * X0 Ω j (x - w) * (X0 Ω p u * X0 Ω q u) =
        ∑ h, κ h * (X0 Ω (μ h 0) x * X0 Ω (μ h 1) x * (X0 Ω (μ h 2) (u + w) * X0 Ω (-μ h 3) (u - w))) := by
  obtain ⟨p, q, h1, h2, h3⟩ := pick hP s i j
  obtain ⟨κ, μ, hκ, R⟩ := rieMu hF hR ![i, j, p, q] h3
  choose ζ hζ ev using thetaChar_neg_eq_rootOfUnity_mul hF
  refine ⟨p, -q, fun h => ⟨(ζ q)⁻¹ * ((2 ^ g)⁻¹ * κ h * ζ (μ h 3)), mul_mem (inv_mem ((hζ _).mem hK))
    (mul_mem (mul_mem (inv_mem (pow_mem (ofNat_mem K 2) g)) ((hκ h).mem hK)) ((hζ _).mem hK))⟩, μ, h1, fun z => h2 ?_, fun x w u => ?_⟩
  · simpa [z] using ev q Ω s 0
  have hh : hd ![x + w, x - w, u, -u] = ![x, x, u + w, -(u - w)] := by
    funext k; fin_cases k <;> simp [hd] <;> module
  have R1 := R Ω s ![x + w, x - w, u, -u]
  rw [hh] at R1
  simp only [Fin.prod_univ_four, cons_val, fun β => ev β Ω s] at R1
  simp only [mul_assoc (ζ q)⁻¹]
  rw [← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ (hζ q).ne]
  exact Eq.trans (by ring) (R1.trans (Finset.sum_congr rfl fun h _ => by ring))
end C
open B C

theorem kleinRow_of (hS : Stk) (hR : RieRow) (hP : SupRow) : KleinRow := by
  classical
  intro hL K₀ n g Φ Z c₀ l hZ hB ⟨⟨c, _, hc⟩, hnull, hadd⟩ y hy
  have hF := (hS.facts g).toFacts
  obtain ⟨β, hβ⟩ := hZ.th
  obtain ⟨ν, n0, hν⟩ := hβ y hy
  obtain ⟨s, hA⟩ := hZ.sieg y hy
  have hLeg := (hB.dom.2.2 y hy).2
  have onto : ∀ z, ∃ x, Φ.P y *ᵥ rc x = z := by
    rw [← LevelRing.Z.top_per] at hA ⊢
    exact AH.Frame.onto ⟨hLeg, hA⟩ s
  have leg : ∀ x x', (Φ.η y *ᵥ x') ⬝ᵥ (Φ.P y *ᵥ x) - (Φ.η y *ᵥ x) ⬝ᵥ (Φ.P y *ᵥ x') = 2 * Real.pi * I * IntMatrixBilinearForm Φ.E x x' := fun x x' => by
    have := AH.top_bot_blocks_of_legendre_relation hLeg x x'
    rw [LevelRing.Z.top_per, LevelRing.Z.bot_per, ← dotProduct_standardSymplectic_mulVec, ← symplecticForm_map_intCast] at this
    rw [dotProduct_comm, this, hZ.E_eq]
    simp only [IntMatrixBilinearForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc, map_apply]
  have f0 : ∀ x, fc Φ y x ≠ 0 := fun x => exp_ne_zero _
  have hθ : ∀ i x, Φ.θ i y (Φ.P y *ᵥ rc x) = (fc Φ y (rc x))⁻¹ * (ν * X0 (Z y) (β i) x) := fun i x => by
    rw [← hν, Ψ_eq, inv_mul_cancel_left₀ (f0 _)]
  have hθ0 : ∀ i, Φ.θ i y 0 = ν * X0 (Z y) (β i) 0 := fun i => by rw [← hν, LevelRing.Z.psi_zero]
  have l0 : (l : ℝ) ≠ 0 := by exact_mod_cast hB.b_dvd.1.pos.ne'
  have k32 : ee (1 / 32) ∈ Φ.fld y := by
    have : ee (1 / (32 * l)) ∈ Φ.fld y := (le_sup_left : K₀ ≤ _) hB.b_dvd.2.2.2
    convert pow_mem this l using 1
    rw [← expTwoPiI_natCast_mul]; congr 1; field_simp
  have k8 : ee (1 / 8) ∈ Φ.fld y := by
    convert pow_mem k32 4 using 1
    rw [← expTwoPiI_natCast_mul]; norm_num
  have an : ∀ i, AnalyticOnNhd ℂ (Φ.θ i y) Set.univ := fun i z _ =>
    (hB.an.2.2 i (y, z) ⟨hy, trivial⟩).comp (f := fun z => (y, z)) (analyticAt_const.prod analyticAt_id)
  have nz : ∀ z, ∃ i, Φ.θ i y z ≠ 0 := fun z => by
    obtain ⟨x, rfl⟩ := onto z
    obtain ⟨b, hb⟩ := exists_thetaChar_ne_zero hF s x
    exact ⟨β.symm b, by simp [hθ, f0, n0, hb]⟩
  have inj : ∀ (x x' : Vr g) (a : ℂ), (∀ i, Φ.θ i y (Φ.P y *ᵥ rc x) = a * Φ.θ i y (Φ.P y *ᵥ rc x')) → ∀ t, ∃ m : ℤ, x t - x' t = m := fun x x' a h t => by
    obtain ⟨m, hm⟩ := hF.inj _ s x x' (fc Φ y (rc x) * a * (fc Φ y (rc x'))⁻¹) fun b => by
      have := h (β.symm b)
      rw [hθ, hθ, Equiv.apply_symm_apply, inv_mul_eq_iff_eq_mul₀ (f0 _)] at this
      exact mul_left_cancel₀ n0 (this.trans (by simp only [X0]; ring))
    exact ⟨m t, congrFun hm t⟩
  refine ⟨⟨Φ.o, fun i => Φ.θ i y, an, Φ.P y, Φ.η y, onto, Φ.E, ?_, leg, fun i m => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, nz, ?_, inj,
    fun z v a h => ?_, fun t => ?_, fun σ hσ N N0 => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hZ.E_eq, isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one _ det_symplecticForm_mul_self
  · obtain ⟨ε, e1, e2, e3⟩ := thetaChar_add_lattice hF s (β i) m
    refine ⟨ε, e1, e2, fun z => ?_⟩
    obtain ⟨x, rfl⟩ := onto z
    have e : zc m = rc (zr m) := by funext i; simp [zc, rc, zr]
    have k : (fc Φ y (rc x + rc (zr m)))⁻¹ * ee (RealAlternatingForm x (zr m) / 2) =
        exp ((Φ.η y *ᵥ rc (zr m)) ⬝ᵥ (Φ.P y *ᵥ rc x + (1 / 2 : ℂ) • Φ.P y *ᵥ rc (zr m))) * (fc Φ y (rc x))⁻¹ := by
      rw [Q.exp_half_symplecticForm_eq, ← hZ.E_eq, ← leg]
      simp only [fc, ← Complex.exp_neg, ← Complex.exp_add, mulVec_add, add_dotProduct, dotProduct_add, smul_add, dotProduct_smul, smul_eq_mul]
      congr 1; ring
    rw [e, ← mulVec_add, ← Q.rc_add, hθ, hθ, e3, Q.rc_add]
    linear_combination ν * ε * X0 (Z y) (β i) x * k
  · obtain ⟨p, q, κ, μ, h1, h2, R⟩ := X0_rie hF hR hP s k8 (β i) (β j)
    let μ' := fun h => (β.symm (μ h 0), β.symm (μ h 1), β.symm (μ h 2), β.symm (-μ h 3))
    refine ⟨β.symm p, β.symm q, fun r s t u => ∑ h with μ' h = (r, s, t, u), κ h, by simp [hθ0, n0, h1], by simp [hθ0, n0, h2], fun z w u => ?_⟩
    obtain ⟨x, rfl⟩ := onto z
    obtain ⟨w, rfl⟩ := onto w
    obtain ⟨u, rfl⟩ := onto u
    simp only [AddSubmonoidClass.coe_finset_sum]
    rw [spread (fun h => (κ h : ℂ)) μ']
    simp only [μ', ← mulVec_add, ← mulVec_sub, ← H.rc_add, ← H.rc_sub, hθ, Equiv.apply_symm_apply]
    have p1 := congrArg (·⁻¹) (factor_parallelogram Φ y (rc x) (rc w))
    have p2 := congrArg (·⁻¹) (factor_parallelogram Φ y (rc u) (rc w))
    have R1 := congrArg (ν ^ 4 * (fc Φ y (rc x))⁻¹ ^ 2 * ((fc Φ y (rc (u + w)))⁻¹ * (fc Φ y (rc (u - w)))⁻¹) * ·) (R x w u)
    simp only [mul_inv, ← inv_pow, ← H.rc_add, ← H.rc_sub, Finset.mul_sum] at p1 p2 R1
    refine Eq.trans ?_ (R1.trans (Finset.sum_congr rfl fun h _ => by ring))
    rw [p2, mul_mul_mul_comm (fc Φ y (rc (x + w)))⁻¹, p1]; ring
  · obtain ⟨ζ, hζ, ev⟩ := thetaChar_neg_eq_rootOfUnity_mul hF (β i)
    refine ⟨β.symm (-β i), ⟨ζ, hζ.mem k8⟩, fun z => ?_⟩
    obtain ⟨x, rfl⟩ := onto z
    have e : rc (-x) = -rc x := by funext i; simp [rc]
    have k : fc Φ y (-rc x) = fc Φ y (rc x) := by simp [fc, mulVec_neg]
    rw [← mulVec_neg, ← e, hθ, hθ, e, k, ev _ s, Equiv.apply_symm_apply]; ring
  · obtain ⟨a, ha⟩ := hnull i
    exact ⟨fun p => ⟨_, LevelRing.Z.reg_fld Φ y (a p).2⟩, ha y hy⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (theta_ne_zero_of_siegel hF s)
    exact ⟨Φ.P y *ᵥ rc (x - ch (β Φ.o)), by simpa [hθ, f0, n0, X0, tr, exp_two_pi_I_ne_zero] using hx⟩
  · have := flat (fun i => Φ.θ i y) (fun i z => (an i z trivial).differentiableAt) nz
      (fun i j => (hadd i j).elim fun a h => ⟨fun s => (a s).1 y, h y hy⟩) z v a h
    obtain ⟨x, rfl⟩ := onto v
    have r0 : Φ.P y *ᵥ rc 0 = 0 := by rw [show rc (0 : Vr g) = 0 by funext i; simp [rc], mulVec_zero]
    obtain rfl : x = 0 := funext fun t => zero_of_int (((continuous_ofReal.tendsto' 0 0 rfl).eventually this).mono fun r ⟨b, hb⟩ => by
      simpa using inj (r • x) 0 b (fun i => by rw [H.rc_smul, mulVec_smul, r0, hb]) t)
    exact r0
  · let e : Fin (g + 2) ≃ Option (Option (Fin g)) := (finSuccEquiv _).trans (finSuccEquiv g).optionCongr
    obtain ⟨Q, h0, ⟨d, hd⟩, hQ⟩ := H.dep_one (hS.facts g) s fun k => β ((e k).elim Φ.o t)
    refine dehom e Q h0 (fun z k => Φ.θ (k.elim Φ.o t) y z) fun z a => ?_
    obtain ⟨x, rfl⟩ := onto z
    have := D.eval_smul hd (a * ((fc Φ y (rc x))⁻¹ * ν)) (Xv (Z y) x)
    rw [hQ, mul_zero, MvPolynomial.eval_rename] at this
    simpa only [hθ, Function.comp_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Xv] using this
  · obtain ⟨U, h1, h2⟩ := hL g (Z y) ν σ N s n0 N0 (hσ _ k32) fun b => hσ _ (by
      rw [← X0_zero, ← β.apply_symm_apply b, ← hθ0, (hc y hy).1]
      exact LevelRing.Z.reg_fld Φ y (c _).2)
    refine ⟨U, trivial, fun m i => ?_, hZ.E_eq ▸ h2⟩
    have k : ∀ m, exp (-(1 / 2) * ((Φ.η y *ᵥ rq N m) ⬝ᵥ (Φ.P y *ᵥ rq N m))) * Φ.θ i y (Φ.P y *ᵥ rq N m) = ν * X0 (Z y) (β i) (rr N m) := fun m => by
      rw [← hν, ← fractionVector_eq_complexify_real, Ψ_eq, fc, dotProduct_smul, smul_eq_mul, neg_mul]
    rw [k, k, h1]

end MumfordTateTateForms.LG.LevelRing
