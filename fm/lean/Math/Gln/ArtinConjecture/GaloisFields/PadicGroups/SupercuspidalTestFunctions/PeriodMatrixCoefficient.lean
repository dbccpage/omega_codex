import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.Periods
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {W W' : Q.x.G (m + 1) → ℂ}

theorem up_surj (Q : QS G) (n : ℕ) : Function.Surjective (Q.up (m := n)) := fun g => by
  obtain ⟨h, e⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := RingEquiv.ofBijective Q.e.f (f_bij Q)) g
  exact ⟨h, e⟩

theorem per_inv (hD : Q.Dist σ₁ σ₂) (h : W ∈ σ₁.Wh Q.D.ψ) (h' : W' ∈ σ₂.Wh Q.D.ψ⁻¹) (g : Q.x.G (m + 1)) :
    Q.per (fun a => W (a * g)) (fun a => W' (a * g)) = Q.per W W' := by
  obtain ⟨y, rfl⟩ := up_surj Q (m + 1) g
  exact hD W h W' h' y

theorem per_move (hD : Q.Dist σ₁ σ₂) (h : W ∈ σ₁.Wh Q.D.ψ) (h' : W' ∈ σ₂.Wh Q.D.ψ⁻¹) (g : Q.x.G (m + 1)) :
    Q.per W (fun a => W' (a * g)) = Q.per (fun a => W (a * g⁻¹)) W' := by
  rw [← per_inv hD (rightTranslate_mem_whittakerModel₃ h g⁻¹) h' g]
  simp

theorem phi_val (W W' : Q.x.G (m + 1) → ℂ) (g : Q.x.G (m + 1)) :
    Q.SplitTestFunctionOfWhittaker W W' g.val = Q.per W fun a => W' (a * g) := by
  unfold QS.SplitTestFunctionOfWhittaker
  congr 1
  funext a
  rw [← Units.val_mul, LocalCorrespondence.LocalFunctionalEquation.ev_val]

theorem phi_zero (W W' : Q.x.G (m + 1) → ℂ) {s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K} (h : ¬ IsUnit s.det) :
    Q.SplitTestFunctionOfWhittaker W W' s = 0 := by
  obtain ⟨κ, -, hκ⟩ := per_eq Q m
  rw [QS.SplitTestFunctionOfWhittaker, hκ]
  have : ∀ a : Q.x.G (m + 1), LocalCorrespondence.ev W' (a.val * s) = 0 := fun a => by
    rw [LocalCorrespondence.ev, dif_neg]
    rw [det_mul, mul_ne_zero_iff, not_and, not_not]
    exact fun _ => by simpa using h
  simp only [this, mul_zero]
  simp [AutomorphicRepresentationsGL.intN]

variable {W₁ W₂ : Q.x.G (m + 1) → ℂ}

theorem exists_unit {s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K} (h : IsUnit s.det) :
    ∃ g : Q.x.G (m + 1), g.val = s := ⟨((Matrix.isUnit_iff_isUnit_det s).2 h).unit, IsUnit.unit_spec _⟩

theorem test_lr (hD : Q.Dist σ₁ σ₂) (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    ∃ M : ℕ, ∀ (g g₁ g₂ : Q.x.G (m + 1)), g₁ ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M → g₂ ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M →
      Q.SplitTestFunctionOfWhittaker W₁ W₂ (g₁⁻¹ * g * g₂).val = Q.SplitTestFunctionOfWhittaker W₁ W₂ g.val := by
  obtain ⟨V, hV, e1⟩ := whittaker_right_invariant_nhds_one h1
  obtain ⟨V', hV', e2⟩ := whittaker_right_invariant_nhds_one h2
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL (Filter.inter_mem hV hV')
  refine ⟨M, fun g g₁ g₂ a b => ?_⟩
  rw [phi_val, phi_val, ← per_inv hD h1 (rightTranslate_mem_whittakerModel₃ h2 _) g₁]
  congr 1
  · exact funext fun z => e1 z _ (hM _ a).1
  · funext z
    simp only [← mul_assoc, mul_inv_cancel_right]
    exact e2 _ _ (hM _ b).2

theorem test_cpt (hS : SupercuspidalWhittakerMirabolicSupport) (hc : Continuous Q.D.ψ) (hψ : Q.D.ψ ≠ 1) (hsc : σ₁.SC) (hD : Q.Dist σ₁ σ₂)
    (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    ∃ C : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsCompact C ∧ (∀ s ∈ C, IsUnit s.det) ∧
      ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → IsUnit s.det ∧ ∃ z : Q.x.Kˣ, (z : Q.x.K) • s ∈ C := by
  obtain ⟨Λ, a₁, hΛ, rfl⟩ := h1
  obtain ⟨V, hV, e2⟩ := whittaker_right_invariant_nhds_one h2
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hV
  obtain ⟨κ, κ0, hκ⟩ := per_eq Q m
  have hcs : ∀ b : σ₁.V, LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := Q.x.v) fun h : Q.x.G m => Λ (σ₁.π (dG h) b) * W₂ (dG h) := fun b =>
    cs_mul (sc_cs hS hc hψ hsc ⟨Λ, b, hΛ, rfl⟩) ((isLocallyConstant_of_mem_whittakerModel h2).continuous.comp continuous_blockEmbedding₃)
  let ℓ : σ₁.V → ℂ := fun b => Q.per (fun g => Λ (σ₁.π g b)) W₂
  have hsub : ∀ b c, ℓ (b - c) = ℓ b - ℓ c := fun b c => by
    simp only [ℓ, hκ, map_sub, sub_mul]
    rw [LocalHarmonicAnalysis.Ja.integralModUnipotent_sub (hcs b) (hcs c), mul_sub]
  have hsmul : ∀ (r : ℂ) b, ℓ (r • b) = r * ℓ b := fun r b => by
    simp only [ℓ, hκ, map_smul, smul_eq_mul, mul_assoc]
    rw [intN_mul, mul_left_comm]
  have h0 : ℓ 0 = 0 := by simpa using hsmul 0 0
  have hk : ∀ b ∈ LB.cv σ₁.π ((LocalHarmonicAnalysis.Jac.glD Q.x.v (Fin (m + 1))).J M), ℓ b = 0 := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, ξ, rfl⟩ := hy
      have hj' : j ∈ PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M := hj
      rw [hsub, sub_eq_zero]
      simp only [ℓ]
      conv_rhs => rw [← per_inv hD ⟨Λ, ξ, hΛ, rfl⟩ h2 j]
      congr 1
      · funext g
        simp [map_mul]
      · exact funext fun g => (e2 g j (hM j hj')).symm
    | zero => exact h0
    | add y z _ _ hy hz =>
      have : y + z = y - (-1 : ℂ) • z := by simp
      rw [this, hsub, hsmul, hy, hz]; simp
    | smul r y _ hy => rw [hsmul, hy, mul_zero]
  have hsm : SymplecticTransfer.Smooth σ₁.π := σ₁.smooth
  obtain ⟨C, hC, hCg⟩ := LocalHarmonicAnalysis.Jac.JD.cusp_cpt _ hsm (AutomorphicRepresentationsGL.Red.cusp_fin ((LocalCorrespondence.LocalGenericityComparison.sc σ₁).1 hsc)) M a₁
  refine ⟨(fun c : Q.x.G (m + 1) => (c⁻¹).val) '' C, hC.image (Units.continuous_coe_inv),
    fun s ⟨c, _, e⟩ => e ▸ (Matrix.isUnit_iff_isUnit_det _).1 (c⁻¹).isUnit, fun s hs => ?_⟩
  have hu : IsUnit s.det := by_contra fun e => hs (phi_zero _ _ e)
  obtain ⟨g, rfl⟩ := exists_unit hu
  refine ⟨hu, ?_⟩
  rw [phi_val, per_move hD ⟨Λ, a₁, hΛ, rfl⟩ h2 g] at hs
  obtain ⟨μ, -, hμ, hg⟩ := hCg g⁻¹ fun e => hs (by
    have := hk _ e
    simp only [ℓ] at this
    simpa [map_mul] using this)
  have ht : (LocalHarmonicAnalysis.Jac.glD Q.x.v (Fin (m + 1))).t μ = LocalHarmonicAnalysis.Jac.tG Q.x.v μ :=
    Function.invFun_eq (f := (LocalHarmonicAnalysis.Jac.glD Q.x.v (Fin (m + 1))).φ) ⟨_, rfl⟩
  refine ⟨unif Q.x.v ^ μ 0, _, hg, ?_⟩
  have hd : (LocalHarmonicAnalysis.Jac.tG Q.x.v μ).val = ((unif Q.x.v ^ μ 0).val) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) := by
    ext i j
    have : μ i = μ 0 := hμ i 0 trivial
    simp [LocalHarmonicAnalysis.Jac.tG, one_apply, diagonal_apply, this]
  beta_reduce
  rw [ht, _root_.mul_inv_rev, inv_inv, inv_inv, Units.val_mul, hd, smul_mul_assoc, one_mul]

theorem test_cc {ω : Q.x.Kˣ →* ℂˣ} (hω : σ₂.IsCentralCharacter ω) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) (z : Q.x.Kˣ)
    (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    Q.SplitTestFunctionOfWhittaker W₁ W₂ ((z : Q.x.K) • s) = (ω z : ℂ) * Q.SplitTestFunctionOfWhittaker W₁ W₂ s := by
  obtain ⟨κ, -, hκ⟩ := per_eq Q m
  by_cases h : IsUnit s.det
  · obtain ⟨g, rfl⟩ := exists_unit h
    have e : (z : Q.x.K) • g.val = (g * RamanujanSelberg.blockScalarDiagonal (m + 1) z).val := by
      ext i j
      simp [RamanujanSelberg.blockScalarDiagonal, mul_comm, Fin.is_le]
    obtain ⟨Λ, a, -, rfl⟩ := h2
    rw [e, phi_val, phi_val, hκ, hκ]
    simp only [← mul_assoc, map_mul σ₂.π _ (RamanujanSelberg.blockScalarDiagonal (m + 1) z), Module.End.mul_apply, hω z a, map_smul, smul_eq_mul]
    rw [mul_comm (ω z : ℂ) κ, mul_assoc κ, ← intN_mul (ω z : ℂ)]
    refine congrArg (κ * ·) (congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_))
    ring
  · rw [phi_zero _ _ h, phi_zero, mul_zero]
    rw [det_smul, IsUnit.mul_iff]
    exact fun e => h e.2

theorem test (hS : SupercuspidalWhittakerMirabolicSupport) (hc : Continuous Q.D.ψ) (hψ : Q.D.ψ ≠ 1) (hsc : σ₁.SC) (hD : Q.Dist σ₁ σ₂)
    {ω : Q.x.Kˣ →* ℂˣ} (hω : σ₂.IsCentralCharacter ω) (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) := by
  refine ⟨?_, test_cpt hS hc hψ hsc hD h1 h2, test_cc hω h2⟩
  obtain ⟨M, hM⟩ := test_lr hD h1 h2
  refine ⟨{g | Cong Q.x.v (M + 1) g}, ?_, fun s g₁ g₂ a b u1 u2 => ?_⟩
  · have hn : {g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K | ∀ i j, ‖(g - 1) i j‖ < (qv Q.x.v)⁻¹ ^ (M + 1)} ∈ 𝓝 1 := by
      refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
      have hc : Continuous fun g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K => ‖(g - 1) i j‖ :=
        ((continuous_id.sub continuous_const).matrix_elem i j).norm
      refine hc.tendsto 1 (gt_mem_nhds ?_)
      simpa using pow_pos (residueCard_pos₃ Q.x.v) (M + 1)
    exact Filter.mem_of_superset hn fun g hg i j => (hg i j).le
  · obtain ⟨x₁, rfl⟩ := exists_unit u1
    obtain ⟨x₂, rfl⟩ := exists_unit u2
    by_cases h : IsUnit s.det
    · obtain ⟨g, rfl⟩ := exists_unit h
      rw [← Matrix.coe_units_inv, ← Units.val_mul, ← Units.val_mul]
      exact hM g x₁ x₂ (mem_principalCongruenceSubgroupGL.2 ⟨a.mono M.le_succ, ((mem_principalCongruenceSubgroupGL_pos M.succ_pos).2 a).2.mono M.le_succ⟩)
        (mem_principalCongruenceSubgroupGL.2 ⟨b.mono M.le_succ, ((mem_principalCongruenceSubgroupGL_pos M.succ_pos).2 b).2.mono M.le_succ⟩)
    · rw [phi_zero _ _ h, phi_zero]
      rw [det_mul, det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
      exact fun e => h e.1.2

end ArtinGaloisProofs.SupercuspidalFixedPlace
