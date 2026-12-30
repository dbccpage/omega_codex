import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.SphericalCuspidalLevi
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.CuspidalDatumEigenvector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.Additivity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.FiniteLength
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n i c : ℕ}

theorem chi_near {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (h : IsChi c ϖ χ) : ∀ᶠ u : x.K in 𝓝 1, χ u = 1 := by
  have h0 : Valued.v ((ϖ : x.K) ^ c) ≠ 0 := by simp
  have hn : {u : x.K | Valued.v (u - 1) ≤ Valued.v ((ϖ : x.K) ^ c)} ∈ 𝓝 1 := by
    have hr : Valuation.restrict (Valued.v (R := x.K)) ((ϖ : x.K) ^ c) ≠ 0 := by simp
    refine Valued.mem_nhds.2 ⟨Units.mk0 _ hr, fun u hu => ?_⟩
    exact (Valuation.restrict_le_iff _).1 (le_of_lt hu)
  filter_upwards [hn] with u hu
  exact h.2.2 u hu

theorem continuous_secondBlockDet : Continuous fun g : GL (Fin n) x.K => secondBlockDet i g :=
  Continuous.matrix_det (Units.continuous_val.matrix_submatrix _ _)

theorem emb_ps (σ : LocalCorrespondence.Irr x n) {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ} (hχ : IsChi c ϖ χ) {y : Jac σ i}
    (hy : y ∈ JacquetModuleEigenspace σ i χ) (y0 : y ≠ 0) :
    ∃ C : Fin n → (x.Kˣ →* ℂˣ), ∃ T : σ.V →ₗ[ℂ] (GL (Fin n) x.K → ℂ), Function.Injective T ∧
      (∀ g a, T (σ.π g a) = rr g (T a)) ∧ ∀ a, T a ∈ PS C := by
  let π : Representation ℂ (GL (Fin n) (Fv x.F x.v)) σ.V := σ.π
  letI : MeasurableSpace (GL (Fin n) (Fv x.F x.v)) := borel _
  haveI : BorelSpace (GL (Fin n) (Fv x.F x.v)) := ⟨rfl⟩
  have hs : Smooth π := ArtinGaloisProofs.JacquetAdmissibility.smooth' σ
  have hi : Irred π := ArtinGaloisProofs.JacquetAdmissibility.irred' σ
  have := hi.1
  obtain ⟨μ, anti, h0, hc⟩ := exists_std π
  set D := glD x.v (Fin n)
  have : Nontrivial (σ.V ⧸ cv π (D.U μ)) := Submodule.Quotient.nontrivial_iff.2 h0
  obtain ⟨B, hB, hiW⟩ := exists_max (D.jac_fg (μ := μ) trivial hs (irr_fg hi))
  have hsW : Smooth (quo _ B hB) := smooth_quo (D.jac_smooth hs) hB
  have hcW := hc.cuspidal_of_subquotient (D.jac_smooth hs) (subquotient_quotient hB)
  let q : σ.V →ₗ[ℂ] _ ⧸ B := B.mkQ ∘ₗ (cv π (D.U μ)).mkQ
  have pm : IsLeviUnipotentMap π (D.L μ).subtype (D.U μ) (quo _ B hB) q :=
    ⟨fun _ _ => rfl, fun u hu a => congrArg B.mkQ (D.jac_pmap.2 u hu a)⟩
  have qs : Function.Surjective q := B.mkQ_surjective.comp (Submodule.mkQ_surjective _)
  have ne : leviFrobeniusMap hs pm ≠ 0 := fun e => by
    have := hiW.1
    obtain ⟨w, hw⟩ := exists_ne (0 : _ ⧸ B)
    obtain ⟨a, rfl⟩ := qs w
    exact hw (by simpa using (leviFrobeniusMap_eq_zero_iff hs pm).1 (LinearMap.congr_fun e a) 1)
  have inj : Function.Injective (leviFrobeniusMap hs pm) := (equivariant_leviFrobeniusMap hs pm).inj hi ne
  let lam0 := μ
  have L : IsLeviIdentification D (D.levi μ trivial) (D.L μ).subtype 0 lam0 μ :=
    ⟨gt_gl, gt_gl.levi μ (by simp [lam0]), fun _ => rfl, fun a b => by simp [lam0]⟩
  obtain ⟨a0, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have ecv : cv π (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) = JacquetKernel σ i := ArtinGaloisProofs.JacquetAdmissibility.blockWeight_value_eq σ i
  have ha0 : a0 ∉ cv π (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) := fun h =>
    y0 ((Submodule.Quotient.mk_eq_zero _).2 (ecv ▸ h))
  have hT : leviFrobeniusMap hs pm a0 ∉ cv (leviInducedRepresentation (D.L μ).subtype (D.U μ) (quo _ B hB)) (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) := fun h =>
    ha0 (LocalHarmonicAnalysis.SquareIntegrableExponents.mem_coinvariantKernel_of_injective (D.exh trivial) hs (smooth_leviInducedRepresentation _) (fun g a _ => equivariant_leviFrobeniusMap hs pm g a trivial) inj h)
  have hψ : ∀ k ∈ D.K ⊓ D.L (ArtinGaloisProofs.JacquetAdmissibility.wt n i),
      π k a0 - χ (secondBlockDet i k) • a0 ∈ cv π (D.U (ArtinGaloisProofs.JacquetAdmissibility.wt n i)) := fun k hk => by
    have hl : k ∈ ArtinGaloisProofs.JacquetOperatorsCommute.Lev x n i := ArtinGaloisProofs.JacquetOperatorsCommute.mem_lev.2 (ArtinGaloisProofs.JacquetAdmissibility.mem_L hk.2)
    have h := ArtinGaloisProofs.JacquetOperatorsCommute.fixed_of_mem_jacquetEigenspace σ χ hy ⟨k, hl⟩ (by
      show k ∈ RamanujanSelberg.KO x.v n; rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk.1)
    rw [ArtinGaloisProofs.JacquetOperatorsCommute.tau_apply, ArtinGaloisProofs.JacquetOperatorsCommute.rho_mk, inv_smul_eq_iff₀ (ArtinGaloisProofs.JacquetOperatorsCommute.chi_ne χ _),
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
    rw [ecv]; exact h
  obtain ⟨s, fine, S, Λ, hS0, n0, st, kc, inv', eig, tor⟩ :=
    exists_cuspidalDatum_eigenvector L hsW hcW (leviFrobeniusMap hs pm) (fun g a => equivariant_leviFrobeniusMap hs pm g a trivial) (ArtinGaloisProofs.JacquetAdmissibility.wt n i) hT
      (fun k => χ (secondBlockDet i k)) hψ
  have hlev : ∀ m : D.L μ, IsLev (x := x) i ((D.w s)⁻¹ * m.1 * D.w s) := fun m => ArtinGaloisProofs.JacquetAdmissibility.mem_L
    (mem_weightLeviGL.2 fun a b e => (gt_gl.w_conj (fun _ => rfl) _ a b).trans
      (mem_weightLeviGL.1 m.2 _ _ fun e' => e (fine a b e')))
  let θ0 : D.L μ →* ℂ :=
    { toFun := fun m => χ (secondBlockDet i ((D.w s)⁻¹ * m.1 * D.w s))
      map_one' := by simp [ArtinGaloisProofs.JacquetOperatorsCommute.det2_one]
      map_mul' := fun a b => by
        rw [← map_mul, ← ArtinGaloisProofs.JacquetOperatorsCommute.det2_mul (hlev a)]; congr 2; simp [mul_assoc] }
  let θ : D.L μ →* ℂˣ := (θ0.toHomUnits)⁻¹
  have θv : ∀ m, (θ m : ℂ) = (θ0 m)⁻¹ := fun m => by simp [θ, MonoidHom.coe_toHomUnits]
  have hc1 : Continuous fun m : D.L μ => secondBlockDet i ((D.w s)⁻¹ * m.1 * D.w s) :=
    continuous_secondBlockDet.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have θ1 : ∀ᶠ m in 𝓝 (1 : D.L μ), θ m = 1 := by
    have := hc1.tendsto 1
    rw [show secondBlockDet i ((D.w s)⁻¹ * (1 : D.L μ).1 * D.w s) = 1 by simp [ArtinGaloisProofs.JacquetOperatorsCommute.det2_one]] at this
    filter_upwards [this.eventually (chi_near hχ)] with m hm
    refine Units.ext ((θv m).trans ?_)
    show (χ _)⁻¹ = _
    rw [hm]; simp
  have θU : ∀ κ, ∀ u ∈ (D.levi μ trivial).U κ, θ u = 1 := fun κ u hu => by
    obtain ⟨m, hm, hJ⟩ := (D.levi μ trivial).exists_J θ1
    obtain ⟨k, hk⟩ := (D.levi μ trivial).shrink (isCompact_singleton (x := u)) (by simpa using hu) hm
    have := hJ _ (hk _ trivial ((D.levi μ trivial).gap_nsmul κ k) u rfl)
    simpa [mul_comm (θ ((D.levi μ trivial).t (k • κ))) (θ u)] using this
  have hsT : Smooth (tw (quo _ B hB) θ) := LocalHarmonicAnalysis.Jac.smooth_iff.2 fun w => by
    filter_upwards [LocalHarmonicAnalysis.Jac.smooth_iff.1 hsW w, θ1] with g a b
    simp [a, b]
  have hcT : (D.levi μ trivial).Cusp (tw (quo _ B hB) θ) := fun κ hκ hn =>
    (cv_tw_eq_of_trivial (θU κ)).trans (hcW κ hκ hn)
  have hfx : Λ a0 ∈ fx (tw (quo _ B hB) θ) (D.levi μ trivial).K := fun m hm => by
    have h := (eig m hm).2
    show (θ m : ℂ) • quo _ B hB m (Λ a0) = _
    rw [h, θv, smul_smul]
    exact (congrArg (· • Λ a0) (inv_mul_cancel₀ (ArtinGaloisProofs.JacquetOperatorsCommute.chi_ne χ ⟨_, ArtinGaloisProofs.JacquetOperatorsCommute.mem_lev.2 (hlev m)⟩))).trans
      (one_smul _ _)
  have := locallyCompactSpace_closed_subgroup (D.L_closed μ)
  letI : MeasurableSpace (D.L μ) := borel _
  haveI : BorelSpace (D.L μ) := ⟨rfl⟩
  have minj : Function.Injective μ := fun a b e =>
    sph_cusp_lev (D.levi μ trivial) (fun _ => trivial) hsT hcT hfx n0 a b ⟨trivial, e⟩
  have comm : ∀ a b : D.L μ, a * b = b * a := fun a b => Subtype.ext (Units.ext (Matrix.ext fun p r => by
    have d : ∀ (g : D.L μ) (p r : Fin n), p ≠ r → g.1.val p r = 0 := fun g p r h =>
      mem_weightLeviGL.1 g.2 p r fun e => h (minj e)
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : p = k
    · subst hk
      by_cases hr : p = r
      · subst hr; ring
      · rw [d b _ _ hr, d a _ _ hr]; ring
    · rw [d a _ _ hk, d b _ _ hk]; ring))
  have := locallyCompactSpace_closed_subgroup (D.L_closed μ)
  choose z hz using fun m : D.L μ => (D.levi μ trivial).schur hsW hiW (quo _ B hB m) fun h => by
    rw [← map_mul, ← map_mul, comm]
  have line : ∀ w : _ ⧸ B, ∃ t : ℂ, t • Λ a0 = w := fun w => by
    rcases hiW.2 (Submodule.span ℂ {Λ a0}) (fun m w hw => by
      rw [hz m]; simpa using Submodule.smul_mem _ (z m) hw) with e | e
    · exact absurd (Submodule.span_singleton_eq_bot.1 e) n0
    · exact Submodule.mem_span_singleton.1 (e ▸ Submodule.mem_top)
  obtain ⟨f0, hf0⟩ := Module.Projective.exists_dual_eq_one ℂ n0
  have f0i : ∀ w, w = f0 w • Λ a0 := fun w => by
    obtain ⟨t, rfl⟩ := line w; simp [hf0]
  have z1 : z 1 = 1 := by
    have := LinearMap.congr_fun (hz 1) (Λ a0); simpa [hf0] using (congrArg f0 this).symm
  have zm : ∀ a b, z (a * b) = z a * z b := fun a b => by
    have := LinearMap.congr_fun (hz (a * b)) (Λ a0)
    rw [map_mul, hz a, hz b] at this
    rw [mul_comm]; simpa [hf0] using (congrArg f0 this).symm
  let zh : D.L μ →* ℂˣ := (⟨⟨z, z1⟩, zm⟩ : D.L μ →* ℂ).toHomUnits
  let dg : (Fin n → x.Kˣ) →* D.L μ :=
    { toFun := fun d => ⟨⟨diagonal fun k => (d k : x.K), diagonal fun k => ((d k)⁻¹ : x.Kˣ).val,
          by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩,
        mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ fun h => e (congrArg μ h)⟩
      map_one' := Subtype.ext (Units.ext (by simp))
      map_mul' := fun a b => Subtype.ext (Units.ext (by simp [diagonal_mul_diagonal])) }
  let ex : Fin n → ℂ := fun k => ((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2
  let nr : Fin n → x.Kˣ →* ℂ := fun k =>
    { toFun := fun t => (‖(t : x.K)‖ : ℂ) ^ (-ex k)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [Units.val_mul, norm_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)] }
  let C : Fin n → (x.Kˣ →* ℂˣ) := fun k =>
    (zh.comp (dg.comp (MonoidHom.mulSingle (fun _ => x.Kˣ) k))) * (nr k).toHomUnits
  let T : σ.V →ₗ[ℂ] (GL (Fin n) x.K → ℂ) :=
    (f0.compLeft _) ∘ₗ (Submodule.subtype _) ∘ₗ leviFrobeniusMap hs pm
  have Te : ∀ g a, T (π g a) = rr g (T a) := fun g a => by
    show f0 ∘ (leviFrobeniusMap hs pm (π g a)).1 = _
    rw [equivariant_leviFrobeniusMap hs pm g a trivial]; rfl
  refine ⟨C, T, fun a b e => inj (Subtype.ext (funext fun g => ?_)), Te, fun a => ?_⟩
  · exact (f0i _).trans ((congrArg (· • Λ a0) (congrFun e g)).trans (f0i _).symm)
  refine Submodule.subset_span ⟨?_, fun b g hb => ?_⟩
  · refine Subgroup.isOpen_of_mem_nhds (g := 1)
      { carrier := {k | ∀ g, T a (g * k) = T a g}
        one_mem' := fun g => by simp
        mul_mem' := fun {p r} hp hr g => by rw [← mul_assoc, hr, hp]
        inv_mem' := fun {p} hp g => by rw [← hp (g * p⁻¹), inv_mul_cancel_right] } ?_
    filter_upwards [LocalHarmonicAnalysis.Jac.smooth_iff.1 hs a] with k hk
    intro g
    exact (congrFun (Te k a) g).symm.trans (by rw [hk])
  have anti' : ∀ p r : Fin n, r < p → μ p < μ r := fun p r h =>
    lt_of_le_of_ne (anti h.le) fun e => h.ne' (minj e)
  have hbP : b ∈ D.P μ := fun p r h => hb (by
    rcases lt_trichotomy r p with h' | h' | h'
    · exact h'
    · exact absurd h (by simp [h'])
    · exact absurd (anti' r p h') (not_lt.2 h.le))
  obtain ⟨u, hu, l, hl, e, e1, -⟩ := D.dec (μ := μ) trivial hbP
  have key : T a (b * g) = z ⟨l, hl⟩ * T a g := by
    show f0 (q (π (b * g) a)) = z ⟨l, hl⟩ * f0 (q (π g a))
    rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, pm.2 u hu,
      show q (π l (π g a)) = z ⟨l, hl⟩ • q (π g a) from (pm.1 ⟨l, hl⟩ _).trans (by rw [hz]; simp),
      map_smul, smul_eq_mul]
  have ld : ∀ k, l.val k k = b.val k k := fun k => by
    have := congrFun (congrFun e1 k) k
    simp only [leviPartMatrix, of_apply, if_true] at this
    exact this
  have off : ∀ p r, p ≠ r → l.val p r = 0 := fun p r h => mem_weightLeviGL.1 hl p r fun e => h (minj e)
  have lne : ∀ k, l.val k k ≠ 0 := fun k h => by
    have := congrFun (congrFun (show l.val * (l⁻¹ : GL (Fin n) _).val = 1 by simp) k) k
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun r _ hr => by rw [off k r hr.symm, zero_mul]) (by simp),
      h, zero_mul, one_apply_eq] at this
    exact zero_ne_one this
  let d : Fin n → x.Kˣ := fun k => Units.mk0 (l.val k k) (lne k)
  have el : (⟨l, hl⟩ : D.L μ) = dg d := Subtype.ext (Units.ext (Matrix.ext fun p r => by
    by_cases h : p = r
    · subst h; simp [dg, d]
    · simp [dg, off p r h, h]))
  have ez : z (dg d) = ∏ k, ((zh (dg (MonoidHom.mulSingle (fun _ => x.Kˣ) k (d k))) : ℂˣ) : ℂ) := by
    have h : zh.comp dg d = ∏ k, zh.comp dg (MonoidHom.mulSingle (fun _ => x.Kˣ) k (d k)) := by
      rw [← map_prod]; exact congrArg _ (Finset.univ_prod_mulSingle d).symm
    have h2 := congrArg (Units.coeHom ℂ) h
    rw [map_prod] at h2
    exact h2
  show T a (b * g) = _
  rw [key, el, ez]
  refine congrArg (· * T a g) (Finset.prod_congr rfl fun k _ => ?_)
  have hk : b.val k k = (d k : x.K) := (ld k).symm
  rw [hk, cK, dif_pos (d k).ne_zero, Units.mk0_val]
  show _ = ((zh (dg (MonoidHom.mulSingle (fun _ => x.Kˣ) k (d k))) : ℂˣ) : ℂ) * (‖(d k : x.K)‖ : ℂ) ^ (-ex k) *
    (‖(d k : x.K)‖ : ℂ) ^ ex k
  rw [mul_assoc, ← Complex.cpow_add _ _ (by simp), neg_add_cancel, Complex.cpow_zero, mul_one]

end ArtinGaloisProofs.BlockSatakeValues
