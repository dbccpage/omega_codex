import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.Statement
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter Matrix Polynomial AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Loc
theorem dim_one {H : Type} [Group H] (c : ∀ a b : H, a * b = b * a) {d} {ρ : H →* Mat d ℂ} (h : WeilDeligneTheory.Irred ρ) : d = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
  have s : ∀ g, ∃ a : ℂ, ∀ v, ρ g *ᵥ v = a • v := fun g => by
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (ρ g).mulVecLin
    refine ⟨a, fun v => Module.End.mem_eigenspace_iff.1
      (((h.2 (Module.End.eigenspace (ρ g).mulVecLin a) fun k v hv => ?_).resolve_left ha).ge Submodule.mem_top)⟩
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp only [mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, ← map_mul, c, map_mul, ← mulVec_mulVec, hv, mulVec_smul]
  obtain ⟨y, y0⟩ := exists_ne (0 : Fin d → ℂ)
  have := (h.2 (Submodule.span ℂ {y}) fun g v hv => (s g).elim fun a e => e v ▸ Submodule.smul_mem _ _ hv).resolve_left (by simpa)
  have e := finrank_span_singleton (K := ℂ) y0
  rw [this] at e
  simpa using e
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {χ : (Ew E w)ˣ →* ℂˣ}
abbrev chE (χ : (Ew E w)ˣ →* ℂˣ) : Rp (GLv (Fin 1) w) := twC (triv _) (χ.comp GeneralLinearGroup.det)
theorem nh (k : Continuous χ) : ∀ᶠ g : GLv (Fin 1) w in 𝓝 1, χ (GeneralLinearGroup.det g) = 1 :=
  (AutomorphicRepresentationsGL.Loc.char_open (χ.comp GeneralLinearGroup.det) (k.comp GeneralLinearGroup.continuous_det)).mono fun _ hg => Units.ext hg
theorem good_twist_rankOne {ρ : Rp (GLv (Fin 1) w)} (h : ρ.Good) (z) : (ρ.tw z).Good := by
  refine ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => ?_, h.2.1, fun W hW => h.2.2 W fun g y hy => ?_⟩
  · filter_upwards [LocalHarmonicAnalysis.Jac.smooth_iff.1 h.1 y, SymplecticTransfer.integralGLSubgroup_open.mem_nhds (SymplecticTransfer.IntegralGLSubgroup w _).one_mem] with g a b
    show (‖g.val.det‖ : ℂ) ^ z • ρ.π g y = y
    rw [a, (SymplecticTransfer.mem_integralGL_iff_norm_det.1 b).2]; simp
  · exact (W.smul_mem_iff (Complex.cpow_ne_zero_iff.2 (.inl (by simpa using g.det_ne_zero)))).1 (hW g y hy)
theorem nK (k : Continuous χ) {g} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 1)) : ‖(χ (GeneralLinearGroup.det g) : ℂ)‖ = 1 := by
  obtain ⟨C, hC⟩ := SymplecticTransfer.integralGLSubgroup_compact.exists_bound_of_continuousOn (f := fun g : GLv (Fin 1) w => (χ (GeneralLinearGroup.det g) : ℂ))
    (Units.continuous_val.comp (k.comp GeneralLinearGroup.continuous_det)).continuousOn
  have a : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 1), ‖(χ (GeneralLinearGroup.det g) : ℂ)‖ ≤ 1 := fun g hg => le_of_not_gt fun l => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C l
    exact hn.not_ge (by simpa using hC _ (pow_mem hg n))
  refine (a g hg).antisymm ?_
  have := a _ (inv_mem hg)
  rwa [map_inv, map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at this
theorem good_chE (k : Continuous χ) : (chE χ).Good :=
  ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => (nh k).mono fun g e => by
    show (χ (GeneralLinearGroup.det g) : ℂ) • y = y
    rw [e, Units.val_one, one_smul],
  LocalHarmonicAnalysis.Jac.irr_tw ⟨(inferInstance : Nontrivial ℂ), fun W _ => (eq_bot_or_eq_top (α := Submodule ℂ ℂ) W)⟩⟩
theorem hasChar_chE (k : Continuous χ) (g) : HasChar (chE χ) g (χ (GeneralLinearGroup.det g)) := ⟨_, nh k, fun J _ _ s => by
  have : FiniteDimensional ℂ (chE χ).Y := inferInstanceAs (FiniteDimensional ℂ ℂ)
  refine ⟨inferInstance, (χ (GeneralLinearGroup.det g) : ℂ) • 1, ?_, fun y => ?_⟩
  · have : Representation.invariants ((chE χ).π.comp J.subtype) = ⊤ := top_unique fun y _ j => by
      show (χ (GeneralLinearGroup.det j.1) : ℂ) • y = y
      rw [show χ (GeneralLinearGroup.det j.1) = 1 from s j.2, Units.val_one, one_smul]
    rw [map_smul, LinearMap.trace_one, this, finrank_top, show Module.finrank ℂ (chE χ).Y = 1 from Module.finrank_self ℂ]
    simp
  · exact (sub_self (_ : (chE χ).Y)).symm ▸ zero_mem _⟩
theorem essSq_chE (k : Continuous χ) : EssSq (chE χ) := by
  have q : 1 < SymplecticTransfer.qv w := SymplecticTransfer.one_lt_residueCard₇ w
  set t : ℝ := -Real.logb (SymplecticTransfer.qv w) ‖(χ (SymplecticTransfer.unif w) : ℂ)‖
  have n : ∀ a, ‖(χ a : ℂ)‖ = ‖a.val‖ ^ t := fun a => by
    obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow a.ne_zero
    have d : ∀ b : (Ew E w)ˣ, GeneralLinearGroup.det (SymplecticTransfer.dg fun _ : Fin 1 => b) = b := fun b => Units.ext (by simp [SymplecticTransfer.diagonalGL_val])
    have := nK k (g := SymplecticTransfer.dg fun _ => a * SymplecticTransfer.unif w ^ m) (SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun _ => by
      rw [Units.val_mul, norm_mul, hm, SymplecticTransfer.norm_unif_zpow, ← zpow_add₀ (SymplecticTransfer.residueCard_pos₃ w).ne']; simp)
    rw [d, map_mul, map_zpow, Units.val_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow] at this
    have p : 0 < ‖(χ (SymplecticTransfer.unif w) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
    rw [hm, ← Real.rpow_intCast, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ w).le, mul_comm, Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ w).le,
      Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ w).le, Real.rpow_logb (SymplecticTransfer.residueCard_pos₃ w) q.ne' p, Real.rpow_intCast, _root_.inv_zpow]
    exact eq_inv_of_mul_eq_one_left this
  have n0 : ∀ g : GLv (Fin 1) w, 0 < ‖g.val.det‖ := fun g => norm_pos_iff.2 (GeneralLinearGroup.det g).ne_zero
  let ρ := (chE χ).tw (-t)
  let π : Representation ℂ (GLv (Fin 1) w) ℂ := ρ.π
  have e : ∀ g (y : ℂ), π g y = ((‖g.val.det‖ : ℂ) ^ (-t : ℂ) * (χ (GeneralLinearGroup.det g) : ℂ)) * y := fun g y => (mul_assoc _ _ _).symm
  have u : ∀ g : GLv (Fin 1) w, ‖(‖g.val.det‖ : ℂ) ^ (-t : ℂ) * χ (GeneralLinearGroup.det g)‖ = 1 := fun g => by
    rw [norm_mul, n, Complex.norm_cpow_eq_rpow_re_of_pos (n0 g), GeneralLinearGroup.val_det_apply, ← Real.rpow_add (n0 g)]; simp
  have G : ρ.Good := good_twist_rankOne (good_chE k) _
  refine ⟨{ V := ℂ, π := π, smooth := G.1, irr := G.2, ip := innerₛₗ ℂ, ip_pos := fun x h => ?_, ip_symm := fun x y => ?_
            ip_inv := fun g x y => ?_, sq := fun x y => ?_ }, t, tw_tw t⟩
  · simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, h]
  · simp [mul_comm]
  · have := Complex.mul_conj' ((‖g.val.det‖ : ℂ) ^ (-t : ℂ) * χ (GeneralLinearGroup.det g))
    rw [u, Complex.ofReal_one, one_pow] at this
    simp only [e, innerₛₗ_apply_apply, RCLike.inner_apply, map_mul] at this ⊢
    linear_combination (y * (starRingEnd ℂ) x) * this
  · have : ∀ g, ‖innerₛₗ ℂ x (π g y)‖ₑ ^ 2 = ‖x‖ₑ ^ 2 * ‖y‖ₑ ^ 2 := fun g => by
      simp only [← ofReal_norm_eq_enorm, e, innerₛₗ_apply_apply, RCLike.inner_apply, norm_mul (_ * y), norm_mul _ y, u, RCLike.norm_conj]
      rw [one_mul, ENNReal.ofReal_mul (norm_nonneg _), mul_pow, mul_comm]
    simp only [this, setLIntegral_const]
    refine ENNReal.mul_lt_top (by finiteness) ((measure_mono fun g hg => ?_).trans_lt SymplecticTransfer.integralGLSubgroup_compact.measure_lt_top)
    exact SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← det_fin_one g.val]; exact le_of_eq hg, hg⟩
abbrev fD (D : Type) [Ring D] [Algebra (Ew E w) D] : (Ew E w)ˣ →* Dˣ := Units.map (algebraMap (Ew E w) D).toMonoidHom
theorem match_iff {D : Type} [Ring D] [Algebra (Ew E w) D] [FiniteDimensional (Ew E w) D] [Nontrivial D]
    (hd : Module.finrank (Ew E w) D = 1) (sf : Function.Surjective (fD (w := w) D)) (g : GLv (Fin 1) w) (g' : Dˣ) :
    Match g g' ↔ g' = fD D (GeneralLinearGroup.det g) := by
    obtain ⟨a, rfl⟩ := sf g'
    have e1 : g.val.charpoly = X - C (g.val.det) := by simp [charpoly, det_fin_one]
    have e2 : (LinearMap.mulLeft (Ew E w) (fD D a : D)).charpoly = X - C a.val := by
      rw [show LinearMap.mulLeft (Ew E w) (fD D a : D) = algebraMap _ _ a.val from LinearMap.ext fun y => by simp [fD, Algebra.smul_def],
        ← LinearMap.charpoly_toMatrix _ (Module.finBasisOfFinrankEq _ _ hd)]
      simp [charpoly, det_fin_one, Algebra.algebraMap_eq_smul_one, LinearMap.toMatrix_apply]
    rw [Match, IsPrd, e1, e2, pow_one]
    refine ⟨fun h => congrArg (fD D) (Units.ext (C_injective (sub_right_injective h.2.2)).symm), fun h => ⟨separable_X_sub_C, monic_X_sub_C _, ?_⟩⟩
    rw [show a.val = g.val.det from (algebraMap (Ew E w) D).injective (congrArg Units.val h)]
theorem local_jacquetLanglands_rank_one : LocalJacquetLanglandsRank 1 := fun E _ _ w D _ _ _ _ _ _ hu _ hd d ρ o i => by
  have nt : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Ew E w) (by omega)
  have sj : ∀ y : D, ∃ a : Ew E w, algebraMap _ _ a = y := fun y =>
    ((finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).1 hd y).imp fun a e => by rwa [Algebra.algebraMap_eq_smul_one]
  let f : (Ew E w)ˣ →* Dˣ := fD D
  have sf : Function.Surjective f := fun y => by
    obtain ⟨a, e⟩ := sj y
    exact ⟨Units.mk0 a fun z => y.ne_zero (by rw [← e, z, map_zero]), Units.ext e⟩
  obtain rfl := dim_one (fun a b => by
    obtain ⟨a, rfl⟩ := sf a; obtain ⟨b, rfl⟩ := sf b; rw [← map_mul, mul_comm, map_mul]) i
  let χ : (Ew E w)ˣ →* ℂˣ := ((detMonoidHom.comp ρ).comp f).toHomUnits
  have cf : Continuous f := Continuous.units_map _ (by
    have := IsModuleTopology.toContinuousSMul (Ew E w) D
    exact ((continuous_id (X := Ew E w)).smul (continuous_const (y := (1 : D)))).congr fun a => (Algebra.algebraMap_eq_smul_one a).symm)
  have k : Continuous χ := continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr (by
    filter_upwards [(o.preimage cf).mem_nhds (x := 1) (by simp)] with a ha
    exact Units.ext (by simp [χ, show ρ (f a) = 1 from ha])))
  have M := match_iff hd sf
  have tr : ∀ a, (ρ (f a)).trace = χ a := fun a => by simp [χ, det_fin_one, trace_fin_one]
  refine ⟨chE χ, ⟨essSq_chE k, fun g g' m => by simpa [(M g g').1 m, show (ρ (fD D _)).trace = _ from tr _] using hasChar_chE k g⟩, fun σ' ⟨⟨δ, t, e⟩, h⟩ => ?_⟩
  have G : σ'.Good := DefiniteUnitaryGroup.good_iso (Lc.RIso.symm e) (good_twist_rankOne (ρ := AutomorphicComparison.squareIntegrableRep δ) ⟨δ.smooth, δ.irr⟩ _)
  obtain ⟨χ', k', i'⟩ := Ld.exists_iso_character_twist_of_gl_one G
  obtain rfl : χ' = χ := MonoidHom.ext fun a => Units.ext (by
    have := HasChar.uniq G.1 (HasChar.iso i' (hasChar_chE k' (GeneralLinearGroup.scalar _ a))) (h _ _ ((M _ _).2 rfl))
    simpa [show (ρ (fD D _)).trace = _ from tr _] using this)
  exact i'
end LocalCoefficients.Loc
end
end
section
open scoped NumberField Topology Classical
open MeasureTheory Filter AutomorphicRepresentationsGL UnitaryTraceComparison
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Loc
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] {D : Set H}
theorem cusp_chr (hD : IsFundamentalDomain Γ D μ) {C} (hC : IsCompact C) (h : ∀ x, ∃ γ ∈ Γ, γ * x ∈ C) (c : H →* ℂˣ)
    (k : Continuous c) (t : ∀ γ ∈ Γ, c γ = 1) : SymplecticTransfer.CuspRep Γ ∅ μ D (Submodule.span ℂ {fun g => (c g : ℂ)}) := by
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using (fd_le hD h).trans_lt hC.measure_lt_top⟩
  set f : H → ℂ := fun g => (c g : ℂ)
  have n0 : f ≠ 0 := fun e => (c 1).ne_zero (congrFun e 1)
  have cf : Continuous f := Units.continuous_val.comp k
  have iv : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g := fun γ a g => by simp [f, t γ a]
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn cf.continuousOn
  have m1 : MemLp f 2 (μ.restrict D) := MemLp.of_bound cf.aestronglyMeasurable M (.of_forall fun g => by
    obtain ⟨γ, a, b⟩ := h g
    exact iv γ a g ▸ hM _ b)
  refine ⟨⟨fun φ hφ => ?_, fun g φ hφ => ?_, fun φ hφ ha => ?_⟩, by simpa using n0, fun τ hτ _ => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    exact ⟨cf.const_smul a, fun γ p g => congrArg (a • ·) (iv γ p g), m1.const_smul a, fun _ h => h.elim⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hφ
    exact Submodule.mem_span_singleton.2 ⟨a * c g, funext fun x => by simp [SymplecticTransfer.rt, f]; ring⟩
  · have : hφ.2.2.1.toLp φ ∈ closure (Submodule.span ℂ {m1.toLp f} : Set _) :=
      EMetric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨ψ, a, b⟩ := ha ε hε
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
        refine ⟨c • m1.toLp f, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), lt_of_eq_of_lt ?_ b⟩
        rw [← MemLp.toLp_const_smul, Lp.edist_toLp_toLp]
    rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at this
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 this
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff] at e
    exact Submodule.mem_span_singleton.2 ⟨a, eq_of_ae hD (cf.const_smul a) hφ.1 (fun γ p g => congrArg (a • ·) (iv γ p g)) hφ.2.1 e⟩
  · exact ((nonzero_span_atom _ n0).le_iff.1 hτ)
theorem nrm_ne (hD : IsFundamentalDomain Γ D μ) {𝒩 σ f} (h : SymplecticTransfer.CuspRep Γ 𝒩 μ D σ) (m : f ∈ σ) (f0 : f ≠ 0) :
    eLpNorm f 2 (μ.restrict D) ≠ 0 ∧ eLpNorm f 2 (μ.restrict D) ≠ ⊤ := by
  have p := h.1.1 m
  exact ⟨fun e => f0 (eq_of_ae hD p.1 continuous_zero p.2.1 (fun _ _ _ => rfl)
    ((eLpNorm_eq_zero_iff two_ne_zero).1 e)), p.2.2.1.eLpNorm_ne_top⟩
end
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H]
def uch (c : G →* ℂˣ) (k : Continuous c) (n : ∀ g, ‖(c g : ℂ)‖ = 1) : SymplecticTransfer.URep G where
  E := ℂ
  ρ := { toFun := fun g => ⟨LinearEquiv.smulOfUnit (c g), fun y => by
           show ‖(c g : ℂ) * y‖ = _
           rw [norm_mul, n, one_mul]⟩
         map_one' := LinearIsometryEquiv.ext fun y => by
           show (c 1 : ℂ) * y = y
           simp
         map_mul' := fun a b => LinearIsometryEquiv.ext fun y => by
           show (c (a * b) : ℂ) * y = c a * (c b * y)
           simp [mul_assoc] }
  cont y := (Units.continuous_val.comp k).mul continuous_const
  nontriv := inferInstance
  irr W _ _ := eq_bot_or_eq_top W
theorem occ_uch_of_eigenfunction {c : G →* ℂˣ} {k n} {i : G → H} {V : Submodule ℂ (H → ℂ)} {nr : (H → ℂ) → ENNReal} {f} (m : f ∈ V)
    (e : ∀ g, SymplecticTransfer.rt (i g) f = (c g : ℂ) • f) (s : ∀ a : ℂ, nr (a • f) = ‖a‖ₑ * nr f) (h : nr f ≠ 0 ∧ nr f ≠ ⊤) :
    OccursIn (uch c k n) i V nr := by
  refine ⟨⊤, LinearMap.toSpanSingleton ℂ _ ((((nr f).toReal⁻¹ : ℝ) : ℂ) • f), (top_ne_bot (α := Submodule ℂ ℂ)),
    fun (y : ℂ) _ => ⟨V.smul_mem _ (V.smul_mem _ m), ?_, fun g => ⟨trivial, ?_⟩⟩⟩
  · show nr (y • _ • f) = ‖y‖ₑ
    rw [smul_smul, s, enorm_mul, mul_assoc, ← ofReal_norm_eq_enorm (_ : ℂ), ← ofReal_norm_eq_enorm (((_ : ℝ) : ℂ)), Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h.1 h.2), ENNReal.ofReal_toReal h.2,
      ENNReal.inv_mul_cancel h.1 h.2, mul_one]
  · show ((c g : ℂ) * y) • (_ : ℂ) • f = SymplecticTransfer.rt (i g) (y • (_ : ℂ) • f)
    rw [show ∀ a b : ℂ, SymplecticTransfer.rt (i g) (a • b • f) = a • b • SymplecticTransfer.rt (i g) f from fun _ _ => rfl, e]
    simp only [smul_smul]; congr 1; ring
theorem scalar_action_of_occ_span {X : SymplecticTransfer.URep G} {c : G → ℂ} {i : G → H} {nr : (H → ℂ) → ENNReal} {f : H → ℂ} (z : nr 0 = 0)
    (e : ∀ g, SymplecticTransfer.rt (i g) f = c g • f) (o : OccursIn X i (Submodule.span ℂ {f}) nr) (g y) : X.ρ g y = c g • y := by
  obtain ⟨X₀, j, x0, h⟩ := o
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 x0
  have a : ∀ g, X.ρ g u = c g • u := fun g => by
    have m := X₀.sub_mem ((h u hu).2.2 g).1 (X₀.smul_mem (c g) hu)
    have := (h _ m).2.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h u hu).1
    rw [map_sub, ((h u hu).2.2 g).2, map_smul, ← hb, show SymplecticTransfer.rt (i g) (b • f) = b • SymplecticTransfer.rt (i g) f from rfl, e,
      smul_comm, sub_self, z] at this
    exact sub_eq_zero.1 (enorm_eq_zero.1 this.symm)
  have t := (X.irr (Submodule.span ℂ {u}) (Submodule.closed_of_finiteDimensional _) fun g x hx => by
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, a]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))).resolve_left (by simpa)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (t.ge (Submodule.mem_top (x := y)))
  rw [map_smul, a, smul_comm]
end LocalCoefficients.Loc
end
end
