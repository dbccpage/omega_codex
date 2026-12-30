import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.InvariantAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.PolarParts
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology
open PadicHodge (Cfl Qp)
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec hiding deg Emb
open Blk Blk.Tilt Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} (Λ : Legs F) {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [NormedAlgebra ℂ_[p] S] [IsScalarTower (PadicAlgCl p) ℂ_[p] S]
set_option linter.unusedSectionVars false
variable {x : Blk.Per p R} {σ : Emb p K} {N : ℕ}

theorem fontaineMap_smul_io (g : Weil p) (f) : fontaineMap (g • io Λ R f) = algebraMap _ _ (Hol.ev _ (move Λ.B1.D g (gen Λ)) f) := by
  refine (((hasSum_periodEval R f).const_smul g).mapL fontaineMap).unique (((hasSum_ev f _).map _ (continuous_algebraMap ℂ_[p] R)).congr_fun fun a => ?_)
  have : g • pm Λ R (df a 0) = Per.inf R (PadicHodge.tm (Leg.tilt Λ.B1.D (move Λ.B1.D g (gen Λ)) a)) := by
    rw [← Per.map_inf (isHom_scalarMap p R), Div.inf_tm', ← xi_apply, xi_move]; simp [pm, xm_df_eq_div]
  rw [smul_comm, map_smul, this, fontaineMap_inf_eq_theta]; simp [scalarMap_eq_algebraMap]

theorem exists_frame (p2 : p ≠ 2) : ∃ Fr : Frame K, ∀ σ, Fr.l σ = iota Λ.B1.D (gen Λ) (holomorphicEmbeddingFunction Λ σ) ∧ move Λ.B1.D (Fr.pt σ) (gen Λ) = Λ.t σ := by
  choose g hg using exists_weil_emb (K := K)
  let Fr : Frame K := ⟨g, hg, fun σ => iota Λ.B1.D (gen Λ) (holomorphicEmbeddingFunction Λ σ), fun σ h => by
    obtain ⟨τ, ne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [AlgHom.card]; exact two Λ) σ
    have := (val_periodEval (R := ℂ_[p]) (y := ⟨_, t_ne Λ τ⟩) (holomorphicEmbeddingFunction Λ σ)).symm
    rw [periodEval_apply, h] at this
    exact l_ne Λ ne (by simpa using this), fun σ w => by rw [smul_iota_gen, ← map_smul]; congr 1; ext; simp [l_smul]⟩
  have this (σ) : ∃ w : weil K, move Λ.B1.D (g σ * w) (gen Λ) = Λ.t σ := by
    have h : fontaineMap (g σ • iota Λ.B1.D (gen Λ) (holomorphicEmbeddingFunction Λ σ)) = 0 := (Fr.per_eq_zero p2 σ σ).2 rfl
    rw [smul_iota, fontaineMap_iota, eval_ellFunction] at h
    obtain ⟨a, e⟩ := Leg.CoverConjugation.exists_smul (base Λ σ) h
    have a0 := left_ne_zero_of_smul (e ▸ move_ne Λ (g σ) (gen Λ))
    exact (recip_surjective (.mk0 _ (inv_ne_zero a0))).imp fun w h => by rw [move_mul, move_gen, move_smul, e, h, Units.val_mk0, inv_smul_smul₀ a0]
  choose w e using this
  exact ⟨{ Fr with pt σ := g σ * w σ, gal_pt σ a := by rw [map_mul, ← hg]; exact congrArg (gal (g σ)) ((w σ).2 a) }, fun σ => ⟨rfl, e σ⟩⟩

variable (p2 : p ≠ 2)
def raw : Frame K := (exists_frame Λ p2).choose
theorem raw_l_eq_iota : (raw Λ p2).l σ = iota Λ.B1.D (gen Λ) (holomorphicEmbeddingFunction Λ σ) := ((exists_frame Λ p2).choose_spec σ).1
theorem move_raw_pt_gen : move Λ.B1.D ((raw Λ p2).pt σ) (gen Λ) = Λ.t σ := ((exists_frame Λ p2).choose_spec σ).2
theorem raw_per_eq (τ) : (raw Λ p2).per σ τ = Λ.l τ (Λ.t σ) := by rw [Frame.per, raw_l_eq_iota, smul_iota, fontaineMap_iota, move_raw_pt_gen, eval_ellFunction]
theorem raw_ell_eq_io : (raw Λ p2).ell R σ = io Λ R (holomorphicEmbeddingFunction Λ σ) := by rw [Frame.ell, raw_l_eq_iota, periodEval_apply]
theorem toPer_ell : toPer (Fn.ell Λ R σ) = (raw Λ p2).ell R σ := by rw [raw_ell_eq_io]; exact toPer_eq (periodEval_mem_invariants _) (by simp)

def frame : Frame K := { raw Λ p2 with
  l σ := Λ.per σ σ • (raw Λ p2).l σ
  l_ne σ := smul_ne_zero (per_ne Λ _ _) (Frame.l_ne _ _)
  smul_l σ w := by rw [smul_comm, Frame.smul_l, smul_comm] }

theorem evalAtZero_eq_val_of_mem_invariants (h : x ∈ Inv K R) : atT R (raw Λ p2) σ x = val ⟨_, t_ne Λ σ⟩ x := by
  refine inv_ind Λ h (isClosed_eq (fontaineMap.continuous.comp (continuous_const_smul ((raw Λ p2).pt σ))) (val _).continuous) (fun r q => ?_)
    fun _ _ a b => by simp only [map_add, a, b]
  obtain ⟨a, b, rfl⟩ := exists_df q
  have e : pm Λ R (df a b) * io Λ R (tt _ b) = io Λ R (tt _ a) := by
    simp only [periodEval_apply, iota_tt, Per.map_teichmuller_of_isHom]
    rw [pm, ← map_mul, xm_df_eq_div, div_mul_cancel₀ _ (character_apply_ne_zero₂ (rd_point_pos (gen Λ)) norm_xi b)]
  have := congr(fontaineMap ((raw Λ p2).pt σ • $e))
  simp only [smul_mul', fontaineMap_mul, fontaineMap_smul_io, move_raw_pt_gen, ev_tt] at this
  show fontaineMap _ = _
  rw [smul_comm, map_smul _ r, map_smul _ r, val_periodMonomial, ym_df_eq_div, div_eq_mul_inv, map_mul, ← this, mul_assoc, ← map_mul,
    mul_inv_cancel₀ (character_apply_ne_zero₂ (rd_point_pos ⟨_, t_ne Λ σ⟩) (norm_addChar _) b), map_one, mul_one]

theorem tendsto_toward {f} (h : f ∈ Λ.B1.D.hol) (z) : Tendsto (fun y => f y.1) (toward Λ z) (𝓝 (f z)) := by
  have := Disc.tendsto_of_T ((Λ.B1.add_mor.mono le_top).comp_mem h) (l := toward Λ z) (x := fun y => (y.1 - z, z)) (y := (0, z)) <| by
    rintro (i | i) a
    swap; exact tendsto_const_nhds
    obtain rfl := Subsingleton.elim 0 i
    obtain rfl | a0 := eq_or_ne a 0
    · simp [tendsto_const_nhds]
    have e : (0 : ℝ) ^ (a.1 : ℝ) = 0 := Real.zero_rpow (by simpa using a0)
    show Tendsto (fun y : Pts Λ => Λ.B1.D.T (y.1 - z) 0 a) _ (𝓝 (Λ.B1.D.T 0 0 a))
    rw [show Λ.B1.D.T 0 0 a = 0 from norm_eq_zero.1 (by rw [norm_addChar, ← rad_eq, Λ.B1.rad_zero, e]), tendsto_zero_iff_norm_tendsto_zero, ← e]
    simp only [norm_addChar _ a, ← rad_eq]
    exact tendsto_comap.rpow_const (.inr (Ser.exponent_nonneg₂ a))
  simpa using this

theorem isBigO_van (h : x ∈ Inv K R) (v : x ∈ van R (raw Λ p2) σ N (deg ((raw Λ p2).pt σ))) {u : Kˣ} (u1 : ‖(u : K)‖ = 1) :
    (val · x) =O[toward Λ (u • Λ.t σ)] fun y => Λ.l σ y ^ N := by
  obtain ⟨q, e⟩ := (mem_van _).1 v
  have reg := (reg_res R (raw Λ p2) p2 σ (.pure (deg ((raw Λ p2).pt σ)))).pow N
  rw [raw_ell_eq_io, ← map_pow, ← map_pow] at e reg
  have fx (g) (k : g ∈ reciprocityKer K) : Ann.ia g q = q := reg <| by
    have := res_fixed h (.pure (deg ((raw Λ p2).pt σ))) g k
    rwa [e, map_mul, res_fixed (periodEval_mem_invariants _) _ g k] at this
  have r : ‖Λ.B1.D.T (u • Λ.t σ) 0 1‖ = circ Λ (deg ((raw Λ p2).pt σ)) := by
    obtain ⟨w, rfl⟩ := recip_surjective u
    simpa [← xi_move, norm_xi, rd, circ, move_mul, move_gen, move_smul, move_raw_pt_gen, deg_eq_zero.2 u1, Units.smul_def] using
      norm_weil_smul ((raw Λ p2).pt σ * w.1) (xi Λ.B1.D (gen Λ) 1)
  refine .of_bound ‖q‖ ((Metric.tendsto_nhds.1 (tendsto_toward Λ (Disc.T_mem 0 1) _) _ (rd_point_pos (u • ⟨_, t_ne Λ σ⟩))).mono fun y hy => ?_)
  have l := (circ_anti Λ).injective ((circ_lr (y := y)).trans ((LF.norm_eq_of_near ((dist_eq_norm' _ _).symm.trans_lt hy)).trans r))
  have t : Tendsto (fun ε => ‖Λ.l σ y ^ N‖ * (‖q‖ + ε) + ‖Per.res (.pure (deg ((raw Λ p2).pt σ))) (io Λ R (holomorphicEmbeddingFunction Λ σ ^ N))‖ * ε) (𝓝[>] 0) (𝓝 (‖q‖ * ‖Λ.l σ y ^ N‖)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by ring))
  refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun ε (e0 : 0 < ε) => ?_)
  obtain ⟨z, a, b⟩ := exists_laurentPolynomial_approx Λ fx e0
  refine (norm_le_insert (val y (io Λ R (holomorphicEmbeddingFunction Λ σ ^ N) * z)) _).trans (add_le_add ?_ ?_)
  · rw [val_mul (periodEval_mem_invariants _) (mem_invariants_of_mem_laurent a), val_periodEval]
    exact norm_mul_le_of_le (by rw [norm_algebraMap', map_pow, eval_ellFunction])
      ((norm_val_le (mem_invariants_of_mem_laurent a) (NonemptyInterval.mem_pure.2 l)).trans ((norm_le_insert' _ q).trans (add_le_add le_rfl b.le)))
  · rw [← map_sub]
    refine (norm_val_le (sub_mem (mul_mem (periodEval_mem_invariants _) (mem_invariants_of_mem_laurent a)) h) (NonemptyInterval.mem_pure.2 l)).trans ?_
    rw [map_sub, e, map_mul, ← mul_sub]; exact norm_mul_le_of_le le_rfl b.le

variable (σ) in
theorem exists_step {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} (lc : IsLocallyConstant ϑ) (N0 : 0 < N) : ∃ e : Hol Λ.B1.D, ∀ u : Kˣ, ‖(u : K)‖ = 1 →
    holomorphicEmbeddingFunction Λ σ ^ N ∣ (ϑ u : ℂ_[p]) • dil Λ u e - e ∧ (fun y => Hol.ev _ y.1 e - ϑ u⁻¹) =O[toward Λ (u • Λ.t σ)] fun y => Λ.l σ y ^ N := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : K →*₀ ℂ_[p], ∀ u : Kˣ, χ u = ϑ u := ⟨(MulChar.ofUnitHom ϑ.1).toMonoidWithZeroHom, MulChar.ofUnitHom_coe _⟩
  have Ψ := isSchwartz_onUnits (χ := χ) (k := 0) <| by
    rw [HasIntegerWeights, ← Units.val_one, ← Units.isOpenEmbedding_val.map_nhds_eq]
    exact (lc.eventually_eq 1).mono fun u h => by simp [hχ, h, C.Rec.algChar]
  have Z : Λ.B1.D.IsZeros (fun _ => Λ.l σ ^ N) fun a : K => a • Λ.t σ := (base Λ σ).zeros.pow (fun _ => by omega)
  obtain ⟨e, st, v⟩ := Z.exists_step Ψ.1 Ψ.2
  replace v (a : K) : e (a • Λ.t σ) = if ‖a‖ = 1 then (χ a)⁻¹ else 0 := (congrFun v a).trans (by simp [C.Rec.onUnits, C.Rec.smooth, C.Rec.algChar]; rfl)
  have I {f} : f ∈ Λ.B1.D.ideal (fun _ : Fin 1 => Λ.l σ ^ N) ↔ ∃ k : Hol Λ.B1.D, ∀ y, Hol.ev _ y k * Λ.l σ y ^ N = f y := by
    rw [Disc.ideal, Set.range_const, Submodule.mem_span_singleton]; exact exists_congr fun _ => funext_iff
  refine ⟨Hol.mk _ e, fun u u1 => ⟨?_, ?_⟩⟩
  · have D {f g} (h : f ∈ Λ.B1.D.ideal (fun _ : Fin 1 => Λ.l σ ^ N)) (c : ℂ_[p]) (e : g = fun y => c * f (u.1 • y)) :
        g ∈ Λ.B1.D.ideal (fun _ : Fin 1 => Λ.l σ ^ N) :=
      (I.1 h).elim fun k h => I.2 ⟨(c * (σ u : ℂ_[p]) ^ N) • dil Λ u k, fun y => by simp only [e, ← h, l_smul, map_smul, ev_dil, smul_eq_mul]; ring⟩
    obtain ⟨s, hs⟩ := st.sep
    obtain ⟨P, P1, P2⟩ := st.fin
    have st' : Λ.B1.D.IsStep (fun _ => Λ.l σ ^ N) fun y => ϑ u * e (u.1 • y) :=
      ⟨mul_mem (Disc.const_mem (Subring.mem_top _)) (((Λ.B1.smul_mor u).mono le_top).comp_mem st.mem),
        ⟨s.map (ϑ u).mulLeft.toEmbedding, D hs (ϑ u ^ s.card) (by simp [← mul_sub, Finset.prod_mul_distrib])⟩,
        _, ((Λ.B1.smul_mor u).isAdic (Λ.B1.smul_mor u.1⁻¹) (inv_smul_smul₀ u.ne_zero)).isSys P1, fun i => D (P2 i) (ϑ u) (funext fun _ => mul_assoc ..)⟩
    obtain ⟨k, h⟩ := I.1 (Z.step_unique st' st (funext fun a => by
      simp only [Function.comp, smul_smul, v, norm_mul, u1, one_mul, map_mul, hχ, mul_ite, mul_zero, mul_inv, mul_inv_cancel_left₀ (ϑ u).ne_zero]))
    exact Dvd.intro_left k (by ext; simp [h, Hol.ev_mk st.mem])
  · obtain ⟨s, s1, s2⟩ := Disc.ReciprocityFractions.IsSeparableRootModulo.erase st.sep st.mem (e (u • Λ.t σ))
    obtain ⟨k, h⟩ := I.1 s2
    have t := tendsto_finsetProd s fun c _ => (tendsto_toward Λ st.mem (u • Λ.t σ)).sub_const c
    have nz : ∏ c ∈ s, (e (u • Λ.t σ) - c) ≠ 0 := by simpa [Finset.prod_eq_zero_iff, sub_eq_zero]
    refine ((((t.inv₀ nz).mul (tendsto_toward Λ (Hol.mem _ k) _)).isBigO_one ℂ_[p]).mul (Asymptotics.isBigO_refl (fun y : Pts Λ => Λ.l σ y ^ N) _)).congr'
      ((t.eventually_ne nz).mono fun y hy => ?_) (by simp)
    simp only [mul_assoc, h, Pi.mul_apply, Finset.prod_apply, Pi.sub_apply, inv_mul_cancel_left₀ hy, Hol.ev_mk st.mem]
    rw [Units.smul_def, v, if_pos u1]; simp [hχ]

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
