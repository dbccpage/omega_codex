import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.CircleQuotient
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.Period
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.StandardFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  (F : Frame K) (σ : Emb p K)

attribute [-simp] NonemptyInterval.pure_zero

theorem exists_quot {A : Type} [NormedCommRing A] [Algebra R A] [IsBoundedSMul R A] [IsUltrametricDist A] [CompleteSpace A] (I : Ideal A)
    (cl : IsClosed (I : Set A)) : ∃ (Q : Type) (_ : NormedCommRing Q) (_ : Algebra R Q) (_ : CompleteSpace Q) (μ : A →ₐ[R] Q), IsOpenQuotientMap μ ∧
      (∀ x, μ x = 0 ↔ x ∈ I) ∧ (∀ x, ‖μ x‖ ≤ ‖x‖) ∧ (∀ q, ∀ M > ‖q‖, ∃ x, μ x = q ∧ ‖x‖ ≤ M) ∧ IsUltrametricDist Q := by
  have ge : ∀ q : A ⧸ I, ∀ M > ‖q‖, ∃ x, Ideal.Quotient.mk I x = q ∧ ‖x‖ ≤ M := fun q M h =>
    (Ideal.Quotient.norm_mk_lt q (sub_pos.2 h)).imp fun x h => ⟨h.1, by linarith⟩
  refine ⟨A ⧸ I, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ R I, QuotientRing.isOpenQuotientMap_mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem,
    Ideal.Quotient.norm_mk_le I, ge, .isUltrametricDist_of_forall_norm_add_le_max_norm fun a b => le_of_forall_gt_imp_ge_of_dense fun M h => ?_⟩
  obtain ⟨x, rfl, a⟩ := ge a M (max_lt_iff.1 h).1
  obtain ⟨y, rfl, b⟩ := ge b M (max_lt_iff.1 h).2
  exact (Ideal.Quotient.norm_mk_le I (x + y)).trans ((IsUltrametricDist.norm_add_le_max x y).trans (max_le a b))

abbrev circ : Ivl := .pure (deg (F.pt σ))

variable (R) in
structure Fibre where
  Q : Type
  [ring : NormedCommRing Q] [alg : Algebra R Q] [bdd : IsBoundedSMul R Q] [ultra : IsUltrametricDist Q] [complete : CompleteSpace Q]
  μ : Ann p R (circ F σ) →ₐ[R] Q
  quot : IsOpenQuotientMap μ
  ker : ∀ x, μ x = 0 ↔ Per.res _ (F.ell R σ) ∣ x
  fib : Fib p R (inertia K) Q
  cyc : ∀ g, cyc (fib.κ g) = cyc g.1
  ρ : ∀ g x, fib.ρ g (μ x) = μ (Ann.ia g.1 x)
  ev : ∀ x, fib.ev (μ (Per.res _ x)) = fontaineMap (F.pt σ • x)

attribute [instance] Fibre.ring Fibre.alg Fibre.bdd Fibre.ultra Fibre.complete

theorem annulusAction_res_inertia (g : inertia K) (J) (x : Per p R) : Ann.ia g.1 (Per.res J x) = Per.res J (g.1 • x) := by rw [Ann.annulusAction_eq_of_deg_zero (deg_inertia g), Ann.act_res]

def onI (δ : Kˣ →ₜ* Rˣ) : inertia K →ₜ* R := .comp ⟨Units.coeHom R, Units.continuous_val⟩ (δ.comp (recip.comp ofI))
theorem onInertia_apply (δ : Kˣ →ₜ* Rˣ) (g) : onI δ g = δ (recip (ofI g)) := rfl

theorem annulusAction_res_ell (g : inertia K) (J) : Ann.ia g.1 (Per.res J (F.ell R σ)) = onI (emb R σ) g • Per.res J (F.ell R σ) := by
  rw [annulusAction_res_inertia, ← coe_ofInertia, F.smul_ell, map_smul]; rfl

theorem norm_recip_eq_one (w : weil K) : ‖(recip w : K)‖ = 1 ↔ deg w.1 = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, and_comm]
  exact and_congr (by simpa using Div.norm_recip_le (v := 1) (w := w)) (by simpa using Div.norm_recip_le (v := w) (w := 1))

variable (hp : p ≠ 2) [F.IsStd]
include hp

theorem ell_dvd_theta (a : OE K) {A : Ainf p} (h : (θ p A : ℂ_[p]) = σ (Div.ofO a)) :
    Per.res (circ F σ) (F.ell R σ) ∣ algebraMap R _ (algebraMap _ R (σ (Div.ofO a))) - Per.res _ ((F.pt σ)⁻¹ • Per.inf R A) := by
  have ty : deg (F.pt σ) ∈ Div.RadiiOfType σ := ⟨_, rfl, F.gal_pt σ⟩
  have d := (Div.point K).dvd_Ψ (r := LocalCoefficients.Gal.al a - LocalCoefficients.Gal.sT (gal (F.pt σ)⁻¹) (O.iT K A)) ty (by
    rw [map_sub, LocalCoefficients.Gal.thS_al, Div.galois_ofAinf, O.thetaEmbedding_ainfInclusion, θ_σA, sub_eq_zero]
    change _ = σC (gal (F.pt σ)⁻¹) (θ p A : ℂ_[p])
    rw [h, σC_coe, ← F.gal_pt]; simp [Div.coe_ofIntegers])
  have e := Div.smul_Ψ (σ := σ) (n := 0) (F.pt σ)⁻¹ (O.iT K A)
  rw [deg_inv, sub_neg_eq_add, zero_add, Div.psi_ofAinf, show Div.fA (-0) A = A from (Div.phi_pow_apply_eq_fA 0 A).symm] at e
  rw [map_sub, ← e, Div.psi_scalar₂, Div.cst_eq] at d
  simpa only [map_sub, Per.map_algebraMap, cp_coe_eq_algebraMap, Per.map_act, Per.map_inf, AlgHom.commutes] using
    ((F.splits R hp σ).circle ty).symm.dvd.trans (map_dvd (Per.res _) (Dvd.dvd.trans (dvd_of_eq (by
      simp only [Div.Factor.d, Div.Factor.u, map_sub, map_one, Per.map_smul, Per.map_teichmuller_of_isHom, ← PadicComplex.coe_eq, cp_coe_eq_algebraMap])) (map_dvd (Per.map (isHom_scalarMap p R)) d)))

variable (R) in
theorem nonempty_fibre : Nonempty (Fibre R F σ) := by
  obtain ⟨Q, _, _, _, μ, quot, ker, le, ge, _⟩ := exists_quot (R := R) _ ((F.splits R hp σ).isClosed_span (circ F σ))
  simp only [Ideal.mem_span_singleton] at ker
  have : IsBoundedSMul R Q := .of_norm_smul_le fun r x => by rw [Algebra.smul_def, ← μ.commutes]; grw [norm_mul_le, le, Ann.norm_algebraMap]
  obtain ⟨κ, o, eκ⟩ : ∃ κ : inertia K →ₜ* Weil p, IsOpenEmbedding κ ∧ ∀ g, κ g = F.pt σ * g * (F.pt σ)⁻¹ :=
    have o := ((Homeomorph.mulLeft (F.pt σ)).trans (.mulRight (F.pt σ)⁻¹)).isOpenEmbedding.comp (isOpen_inertia (K := K)).isOpenEmbedding_subtypeVal
    ⟨⟨(MulAut.conj (F.pt σ)).toMonoidHom.comp (Subgroup.subtype _), o.continuous⟩, o, fun _ => rfl⟩
  have d0 : ∀ g, deg (κ g) = 0 := fun g => by simp [eκ]
  have h1 : ∀ s ∈ circ F σ, s + deg (F.pt σ)⁻¹ ∈ (.pure 0 : Ivl) := by simp
  have h2 : ∀ s ∈ (.pure 0 : Ivl), s + deg (F.pt σ) ∈ circ F σ := by simp
  have i1 : ∀ x : Ann p R _, Ann.mor _ h1 (Ann.mor _ h2 x) = x := by simp [Ann.mor_mor]
  have i2 : ∀ x : Ann p R _, Ann.mor _ h2 (Ann.mor _ h1 x) = x := by simp [Ann.mor_mor]
  have cm : ∀ g (x : Ann p R _), Ann.mor _ h1 (Ann.ia (κ g) x) = Ann.ia g.1 (Ann.mor _ h1 x) := fun g x => by
    rw [Ann.annulusAction_eq_of_deg_zero (d0 g), Ann.annulusAction_eq_of_deg_zero (deg_inertia g)]; simp [Ann.act, Ann.mor_mor, eκ, mul_assoc]
  obtain ⟨y, hy⟩ := exists_untilt (p := p) (c := (σ (recip (Div.point K).Φ) : Qp p)) (by
    rw [UniformSpace.Completion.norm_coe, ← F.gal_pt, norm_galois_apply₂, (Div.point K).recip_eq]; exact (Div.point K).unif.2.2.1.le)
  obtain ⟨B, e1, e2, e3⟩ := exists_fib κ o d0 (μ.comp (Ann.mor _ h1)) (fun x => (le _).trans (Ann.norm_mor_le ..))
    (fun q M h => (ge q M h).imp' (Ann.mor _ h2) fun x h => ⟨by rw [AlgHom.comp_apply, i1, h.1], (Ann.norm_mor_le ..).trans h.2⟩)
    (A := tm y) (ϖ := σ (recip (Div.point K).Φ)) (by rw [theta_teichmuller_eq_untilt₂, hy])
    (fun g => by rw [← F.gal_pt, ← AlgEquiv.mul_apply, ← map_mul, eκ, inv_mul_cancel_right, map_mul]; exact congrArg (gal _) ((ofI g).2 _))
    (fun x h => by
      simp only [AlgHom.comp_apply, ker, cm] at h ⊢
      refine ⟨?_, fun g => .trans (by rw [annulusAction_res_ell, Algebra.smul_def]; exact dvd_mul_left ..) (map_dvd _ h)⟩
      have := map_dvd (Ann.mor _ h2) h
      rwa [i2, Ann.mor_res, (F.associated_ell hp σ (by simp) (Div.point K).isFrob hy).dvd_iff_dvd_left, map_sub, AlgHom.commutes, Per.res_inf] at this)
    (Set.range fun a => σ (Div.ofO a)) ⟨0, by simp⟩ (Set.forall_mem_range.2 fun a => ⟨by rw [← F.gal_pt, norm_galois_apply₂]; exact a.2.2, fun A h => by
      rw [AlgHom.comp_apply, ← Per.res_inf, Ann.mor_res, eq_comm, ← μ.commutes, ← sub_eq_zero, ← map_sub, ker]; exact ell_dvd_theta F σ hp a h⟩)
    fun s i h => ⟨⟨(F.pt σ)⁻¹ * i.weil * F.pt σ, mem_inertia.2 ⟨fun a => (gal (F.pt σ)).symm_apply_eq.2 (show s (gal (F.pt σ) a) = gal (F.pt σ) a by
      rw [F.gal_pt σ a]; exact ball_ext (C := K) (.comp s σ.toRingHom) σ.toRingHom (fun a l => h _ ⟨⟨a, a.2, l⟩, rfl⟩) a), by simp; rfl⟩⟩,
      by rw [eκ]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]; rfl⟩
  simp only [AlgHom.comp_apply, cm, Ann.mor_res] at e2 e3
  exact ⟨Q, μ, quot, ker, B, fun g => by simp [e1, eκ], fun g x => by rw [← i1 x, e2], fun x => by rw [← e3, inv_smul_smul]⟩

variable {F σ}

attribute [local irreducible] algebraLog P.padicLogarithm in
theorem Fibre.isWt (B : Fibre R F σ) (δ : Kˣ →ₜ* Rˣ) : B.fib.IsWt (onI δ) (wt δ σ) := by
  classical
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (Qp p) R
  let _ : NormedAlgebra ℚ_[p] B.Q := { Algebra.compHom B.Q (algebraMap ℚ_[p] R) with
    norm_smul_le := fun r x => norm_algebraMap' R r ▸ norm_smul_le (algebraMap _ R r) x }
  have N : ∀ g, B.fib.lg g = algebraLog (Algebra.norm ℚ_[p] (recip (ofI g) : K)) := fun g => by rw [Fib.lg_def, B.cyc, algNorm_recip]; simp
  have n1 := fun g : inertia K => (norm_recip_eq_one (ofI g)).2 (deg_inertia g)
  refine B.fib.isWt _ ?_ ?_
  · have L : HasLog p ((p + 1 : ℕ) : ℚ_[p]) := .of_lt p (by simpa using Tilt.prime_inv_lt_one (p := p))
    obtain ⟨w, e⟩ := recip_surjective (Units.mk0 _ ((map_ne_zero (algebraMap _ K)).2 L.ne_zero))
    obtain ⟨g, rfl⟩ : ∃ g, ofI g = w := ⟨⟨w, mem_inertia.2 ⟨w.2, (norm_recip_eq_one w).1 (by rw [e, Units.val_mk0, norm_algebraMap', L.norm_eq])⟩⟩, rfl⟩
    refine ⟨g, ?_⟩
    rw [N, e, Units.val_mk0, Algebra.norm_algebraMap, Ne, (L.pow _).algebraLog_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, n0, h⟩
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_eq_one] at h
    simp [n0.ne', Module.finrank_pos.ne', NeZero.ne p] at h
  have : ∑ τ, (wt δ σ - wt δ τ) • (fun g => algebraLog (onI (emb R τ) g)) ∈ B.fib.Cob := sum_mem fun τ _ => by
    obtain rfl | n := eq_or_ne σ τ
    · rw [sub_self, zero_smul]; exact zero_mem _
    have : IsCoprime (B.μ (Per.res _ (F.ell R σ))) (B.μ (Per.res _ (F.ell R τ))) := (F.isCoprime_ell hp σ n).map (B.μ.comp (Per.res _)).toRingHom
    rw [(B.ker _).2 dvd_rfl, isCoprime_zero_left] at this
    exact Submodule.smul_mem _ _ (B.fib.log_mem _ this fun g => by rw [B.ρ, annulusAction_res_ell, map_smul])
  refine (congrArg (· ∈ B.fib.Cob) (funext fun g => ?_)).mp this
  have E : ∀ τ : Emb p K, algebraMap _ R (τ (P.padicLogarithm (recip (ofI g) : K))) = algebraLog (onI (emb R τ) g) := fun τ => by
    rw [onInertia_apply, show emb R τ = LocalCharacterWeights.char R τ from rfl, alog_eq_sum_padicLog_smul_wt p _ (n1 g)]; simp [wt_char, Algebra.algebraMap_eq_smul_one]
  have T : algebraMap _ R (B.fib.lg g) = ∑ τ : Emb p K, algebraLog (onI (emb R τ) g) := by
    rw [Fib.lg_def, ← (Fib.hasLog _).algebraLog_map _ (continuous_algebraMap _ R), ← HasLog.algebraLog_prod (p := p) fun τ _ => Fib.hasLog_char _ g]
    simp only [onInertia_apply, emb_apply, ← map_prod, ← Algebra.norm_eq_prod_embeddings, algNorm_recip, B.cyc, coe_ofInertia, deg_inertia, zpow_zero, mul_one]; rfl
  rw [Algebra.smul_def, T, onInertia_apply δ, alog_eq_sum_padicLog_smul_wt p δ (n1 g), Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun τ _ => by rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, E]; ring

end ArtinSoluble.L.Blk.Sen
