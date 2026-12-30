import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.DescendingProductExponents
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.TwoBlockParabolic
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {x : Pt} {n d k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {s t : ℝ}
  {σ : Rp (GLv (Fin d) x.v)} {τ τ' : Rp (GLv ι x.v)} {ρ ρ' Δ Δ' : Rp (GLv (Fin n) x.v)} {β γ : Blocks n}
theorem r1 : R1 := WhittakerTypeLFactors.r1 LocalHarmonicAnalysis.j31
theorem psi (x : Pt) : ∃ ψ, GoodPsi x ψ := ⟨_, (WeilDeligneTheory.psi'.std x).2⟩
theorem qDual : CasselmanPairingExponents := fun x n ρ ρ' μ z g g' d q => by
  have z0 : z ≠ 0 := by
    rintro rfl
    obtain ⟨l, l0, -, b⟩ := q
    exact l0 (LinearMap.ext fun y => by simpa [pi_inv'] using b (ρ.π (tG x.v μ)⁻¹ y))
  obtain ⟨B, b0, hB⟩ := d
  set D := glD x.v (Fin n)
  rw [← gl_t] at q
  obtain ⟨m, m0, ev⟩ := HasInvariantEigenfunctional.eig D g.1 g.2 trivial q
  obtain ⟨u, hu⟩ := ev.exists_hasEigenvector
  have := fd_adm (D.irr_adm g'.1 g'.2) (D.J_open m)
  have tr : ∀ g a b, B (ρ.π g a) b = B a (ρ'.π g⁻¹ b) := fun g a b => by rw [← hB g a, pi_inv']
  have l1 : ∀ a, ∀ b ∈ fx ρ'.π (D.J m), B (ej g.1 (D.J_cpt m) a) b = B a b := fun a b hb =>
    Red.dual_apply_ej_of_fixed g.1 (D.J_cpt m) (l := B.flip b) (fun j hj => LinearMap.ext fun a => (tr _ _ _).trans (by
      rw [inv_inv, hb j hj]; rfl)) a
  have l2 : ∀ a ∈ fx ρ.π (D.J m), ∀ b, B a (ej g'.1 (D.J_cpt m) b) = B a b := fun a ha b =>
    Red.dual_apply_ej_of_fixed g'.1 (D.J_cpt m) (l := B a) (fun j hj => LinearMap.ext fun b => by
      show B a (ρ'.π j⁻¹ b) = _
      rw [← tr, ha j hj]) b
  refine gl_t (v := x.v) (-μ) ▸ Ex.qe D g'.1 g'.2 trivial trivial (fun a b r => r.2)
    (ex_of_eig D g'.1 m0 trivial z0 (Module.End.hasEigenvalue_iff.2 fun k => hu.2 ?_))
  rw [Module.End.eigenspace_def, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective] at k
  have : B u.1 = 0 := LinearMap.ext fun b => by
    obtain ⟨w, hw⟩ := k ⟨_, ej_mem_fx g'.1 (D.J_cpt m) b⟩
    have a := congrArg (fun u : fx ρ.π (D.J m) => B u.1 w.1) hu.apply_eq_smul
    have a' := congrArg (fun w : fx ρ'.π (D.J m) => B u.1 w.1) hw
    simp only [JD.Uop_val, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul,
      map_sub, map_smul, l2 _ u.2, l1 _ _ w.2, tr] at a a'
    rw [LinearMap.zero_apply, ← a', gl_t, tG_map_neg, ← gl_t, a, sub_self]
  refine Subtype.ext ((g.2.2 (LinearMap.ker B) fun h a ha => LinearMap.ext fun b => ?_).resolve_right
    (fun e => b0 (LinearMap.ker_eq_top.1 e)) |>.le this)
  rw [tr, show B a = 0 from ha]; rfl
theorem tw_iso (h : Tw σ τ s) (g : τ'.Good) : AutomorphicRepresentationsGL.IsIsomorphicRep τ τ' → Tw σ τ' s := fun ⟨S, hS⟩ => by
  obtain ⟨-, e, T, h⟩ := h
  refine ⟨g, e, S.symm.trans T, fun a y => ?_⟩
  obtain ⟨y, rfl⟩ := S.surjective y
  simp [← hS, h]
theorem tw_add {u : ℝ} : Tw (σ.tw s) τ u ↔ Tw σ τ (s + u) := and_congr_right fun _ => exists_congr fun e => exists_congr fun T =>
  forall₂_congr fun g y => iff_of_eq (congrArg (T (τ.π g y) = ·) (by
    show (_ : ℂ) • (‖(rx e g).val.det‖ : ℂ) ^ (s : ℂ) • σ.π (rx e g) (T y) = _
    rw [smul_smul, det_reindexGL₂, ← Complex.cpow_add _ _ (norm_det_ne_zero _), add_comm, Complex.ofReal_add]; rfl))
theorem descendingSubmodule_twist_iff : IsDescendingProductSub (σ.tw s) ρ 0 ↔ IsDescendingProductSub σ ρ s := by simp only [IsDescendingProductSub, tw_add, zero_add]
theorem exists_centralExponent_of_supercuspidal (c : SC σ) : ∃ t : ℝ, HasCentralExponent σ (d * t) := by
  obtain ⟨e0, ce0⟩ := BernsteinZelevinskyTheory.exists_isCentralExponent c.2.1
  exact ⟨e0 / d, fun z => let ⟨ω, a, b⟩ := ce0 z
    ⟨ω, LinearMap.ext a, by rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 c.1.ne')]⟩⟩
theorem CE_of_expo (g : σ.Good) (ex : HasCentralExponent₄ σ t) : HasCentralExponent σ (d * t) := fun m => by
  obtain ⟨ω, h⟩ := Lt.exists_isLocalCentralCharacter g
  refine ⟨ω (unif x.v ^ m), (congrArg _ (Units.ext (uniformizerTorus_val.trans <| Matrix.ext fun a b => by
    generalize unif x.v ^ m = u; simp [diagonal_apply]))).trans (h _), ?_⟩
  rw [ex ω h, norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ _).le]; simp
theorem CE_du_neg {e} (h : HasCentralExponent τ e) : HasCentralExponent (du τ) (-e) := fun j => by
  obtain ⟨ω, a, b⟩ := h (-j)
  refine ⟨ω, (congrArg τ.π (Units.ext ?_)).trans a, by rw [b]; congr 1; push_cast; ring⟩
  show ((tG x.v fun _ => j)⁻¹).valᵀ = _
  rw [← tG_map_neg, uniformizerTorus_val, diagonal_transpose, uniformizerTorus_val]; rfl
theorem supercuspidal_dual (c : SC σ) : SC (du σ) := ⟨c.1, good_dual₂ c.2.1, fun a ⟨b, hb⟩ y =>
  (WhittakerTypeLFactors.cv_radGL_le_cv_radGL_neg (ρ := σ.π) _).trans_eq (congrArg (cv _ <| unipotentRadicalGL · _) (neg_neg _))
    ((cusp_fin c.2.2 (-fun i => if i ≤ a then 1 else 0) trivial fun e => by simpa [hb.not_ge] using e a b trivial).ge
      Submodule.mem_top)⟩
theorem seg_dual : IsSeg σ k Δ → n = d * (k + 1) ∧ ∃ ρ : Rp (GLv (Fin n) x.v), IsDual Δ ρ ∧ IsDescendingProductSub (du σ) ρ 0 := by
  rintro ⟨c, g, β, π, r, h, q⟩
  choose e he using h
  obtain rfl : π = _ := funext he
  obtain ⟨ψ, p1, p2⟩ := psi x
  obtain ⟨B0, b0, hB0⟩ := (Ld.sc_unit c p1 p2).2
  have g' := good_dual₂ c.2.1
  have u : Un β d := fun i => (Fintype.card_congr (e i)).trans (Fintype.card_fin d)
  have m0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c.1.ne'
  let w : Fin β.r → ℝ := fun i => 0 + (β.rho i).re / d
  have hw : ∀ i, rhoB β.r i = w i := fun i => by simp only [w, u.rho, mul_div_cancel_right₀ _ m0]; simp [rhoB]
  have t' := fun i => (tw_tw g' Fin.revPerm (w i)).rx (e i)
  have g1 := fun i => good_tw (good_reidx (e i) c.2.1) (-rhoB β.r i)
  rw [← induced_twist_zero_eq] at q
  obtain ⟨ρ, a, d, E⟩ := quo_dual g1 (fun i => (t' i).1) (fun i => ⟨B0, b0, fun a y y' => by
    show B0 ((_ : ℂ) • σ.π (rx (e i) a) y) ((‖(rx (e i) a).val.det‖ : ℂ) ^ (w i : ℂ) • (th σ).π (rx (e i) a) y') = _
    rw [map_smul, map_smul, LinearMap.smul_apply, hB0, smul_smul, det_reindexGL₂, ← Complex.cpow_add _ _ (norm_det_ne_zero _), hw]; simp; rfl⟩) g q
  exact ⟨by rw [← u.mul, r, mul_comm], ρ, d, a, β, _, t', E⟩
theorem harishChandraAdmissibility_of_descendingSubmodule (c : SC σ) (ce : HasCentralExponent σ (d * t)) (h : IsDescendingProductSub σ ρ s) (n0 : 0 < n) : HasExponentFormula ρ d (t + s) := by
  obtain ⟨g, γ, τ, h, E⟩ := id h
  have u : Un γ d := fun k => (h k).card
  obtain ⟨j, hj⟩ : ∃ j, γ.r = j + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by have := u.mul; rw [e] at this; omega
  obtain ⟨ρ0, d0, H⟩ := exists_descendingProduct_submodule c ce r1 j n (by rw [← u.mul, hj, mul_comm]) s
  exact H.iso (IsDescendingProductSub.iso c ce d0 ‹_›)
theorem perm {σ : ∀ i, Rp (GLv (β.B i) x.v)} {τ : ∀ i, Rp (GLv (γ.B i) x.v)} (hσ : ∀ i, (σ i).Good ∧ (glD x.v _).Cusp (σ i).π)
    (hτ : ∀ i, (τ i).Good ∧ (glD x.v _).Cusp (τ i).π) (g : ρ.Good) (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ) (e : Emb (ParabolicInducedSpace γ τ 0) ρ) :
    ∃ e : Fin β.r ≃ Fin γ.r, ∀ i k, e i = k → ∃ f : γ.B k ≃ β.B i, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx f (σ i)) (τ k) :=
  let ⟨_, g1, S, h⟩ := step1 hσ hτ g s e; step2 (fun i => (hσ i).1) (fun i => (hτ i).1) g1 S h
theorem desc_of (c : SC σ) (ce : HasCentralExponent σ (d * t)) {τ0 : ∀ i, Rp (GLv (β.B i) x.v)} {τ : ∀ i, Rp (GLv (γ.B i) x.v)}
    (w : Equiv.Perm (Fin β.r)) (h0 : ∀ k, Tw σ (τ0 k) (s + (((β.r : ℝ) - 1) / 2 - w k))) (g : ρ.Good)
    (sq : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β τ0 0) ρ) (hτ : ∀ i, (τ i).Good ∧ (glD x.v _).Cusp (τ i).π) (E : Emb (ParabolicInducedSpace γ τ 0) ρ)
    (H : ∀ μ z, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL μ _) (tG x.v μ) z → ‖z‖ = qv x.v ^ (-GG d (t + s) μ μ)) (k) :
    Tw σ (τ k) (s + (γ.rho k).re / d) := by
  obtain ⟨e, he⟩ := perm (fun k => ⟨(h0 k).1, (h0 k).cusp c⟩) hτ g sq E
  have h1 : ∀ k, Tw σ (τ k) (s + (((β.r : ℝ) - 1) / 2 - w (e.symm k))) := fun k =>
    let ⟨f, i⟩ := he _ k (e.apply_symm_apply k); tw_iso ((h0 _).rx f) (hτ k).1 i
  have u : Un γ d := fun k => (h1 k).card
  obtain rfl := Un.eq (fun k => (h0 k).card) u c.1
  have d1 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c.1.ne'
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  obtain ⟨z, a, b⟩ := exists_QE_norm_eq_of_radGL_le (κ := mu β) (x := mu β) q0 hq (fun k => (h1 k).ce ce) (fun a b => lev) le_rfl
  have r := rho_S (β := β) (x := mu β)
  rw [H _ _ a, Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne', GG, neg_inj,
    ← sum_blk (g := fun k => t + (s + (((β.r : ℝ) - 1) / 2 - w (e.symm k))))] at b
  rw [← sum_blk (g := fun i => (β.rho i).re)] at r
  have m : ∀ i, (∑ a : β.B i, mu β a : ℤ) = -(i * d) := fun i => by
    rw [Finset.sum_congr rfl (g := fun _ => -(i : ℤ)) fun a _ => by simp [mu, a.2]]; simp [u i, mul_comm]
  have m2 := sum_blk (β := β) (x := mu β) fun _ => 1
  simp only [m, u.rho, mul_one] at b r m2
  set v := e.symm.trans w
  have z : ∑ i, ((v i : ℝ) - i) ^ 2 = 0 := by
    have p := Equiv.sum_comp v fun a => (a : ℝ) * a
    rw [Finset.sum_congr rfl (g := fun a => (v a : ℝ) * v a + (a : ℝ) * a - 2 * ((a : ℝ) * v a)) fun a _ => by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, p]
    push_cast at b r m2
    rw [← m2] at b
    generalize (S (mu β) (mu β) : ℝ) = X at b r
    have e1 : ∀ i : Fin β.r, -((i : ℝ) * d) * (t + (s + (((β.r : ℝ) - 1) / 2 - w (e.symm i)))) =
      d * ((i : ℝ) * v i) - d * (t + s + ((β.r : ℝ) - 1) / 2) * i := fun i => by simp only [v, Equiv.trans_apply]; ring
    have e2 : ∀ i : Fin β.r, -((i : ℝ) * d) * ((((β.r : ℝ) - 1) / 2 - i) * d) =
      d * d * ((i : ℝ) * i) - d * d * (((β.r : ℝ) - 1) / 2) * i := fun i => by ring
    simp only [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_mul] at b r
    rw [show X = 2 * (X / 2) by ring, ← r] at b
    refine mul_left_cancel₀ d1 ?_
    have : (1 + 1 / (d : ℝ)) = (d + 1) * (d : ℝ)⁻¹ := by field_simp
    rw [this] at b
    have i := mul_inv_cancel₀ d1
    generalize (d : ℝ)⁻¹ = j at b i
    generalize ∑ i : Fin β.r, (i : ℝ) * i = B at b ⊢
    generalize ∑ i : Fin β.r, (i : ℝ) * v i = C at b ⊢
    generalize ∑ i : Fin β.r, (i : ℝ) = A at b
    linear_combination 2 * b - 2 * (d + 1) * (d * B - d * ((β.r - 1) / 2) * A) * i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 z k (by simp)
  rw [u.rho, mul_div_cancel_right₀ _ d1, ← sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)]
  exact h1 k
theorem descendingSubmodule_of_isSeg (h : IsSeg σ k Δ) : IsDescendingProductSub σ Δ 0 := by
  obtain ⟨hn, ρ, du, ds⟩ := seg_dual h
  obtain ⟨c, g, β, π, r, h, q⟩ := h
  obtain ⟨t, ce⟩ := exists_centralExponent_of_supercuspidal c
  have H := harishChandraAdmissibility_of_descendingSubmodule (t := -t) (supercuspidal_dual c) (by simpa using CE_du_neg ce) ds (by have := c.1; rw [hn]; positivity)
  choose e he using h
  obtain rfl : π = _ := funext he
  obtain ⟨γ, τ, hτ, E⟩ := emb_cusp g
  rw [← induced_twist_zero_eq] at q
  refine ⟨g, γ, τ, desc_of c ce Fin.revPerm (fun k => ?_) g ⟨_, le_rfl, AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _, q⟩ hτ E fun μ z a => ?_, E⟩
  · convert tw_tw c.2.1 (e k) _ using 2
    have := k.2
    simp [rhoB, Nat.cast_sub (Nat.succ_le_of_lt this)]; ring
  · rw [H _ _ _ (fun _ _ => id) (qDual _ _ _ _ _ _ g ds.1 du a), WhittakerTypeLFactors.S_neg, GG]; simp
theorem seg_uniq (h : IsSeg σ k Δ) (h' : IsSeg σ k Δ') : AutomorphicRepresentationsGL.IsIsomorphicRep Δ Δ' :=
  let ⟨_, ce⟩ := exists_centralExponent_of_supercuspidal h.1; IsDescendingProductSub.iso h.1 ce (descendingSubmodule_of_isSeg h) (descendingSubmodule_of_isSeg h')
theorem segmentDescendingSubmodule_holds : SegmentDescendingSubmodule := fun x n m k σ Δ s c => ⟨fun h => ⟨(seg_dual h).1, descendingSubmodule_twist_iff.1 (descendingSubmodule_of_isSeg h)⟩, fun ⟨hn, h⟩ =>
  let ⟨_, a⟩ := ZelevinskyClassification.seg_ex (ZelevinskyClassification.sc_tw c s) hn; let ⟨_, ce⟩ := exists_centralExponent_of_supercuspidal c
  ZelevinskyClassification.seg_iso (IsDescendingProductSub.iso c ce (descendingSubmodule_twist_iff.1 (descendingSubmodule_of_isSeg a)) h) a⟩
theorem z91 : ZelevinskySegmentUniqueQuotient := fun x n m k σ Δ Δ' h => ⟨seg_uniq h, fun β π r f g E => by
  choose e he using f
  obtain rfl : π = _ := funext he
  obtain ⟨t, ce⟩ := exists_centralExponent_of_supercuspidal h.1
  have u : Un β m := fun i => (Fintype.card_congr (e i)).trans (Fintype.card_fin m)
  refine IsDescendingProductSub.iso h.1 ce (descendingSubmodule_of_isSeg h) ⟨g, β, _, fun i => ?_, induced_twist_zero_eq _ _ ▸ E⟩
  convert tw_tw h.1.2.1 (e i) _ using 2
  rw [u.rho, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 h.1.1.ne')]; simp [rhoB]⟩
theorem iso_twist_neg_twist (ρ : Rp (GLv ι x.v)) (z) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ((ρ.tw (-z)).tw z) := ⟨.refl _ _, fun g y => by
  show ρ.π g y = (_ : ℂ) • (_ : ℂ) • ρ.π g y
  rw [smul_smul, ← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp⟩
theorem hc_d (n0 : 0 < n) (d0 : 0 < d) (g : ρ.Good) (h : HasExponentFormula ρ d t) : InD ρ t := by
  obtain ⟨δ, e⟩ := HasExponentFormula.sq n0 d0 (good_tw g ((-t : ℝ) : ℂ)) (by simpa using h.tw (-t))
  exact ⟨δ, ZelevinskyClassification.tr (iso_twist_neg_twist ρ t) (ZelevinskyClassification.iso_tw _ (by simpa using e))⟩
theorem seg_pos (h : IsSeg σ k Δ) : 0 < n := by have := h.1.1; rw [(seg_dual h).1]; positivity
theorem segD : SegmentExponents := fun x n m k σ Δ t h ex => by
  have H := harishChandraAdmissibility_of_descendingSubmodule h.1 (CE_of_expo h.1.2.1 ex) (descendingSubmodule_of_isSeg h) (seg_pos h)
  rw [add_zero] at H
  exact ⟨H, hc_d (seg_pos h) h.1.1 h.2.1 H⟩
theorem essentiallySquareIntegrable_of_isSeg (h : IsSeg σ k Δ) : ∃ e, InD Δ e :=
  let ⟨_, ce⟩ := exists_centralExponent_of_supercuspidal h.1; ⟨_, hc_d (seg_pos h) h.1.1 h.2.1 (harishChandraAdmissibility_of_descendingSubmodule h.1 ce (descendingSubmodule_of_isSeg h) (seg_pos h))⟩
theorem generic_of_essentiallySquareIntegrable {ψ} (G : GoodPsi x ψ) : InD ρ t → BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π := fun ⟨δ, T, hT⟩ => by
  obtain ⟨l, l0, hl⟩ := GelfandKazhdan.sqInt_generic (casselmanCriterionGL_holds _) δ G.1 G.2
  refine ⟨l ∘ₗ T.toLinearMap, fun e => l0 (LinearMap.ext fun y => ?_), fun u hu y => ?_⟩
  · exact (congrArg l (T.apply_symm_apply y)).symm.trans (LinearMap.congr_fun e (T.symm y))
  · refine (congrArg l (hT u y)).trans (Eq.trans ?_ (hl u hu (T y)))
    show l ((‖u.val.det‖ : ℂ) ^ (t : ℂ) • δ.π u (T y)) = _
    rw [hu.det]; simp
theorem qGen : SegmentRepresentationGeneric := fun x n m k σ Δ ψ G h => let ⟨_, a⟩ := essentiallySquareIntegrable_of_isSeg h; generic_of_essentiallySquareIntegrable G a
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n d : ℕ} {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} {ρ : Rp (GLv (Fin n) v)} {e : Fin β.r → ℝ} {z : ℂ}
structure Sp (σ : ∀ i, Rp (GLv (β.B i) v)) (e : Fin β.r → ℝ) : Prop where
  g : ∀ i, (σ i).Good ∧ (glD v _).Cusp (σ i).π
  ce : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)
  sep : ∀ s, Gd (mu β) (mu β) s → ∑ a, mu β a * e (β.blk (s a)) = ∑ a, mu β a * e (β.blk a) → ∀ a, mu β (s a) = mu β a
def NN (v : AdelicSymplecticBasics.Pl F) (β : Blocks n) (e : Fin β.r → ℝ) : ℝ := qv v ^ (-(∑ a, mu β a * e (β.blk a) + S (mu β) (mu β) / 2))
theorem Sp.key (D : Sp σ e) {s α} (h : Val (lv β) (nT σ) (mu β) s α) : ‖α‖ = NN v β e ↔ ∀ a, mu β (s a) = mu β a := by
  obtain ⟨g, h⟩ := h
  have e' : cw (lv β).gm (lv β).gm g ((BlockJacquetDatum v β).t (mu β)) = (BlockJacquetDatum v β).t (mu β ∘ s.symm) := by
    rw [← weylConjugation_torus (lv β).gm (lv β).gm g (mu β ∘ s.symm)]; simp [Function.comp_def]
  obtain ⟨c1, n1, e1⟩ := exists_ten_lt_eq_smul_one (x := mu β ∘ s.symm) D.ce fun a b r => (g _ _).1 (by simpa using lev r)
  obtain ⟨c2, n2, e2⟩ := act_t (σ := σ) (x := mu β)
  have := (irred_ten fun i => (D.g i).1).1
  obtain ⟨w, w0⟩ := exists_ne (0 : ⨂[ℂ] i, (σ i).Y)
  have k1 : c1 = dl (BlockJacquetDatum v β) 0 (mu β) ((BlockJacquetDatum v β).t (mu β)) * α :=
    smul_left_injective ℂ w0 (by have := h w; rw [e'] at this; simpa [smul_smul, DB_t_eq_lt, e1] using this)
  have k2 : (dl (BlockJacquetDatum v β) 0 (mu β) (lt β v (mu β)) : ℂ)⁻¹ = c2 := smul_left_injective ℂ (pi_eq_zero.not.2 w0) (by
    have := nT_eq_act_zero σ (lt β v (mu β)) w
    rw [e2] at this; simpa using this)
  rw [DB_t_eq_lt, ← inv_mul_eq_iff_eq_mul₀ (Units.ne_zero _), k2] at k1
  rw [← k1, norm_mul, n1, n2, ← Real.rpow_add (residueCard_pos₃ _), NN, ← Equiv.sum_comp s,
    Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne']
  simp only [Function.comp, Equiv.symm_apply_apply]
  refine ⟨fun k => D.sep s g (by linarith), fun k => ?_⟩
  simp only [fun a => (blk_eq (hmu β) _ _).1 (k a)]; ring
theorem Sp.mfY (D : Sp σ e) (b : Prop) (hb : ¬ b → β.r = 2) {Y : Submodule ℂ (leviInductionSpace β.levi ((glD v _).U (mu β)) (nT σ))} (hY : ∀ q ∈ (glD v _).P (mu β), ∀ f ∈ Y, BlockInduction₂ σ q f ∈ Y)
    (le : cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) ≤ Y) : ∃ p : ℂ[X], (∀ w : ℂ, (‖w‖ = NN v β e ↔ b) → p.eval w ≠ 0) ∧
      ((∀ f ∈ Y, aeval (BlockInduction₂ σ (tG v (mu β))) p f ∈ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _)) ∨ ∀ f, aeval (BlockInduction₂ σ (tG v (mu β))) p f ∈ Y) := by
  obtain ⟨p, p0, hp⟩ := SquareIntegrableExponents.mf (lv β) (smooth_nS (smooth_ten fun i => (D.g i).1)) (irr_tw (irred_ten fun i => (D.g i).1))
    ((BlockJacquetDatum v β).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (D.g i).2)) (y := mu β) (fun a b r => r.2)
    {w | ‖w‖ = NN v β e ↔ b} (fun s s' α h α' h' k k' a => by
      rw [Set.mem_ofPred_eq, D.key k] at h; rw [Set.mem_ofPred_eq, D.key k'] at h'
      by_cases e : b
      · rw [h.2 e, h'.2 e]
      obtain ⟨a1, h1⟩ := not_forall.1 (mt h.1 e); obtain ⟨a2, h2⟩ := not_forall.1 (mt h'.1 e)
      have g1 := k.1 a a1; have g2 := k'.1 a a2
      have bd : ∀ a, mu β a = 0 ∨ mu β a = -1 := fun a => by have := (β.blk a).2; have := hb e; simp only [mu]; omega
      have := bd a; have := bd a1; have := bd a2; have := bd (s a); have := bd (s' a); have := bd (s a1); have := bd (s' a2)
      omega) Y hY le
  rw [gl_t] at hp
  exact ⟨p, p0, hp⟩
theorem Sp.mf (D : Sp σ e) (b : Prop) (hb : ¬ b → β.r = 2) {A} (hA : Inv (BlockInduction₂ σ) A)
    (q : Ex (V := A) (sub _ A hA) (unipotentRadicalGL (mu β) _) (tG v (mu β)) z) (hz : ‖z‖ = NN v β e ↔ b) :
    ∃ p : ℂ[X], (∀ w : ℂ, (‖w‖ = NN v β e ↔ b) → p.eval w ≠ 0) ∧
      ∀ f, aeval (BlockInduction₂ σ (tG v (mu β))) p f ∈ A ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) := by
  obtain ⟨p, p0, hp⟩ := D.mfY b hb (Y := A ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _))
    (fun g hg => sup_le (c := (A ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _)).comap (BlockInduction₂ σ g))
      (fun f hf => Submodule.mem_sup_left (hA g f hf)) fun f hf => Submodule.mem_sup_right (action_mem_coinvariantsKer_of_conj ((glD v _).conj_mem_unipotentRadical₂ _ g hg) hf))
      le_sup_right
  refine ⟨p, p0, hp.resolve_left fun k => p0 z hz (q p fun y => ((glD v _).exh trivial).inter (smooth_leviInducedRepresentation _) hA ?_)⟩
  rw [sub_aeval]
  exact k _ (Submodule.mem_sup_left y.2)
theorem jacquetEigenvalue_nn (ce : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (g : ρ.Good) (E : Emb (ParabolicInducedSpace β σ 0) ρ) :
    ∃ z, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL (mu β) _) (tG v (mu β)) z ∧ ‖z‖ = NN v β e :=
  let ⟨_, q0, hq⟩ := (emb_fr g).1 E; exists_QE_norm_eq_of_radGL_le (κ := mu β) (x := mu β) q0 hq ce (fun _ _ => lev) le_rfl
theorem Sp.two (x0 : ∀ {ρ : Rp (GLv (Fin n) v)}, ρ.Good → ∃ (γ : Blocks n)
      (τ : ∀ i, Rp (GLv (γ.B i) v)), (∀ i, (τ i).Good ∧ (glD v _).Cusp (τ i).π) ∧ Emb (ParabolicInducedSpace γ τ 0) ρ) (D : Sp σ e) (un : Un β d) (d0 : 0 < d) (r2 : β.r = 2) (red : ¬ IrrFn (ParabolicInducedSpace β σ 0)) (g : ρ.Good)
    (E : Emb (ParabolicInducedSpace β σ 0) ρ) (q : HasInvariantEigenfunctional ρ.π (unipotentRadicalGL (mu β) _) (tG v (mu β)) z) : ‖z‖ = NN v β e := by_contra fun hz => by
  obtain ⟨z', q', hz'⟩ := jacquetEigenvalue_nn D.ce g E
  obtain ⟨T, i, te⟩ := emb_X E
  have hA : Inv (BlockInduction₂ σ) (LinearMap.range T) := by rintro g _ ⟨y, rfl⟩; exact ⟨_, te g y trivial⟩
  have := g.2.1
  have A1 : LinearMap.range T ≠ ⊤ := fun k => red ⟨ind_ne fun i => (D.g i).1, fun I hI r => by
    obtain ⟨T', a, b, c⟩ : ∃ T' : ρ.Y →ₗ[ℂ] _, Function.Injective T' ∧ LinearMap.range T' = AutomorphicComparison.ParabolicInducedSpace β σ 0 ∧
        ∀ g y, T' (ρ.π g y) = rt g (T' y) := ⟨Submodule.subtype _ ∘ₗ T, Subtype.val_injective.comp i, by
      rw [LinearMap.range_comp, k, Submodule.map_subtype_top, ind_eq], fun g y => congrArg Subtype.val (te g y trivial)⟩
    have m := Submodule.map_comap_eq_of_le (hI.trans b.ge)
    exact (g.2.2 (I.comap T') fun g y hy => by rw [Submodule.mem_comap, c]; exact r g _ hy).imp
      (fun z => by rw [← m, z]; simp) fun z => by rw [← m, z, Submodule.map_top, b]⟩
  obtain ⟨f, f0⟩ := @exists_ne _ (Submodule.Quotient.nontrivial_iff.2 A1) 0
  obtain ⟨ρ2, g2, -, s2⟩ := irr_fix (smooth_quo (smooth_leviInducedRepresentation _) hA) f0
  obtain ⟨γ, τ, hτ, E2⟩ := x0 g2
  obtain ⟨s, gd, -⟩ := step1 D.g hτ g2 (by rw [← ind_eq]; exact (sq_iff _).2 ((subquotient_quotient hA).trans s2)) E2
  obtain rfl := un.eq (un.of_block_preserving_perm (s := s) fun a b => by rw [← blk_eq (hmu β), ← blk_eq (hmu γ)]; exact gd a b) d0
  choose c hc using fun i => BernsteinZelevinskyTheory.exists_isCentralExponent (hτ i).1
  obtain ⟨w, Q2, -⟩ := jacquetEigenvalue_nn (e := fun i => c i / d) (fun i m => let ⟨ω, a, b⟩ := hc i m; ⟨ω, LinearMap.ext a, by
    rwa [un i, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 d0.ne')]⟩) g2 E2
  have ex : ∀ {z}, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL (mu β) _) (tG v (mu β)) z → Ex (V := LinearMap.range T) (sub _ _ hA) (unipotentRadicalGL (mu β) _)
      (tG v (mu β)) z := fun q => q.ex.inj ((glD v _).exh trivial) g.1 (smooth_sub (smooth_leviInducedRepresentation _) _) (T := T.rangeRestrict)
        (fun g y _ => Subtype.ext (te g y trivial)) fun _ _ k => i (congrArg Subtype.val k)
  obtain ⟨p, p0, hp⟩ : ∃ p : ℂ[X], p.eval w ≠ 0 ∧
      ∀ f, aeval (BlockInduction₂ σ (tG v (mu β))) p f ∈ LinearMap.range T ⊔ cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) := by
    by_cases k : ‖w‖ = NN v β e
    · exact (D.mf True (by simp) hA (ex q') (by simpa)).imp fun p h => ⟨h.1 w (by simpa), h.2⟩
    · exact (D.mf False (fun _ => r2) hA (ex q) (by simpa)).imp fun p h => ⟨h.1 w (by simpa), h.2⟩
  exact p0 (Q2.ex p (kill_sq ((glD v _).exh trivial) (smooth_leviInducedRepresentation _) hA s2 hp))
theorem Sp.exists_surjective_jacquet_to_inducing (D : Sp σ e) (g : ρ.Good) (E : Emb (ParabolicInducedSpace β σ 0) ρ)
    (H : ∀ z, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL (mu β) _) (tG v (mu β)) z → ‖z‖ = NN v β e) : ∃ q : ρ.Y →ₗ[ℂ] ⨂[ℂ] i, (σ i).Y,
      Function.Surjective q ∧ (∀ l p y, β.HasLeviComponent l p → q (ρ.π p y) = act β σ 0 l (q y)) ∧
      ∀ y, q y = 0 → y ∈ cv ρ.π (unipotentRadicalGL (mu β) _) := by
  obtain ⟨T, i, te⟩ := emb_X E
  let ev : leviInductionSpace β.levi ((glD v _).U (mu β)) (nT σ) →ₗ[ℂ] ⨂[ℂ] i, (σ i).Y := LinearMap.proj 1 ∘ₗ Submodule.subtype _
  have hv : ∀ l p f, β.HasLeviComponent l p → ev (BlockInduction₂ σ p f) = act β σ 0 l (ev f) := fun l p f h => by
    simpa [rt, ev] using (mem_I.1 ((ind_eq σ).le f.2)).2 l p 1 h
  have hq : ∀ l p y, β.HasLeviComponent l p → ev (T (ρ.π p y)) = act β σ 0 l (ev (T y)) := fun l p y h => by rw [te p y trivial, hv l p _ h]
  have q0 : ev ∘ₗ T ≠ 0 := fun k => by
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    refine hy (i ((Subtype.ext (funext fun a => ?_)).trans (map_zero T).symm))
    have := LinearMap.congr_fun k (ρ.π a y)
    rw [LinearMap.comp_apply, te a y trivial] at this
    simpa [ev, rt] using this
  have sj : Function.Surjective (ev ∘ₗ T) := LinearMap.range_eq_top.1 (((irr_tw (χ := (dl (BlockJacquetDatum v β) 0 (mu β))⁻¹)
    (irred_ten fun i => (D.g i).1)).2 _ (by
      rintro l _ ⟨y, rfl⟩; exact ⟨_, (hq l _ y (β.hasLeviComponent_levi l)).trans (nT_eq_act_zero σ l _).symm⟩)).resolve_left
      fun k => q0 (LinearMap.range_eq_bot.1 k))
  refine ⟨ev ∘ₗ T, sj, hq, fun y hy => ?_⟩
  obtain ⟨c1, n1, e1⟩ := exists_ten_lt_eq_smul_one (x := mu β) D.ce fun a b => lev
  obtain ⟨c2, n2, e2⟩ := act_t (σ := σ) (x := mu β)
  have nz : ‖c2 * c1‖ = NN v β e := by rw [norm_mul, n1, n2, ← Real.rpow_add (residueCard_pos₃ _), NN]; congr 1; ring
  have et : ∀ f, ev (BlockInduction₂ σ (tG v (mu β)) f) = (c2 * c1) • ev f := fun f => by
    rw [hv (lt β v (mu β)) _ _ (lt_levi (v := v) (β := β) ▸ β.hasLeviComponent_levi _), e2, e1]; simp [smul_smul]
  have kc : cv (BlockInduction₂ σ) (unipotentRadicalGL (mu β) _) ≤ LinearMap.ker ev := fun f =>
    map_eq_zero_of_mem_coinvariantKernel fun u hu f => (hv _ u f (Blocks.hasLeviComponent_one_iff.2 hu)).trans (act_one _ _ _ _)
  obtain ⟨p, p0, hp⟩ := D.mfY True (by simp) (Y := LinearMap.ker ev) (fun a ha f hf => by
    rw [LinearMap.mem_ker, hv _ _ _ (BernsteinZelevinskyTheory.diagonalBlocks_leviComponent ⟨a, ha⟩), show ev f = 0 from hf, map_zero]) kc
  replace hp := hp.resolve_right fun k => by
    obtain ⟨w, w0⟩ := DFunLike.ne_iff.1 q0
    have := (aeval_eig (C := ⊤) (by simp) (fun f _ => et f) p (T w) trivial).symm.trans (k (T w))
    exact (smul_eq_zero.1 this).elim (p0 _ (iff_of_true nz trivial)) w0
  obtain ⟨A, a1, a2⟩ := WhittakerTypeLFactors.exists_jacquet_exponent_polynomial g (mu β)
  have py : aeval (ρ.π (tG v (mu β))) p y ∈ cv ρ.π (unipotentRadicalGL (mu β) _) :=
    mem_coinvariantKernel_of_injective ((glD v _).exh (μ := mu β) trivial) g.1 (smooth_leviInducedRepresentation _) te i (by
      rw [aeval_int (C := ⊤) (by simp) (fun y _ => te _ y trivial) p y trivial]; exact hp _ hy)
  obtain ⟨a, b, ab⟩ : IsCoprime p (WhittakerTypeLFactors.pr A) := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun w => by
    by_cases m : w ∈ A
    · refine .inl (by
        simpa using p0 w (by simpa using H w (gl_t (v := v) (mu β) ▸ Ex.qe (glD v _) g.1 g.2 trivial trivial (fun a b r => r.2)
          (gl_t (v := v) (mu β) ▸ (a1 w).1 m))))
    · refine .inr ?_
      simpa [WhittakerTypeLFactors.pr, eval_multiset_prod, sub_eq_zero] using m
  have tc : ∀ y ∈ cv ρ.π (unipotentRadicalGL (mu β) _), ρ.π (tG v (mu β)) y ∈ cv ρ.π (unipotentRadicalGL (mu β) _) := fun y h =>
    gl_t (v := v) (mu β) ▸ (glD v _).torus_apply_mem_jacquetKernel trivial h
  have := add_mem (G2.aeval_mem tc a _ py) (G2.aeval_mem tc b _ (a2 y))
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← LinearMap.add_apply, ← map_add, ab, map_one] at this
theorem hasSimpleCuspidalExponent_of_two_blocks (r2 : β.r = 2) (g : ∀ i, (σ i).Good ∧ (glD v _).Cusp (σ i).π)
    (ce : ∀ i, HasCentralExponent (σ i) (Fintype.card (β.B i) * e i)) (ne : Function.Injective e) : Sp σ e := ⟨g, ce, fun s gd h => by
  by_contra k
  obtain ⟨a1, h1⟩ := not_forall.1 k
  have bd : ∀ a, mu β a = 0 ∨ mu β a = -1 := fun a => by have := (β.blk a).2; simp only [mu]; omega
  have sw : ∀ a, mu β (s a) ≠ mu β a := fun a => by
    have := gd a a1; have := bd a; have := bd a1; have := bd (s a); have := bd (s a1); omega
  let i0 : Fin β.r := ⟨0, by omega⟩
  let i1 : Fin β.r := ⟨1, by omega⟩
  have : ∑ a, (mu β a : ℝ) * (e i0 - e i1) = 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    refine (Finset.sum_congr rfl fun a _ => ?_).trans h
    rcases bd a with p | p
    · simp [p]
    · have := sw a; have := bd (s a)
      rw [show β.blk (s a) = i0 from Fin.ext (by simp only [mu, i0] at *; omega),
        show β.blk a = i1 from Fin.ext (by simp only [mu, i1] at *; omega)]; ring
  rw [← Finset.sum_mul, mul_eq_zero, sub_eq_zero] at this
  obtain ⟨b, hb⟩ := β.surj i1
  refine this.elim (Finset.sum_neg' (fun a _ => ?_) ⟨b, by simp, by simp [mu, hb, i1]⟩).ne fun k => by simpa [i0, i1] using ne k
  simp [mu]⟩
theorem spaced_desc {c} (D : Desc σ d c) : Sp σ fun i => c + (β.rho i).re / d := ⟨D.g, D.ce, fun s _ h a => by
  have d1 : (d : ℝ) ≠ 0 := by have := D.pos; positivity
  have m : ∀ a, (β.rho (β.blk a)).re / d = ((β.r : ℝ) - 1) / 2 + mu β a := fun a => by
    rw [D.un.rho, mul_div_cancel_right₀ _ d1]; simp [mu]; ring
  simp only [m, mul_add, Finset.sum_add_distrib, add_right_inj] at h
  have z : ∑ a, ((mu β (s a) : ℝ) - mu β a) ^ 2 = 0 := by
    have := Equiv.sum_comp s fun a => (mu β a : ℝ) * mu β a
    rw [Finset.sum_congr rfl (g := fun a => (mu β (s a) : ℝ) * mu β (s a) + (mu β a : ℝ) * mu β a - 2 * ((mu β a : ℝ) * mu β (s a)))
      fun a _ => by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  simpa [sub_eq_zero] using (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 z a (by simp)⟩
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n d : ℕ} {β γ : Blocks n} {σ : ∀ i, Rp (GLv (γ.B i) v)}
  {ρ : Rp (GLv (Fin n) v)} {c : ℝ}
theorem gd' (D : Desc σ d c) (g : ρ.Good) (E : Emb (ParabolicInducedSpace γ σ 0) ρ) {μ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ ((glD v (Fin n)).L μ) W} (hs : Smooth τ) (hi : Irred τ) (cτ : ((glD v _).levi μ trivial).Cusp τ)
    (q : Jac.SubQ ((glD v _).jac ρ.π μ) τ) : ∃ s : Equiv.Perm (Fin n), ∀ a b, γ.blk (s a) = γ.blk (s b) ↔ μ a = μ b := by
  obtain ⟨lam, L'⟩ := (gt_gl (v := v)).lv μ
  have := locallyCompactSpace_closed_subgroup ((glD v (Fin n)).L_closed μ)
  obtain ⟨T, i, e⟩ := emb_X E
  obtain ⟨A, R, a, b, c'⟩ := ((glD v _).subquotient_jacquetModule (smooth_leviInducedRepresentation _) (μ := μ) trivial (e.subquotient_of_injective i)).trans q
  obtain ⟨s', gd, -⟩ := geo (lv γ) L' (smooth_nS (smooth_ten fun i => (D.g i).1)) (irr_tw (irred_ten fun i => (D.g i).1))
    ((BlockJacquetDatum v γ).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (D.g i).2)) hs hi cτ ⟨A, R, fun m => a _, b, fun m => c' _⟩
  exact ⟨s', fun a b => by rw [← blk_eq (hmu γ), gd a b, L'.e]; simp⟩
theorem fine (D : Desc σ d c) (g : ρ.Good) (E : Emb (ParabolicInducedSpace γ σ 0) ρ) {Y Z : Submodule ℂ ρ.Y}
    (hY : ∀ p ∈ weightParabolicGL v (mu β), ∀ y ∈ Y, ρ.π p y ∈ Y) (hZ : ∀ p ∈ weightParabolicGL v (mu β), ∀ y ∈ Z, ρ.π p y ∈ Z)
    (h : ¬ Y ≤ Z ⊔ cv ρ.π (unipotentRadicalGL (mu β) _)) :
    (∀ a b, mu β a < mu β b → mu γ a < mu γ b) ∧ ¬ Y ≤ Z ⊔ cv ρ.π (unipotentRadicalGL (mu γ) _) := by
  classical
  set G := glD v (Fin n)
  let rk := fun μ : Fin n → ℤ => (Finset.univ.filter fun p : Fin n × Fin n => μ p.1 = μ p.2).card
  have ne : ∃ N, ∃ μ : Fin n → ℤ, (∀ a b, mu β a < mu β b → μ a < μ b) ∧ (¬ Y ≤ Z ⊔ cv ρ.π (unipotentRadicalGL μ _)) ∧ rk μ = N :=
    ⟨_, _, fun _ _ => id, h, rfl⟩
  obtain ⟨μ, r0, q0, e0⟩ := Nat.find_spec ne
  have lp : ∀ l : G.L μ, l.1 ∈ weightParabolicGL v (mu β) := fun l a b k => G.L_le μ l.2 a b (r0 a b k)
  have h1 : Inv (G.jac ρ.π μ) (Y.map (cv ρ.π (G.U μ)).mkQ) := by rintro l _ ⟨y, a, rfl⟩; exact ⟨_, hY _ (lp l) y a, rfl⟩
  have h2 : Inv (G.jac ρ.π μ) (Z.map (cv ρ.π (G.U μ)).mkQ) := by rintro l _ ⟨y, a, rfl⟩; exact ⟨_, hZ _ (lp l) y a, rfl⟩
  have h3 := (eqOn_mkQ h2).map h1 le_top
  have sq := smooth_quo (G.jac_smooth (μ := μ) g.1) h2
  have cu : (G.levi μ trivial).Cusp (sub _ _ h3) := fun ν _ k => eq_top_iff.2 fun y _ => by
    obtain ⟨N, hN⟩ := exists_big ν
    have e2 : ∀ a b, μ a = μ b → ((N • μ + ν) a ≤ (N • μ + ν) b ↔ ν a ≤ ν b) := fun a b e => by simp [e]
    have le : Y ≤ Z ⊔ cv ρ.π (unipotentRadicalGL (N • μ + ν) _) := by_contra fun z => Nat.find_min ne (m := rk (N • μ + ν)) (by
      rw [← e0]
      have sb : ∀ p : Fin n × Fin n, (N • μ + ν) p.1 = (N • μ + ν) p.2 → μ p.1 = μ p.2 := fun p e =>
        le_antisymm (not_lt.1 fun l => (hN μ _ _ l).ne' e) (not_lt.1 fun l => (hN μ _ _ l).ne e)
      refine Finset.card_lt_card ⟨fun p => by simpa using sb p, fun s => k fun a b r => ?_⟩
      have : (N • μ + ν) a = (N • μ + ν) b := by simpa using @s (a, b) (by simpa using r.2)
      exact le_antisymm ((e2 _ _ r.2).1 this.le) ((e2 _ _ r.2.symm).1 this.ge)) ⟨_, fun a b l => hN μ _ _ (r0 a b l), z, rfl⟩
    refine ((G.levi μ trivial).exh (μ := ν) trivial).inter sq h3 ?_
    obtain ⟨_, _, ⟨y, a, rfl⟩, rfl⟩ := y
    obtain ⟨z, b, w, c, rfl⟩ := Submodule.mem_sup.1 (le a)
    have := (eqOn_mkQ h2).cv _ ((G.trans trivial (hN μ) e2 w).1 c)
    simp only [map_add]
    rwa [show (Z.map (cv ρ.π (G.U μ)).mkQ).mkQ ((cv ρ.π (G.U μ)).mkQ z) = 0 from
      (Submodule.Quotient.mk_eq_zero _).2 ⟨z, b, rfl⟩, zero_add]
  have : Nontrivial ((Y.map (cv ρ.π (G.U μ)).mkQ).map (Z.map (cv ρ.π (G.U μ)).mkQ).mkQ) :=
    Submodule.nontrivial_iff_ne_bot.2 fun z => q0 fun y a => by
      obtain ⟨w, b, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 (z.le ⟨_, ⟨y, a, rfl⟩, rfl⟩)
      show y ∈ Z ⊔ cv ρ.π (G.U μ)
      simpa using add_mem (Submodule.mem_sup_left b) (Submodule.mem_sup_right ((Submodule.Quotient.eq _).1 e.symm))
  obtain ⟨W, _, _, τ, i, s⟩ := exists_irreducible_subquotient (sub _ _ h3)
  have sm := smooth_sub sq h3
  obtain ⟨s', gd⟩ := gd' D g E (let ⟨_, _, _, b, c⟩ := s; c.smooth b sm) i (cu.cuspidal_of_subquotient sm s)
    ((subquotient_quotient h2).trans ((subquotient_subrepresentation h3).trans s))
  let t := Tuple.sort (-μ)
  have an : Antitone (μ ∘ t) := fun a b e => neg_le_neg_iff.1 (Tuple.monotone_sort (-μ) e)
  obtain ⟨γ', hb⟩ := exists_blocks an
  obtain rfl := D.un.eq (D.un.of_block_preserving_perm (γ := γ') (s := s' * t) fun a b => by
    rw [← blk_eq hb]; exact gd _ _) D.pos
  have mt : mu β ∘ t = mu β := Tuple.unique_antitone (σ := t) (τ := 1) (fun a b l => not_lt.1 fun k => (r0 _ _ k).not_ge (an l))
    fun a b l => (hmu β _ _).1 (β.mono l)
  have mt' : ∀ a, mu β (t a) = mu β a := congrFun mt
  have wp : permGL _ t ∈ weightParabolicGL v (mu β) := fun a b k => by
    refine one_apply_ne (fun e : a = t b => ?_)
    rw [e, mt'] at k; exact k.false
  refine ⟨fun a b k => not_le.1 fun l => ?_, fun le => q0 fun y a => ?_⟩
  · exact (r0 (t a) (t b) (by rwa [mt', mt'])).not_ge ((hb _ _).1 ((hmu γ _ _).2 l))
  · obtain ⟨z, b, w, c, e⟩ := Submodule.mem_sup.1 (le (hY _ (inv_mem wp) y a))
    rw [← pi_inv' (π := ρ.π) (permGL _ t) y, ← e, map_add]
    refine add_mem (Submodule.mem_sup_left (hZ _ wp z b)) (Submodule.mem_sup_right (action_mem_coinvariantsKer_of_conj (fun u hu => ?_) c))
    rw [show unipotentRadicalGL (mu γ) (AdelicSymplecticBasics.Fv F v) = unipotentRadicalGL (μ ∘ t) _ from rad_blk hb] at hu
    refine mem_unipotentRadicalGL.2 fun a b e => ?_
    obtain ⟨a, rfl⟩ := t.surjective a; obtain ⟨b, rfl⟩ := t.surjective b
    rw [perm_conj_apply₂, mem_unipotentRadicalGL.1 hu a b e]; simp [one_apply]
end
theorem jacI : SegmentJacquetModuleIrreducibleOrZero := fun x n m k σ Δ β h Y hY le => by
  obtain ⟨t, ce⟩ := exists_centralExponent_of_supercuspidal h.1
  have H := harishChandraAdmissibility_of_descendingSubmodule h.1 ce (descendingSubmodule_of_isSeg h) (seg_pos h)
  obtain ⟨g, γ, τ, hτ, E⟩ := descendingSubmodule_of_isSeg h
  have D := desc h.1 ce hτ
  obtain ⟨z0, q0, n0⟩ := jacquetEigenvalue_nn D.ce g E
  obtain ⟨q, q1, q2, q3⟩ := (spaced_desc D).exists_surjective_jacquet_to_inducing g E fun z a => by
    rw [← n0, H _ _ _ (fun _ _ => id) a, H _ _ _ (fun _ _ => id) q0]
  have hP : ∀ p ∈ weightParabolicGL x.v (mu β), ∀ y ∈ Y, Δ.π p y ∈ Y := fun p hp => hY _ _ (BernsteinZelevinskyTheory.diagonalBlocks_leviComponent ⟨p, hp⟩)
  refine or_iff_not_imp_left.2 fun n1 => by_contra fun n2 => ?_
  obtain ⟨r, a⟩ := fine D g E hP (Z := ⊥) (by simp) fun k => n1 (le.antisymm' (by simpa using k))
  obtain ⟨-, b⟩ := fine D g E (Y := ⊤) (by simp) hP fun k => n2 (eq_top_iff.2 (k.trans (sup_le le_rfl le)))
  refine ((irr_tw (χ := (dl (BlockJacquetDatum x.v γ) 0 (mu γ))⁻¹) (irred_ten fun i => (D.g i).1)).2 (Y.map q) ?_).elim
    (fun e => a fun y m => Submodule.mem_sup_right (q3 y (e.le ⟨y, m, rfl⟩))) fun e => b fun y _ => ?_
  · rintro l _ ⟨y, m, rfl⟩
    exact ⟨_, hP _ (fun a b k => (glD x.v _).L_le _ ((lv γ).mem l) a b (r a b k)) y m,
      (q2 l _ y (γ.hasLeviComponent_levi l)).trans (nT_eq_act_zero τ l _).symm⟩
  · obtain ⟨w, m, e⟩ := e.ge (Submodule.mem_top (x := q y))
    simpa using add_mem (Submodule.mem_sup_left m) (Submodule.mem_sup_right (q3 (y - w) (by simp [e])))
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
