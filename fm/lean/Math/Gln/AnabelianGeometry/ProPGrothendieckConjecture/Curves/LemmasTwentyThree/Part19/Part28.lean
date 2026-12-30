import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part32

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem MB_top_of_hypotheses (lu : SmoothLayersFormModPower) (zk : B.InertialCentralizerLemma) (bf : CuspidalFrameLemma) (fn : NormFormsOnRadicialLayer) (lg : UnramifiedClassesPairing) (gr : FreeLayersOverBase) (xb : LeadsFormGroups) (k2 : K2) (d0 : D0) (bt : BaseLemma) (lj : LeadsAtGenericPoint) (c1 : C1) (ri : PassageToBoundary) (c2 : C2) (dl : DL) (zf : RootFixedByCentralMaps) (mn : SizedCircleLeadLemma) : CuspidalLeadingTermExists ⊤ := by
  classical
  intro p hp Y T v D x fl na cv xm dx ζ γ r S V z mk _ N md
  have pp := hp.out
  obtain ⟨iv, ⟨t, re, tk⟩, -⟩ := bf p Y T v D x fl na cv xm dx ζ γ r S V z mk
  obtain ⟨W, s, dk, sz, v0, hσ, ⟨τ, m, kτ, cτ, lτ, vm, mo⟩, ir, u, hu⟩ := d0 p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk _ rfl
  obtain ⟨sm, ds, vs⟩ := Sm_disc_coordinate Y.odd na cv mk.2.2.2.1.1 dk
  rw [dx, map_one] at ds
  obtain ⟨b0, un⟩ := part19_lemma1 lu p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk W s τ m dk kτ cτ lτ vm mo
  obtain ⟨N', le, md', hN⟩ := CurveTowers.U.exists_md_ge_containing_finset md {x, s} (by simp [xm, sm.1.1])
  refine ⟨N', le, md', fun e e0 => ?_⟩
  replace hσ := hσ N' md' (hN x (by simp))
  obtain ⟨c₀, c0, mn⟩ := mn p
  obtain ⟨r1, -⟩ := ri p Y T v D ζ ⊤ s na cv z sm W dk fun d _ => iv d
  refine (AE_base_and_three_leading_terms bf gr xb bt lj p Y T v D x fl na cv xm dx ζ γ r S V z mk t re tk W s τ dk sz ((sz _).2 v0) b0 e e0 c₀ c0).mono ?_
  rintro a ⟨B, θ, J, C, h, j, k, d, f, n, U, C', M, ρ, ξ, ⟨ba, nm, ⟨-, rθ, kθ, -⟩, x₁, co, vx, mx⟩, ⟨o, oJ⟩, di, dp, hf, hd, hM, M0, cn, cp, cj, hn, ρ1, ρ2, ρ3, ρ4, v₀, v₁, v₂, hξ⟩
  have ρ0 := (inv_pos.2 (one_pos.trans c0)).trans ρ1
  obtain ⟨-, O, KO, OB, gr⟩ := gr p Y _ r S t re B J a _ ba ⟨o, oJ⟩ di rfl
  have km : ∀ {J'}, J' ⊆ J → Kf S B J a ≤ Kf S B J' 0 := fun h => filledKernel_le_of_subset h
  have on : ∀ {H : Subgroup Y.Q}, t.range ≤ H → SubgroupPairCondition₂ (DistinguishedElements T v) H ⊤ := fun h => tk ▸ ker_retraction_transitive_of_range_le re.2.1 h
  replace mn := mn p Y T v D ζ ⊤ s na cv z sm W dk (fun d _ => iv d) rfl _ O ξ (C + d) M _ ρ⁻¹ ds le_top KO (fun H a b => ⟨on (le_sup_right.trans b), (gr H a).1 b⟩) hξ (v₂.trans v₀.symm)
    (by rw [v₁, v₀, inv_mul_cancel_left₀ ρ0.ne']) ((one_lt_inv₀ ρ0).2 ρ3) (inv_le_of_inv_le₀ (one_pos.trans c0) ρ1.le) M0
  have kθ' := Kl_sup_of_le (km J.empty_subset) rθ.1 kθ
  let l : Lw Y := ⟨B, Kf S B J a, θ, n * p ^ U, a, ⟨le_sup_left.trans kθ'.1, kθ.2.1, fun d m => kθ'.2.2 d (mem_sup_left m)⟩, isClosed_topologicalClosure _, (filledKernel_le_and_normal re.1).2⟩
  obtain ⟨sj, V₀, iV, mc⟩ := exists_classes_at_circle lu fn lg k2 re b0.2.2.1.2.1 un l ba.1 rθ nm (km (Finset.singleton_subset_iff.2 oJ)) co.1
  replace iV : DistinguishedElements T v ⊆ V₀ := tk ▸ iV
  have zg := fun σ m => ((zk p Y T N' md' ∅).1 σ m).imp fun g h c => (h c).1
  have gn : ∀ (g : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) c, ‖g c‖ = ‖c‖ := fun g c => (PadicComplex.norm_extends p _).symm.trans ((congrArg norm (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGalois_smul_coe g c).symm).trans ((AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.norm_padicAbsGalois_smul g _).trans (PadicComplex.norm_extends p c)))
  have oB := on ba.1
  obtain ⟨x', co', fx'⟩ := zf p Y T v D ζ ⊤ s na cv z sm W dk (fun d _ => iv d) B C x₁ rfl oB co N' md' fl (hN s (by simp)) fun σ m a => (CurveTowers.T.B.hu_one na (U := ⊤) isClosed_univ σ
    (val_apply_eq_of_image_discRing_eq cv dk _ (fun σ m => ⟨fun c => (zg σ m).elim fun g e => by rw [e, cv, gn], hσ σ m⟩) σ m)).elim fun d k => (k.2 a).trans (iv d a)
  have v1 := (absoluteValue_prime_pos_le_half cv).2.trans_lt two_inv_lt_one
  have sB := (fn p Y T v D ζ ⊤ s na cv z sm B C x₁ τ θ 0 le_top oB (B.toSubgroup.relIndex_top_right.trans co.1) co.2.1 co.2.2).1
  have rx : HasSameLeadingTerm₂ v (D x') ((1 : Qb p) • D x₁) := by
    rw [one_smul, HasSameLeadingTerm₂, ← map_sub]
    exact (sB.2.2.2.2 _ (sub_mem co'.2.1 co.2.1)).2.trans_lt (mul_lt_of_lt_one_left (v.pos sB.2.2.2.1) (abv_sub_lt_one_of_pow_near_same na v1 vs.le co'.2.2 co.2.2))
  obtain ⟨κ, κ1, R1⟩ := exists_Ri_Rl_of_Mo na cv dk.1 vs ds r1 (hasPowerOrderAt_add_of_hasSameLeadingTerm na cv dk.1 vs ds mx rx 0)
  rw [rx.eq na, one_smul, vx, add_zero] at κ1
  rw [add_zero, show (nb S B.toSubgroup - p ^ C : ℤ) * p ^ 0 = -f by rw [show (p : ℤ) ^ C = nb S B.toSubgroup + f by exact_mod_cast hf]; ring] at R1
  obtain ⟨κ', κ2, R2⟩ := dl p Y T v D ζ ⊤ s na cv z sm W dk (fun d _ => iv d) B C x' rfl oB co' τ θ m kθ.2.1 nm (fun V' u d b k => by
    refine ⟨⟨d, b⟩, (em (d = 1)).elim (fun e => (congrArg θ (Subtype.ext e)).trans (map_one θ)) fun n => ?_, rfl⟩
    obtain ⟨i, q, w⟩ := mk.2.2.2.2.2.1.2 V' d u.1 n k
    obtain ⟨y, w'⟩ := ((mk.2.2.2.2.2.1.1 i).2 (q⁻¹ * d * q)).1 fun a => by rw [← w, ← w, ← CurveTowers.T.B.section02_lemma5, mul_assoc, mul_inv_cancel_left, CurveTowers.T.B.section02_lemma5, k]
    exact rθ.1.2.2 _ (le_topologicalClosure _ (subset_closure ⟨b, i, q, y, by simp [CuspIsIndexedIn], by simp [w', mul_assoc]⟩))) lτ vm ds mo
  have nr : ∀ᶠ y in 𝓝[<] (1 : ℝ), (p : ℝ)⁻¹ < y ^ p ^ 2 := nhdsWithin_le_nhds (((continuous_pow (p ^ 2)).tendsto' 1 1 (one_pow _)).eventually_const_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 pp.one_lt)))
  obtain ⟨i, ⟨ϖ₀, c, n1, n2, mn⟩, ji, Ri⟩ := (mn.and ((eventually_ge_atTop (j * p ^ d)).and (eventually_of_pow_mul_eq_one_nhdsLT_one ((R1.and (R2.and (ir.and ((hu V₀ iV).and ((c2 p Y T v D ζ ⊤ s na cv z sm W dk (fun d _ => iv d) B C x' rfl oB co').and
    ((r1 ((x' ^ p ^ C - s) / s)).1 1 (by simpa [vs] using co'.2.2))))))).and ((eventually_inertia_trivial_near_rim mk.2.2.2.2.2.1 sm.1.1).and (nr.and self_mem_nhdsWithin))) M0 pp.one_lt (one_lt_pow₀ ((one_lt_inv₀ ρ0).2 ρ3) (pow_ne_zero _ pp.ne_zero))))).exists
  obtain ⟨⟨R1, R2, ir, hu, c2, R3⟩, ur, a2, a3 : _ < _⟩ := Ri _ (norm_nonneg _) n1
  have ϖ0 : ϖ₀ ≠ 0 := fun o => by simp [o, M0, pp.ne_zero] at n1
  obtain ⟨⟨w, ck⟩, c1⟩ := c1 p Y T v D ζ ⊤ s na cv z sm W dk (fun d _ => iv d) ϖ₀ ϖ0 a3
  obtain ⟨X₀, rfl⟩ : ∃ X, ϖ₀ • X = s := ⟨_, smul_inv_smul₀ ϖ0 s⟩
  obtain ⟨sw, uq, -⟩ := c1 w X₀ _ ck rfl rfl
  obtain ⟨H, HO, E, μ, kE, oH, lE, μ1⟩ := mn w X₀ ck rfl
  have Q0 := pow_ne_zero C pp.ne_zero
  obtain ⟨ϖ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ϖ₀ Q0.bot_lt
  have ϖ1 : ϖ ≠ 0 := ne_zero_pow Q0 ϖ0
  obtain ⟨X, rfl⟩ : ∃ X, ϖ • X = x' := ⟨_, smul_inv_smul₀ ϖ1 x'⟩
  have nw := ck.1
  have cw := fun c => (ck.2.1 c).1
  have ws : w (ϖ ^ p ^ C • X₀) = ‖ϖ‖ ^ p ^ C := by simpa using (ck.2.1 0).2
  have wX : w X₀ = 1 := by simpa [Algebra.smul_def, cw, ϖ1] using ws
  obtain ⟨x1, sX, W', dk', sz'⟩ := c2 _ w rfl ck ϖ X _ ws.symm rfl rfl
  have w1 := (absoluteValue_prime_pos_le_half cw).2.trans_lt two_inv_lt_one
  have X0 : X₀ ≠ 0 := w.pos_iff.1 (wX ▸ one_pos)
  have rX : HasSameLeadingTerm₂ w (X ^ p ^ C) X₀ := by
    have := R3 _ w rfl ck
    rwa [smul_pow, ← smul_sub, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 ϖ0), map_div₀, div_lt_one (w.pos X0)] at this
  have d0 : D X₀ ≠ 0 := right_ne_zero_of_mul sw.2.2.2.1
  have d1 : D X ≠ 0 := right_ne_zero_of_mul sX.2.2.2.1
  have dd : (D X₀ / D X) • (D X₀)⁻¹ • D = (D X)⁻¹ • D := by rw [smul_smul]; congr 1; field_simp
  obtain ⟨⟨I, I1, I2, I3⟩, -⟩ := lu p Y T w _ ζ ⊤ _ nw cw z sw
  replace ir := ir _ w rfl ck
  replace oH := oH B OB θ kθ'
  obtain ⟨P, rfl, g2⟩ := (gr H HO).2 l I rfl rfl rfl (co.1 ▸ hn) (le_sup_left.trans kE.1) sj I2 (I1 ▸ oH)
  obtain ⟨c', c0', hc, rδ, wδ⟩ := exists_Rl_deriv_div_deriv_pow nw cw hf ϖ1 wX d1 (R1 _ w rfl ck)
  rw [pow_add] at n1 n2
  obtain ⟨y1, y2⟩ := le_mul_and_mul_le_one_of_pow_eq pp.one_lt Q0 M0 (norm_pos_iff.2 ϖ0) a3.le (mul_nonneg (norm_nonneg c) (norm_nonneg c')) ρ0 (σ := p ^ h) (pow_pos (Nat.cast_pos.2 pp.pos) h) ji hf.symm n1 (v₀ ▸ n2)
    (by simpa [κ1] using congrArg norm hc)
  have cq := cn.coprime_dvd_right (dvd_mul_right p e)
  choose rt hr using fun c : Qb p => IsAlgClosed.exists_pow_nat_eq c pp.pos
  have nϖ : ‖ϖ‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) Q0).1 (norm_pow ϖ _ ▸ a3)
  have nκ : ‖κ' * ϖ‖ = ‖ϖ‖ := by simp [κ2]
  refine ⟨l, P, topologicalClosure_mono (closure_mono fun y m => ⟨le_topologicalClosure _ (subset_closure m), ?_⟩), w, (D X)⁻¹ • D, ζ, fun k => rt^[k] (κ' * ϖ), X, n, nw, cw, z, sX, cn, I1 ▸ g2,
    ⟨inv_mul_cancel₀ d1, x1, nκ.trans_lt nϖ, a2.le.trans (pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) nϖ.le Q0).trans nκ.ge) _), fun k => ⟨(congrArg (· ^ p) (Function.iterate_succ_apply' rt k _)).trans (hr _),
      (R2 _ w rfl ck k).imp fun y q => ⟨q.1, by
        have := q.2
        rwa [smul_smul, Algebra.smul_def ϖ, map_mul, cw, x1, mul_one, ← nκ] at this⟩⟩, mc T w D ζ X X₀ u nw cw z sw sX.1.1 d1 wX x1 rX (ir.trans iV) (fun b y m => (oH b y m).imp fun _ k => ⟨k.1, k.2.2⟩) fun e a b => by
      have := hu _ w rfl ck e a b
      rwa [D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero (algebraMap (Qb p) T.KK)).2 ϖ0)] at this⟩,
    ⟨W', ϖ, p ^ (U + C' + i) * ((p - 1) * p ^ k), -j * p ^ (C + d), dk', fun V' u d _ k => ?_, (cq.pow_right _).mul_right (cp.mul_right (cq.pow_right _)), by have := Nat.sub_pos_of_lt pp.one_lt; have := pp.pos; positivity,
      (Nat.isCoprime_iff_coprime.2 cj.symm).neg_left.mul_left (Nat.isCoprime_iff_coprime.2 cq.symm).pow_left, ?_, fun σ m => ⟨fx' σ m, val_apply_eq_and_image_eq_of_mem_Zb nw cv zg hσ (hN _ (by simp)) dk dk' ck uq sz' (fun y q => (oH 0 y q).imp fun d k => ⟨I3 d (I1.ge k.1), OB (HO k.2.1)⟩) ϖ1 x1 σ m (fx' σ m)⟩⟩,
    E, c * c', μ * (D X₀ / D X / algebraMap _ _ c'), p ^ C * ((j + 1) * p ^ d * p ^ i), U + C' + i, C + d + i, ⟨le_sup_left.trans kE.1, kE.2.1, fun d m => kE.2.2 d (mem_sup_left m)⟩, (norm_mul _ _).trans_le y2,
    ρ2.le.trans (pow_le_pow_left₀ ρ0.le (y1.trans_eq (norm_mul _ _).symm) _), ?_, ?_, by rw [← hd]; show _ * p ^ a = n * p ^ U * _; ring⟩
  · obtain ⟨b, i, q, y, -, rfl⟩ := m
    split_ifs at b ⊢ with i0
    · obtain ⟨y', k⟩ := dp q y.toAdd (by simpa [i0] using b)
      exact ⟨i, q, ofAdd y', by rw [pow_one, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow, ← k]; rfl⟩
    exact ⟨i, q, y, rfl⟩
  · obtain ⟨a, b, c1, c2⟩ := (sz' V').1 u
    exact ur V' _ d a.1 (by rw [norm_mul, show ‖b‖ = 1 by simpa [cw] using HasSameLeadingTerm₂.eq nw (a := algebraMap _ _ b) (b := 1) (by rw [HasSameLeadingTerm₂, ← map_one (algebraMap (Qb p) T.KK), ← map_sub, cw, cw, norm_one]; exact c1), mul_one]) c2 k ▸ one_mem _
  · rw [inv_pow, mul_inv_eq_one₀ (by positivity), norm_pow, ← pow_mul, ← mul_assoc, hM, mul_assoc, ← pow_add, ← pow_add] at n1
    rw [← mul_assoc, pow_mul, n1, pow_right_comm, ρ4, zpow_mul, ← Nat.cast_pow, zpow_natCast]
  · have c0 := (map_ne_zero (algebraMap (Qb p) T.KK)).2 c0'
    convert dd ▸ w_sc lE (div_ne_zero d0 d1) using 1
    exacts [by simp only [Algebra.smul_def, map_mul]; field_simp, by rw [wδ, norm_mul, mul_comm]]
  rw [pow_add, pow_add] at μ1
  convert absoluteValue_sub_lt_of_lt₂ nw (val_mul_pow_mul_pow_sub_lt_one nw wX rX rδ μ1) (abv_pow_sub_one_pow_prime_pow_sub_lt_one nw Y.odd w1 x1.le n (U + C' + i)) using 2
  rw [← mul_assoc _ M, hM, pow_add, pow_add, pow_add p _ i, mul_assoc n, sub_sub_sub_cancel_right]
end ProPGrothendieck.CurveTowers.W
