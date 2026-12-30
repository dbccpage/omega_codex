import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CurveStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExponents

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ A₂ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {R R₁ : Subgroup (X.Au × X'.Au)} {V : X.ValuationRings} {V' : X'.ValuationRings} {t b : X.Ω} {ρ : Qb p} {e : X.Au → ℤ_[p]} {a : ℂ_[p]}
theorem Cw_Le_refl (A : CurveWithCusps X) : A.IsCoveringWithSameCusps A := ⟨⟨le_rfl, (go_geo A).2, fun _ _ _ _ m _ => m⟩, rfl⟩
theorem op_inf₃ {H H' : Subgroup X.Au} (a : A.IsCoveringGroup H) (b : A.IsCoveringGroup H') : A.IsCoveringGroup (H ⊓ H') := ⟨inf_le_left.trans a.1, by
  obtain ⟨S, f, h⟩ := a.2.1
  obtain ⟨T, g, k⟩ := b.2.1
  exact ⟨S ∪ T, f.union g, fun s m => ⟨h s (Fx_le_Fx_of_subset (by grind) m), k s (Fx_le_Fx_of_subset (by grind) m)⟩⟩, fun W w c s m r => ⟨a.2.2 W w c s m r, b.2.2 W w c s m r⟩⟩
theorem curveWithCusps_le_of_group_le (a : A.IsCoveringWithSameCusps A₁) (b : A.IsCoveringWithSameCusps A₂) (h : A₂.J ≤ A₁.J) : A₁.IsCoveringWithSameCusps A₂ := ⟨⟨h, b.1.2.1, fun W w c s m r => b.1.2.2 W w (a.2 ▸ c) s (a.1.1 m) r⟩, b.2.trans a.2.symm⟩
theorem curveWithCusps_le_trans (a : A.IsCoveringWithSameCusps A₁) (b : A₁.IsCoveringWithSameCusps A₂) : A.IsCoveringWithSameCusps A₂ := ⟨⟨b.1.1.trans a.1.1, b.1.2.1, fun W w c s m r => b.1.2.2 W w (a.2 ▸ c) s (a.1.2.2 W w c s m r) r⟩, b.2.trans a.2⟩
theorem tameElement_k (a : A.IsCoveringWithSameCusps A₁) : A.K ≤ A₁.J := sInf_le a.1
theorem exists_op_le_conj_stable (ht : Transcendental (Qb p) t) {H : Subgroup X.Au} (o : A.IsCoveringGroup H) (i : ∀ s ∈ A.J, s • V = V → s ∈ H) :
    ∃ H' ≤ H, A.IsCoveringGroup H' ∧ (∀ s ∈ A.J, s • V = V → s ∈ H') ∧ ∀ g, A.NormalisesGroupAndCusps g → g • V = V → g t = t → ∀ s, g * s * g⁻¹ ∈ H' ↔ s ∈ H' := by
  let G : Subgroup X.Au := curveStabilizer A ⊓ MulAction.stabilizer _ V ⊓ X.PointwiseFixingSubgroup {t}
  let H' : Subgroup X.Au := ⨅ g : G, H.comap (MulAut.conj g.1).toMonoidHom
  have m : ∀ s, s ∈ H' ↔ ∀ g ∈ G, g * s * g⁻¹ ∈ H := fun s => Subgroup.mem_iInf.trans Subtype.forall
  have le : H' ≤ H := fun s a => by simpa using (m s).1 a 1 (one_mem _)
  have q : ∀ (g s : X.Au) (W : X.ValuationRings), s • W = W → (g * s * g⁻¹) • g • W = g • W := fun g s W r => by rw [mul_smul, inv_smul_smul, mul_smul, r]
  refine ⟨H', le, ⟨le.trans o.1, ?_, fun W w c s a r => (m s).2 fun g u => o.2.2 (g • W) (Pl_smul_valuationSubring w g) (mt (u.1.1.2 W).1 c) _ ((u.1.1.1 s).2 a) (q g s W r)⟩,
    fun s a r => (m s).2 fun g u => i _ ((u.1.1.1 s).2 a) (by have := q g s V r; rwa [show g • V = V from u.1.2] at this), fun g g1 g2 g3 s => ?_⟩
  · obtain ⟨S, f, h⟩ := o.2.1
    have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (trdeg_ambient_eq_one (K := ℚ_[p])) (adjoin ℚ_[p] {t}) (subset_adjoin _ _ rfl) fun a => ht (a.tower_top _)).2
    refine ⟨⋃ x ∈ S, (minpoly (adjoin ℚ_[p] {t}) x).rootSet X.Ω, f.biUnion fun x _ => Polynomial.rootSet_finite _ _, fun s a => (m s).2 fun g u => h _ (mem_Fx_iff_forall_apply_eq.2 fun x c => ?_)⟩
    have : s (g⁻¹ x) = g⁻¹ x := mem_Fx_iff_forall_apply_eq.1 a _ (c.imp (fun c => Set.mem_biUnion c (by
      let γ : X.Ω ≃ₐ[adjoin ℚ_[p] {t}] X.Ω := .ofRingEquiv (f := g⁻¹.toRingEquiv) fun x => ringHom_eq_on_adjoin (f := ((g⁻¹ : X.Au) : X.Ω →+* X.Ω)) (g := .id _) g⁻¹.commutes (mem_Fx_iff_forall_apply_eq.1 (inv_mem u.2)) x x.2
      exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), (Polynomial.aeval_algHom_apply γ x _).trans (by rw [minpoly.aeval, map_zero])⟩))
      fun ⟨y, c⟩ => ⟨_, c ▸ c_res_eq_apply_c _ y⟩)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]
    exact g.apply_symm_apply x
  have u : g ∈ G := ⟨⟨g1, g2⟩, mem_Fx_iff_forall_apply_eq.2 fun x c => c ▸ g3⟩
  rw [m, m]
  exact ⟨fun h k c => by simpa [mul_assoc] using h _ (mul_mem c (inv_mem u)), fun h k c => by simpa [mul_assoc] using h _ (mul_mem c u)⟩
theorem exists_Eu_succ_of_C4 (eu : EulerRankExistsUnique) (p2 : p ≠ 2) (c : A.C4) : ∃ r, A.HasEulerRank (r + 1) := by
  obtain ⟨U, h⟩ := id c
  have u : U 1 ∈ (chF A (U 0)).C := ⟨(h 1).1, fun s a b => absurd ((h 0).2 1 s a b) (by decide)⟩
  obtain ⟨e, e1, s, s1, -, e2⟩ := exists_Hz_stabilizer_apply_eq_one eu p2 u (chF_chF_C_nonempty_of_C4 c _ _)
  obtain ⟨r, o, -⟩ := (eu p X p2 _ ⟨_, u⟩).1 fun k => one_ne_zero (e2.symm.trans (Hz_apply_eq_zero_of_mem_K e1 (k.ge s1)))
  exact ⟨r, (((eu p X p2 _ ⟨_, u⟩).2 A (U 0) rfl (fun o => o.2 1 (one_mem _) (one_smul _ _)) fun W => ⟨fun a => or_iff_not_imp_right.2 fun b => ⟨a, fun s m r => b ⟨s, m, r⟩⟩,
    fun a => a.elim (·.1) fun ⟨s, m, r⟩ => r ▸ (A.st _ (h 0).1).2 s m⟩).1 r).1 o⟩
theorem Av_indicator_of_Le (l1 : L1) (l2 : L2) (p2 : p ≠ 2) (l : A.IsCoveringWithSameCusps A₁) (s : A₁.IsDiscSheet₂ t V ρ b) (h : A.HasValueAtPlace₅ t V e a) : A₁.HasValueAtPlace₅ t V (Set.indicator A₁.J e) a := by
  obtain ⟨r, c, φ, o, q⟩ := h
  have k : ∀ j : ℕ, A₁.IsDiscSheet₂ t V (((p : Qb p) ^ 2) ^ j * ρ) b := fun j => by
    induction j with
    | zero => simpa using s
    | succ j i => rw [pow_succ', mul_assoc]; exact (l1 p X p2 A₁ t V _ b i).1.1
  have p1 : ‖(p : Qb p) ^ 2‖ < 1 := by
    rw [norm_pow, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one two_ne_zero
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one p1).mul_const ρ).norm
  rw [zero_mul, norm_zero] at this
  obtain ⟨j, d⟩ := (this.eventually_lt_const (norm_pos_iff.2 o.2.1.2.2.2.1.1)).exists
  exact ⟨_, _, φ, (l2 p X p2 A t V r c e 0 φ o).2.2.1 A₁ _ b l d.le (k j), q⟩
theorem Av_smul_cj (l2 : L2) (p2 : p ≠ 2) {g} (g1 : A.NormalisesGroupAndCusps g) (g2 : g • V = V) (g3 : g t = t) (u : ℤ_[p]) (h : A.HasValueAtPlace₅ t V e a) : A.HasValueAtPlace₅ t V ((u * (X.χ g).1) • cj ℤ_[p] g e) (zC p u * X.res g • a) := by
  obtain ⟨r, c, φ, o, q⟩ := h
  have := (l2 p X p2 A t V r c e 0 φ o).2.2.2.1 g g1
  rw [g2, g3] at this
  have := (l2 p X p2 A t V _ _ _ 0 _ this).2.1 (u - 1) _ _ _ this
  rw [mul_zero, add_zero, sub_smul, one_smul, add_sub_cancel, smul_smul] at this
  exact ⟨_, _, _, this, by simp [q, sub_mul]⟩
theorem vanishes_at_place_of_classValue (l1 : L1) (p2 : p ≠ 2) (h : A.HasValueAtPlace₅ t V e a) : A.Z0 V e := let ⟨_, _, _, o, _⟩ := h; (((l1 p X p2 A t V _ _ o.2.1).2 p X.ζ _ X.ep o.2.2.1).2 0 _ o.2).1.1 rfl
theorem exists_classValue_of_vanishes_at_place (l1 : L1) (p2 : p ≠ 2) (s : A.IsDiscSheet₂ t V ρ b) (h : A.IsPadicClass p e) (z : A.Z0 V e) : ∃ a, A.HasValueAtPlace₅ t V e a := by
  obtain ⟨sa, al⟩ := (l1 p X p2 A t V ρ b s).1
  obtain ⟨c, φ, o⟩ := al _ h
  obtain rfl := (((l1 p X p2 A t V _ _ sa).2 p X.ζ _ X.ep h).2 c _ o.2).1.2 z
  exact ⟨_, _, _, φ, o, rfl⟩
theorem Ka_zero_of_Ka_pow_succ_zero (ka : KummerExponentsExist) (p2 : p ≠ 2) {l : ℕ} [hl : Fact l.Prime] (lp : l ≠ p) {σ : padicAbsGaloisGroup p} (h : σ ∈ padicInertiaSubgroup p) (N : ℕ) (k : HasKummerExponent 1 (σ ^ (N + 1)) p (0 : ℤ_[l])) : HasKummerExponent 1 σ p (0 : ℤ_[l]) := by
  obtain ⟨⟨ζ, z⟩, K⟩ := ka p p2 l
  obtain ⟨a, h1, -⟩ := (K ζ z σ p).1 (fun m => by
    have r := (isPrimitiveRoot_of_Zs z m).pow_eq_one
    have n1 : ‖(ζ m : ℂ_[p])‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (l ^ m))).1 (by rw [← norm_pow, r, norm_one])
    have z0 : (ζ m : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.1 (n1 ▸ one_ne_zero)
    have := eq_one_of_pow_eq_one_of_norm_sub_one_lt_one₂ (n := l ^ m) (w := σ • (ζ m : ℂ_[p]) / ζ m) (fun d => lp ((Nat.prime_dvd_prime_iff_eq hp.out hl.out).1 (hp.out.dvd_of_dvd_pow d)).symm)
      (by rw [div_pow, ← padicComplex_galois_smul_pow, r, div_one]; exact map_one (galoisExtendCompletion σ)) (by rw [div_sub_one z0, norm_div, n1, div_one]; exact norm_smul_sub_lt_one_of_mem_padicInertiaSubgroup h n1.le)
    rw [div_eq_one_iff_eq z0, padicAbsGalois_smul_coe] at this
    exact (algebraMap (Qb p) ℂ_[p]).injective this) k.1 (map_natCast (galoisExtendCompletion σ) p)
  have h2 : ∀ j : ℕ, HasKummerExponent ζ (σ ^ (j + 1)) p (((j + 1 : ℕ) : ℤ_[l]) * a) := fun j => by
    induction j with
    | zero => rwa [zero_add, pow_one, Nat.cast_one, one_mul]
    | succ j i => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact ((K ζ z _ p).2 _ a i).2.1 σ h1
  have : ((N + 1 : ℕ) : ℤ_[l]) * a = 0 := PadicInt.ext_of_toZModPow.1 fun m => by
    obtain ⟨y, e⟩ := padicComplex_exists_pow_pow_eq (r := l) (p : ℂ_[p]) m
    rw [toZModPow_eq_zero_of_hasKummerExponent_of_smul_eq z (h2 N) e (by simpa using k.2 m y e), map_zero]
  obtain rfl := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 N.succ_ne_zero)
  exact ⟨h1.1, fun m y e => by simpa using h1.2 m y e⟩
def IsTameElementPair (l : ℕ) [Fact l.Prime] (g : padicAbsGaloisGroup p × padicAbsGaloisGroup p) : Prop := g.1 ∈ padicInertiaSubgroup p ∧ g.2 ∈ padicInertiaSubgroup p ∧ Tendsto (fun k => g ^ l ^ k) atTop (𝓝 1) ∧ ¬ HasKummerExponent 1 g.1 p (0 : ℤ_[l])
theorem exists_pow_mem_isTameElementPair (ka : KummerExponentsExist) (p2 : p ≠ 2) {l : ℕ} [hl : Fact l.Prime] (lp : l ≠ p) {g} (h : IsTameElementPair l g) (U : OpenSubgroup (padicAbsGaloisGroup p)) : ∃ N : ℕ, (g ^ N).1 ∈ U ∧ IsTameElementPair l (g ^ N) := by
  obtain ⟨k, o⟩ := (((continuous_fst.tendsto _).comp h.2.2.1).eventually U.mem_nhds_one).exists
  refine ⟨_, o, pow_mem h.1 _, pow_mem h.2.1 _, ((tendsto_add_atTop_iff_nat k).2 h.2.2.1).congr fun j => by rw [← pow_mul, ← pow_add, add_comm], fun q => h.2.2.2 ?_⟩
  obtain ⟨N, e⟩ := Nat.exists_eq_add_one.2 (pow_pos hl.out.pos k)
  exact Ka_zero_of_Ka_pow_succ_zero ka p2 lp h.1 N (e ▸ q)
theorem res_fst_eq_one_iff_res_snd_eq_one (w : A.IsClosedIsomorphismGraph₂ A' n R) {g} (m : g ∈ R) : X.res g.1 = 1 ↔ X'.res g.2 = 1 :=
  ⟨fun a => res_eq_one_iff_fixes_Cs.2 ((go_geo A').1 ((w.1.nm _ m).2 a).2), fun a => res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 ((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).2 a).2)⟩
theorem exists_openSubgroup_mem_map_res_prodMap (w : A.IsClosedIsomorphismGraph₂ A' n R) (v : IsPlaceTrivialOnConstants ℚ_[p] V) (z : HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ γ ∈ R.map (X.res.prodMap X'.res), γ.1 ∈ U → γ ∈ R₁.map (X.res.prodMap X'.res) := by
  obtain ⟨S, f, h⟩ := nearOne_inter z w.1.nr
  refine (exists_openSubgroup_res_lift_stabilizer v f).imp ?_
  rintro U u _ ⟨g, m, rfl⟩ o
  obtain ⟨s, s1, -, s2⟩ := u _ o
  obtain ⟨s', s3⟩ := (h s s1).2 ⟨g, m, s2.symm⟩
  refine ⟨_, (h s s1).1 s' s3, Prod.ext s2 ?_⟩
  have := (res_fst_eq_one_iff_res_snd_eq_one w (mul_mem (inv_mem m) s3)).1 (by simpa [inv_mul_eq_one] using s2.symm)
  exact (inv_mul_eq_one.1 (by simpa using this)).symm
section
variable {Γ Γ₁ : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)} (π : padicAbsGaloisGroup p × padicAbsGaloisGroup p →* padicAbsGaloisGroup p)
theorem relIndex_map_inf_eq_zero {U : OpenSubgroup (padicAbsGaloisGroup p)} (h : ∀ γ ∈ Γ, γ.1 ∈ U → γ ∈ Γ₁) (P) {H : Subgroup (padicAbsGaloisGroup p)} (z : H.relIndex ((Γ ⊓ P).map π) = 0) : H.relIndex ((Γ₁ ⊓ P).map π) = 0 := by
  rw [← Subgroup.relIndex_comap] at *
  refine by_contra fun o => Subgroup.relIndex_ne_zero_trans o (fun q => ?_) z
  have := Subgroup.relIndex_eq_zero_of_le_left (H := U.toSubgroup.comap (MonoidHom.fst _ _) ⊓ (Γ ⊓ P)) (K := Γ₁ ⊓ P) (fun γ c => by exact ⟨h γ c.2.1 c.1, c.2.2⟩) q
  rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap] at this
  have f : Finite (_ ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have f : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.FiniteIndex.index_ne_zero this
theorem Sn_succ_map_inf_inertia (wi : WildInertiaAndTameGroup) (p2 : p ≠ 2) (c : IsClosed (Γ : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p))) (k : Continuous π) (s : Birational₂.IsSubnormalUpToFiniteIndex n (Γ.map π)) : Birational₂.IsSubnormalUpToFiniteIndex (n + 1) ((Γ ⊓ (padicInertiaSubgroup p).prod (padicInertiaSubgroup p)).map π) := by
  have N : ∀ σ ∈ padicInertiaSubgroup p, ∀ g, g * σ * g⁻¹ ∈ padicInertiaSubgroup p := fun σ m g => (wi p p2 _).2.1.2 fun a o => by
    have := (wi p p2 _).2.1.1 m (g⁻¹ a) (by rwa [norm_padicAbsGaloisGroup_apply])
    rwa [← norm_padicAbsGaloisGroup_apply g, map_sub, show g (g⁻¹ a) = a from g.apply_symm_apply a] at this
  refine ⟨((c.inter ((padicInertiaSubgroup_closed p).prod (padicInertiaSubgroup_closed p))).isCompact.image k).isClosed, _, Subgroup.map_mono inf_le_left, .inr ⟨?_⟩, s⟩
  rintro ⟨x, o⟩ ⟨y, m, rfl : π y = x⟩ ⟨_, g, u, rfl⟩
  exact ⟨g * y * g⁻¹, ⟨Γ.mul_mem (Γ.mul_mem u m.1) (Γ.inv_mem u), N _ m.2.1 _, N _ m.2.2 _⟩, by simp⟩
end
theorem inv_mul_conj_smul_mul_eq_mul_smul {σ σ' τ : padicAbsGaloisGroup p} {a b a' b' x y : ℂ_[p]} (x0 : x ≠ 0) (y0 : y ≠ 0) (h : a' * τ • b = b' * τ • a) (k : y * σ' • a' * τ • (x * σ • b) = y * σ' • b' * τ • (x * σ • a)) (z : a = 0 → a' = 0) :
    (σ'⁻¹ * (τ * σ * τ⁻¹)) • a' * b' = a' * (σ'⁻¹ * (τ * σ * τ⁻¹)) • b' := by
  have n : ∀ (μ : padicAbsGaloisGroup p) (c : ℂ_[p]), c ≠ 0 → μ • c ≠ 0 := fun μ c o => (map_ne_zero (galoisExtendCompletion μ)).2 o
  by_cases o : a = 0
  · rw [z o, zero_mul, padicAbsGalois_smul_def, map_zero, zero_mul]
  have h' := congrArg ((τ * σ * τ⁻¹) • ·) h
  simp only [padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, inv_mul_cancel_right] at h' k
  refine (galoisExtendCompletion σ').injective ?_
  simp only [← padicAbsGalois_smul_def, padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, mul_inv_cancel_left]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero y0 (n τ x x0)) (n (τ * σ) a o)) ?_
  linear_combination (y * τ • x * σ' • a') * h' - ((τ * σ * τ⁻¹) • a') * k
end ProPGrothendieck.CurvesOverTowers
