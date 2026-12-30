import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.StandardCovers
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Lang
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {U : Unif p K} {j f g : ℕ} {G : Cover p K κ} {y : TiltCp p}

def Lam (f : ℕ) (d : ℤ) (y : TiltCp p) : ℂ_[p] := ∑' l : ℤ, (p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p (d + f * l) y)

theorem Lam_shift (d δ m : ℤ) (y : TiltCp p) : Lam f (d + δ + f * m) y = (p : ℂ_[p]) ^ m * Lam f d (frobeniusZPow p δ y) := by
  rw [Lam, Lam, ← tsum_mul_left, ← (Equiv.subRight m).tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [Equiv.subRight_apply, ← mul_assoc, frobenius_frobenius, ← zpow_add₀ (mixed p).ne]; ring_nf

theorem norm_Lam_term (d l : ℤ) : ‖(p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p (d + f * l) y)‖ = ‖(p : ℂ_[p])‖ ^ (-l) * ‖y‖ ^ ((p : ℝ) ^ d * (p ^ f) ^ l) := by
  rw [norm_mul, norm_zpow, norm_sharp, norm_frobeniusIterate, zpow_add₀ pR0.ne', zpow_mul, zpow_natCast]

theorem hasSum_Lam (hf : f ≠ 0) (d : ℤ) (hy : ‖y‖ < 1) : HasSum (fun l : ℤ => (p : ℂ_[p]) ^ (-l) * sharp (frobeniusZPow p (d + f * l) y)) (Lam f d y) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun l => (norm_Lam_term d l).le)
    (null (mixed p).pos (mixed p).lt (norm_nonneg _) hy (zpow_pos pR0 _) (one_lt_pow₀ pR hf)))).hasSum

theorem eq_zero_of_Lam (hf : f ≠ 0) {d : ℤ} {t : X → TiltCp p} (ht : Hol K D t) (lt : ∀ x, ‖t x‖ < 1) (h : ∀ x, Lam f d (t x) = 0) (z) : t z = 0 := by
  by_contra hz
  have p0 := hp.1.pos
  have q0 := (mixed p).pos
  obtain ⟨x, sc, x0⟩ := ((frequently_scales K z).and_eventually ((ht.tendsto z).norm.eventually_const_lt (norm_pos_iff.2 hz))).exists
  obtain ⟨e, ⟨y, hy⟩, H⟩ := ((sc 1 one_pos).and_eventually (generic (p := p) (A := fun l : ℤ => ‖(p : ℂ_[p])‖ ^ (-l))
    (a := fun l => ‖t x‖ ^ ((p : ℝ) ^ d * (p ^ f) ^ l)) (o := 0) (fun _ => zpow_pos q0 _) ((zpow_right_injective₀ q0 (mixed p).lt.ne).comp neg_injective)
    (fun _ => by positivity) (fun _ => Real.rpow_le_one x0.le (lt x).le (by positivity)) one_pos
    (by simp only [Real.rpow_one]; exact null q0 (mixed p).lt x0.le (lt x) (zpow_pos pR0 _) (one_lt_pow₀ pR hf)) (by positivity))).exists
  refine (H _ _ (hasSum_Lam hf d (lt y)) fun l => ?_).not_gt (by rw [h, norm_zero]; positivity)
  simp only [norm_Lam_term, hy t ht, ← Real.rpow_mul x0.le, mul_comm e]

theorem Lam_split [NeZero g] (hf : f ≠ 0) (h : U.f = f * g) (τ : Emb p K) (hy : ‖y‖ < 1) :
    Lam f (U.d τ) y = ∑ k : Fin g, τ ((p : K) ^ k.1)⁻¹ * lam U (p ^ g) τ (y ^ p ^ (f * k)) := by
  have H := ((Equiv.prodComm _ _).trans (Int.divModEquiv g).symm).hasSum_iff.2 (hasSum_Lam hf (U.d τ) hy)
  rw [← H.tsum_eq, H.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => Eq.trans (tsum_congr fun i => ?_) tsum_mul_left
  simp only [Function.comp, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, Int.divModEquiv_symm_apply, term, ← frobeniusIterate_natCast, frobenius_frobenius, h]
  simp only [← zpow_natCast, ← zpow_neg, map_zpow₀, map_natCast, ← zpow_mul, ← mul_assoc, ← zpow_add₀ (mixed p).ne]
  push_cast; ring_nf

theorem project [NeZero g] (hf : f ≠ 0) (h : U.f = f * g) {d : Emb p K → ℂ_[p]} (s : Finset (Fin g)) (a : Fin g → K) (a0 : a 0 ≠ 0)
    (hs : ∀ k ∉ s, k ≠ 0 → a k = 0) (H : HasCurve G fun τ y => d τ * ∑ k, τ (a k) * lam U (p ^ g) τ (y ^ p ^ (f * k))) :
    HasCurve G fun τ y => d τ * lam U (p ^ g) τ y := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    refine (Im.smul H (a 0)⁻¹).congr fun τ x => ?_
    dsimp only
    rw [Fintype.sum_eq_single 0 fun k hk => by simp [hs k (by simp) hk], mul_left_comm]; simp [a0]
  | insert m s _ ih =>
    obtain rfl | m0 := eq_or_ne m 0
    · exact ih a a0 (fun k hk k0 => hs k (by simp [*]) k0) H
    have q1 : 1 < p ^ (f * m) := Nat.one_lt_pow (by simp [hf, m0]) hp.1.one_lt
    obtain ⟨t, t1, t2⟩ : ∃ t : K, t ^ p ^ U.f = t ∧ t ^ p ^ (f * m) ≠ t := by
      by_contra! n
      have := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero ((LF.card_digits U).trans_ne q_ne))
      refine FiniteField.X_pow_card_sub_X_ne_zero K q1 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (Subtype.val_injective (p := fun t : K => t ^ p ^ U.f = t)) (fun t => by simp [n t t.2]) ?_)
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq K q1, ← Nat.card_eq_fintype_card, LF.card_digits, h]
      exact Nat.pow_lt_pow_right hp.1.one_lt (Nat.mul_lt_mul_of_pos_left m.2 (by omega))
    obtain ⟨ω, hω, e⟩ := exists_omega U t1
    have key τ (n : ℕ) y : lam U (p ^ g) τ ((ω * y) ^ n) = τ t ^ n * lam U (p ^ g) τ (y ^ n) :=
      Eq.trans (tsum_congr fun i => by simp only [term, map_pow, map_mul, e]; ring) tsum_mul_left
    obtain ⟨φ, hφ, qφ⟩ := H.im (D := std p Unit) ((Hol.const hω).mul (.coord ())) fun _ => (nmul (norm_le_one_of_mem_algClosurePrimeField hω) le_rfl).trans_lt (co_lt ..)
    obtain ⟨ψ, hψ, qψ⟩ := Im.smul H (-t ^ p ^ (f * m))
    refine ih (fun k => a k * (t ^ p ^ (f * k) - t ^ p ^ (f * m))) (by simp [a0, sub_eq_zero, t2.symm]) (fun k hk k0 => ?_) ⟨_, add_mem hφ hψ, fun τ x => ?_⟩
    · obtain rfl | n := eq_or_ne k m
      · simp
      · simp [hs k (by simp [hk, n]) k0]
    · simp only [Pi.add_apply, G.q_add, qφ, qψ, key, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, map_sub, map_neg, map_pow]
      exact Finset.sum_congr rfl fun _ _ => by ring

omit hp in
theorem pow_mod {F : Type} [Monoid F] {t : F} (h : t ^ p ^ f = t) (a : ℕ) : t ^ p ^ (a % f) = t ^ p ^ a := by
  simpa using Function.IsPeriodicPt.iterate_mod_apply (f := (· ^ p)) (n := f) (x := t) (by simpa [Function.IsPeriodicPt, Function.IsFixedPt]) a

variable (U) in
theorem ind_facts {r b} (hG : G.IsInd f r b) : f ∣ U.f ∧ (∀ i, b i ≠ 0) ∧ Rigid G ∧ ∃ (δ : ℤ) (m : Emb p K → ℤ),
    ∀ τ x, G.q τ x = (p : ℂ_[p]) ^ m τ * ∑ i, τ (b i) * Lam f (U.d τ) (frobeniusZPow p δ (co G.D x i)) := by
  classical
  obtain ⟨f2, ⟨t, ht, hr, B, hB⟩, hq⟩ := hG
  obtain ⟨σ⟩ := LF.nonempty_emb p K
  have := LF.ultra p K
  have f0 : 0 < f := by omega
  have tf : t ^ p ^ f = t := by rw [← pow_sub_one_mul q_ne, ht.pow_eq_one, one_mul]
  have inj {a b : ℕ} (h : t ^ p ^ a = t ^ p ^ b) : a ≡ b [MOD f] := by
    have lt (a : ℕ) : p ^ (a % f) < p ^ f - 1 := by
      have h1 : p ^ (a % f) * 2 ≤ p ^ f := (Nat.mul_le_mul_left _ hp.1.two_le).trans (Nat.pow_le_pow_right hp.1.pos (Nat.mod_lt a f0))
      have h2 := (Nat.pow_le_pow_left hp.1.two_le 2).trans (Nat.pow_le_pow_right hp.1.pos f2)
      omega
    exact Nat.pow_right_injective hp.1.two_le (ht.pow_inj (lt a) (lt b) (by rwa [pow_mod tf, pow_mod tf]))
  have tU : t ^ p ^ U.f = t := by
    have t1 := LF.norm_le_of_pow_eq (Nat.one_lt_pow f0.ne' hp.1.one_lt) tf
    obtain ⟨s, hs, -⟩ := LF.existsUnique_digit U t1
    obtain ⟨n, a, b⟩ := ((LF.eventually_pow_eq f0 tf).and (LF.eventually_pow_eq (LF.f_pos U) hs.1)).exists
    rw [LF.digit_unique (by simpa using pow_lt_one₀ (norm_nonneg _) (LF.norm_p_lt p K) n.factorial_ne_zero) t1 ⟨a, by simp⟩ ⟨b, hs.2⟩, hs.1]
  obtain ⟨z, zf, hz⟩ : ∃ z : ℂ_[p], z ^ p ^ f = z ∧ ∀ τ : Emb p K, τ t = z ^ p ^ U.d τ := by
    obtain ⟨ω, hω, e⟩ := exists_omega U tU
    refine ⟨sharp ω, ?_, fun τ => by simp [← e τ 0, frobeniusIterate_natCast]⟩
    rw [← map_pow, (frobeniusZPow p (U.d σ + U.f * 0)).injective (eq_of_mem_Fb_of_norm_sharp_sub_lt (frobenius_mem_Fb (pow_mem hω (p ^ f)) _) (frobenius_mem_Fb hω _) ?_)]
    rw [map_pow, map_pow, e, ← map_pow, tf]; simp
  choose m hm using fun τ => (@inj (U.d τ + r σ) (U.d σ + r τ) (σ.injective (by
    have := congrArg (· ^ p ^ U.d σ) (hr σ τ)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, hz] at this ⊢
    linear_combination -this))).dvd
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, ∀ τ, (r τ : ℤ) = U.d τ + δ + f * m τ := ⟨r σ - U.d σ, fun τ => by have := hm τ; omega⟩
  have q τ x : G.q τ x = (p : ℂ_[p]) ^ m τ * ∑ i, τ (b i) * Lam f (U.d τ) (frobeniusZPow p δ (co G.D x i)) := (hq τ x).unique (by
    simp only [Finset.mul_sum, mul_left_comm _ (τ _), ← Lam_shift, ← hδ, mul_assoc, T_eq]
    exact hasSum_sum fun i _ => (hasSum_Lam f0.ne' _ (co_lt ..)).mul_left _)
  refine ⟨Nat.modEq_zero_iff_dvd.1 (inj (by simpa)), fun i => by simpa [hB] using B.ne_zero (⟨0, f0⟩, i), fun {_ _} _ D φ hφ e => ?_, δ, m, q⟩
  refine funext fun x => co_inj (D := G.D) (funext fun i => ?_)
  rw [Pi.zero_apply, co_zero]
  refine (map_eq_zero (frobeniusZPow p δ)).1 (eq_zero_of_Lam (d := U.d σ) f0.ne' ((isMor_iff.1 hφ i).frob δ) (fun _ => norm_frobenius_lt_one (co_lt ..) _) (fun x => ?_) x)
  let N := Lagrange.nodal ((Finset.range f).erase (U.d σ % f)) fun k => z ^ p ^ k
  have hN : N.natDegree < f := by simp [N, Nat.mod_lt _ f0, f0]
  let E : Fin f × κ ≃ Emb p K := Fintype.equivOfCardEq (by rw [LF.card_emb, Module.finrank_eq_card_basis B])
  have hd := (map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 (Algebra.discr_not_zero_of_basis ℚ_[p] B)
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ_[p] ℂ_[p] B E, pow_ne_zero_iff two_ne_zero] at hd
  have key (τ : Emb p K) : N.eval (τ t) * ∑ i, τ (b i) * Lam f (U.d σ) (frobeniusZPow p δ (co G.D (φ x) i)) = 0 := by
    by_cases h : U.d τ ≡ U.d σ [MOD f]
    · obtain ⟨k, hk⟩ := h.dvd
      have := (mul_eq_zero.1 ((q τ _).symm.trans (e τ x))).resolve_left (zpow_ne_zero _ (mixed p).ne)
      rw [show (U.d σ : ℤ) = U.d τ + 0 + f * k by omega]
      simp only [Lam_shift, frobeniusIterate_zero, mul_left_comm (τ _), ← Finset.mul_sum, this, mul_zero]
    · rw [hz, ← pow_mod zf]
      exact mul_eq_zero_of_left (Lagrange.eval_nodal_at_node (v := fun k => z ^ p ^ k) (Finset.mem_erase.2 ⟨h, Finset.mem_range.2 (Nat.mod_lt _ f0)⟩)) _
  have := Matrix.eq_zero_of_vecMul_eq_zero hd (v := fun k => N.coeff k.1 * Lam f (U.d σ) (frobeniusZPow p δ (co G.D (φ x) k.2))) (funext fun k => by
    refine Eq.trans ?_ (key (E k))
    rw [Polynomial.eval_eq_sum_range' hN, Finset.sum_range, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun l _ => by simp [Algebra.embeddingsMatrixReindex, hB]; ring)
  exact (mul_eq_zero.1 (congrFun this (⟨_, hN⟩, i))).resolve_left (Polynomial.leadingCoeff_ne_zero.2 Lagrange.nodal_ne_zero)

theorem nonempty_iso [NeZero j] {G S : Cover p K (Fin j)} {r b} (hG : G.IsInd f r b) (hS : S.IsStd U) : Nonempty (G.Iso S) := by
  obtain ⟨⟨g, hg⟩, b0, rG, δ, m, q⟩ := ind_facts U hG
  obtain ⟨f2, ⟨t, -, -, B, -⟩, -⟩ := hG
  have f0 : f ≠ 0 := by omega
  have : NeZero g := ⟨right_ne_zero_of_mul (hg ▸ (LF.f_pos U).ne')⟩
  have hn : Module.finrank ℚ_[p] K = f * j := by simp [Module.finrank_eq_card_basis B]
  have l := slope U (NeZero.ne j) (by nlinarith [NeZero.pos j])
  have m0 τ := zpow_ne_zero (m τ) (mixed p).ne
  obtain ⟨c, hc, tw⟩ := exists_twist U (b' := p ^ g) l.b0 l.b1 (by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) f0, norm_pow, norm_pow, ← pow_mul', ← pow_mul', ← hg, ← hn, LF.norm_p, inv_pow]
    exact inv_eq_of_mul_eq_one_left U.norm_pow)
  have cS := (tw S 1).1 (by simpa using l.hasCurve hS)
  obtain ⟨φ, hφ, qφ⟩ : Im G.D S fun τ x => c τ / (p : ℂ_[p]) ^ m τ * G.q τ x := by
    refine (Im.sum .univ fun i => Im.sum .univ fun k : Fin g => (cS.im (((Hol.coord i).frob δ).pow (p ^ (f * k)))
      fun _ => P.Honda.pow_q_lt (norm_frobenius_lt_one (co_lt ..) _)).smul (b i * ((p : K) ^ k.1)⁻¹)).congr fun τ x => ?_
    rw [q, ← mul_assoc, div_mul_cancel₀ _ (m0 τ)]
    simp only [Lam_split f0 hg τ (norm_frobenius_lt_one (co_lt ..) _), Finset.mul_sum, map_mul, Pi.one_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have cG := (tw G fun τ => (p : ℂ_[p]) ^ m τ / c τ).2 (project f0 hg .univ (fun k => ((p : K) ^ k.1)⁻¹) (by simp) (by simp) (by
    obtain ⟨γ, hγ, e⟩ := exists_mor (K := K) (D := std p Unit) G.D (t := fun i x => if i = 0 then frobeniusZPow p (-δ) (co (std p Unit) x ()) else 0)
      (fun _ => by split_ifs; exacts [(Hol.coord _).frob _, .const (zero_mem _)]) fun _ _ => by split_ifs; exacts [norm_frobenius_lt_one (co_lt ..) _, by simp]
    refine ⟨(b 0)⁻¹ • γ, Submodule.smul_mem _ _ hγ, fun τ x => ?_⟩
    dsimp only
    rw [← Lam_split f0 hg τ (co_lt ..), Pi.smul_apply, G.q_smul, q, e, Fintype.sum_eq_single 0 fun i hi => by simp [hi, Lam], mul_left_comm]
    simp [b0, (hc τ).2]))
  obtain ⟨ψ, hψ, qψ⟩ : Im S.D G fun τ x => (p : ℂ_[p]) ^ m τ / c τ * S.q τ x :=
    (Im.sum .univ fun i : Fin j => (cG.im (.coord i) fun _ => co_lt ..).smul (U.π ^ i.1)).congr fun τ x => by
      simp only [l.isStd_iff.1 hS, LL, Finset.mul_sum, mul_left_comm]
  have F {ι X : Type} [Fintype ι] {D : Disc p ι X} {χ} (h : D.IsMor G.D (CompletedUnramifiedIntegers p K) χ) : φ ∘ χ ∈ discToCoverMaps D S := Disc.IsMor.comp hφ h
  exact ⟨{
    toFun := φ, invFun := ψ, mor := hφ, mor_symm := hψ
    map_add' x y := Rigid.ext (l.rigid hS) (F G.add_mor) (add_mem (F Disc.isMor_fst) (F Disc.isMor_snd)) (by simp [qφ, Cover.q_add, mul_add]) (x, y)
    map_smul' a := Rigid.ext (l.rigid hS) (F (G.smul_mor a)) (Submodule.smul_mem _ a hφ) (by simp [qφ, Cover.q_smul, mul_left_comm])
    left_inv := Rigid.ext rG (Disc.IsMor.comp hψ hφ) Disc.isMor_id fun τ x => by simp [qφ, qψ, ← mul_assoc, m0 τ, (hc τ).2]
    right_inv := Rigid.ext (l.rigid hS) (F hψ) Disc.isMor_id fun τ x => by simp [qφ, qψ, ← mul_assoc, m0 τ, (hc τ).2]
    q_eq τ := ⟨c τ / (p : ℂ_[p]) ^ m τ, by simpa [div_eq_mul_inv] using mul_mem (hc τ).1 (LF.emb_mem_Wf τ ((p : K) ^ m τ)⁻¹), div_ne_zero (hc τ).2 (m0 τ), qφ τ⟩ }⟩
end ArtinSoluble.C.Rec.Tower₄
