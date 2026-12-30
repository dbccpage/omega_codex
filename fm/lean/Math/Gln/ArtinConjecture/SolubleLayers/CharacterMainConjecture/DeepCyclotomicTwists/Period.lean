import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TwistedMeans
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.AlmostOrthonormalBases
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {k c c' : ℕ} {x y t : BdRPlus p} {r r' : ℝ}
open Rec.ReciprocityPeriods (U U_mul U_mono pow_mem_U aD_mem_U_zero)

def Bd (k c : ℕ) : AddSubgroup (BdRPlus p) := (U k 0).comap (.mulLeft ((p : BdRPlus p) ^ c))

theorem mem_Bd : x ∈ Bd k c ↔ ∃ r d, (p : BdRPlus p) ^ c * x = aD p r + xiBdRPlus p ^ k * d :=
  exists₂_congr fun r d => by rw [pow_zero, one_mul]; rfl

theorem bd_mul (a : x ∈ Bd k c) (b : y ∈ Bd k c') : x * y ∈ Bd k (c + c') := by
  obtain ⟨r, d, e⟩ := mem_Bd.1 a
  obtain ⟨r', d', e'⟩ := mem_Bd.1 b
  exact mem_Bd.2 ⟨r * r', d * aD p r' + (aD p r + xiBdRPlus p ^ k * d) * d', by rw [pow_add, mul_mul_mul_comm, e, e', map_mul]; ring⟩

theorem aD_mem_bounded (a : Ainf p) : aD p a ∈ Bd k c := mem_Bd.2 ⟨p ^ c * a, 0, by simp⟩

theorem bd_mono (a : x ∈ Bd k c) (l : c ≤ c' := by omega) : x ∈ Bd k c' := by
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 l; simpa using bd_mul a (aD_mem_bounded 1)

theorem bd_ev (k : ℕ) (x : BdRPlus p) : ∀ᶠ c in atTop, x ∈ Bd k c :=
  eventually_atTop.2 ((PadicHodge.G.D_bdd x k).imp fun _ h _ l => bd_mono (mem_Bd.2 h) l)

theorem bd_σ (g : Γ p) (a : x ∈ Bd k c) : σDp g x ∈ Bd k c := by
  obtain ⟨r, d, e⟩ := mem_Bd.1 a
  obtain ⟨v, hv⟩ := σDp_xi g
  have e := congrArg (σDp g) e
  simp only [map_add, map_mul, map_pow, map_natCast, hv] at e
  exact mem_Bd.2 ⟨_, _, by rw [e, galois_ainfToBdRPlus, mul_pow, mul_assoc]⟩

theorem norm_p_padicComplex₄ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast P.toPadicComplex₂, P.norm_toCp_eq, PhiModuleTheory.T.AverageBounds.norm_natCast_p_algClosure]

theorem p_pos (c : ℕ) : 0 < (p : ℝ) ^ c := by have := hp.out.pos; positivity

theorem theta_fD_eq_toCp (a : Qp p) : thD p (fD p a) = P.toPadicComplex₂ a := thetaBdR_algClosureToBdRPlus a

theorem bd_norm (a : x ∈ Bd (k + 1) c) : ‖thD p x‖ ≤ p ^ c := by
  simpa [norm_p_padicComplex₄, inv_mul_le_one₀ (p_pos (p := p) c)] using Rec.ReciprocityPeriods.norm_theta_le_of_mem_U a

theorem bd_lift (k : ℕ) (r : ℝ) : ∃ c, ∀ w : ℂ_[p], ‖w‖ ≤ r → ∃ x ∈ Bd k c, thD p x = w :=
  (pow_unbounded_of_one_lt r (PhiModuleTheory.T.CyclotomicGenerator.one_lt_p (p := p))).imp fun c h w l => by
    obtain ⟨a, ha, -⟩ := PhiModuleTheory.T.ThetaCoordinates.exists_ainf_lift_mem_ideal_pow (p := p) (p ^ c * w) (by simpa [norm_p_padicComplex₄, inv_mul_le_one₀ (p_pos (p := p) c)] using l.trans h.le)
    refine ⟨fD p (p ^ c)⁻¹ * aD p a, mem_Bd.2 ⟨a, 0, ?_⟩, ?_⟩
    · rw [← map_natCast (fD p), ← map_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (NeZero.ne _)]; simp
    · rw [map_mul, theta_fD_eq_toCp, (thetaBdR_ainfToBdRPlus a).trans ha, map_inv₀, map_pow, map_natCast, inv_mul_cancel_left₀ (NeZero.ne _)]

theorem bd_field (k : ℕ) (ξ : Qp p) (r : ℝ) : ∃ c, ∀ a ∈ FixedSubfield (stab ξ), ‖a‖ ≤ r → fD p a ∈ Bd k c := by
  let E := IntermediateField.fixedField (stab ξ)
  have : FiniteDimensional ℚ_[p] E := fin_fixed _ (stab_open ξ)
  let b := Module.finBasis ℚ_[p] E
  obtain ⟨C, C0, hC⟩ := b.equivFunL.toContinuousLinearMap.bound
  obtain ⟨q, hq⟩ := NormedField.exists_lt_norm ℚ_[p] |C * r|
  have q0 := (abs_nonneg _).trans_lt hq
  refine (eventually_all.2 fun i => bd_ev k (fD p (q • (b i).1))).exists.imp fun c h a ha le => ?_
  lift a to E using (IntermediateField.mem_fixedField_iff _ _).2 ha
  rw [← b.sum_repr a, IntermediateField.coe_sum, map_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p], algebraMap _ _ u = b.repr a i / q := ⟨⟨b.repr a i / q, by
    rw [norm_div, div_le_one q0]
    exact (norm_le_pi_norm _ i).trans ((hC a).trans ((mul_le_mul_of_nonneg_left le C0.le).trans ((le_abs_self _).trans hq.le)))⟩, rfl⟩
  refine P.DeRhamPeriods₂.mem_of_eq (bd_mul (c' := 0) (h i) (aD_mem_bounded (algebraMap _ _ u))) ?_
  rw [← algClosureToBdRPlus_padicInt, ← map_mul, mul_comm, ← Algebra.smul_def, ← algebraMap_smul ℚ_[p] u, hu, smul_smul, div_mul_cancel₀ _ (norm_pos_iff.1 q0)]; rfl

theorem bd_xi : xiBdRPlus p * x ∈ Bd (k + 1) c ↔ x ∈ Bd k c := by
  have X (r) : aD p (xi p * r) = xiBdRPlus p * aD p r := map_mul ..
  simp only [mem_Bd]
  refine ⟨fun ⟨r, d, e⟩ => ?_, fun ⟨r, d, e⟩ => ⟨xi p * r, d, by rw [X]; linear_combination xiBdRPlus p * e⟩⟩
  obtain ⟨r, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := r) ⟨p ^ c * x - xiBdRPlus p ^ k * d, by linear_combination -e⟩
  exact ⟨r, d, sub_eq_zero.1 (eq_zero_of_xB_mul_eq_zero _ (by linear_combination e + X r))⟩

def ex {R : Type} [CommRing R] (ι : Qp p →+* R) (t : R) (k : ℕ) (a : Qp p) : R := ∑ i ∈ .range k, ι (a ^ i / i !) * t ^ i

theorem ex_pow {R : Type} [CommRing R] (ι : Qp p →+* R) (t : R) (k N : ℕ) (a : Qp p) : t ^ k ∣ ex ι t k a ^ N - ex ι t k (N * a) := by
  obtain ⟨S, _, f, hf⟩ : ∃ (S : Type) (_ : CommRing S) (f : R →+* S), ∀ x, f x = 0 ↔ t ^ k ∣ x := ⟨_, _, _, Ideal.Quotient.eq_zero_iff_dvd _⟩
  let _ := ((f.comp ι).comp (Rat.castHom _)).toAlgebra
  have z (a) : f (ι a * t) ^ k = 0 := by rw [← map_pow, hf, mul_pow]; simp
  have e (a) : f (ex ι t k a) = IsNilpotent.exp (f (ι a * t)) := by
    rw [IsNilpotent.exp_eq_sum (z a)]
    simp [ex, Algebra.smul_def, RingHom.algebraMap_toAlgebra, div_eq_inv_mul, mul_pow, mul_assoc]
  rw [← hf, map_sub, map_pow, e, e, sub_eq_zero]
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, ih, ← IsNilpotent.exp_add_of_commute (.all _ _) ⟨k, z _⟩ ⟨k, z _⟩]; simp [add_mul]

theorem pow_sub_pow (a : thD p x = 1) (b : thD p y = 1) (N : ℕ) : ∃ v, thD p v = N ∧ v * (x - y) = x ^ N - y ^ N :=
  ⟨_, by simp [a, b], geom_sum₂_mul x y N⟩

theorem th_ex (h : thD p t = 0) (a) : thD p (ex (fD p) t (k + 1) a) = 1 := by simp [ex, Finset.sum_range_succ', h]

open scoped Rec.ReciprocityPeriods in
theorem eq_ex (h : xiBdRPlus p ∣ t) (hx : thD p x = 1) {y : ℕ → BdRPlus p} (hy : Tendsto y atTop (𝓝 0))
    (e : ∀ n, x ^ p ^ (n + 2) = 1 + (p ^ (n + 2) : ℕ) * (t + y n)) : ∀ i ≤ k + 2, xiBdRPlus p ^ i ∣ x - ex (fD p) t (k + 2) 1
  | 0, _ => by simp
  | i + 1, l => by
    obtain ⟨G, cG, hG⟩ : ∃ G : BdRPlus p → BdRPlus p, Continuous G ∧ ∀ N : ℕ, ex (fD p) t (k + 2) (N * 1) = N * (N * G N) + N * t + 1 :=
      ⟨fun N => ∑ i ∈ .range k, N ^ i * (fD p ((i + 2)! : Qp p)⁻¹ * t ^ (i + 2)), by fun_prop, fun N => by
        simp [ex, Finset.sum_range_succ', div_eq_mul_inv, Finset.mul_sum, pow_succ', mul_assoc]⟩
    have N0 : Tendsto (fun n => ((p ^ (n + 2) : ℕ) : BdRPlus p)) atTop (𝓝 0) := by
      push_cast; exact Rec.ReciprocityPeriods.tendsto_p.comp (tendsto_add_atTop_nat 2)
    have lim := ((N0.mul ((cG.tendsto 0).comp N0)).sub hy).const_add (x - ex (fD p) t (k + 2) 1)
    rw [zero_mul, sub_zero, add_zero] at lim
    refine (Rec.ReciprocityPeriods.isClosed_dvd _).mem_of_tendsto lim (.of_forall fun n => ?_)
    have ih := eq_ex h hx hy e i (by omega)
    have e := e n
    have ne := NeZero.ne (p ^ (n + 2))
    dsimp only [Function.comp]
    generalize p ^ (n + 2) = N at e ne
    obtain ⟨v, hv, eq⟩ := pow_sub_pow hx (th_ex (k := k + 1) ((thetaBdR_eq_zero_iff_xi_dvd _).2 h) 1) N
    obtain ⟨a, ha⟩ := mul_dvd_mul ih ((thetaBdR_eq_zero_iff_xi_dvd ((N : BdRPlus p) - v)).1 (by simp [hv]))
    obtain ⟨b, hb⟩ := (pow_dvd_pow_of_dvd_of_le h l).trans (ex_pow (fD p) t _ N 1)
    exact ((D_unit (N : BdRPlus p)).2 (by simpa)).dvd_mul_left.1 ⟨a - b, by linear_combination ha - hb + eq + e - hG N⟩

structure IsFontaineElement (t : BdRPlus p) : Prop where
  assoc : Associated (xiBdRPlus p) t
  σ : ∀ g, σDp g t = fD p (epsL g) * t
  root : ∀ {ζ l}, ζ ^ p ^ l = 1 → ∃ a : ℚ, IsRoot ζ a ∧ ∀ k, fD p ζ * ex (fD p) t (k + 1) a ∈ Bd (k + 1) 0

theorem IsFontaineElement.th (T : IsFontaineElement t) : thD p t = 0 := (thetaBdR_eq_zero_iff_xi_dvd _).2 T.assoc.dvd

theorem IsFontaineElement.ne (T : IsFontaineElement t) : t ≠ 0 := T.assoc.ne_zero_iff.1 xB_ne_zero

theorem IsFontaineElement.bd (T : IsFontaineElement t) (k : ℕ) : ∃ d, ∀ {c x}, (x ∈ Bd k c → t * x ∈ Bd (k + 1) (d + c)) ∧ (t * x ∈ Bd (k + 1) c → x ∈ Bd k (d + c)) := by
  obtain ⟨u, rfl⟩ := T.assoc
  refine ((bd_ev k u.1).and (bd_ev k u⁻¹.1)).exists.imp fun d h c x => ?_
  simp only [mul_assoc, bd_xi]
  exact ⟨bd_mul h.1, fun a => by simpa using bd_mul h.2 a⟩

open Rec.Kummer in open scoped Rec.ReciprocityPeriods in
theorem exists_t (z : P.Roots p) : ∃ t w, IsFontaineElement t ∧ ‖thD p w‖ = 1 ∧ aD p (tm (ExponentialPeriods.zeta z) - 1) = w * t := by
  obtain ⟨w, w1, hw⟩ := exists_ratio z
  obtain ⟨t, ht⟩ : ∃ t, PeriodModulesAndTowers.PeriodRingRegularity.lam p (P.LogCris.lam (ExponentialPeriods.zeta z)) = t := ⟨_, rfl⟩
  rw [ht] at hw
  have as : Associated (xiBdRPlus p) t := (mu_associated z).symm.trans (hw ▸ associated_unit_mul_left _ _ ((D_unit w).2 (norm_ne_zero_iff.1 (by simp [w1]))))
  refine ⟨t, w, ⟨as, fun g => PadicHodge.W.dD_injective ?_, fun {ζ l} hl => ?_⟩, w1, hw⟩
  · have : PadicHodge.W.dD p t = P.Cris.incl p (PadicHodge.W.cB (P.LogCris.lam (ExponentialPeriods.zeta z))) := by rw [P.Cris.incl_acris_image_eq, ht]
    rw [← PadicHodge.W.sD_d, map_mul, this, ← P.Cris.incl_σ, (isKummerCocycle_rootOfUnity (H := ⊤) z).lam_σ (zeta_spec z) trivial, map_sub, map_one, sub_one_mul, add_sub_cancel,
      map_mul, AlgHom.commutes, ← P.DeRhamPeriods₂.al_algebraMap_padicInt]; rfl
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hl)
  have hζ : ζ ^ p ^ n = 1 := hn ▸ pow_orderOf_eq_one ζ
  obtain ⟨i, -, hi⟩ := (Rec.Kummer.prim z n).eq_pow_of_pow_eq_one hζ
  refine ⟨i / p ^ n, ⟨⟨l, hl⟩, fun l hl => ?_⟩, fun k => ?_⟩
  · push_cast
    rw [norm_div, norm_pow, PhiModuleTheory.T.AverageBounds.norm_natCast_p_algClosure, inv_pow, div_inv_eq_mul]
    exact (mul_le_of_le_one_left (p_pos n).le (norm_natCast_le_one _ i)).trans (mod_cast hn.ge.trans (orderOf_le_of_pow_eq_one (NeZero.pos _) hl))
  choose c e using (P.LogCris.small_of_untilt_eq_one (zeta_one z)).ex
  have E := eq_ex (k := k) (x := aD p (tm (ExponentialPeriods.zeta z))) as.dvd (by rw [thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, zeta_one]; rfl) (y := fun n => p ^ (n + 1) * PeriodModulesAndTowers.PeriodRingRegularity.lam p (c n))
    (Rec.ReciprocityPeriods.tendsto_zero.2 fun k m => (eventually_ge_atTop (k + m)).mono fun n h => by
      obtain ⟨r, d, b⟩ := PeriodModulesAndTowers.PeriodRingRegularity.lam_bdd k (c n)
      obtain ⟨j, rfl⟩ := le_iff_exists_add.1 h
      exact U_mono (m' := m + j + 1) le_rfl (by omega) ⟨r, p ^ (m + j + 1) * d, by linear_combination (p : BdRPlus p) ^ (m + j + 1) * b⟩)
    (fun n => by
      have e := congrArg (PeriodModulesAndTowers.PeriodRingRegularity.lam p) (e n)
      simp only [RingHom.map_sub, RingHom.map_pow, RingHom.map_mul, map_natCast, RingHom.map_one, lam_iC_eq_aD, ht] at e
      push_cast; linear_combination e) _ le_rfl
  obtain ⟨A, th, pw⟩ : ∃ A, thD p (aD p A) = P.toPadicComplex₂ ζ ∧ aD p A ^ p ^ n = aD p (tm (ExponentialPeriods.zeta z)) ^ i :=
    ⟨tm (rt n (ExponentialPeriods.zeta z)) ^ i, by rw [map_pow, map_pow, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, zeta_spec, ← hi, map_pow]; rfl,
      by rw [map_pow, pow_right_comm, ← map_pow, ← show ∀ (x : Fl p) (k : ℕ), tm (x ^ k) = tm x ^ k from fun _ _ => map_pow .., tiltRoot_pow₂]⟩
  have N : ((p ^ n : ℕ) : Qp p) * (i / p ^ n : ℚ) = i * 1 := by have := NeZero.ne (p : Qp p); push_cast; field_simp
  generalize ((i / p ^ n : ℚ) : Qp p) = a at N
  obtain ⟨v, hv, eq⟩ := pow_sub_pow (x := fD p ζ⁻¹ * aD p A) (by rw [map_mul, th, theta_fD_eq_toCp, ← map_mul, inv_mul_cancel₀ (root_ne hl), map_one])
    (th_ex (k := k + 1) ((thetaBdR_eq_zero_iff_xi_dvd _).2 as.dvd) a) (p ^ n)
  rw [mul_pow, pw, ← map_pow, inv_pow, hζ, inv_one, map_one, one_mul] at eq
  have ep (N a) := (pow_dvd_pow_of_dvd as.dvd _).trans (ex_pow (fD p) t (k + 2) N a)
  have d := ((E.trans (sub_dvd_pow_sub_pow _ _ i)).add (ep i 1)).sub (ep (p ^ n) a)
  rw [N, sub_add_sub_cancel, sub_sub_sub_cancel_right, ← eq, ((D_unit v).2 (hv.trans_ne (NeZero.ne _))).dvd_mul_left, ex, Finset.sum_range_succ, ← ex] at d
  obtain ⟨d, hd⟩ := d
  obtain ⟨u, rfl⟩ := as.dvd
  exact mem_Bd.2 ⟨A, -fD p ζ * (xiBdRPlus p * d + fD p (a ^ (k + 1) / (k + 1)!) * u ^ (k + 1)), by
    linear_combination aD p A * map_mul_eq_one (fD p) (mul_inv_cancel₀ (root_ne hl)) - fD p ζ * hd⟩

end ArtinSoluble.C.Deep
