import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.JacobiMontgomeryLadder
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Cartier
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open PowerSeries IsLocalRing
open Cartier (typ pTypical_one pTypical_pow typ_eq_zero_of_not_pow one_lt_q)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
  {a α : K} {s f : K⟦X⟧}

theorem map_aeval {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (Q : Polynomial R) (f : R⟦X⟧) :
    map i (Q.aeval f) = (Q.map i).aeval (map i f) := by
  induction Q using Polynomial.induction_on' <;> simp [*]

theorem height_aux {k : Type} [Field k] {P Q : Polynomial k} {q : ℕ} {g w : k⟦X⟧} (h : Head q P 1) (g0 : constantCoeff g = 1)
    (e : P.aeval ((X * g) ^ 2) = (X ^ q * w) ^ 2 * Q.aeval ((X * g) ^ 2)) : P = .X ^ q ∧ constantCoeff w ≠ 0 := by
  obtain ⟨R, hR, R0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h.monic.ne_zero 0
  rw [Polynomial.dvd_iff_isRoot] at R0
  generalize P.rootMultiplicity 0 = n at hR
  rw [map_zero, sub_zero] at hR
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ q by
    simpa using (Polynomial.natDegree_le_of_dvd ⟨_, hR⟩ h.monic.ne_zero).trans h.1)
  have : (g ^ 2) ^ n * R.aeval ((X * g) ^ 2) = (X ^ m * w) ^ 2 * Q.aeval ((X * g) ^ 2) :=
    mul_left_cancel₀ (pow_ne_zero (2 * n) X_ne_zero) (by
      rw [hR, map_mul, map_pow, Polynomial.aeval_X] at e; linear_combination e)
  have : R.eval 0 = (0 ^ m * constantCoeff w) ^ 2 * Q.eval 0 := by simpa [const_aeval, g0] using congrArg constantCoeff this
  obtain ⟨⟨rfl, w0⟩, -⟩ : (m = 0 ∧ constantCoeff w ≠ 0) ∧ Q.eval 0 ≠ 0 := by simpa [this] using R0
  exact ⟨Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_X_pow _) h.monic ⟨_, hR⟩ (by simpa using h.1), w0⟩

theorem typ_eq_zero_of_lt_sq (β : ℕ → K) {n : ℕ} (h : n < p ^ 2) (h1 : n ≠ 1) : typ p β n = 0 := typ_eq_zero_of_not_pow _ <| by
  rintro ⟨_ | k, rfl⟩
  exacts [h1 rfl, h.not_ge (Nat.le_self_pow (by simp) _)]

theorem typ_apply_zero (β : ℕ → K) : typ p β 0 = 0 := typ_eq_zero_of_lt_sq β (one_pos.trans one_lt_q) zero_ne_one

namespace Jac
variable (J : Jac a s) (h2 : ‖(2 : K)‖ = 1)
include J h2

theorem smul_mem {P Q : Polynomial K} (hα : ‖α‖ = 1) (h0 : P.eval 0 = 0 → Q.eval 0 ≠ 0)
    (h : ∀ x ≠ 0, ‖x‖ < 1 → P.eval x ≠ 0 ∧ Q.eval x ≠ 0) (e : P.aeval (s ^ 2) = rescale α s ^ 2 * Q.aeval (s ^ 2))
    (hf : sb f s ∈ IntegralSeries₂ K) : sb (C α * f) s ∈ IntegralSeries₂ K := by
  have P0 : P.eval 0 = 0 := by simpa [const_aeval, J.zero, rescale_eq_sb] using congrArg constantCoeff e
  have Q0 := h0 P0
  have a0 : α ≠ 0 := by rintro rfl; simp at hα
  obtain ⟨P, rfl⟩ := Polynomial.X_dvd_iff.2 (P.coeff_zero_eq_eval_zero.trans P0)
  obtain ⟨u, u0, hu⟩ : ∃ u, constantCoeff u = α ∧ rescale α s = s * u := by
    obtain ⟨g, rfl⟩ := X_dvd_iff.2 J.zero
    have g0 : constantCoeff g = 1 := by simpa using J.one
    refine ⟨C α * rescale α g * g⁻¹, by simp [rescale_eq_sb, g0], ?_⟩
    rw [map_mul, rescale_X]
    linear_combination -(C α * X * rescale α g) * PowerSeries.mul_inv_cancel g (by simp [g0])
  have e : P.aeval (s ^ 2) = u ^ 2 * Q.aeval (s ^ 2) :=
    mul_left_cancel₀ (a := s ^ 2) (pow_ne_zero 2 fun e => by simpa [e] using J.one) (by
      rw [map_mul, Polynomial.aeval_X, hu] at e; linear_combination e)
  have P1 : P.eval 0 = α ^ 2 * Q.eval 0 := by simpa [const_aeval, J.zero, u0] using congrArg constantCoeff e
  have mP := noRoot (Q := P) (fun x hx => by
    obtain rfl | x0 := eq_or_ne x 0
    exacts [by simp [P1, a0, Q0], by simpa [x0] using (h x x0 hx).1]) (pow_mem hf 2)
  have mQ := noRoot (Q := Q) (fun x hx => by
    obtain rfl | x0 := eq_or_ne x 0
    exacts [Q0, (h x x0 hx).2]) (pow_mem hf 2)
  rw [show sb (C α * f) s = sb f (rescale α s) by rw [rescale_eq_sb, substitution_substitution]; exact sb_congr_of_derivative_eq _ (by simp [substitution_X]), hu, map_mul]
  refine mul_mem hf (of_sq h2 (of_mul ?_ mQ (by simp [const_aeval, J.zero, Q0])) (by simpa [u0]))
  have e := congrArg (sb f) e
  simp only [map_mul, map_pow, ← Polynomial.aeval_algHom_apply] at e
  have := mul_mem (C_mem (a := α ^ 2) (by simp [hα])) mP
  rwa [e, P1, ← mul_assoc, ← map_mul, mul_inv, mul_inv_cancel_left₀ (by simpa), mul_left_comm] at this

variable (ha : ‖a‖ ≤ 1)
include ha

theorem deriv_mem (hf : sb f s ∈ IntegralSeries₂ K) : sb f (d⁄dX s) ∈ IntegralSeries₂ K :=
  of_sq h2 (J.sb_derivative_sq f ▸ add_mem (add_mem (one_mem _) (mul_mem (C_mem ha) (pow_mem hf 2))) (pow_mem hf 4)) (by simp [J.const])

def logs : AddSubgroup K⟦X⟧ where
  carrier := {f | sb f s ∈ IntegralSeries₂ K}
  zero_mem' n := by simp [coeff_substitution, Finset.sum_range_succ', J.zero]
  neg_mem' {f} h := show sb _ _ ∈ IntegralSeries₂ K from (J.neg f).1 ▸ (IntegralSeries₂ K).neg_mem h
  add_mem' {f g} (hf : sb f s ∈ IntegralSeries₂ K) (hg : sb g s ∈ IntegralSeries₂ K) :=
    of_mul (g := sb (f + g) s) (J.add f g ▸ add_mem (mul_mem hf (J.deriv_mem h2 ha hg)) (mul_mem hg (J.deriv_mem h2 ha hf)))
      (sub_mem (one_mem _) (mul_mem (pow_mem hf 2) (pow_mem hg 2))) (by simp [J.zero])

variable (m : P.Honda.Mixed p 2 K)
include m

theorem height {β : ℕ → K} (h : sb (.mk (typ p β)) s ∈ IntegralSeries₂ K) (h1 : β 0 = 1) {P Q : Polynomial (O K)} (hP : Head (p ^ 2) P 1)
    (e : (P.map (O K).subtype).aeval (s ^ 2) = rescale (p : K) s ^ 2 * (Q.map (O K).subtype).aeval (s ^ 2)) :
    P.map (residue _) = .X ^ p ^ 2 ∧ 1 ≤ ‖β 1‖ := by
  set l := PowerSeries.mk (typ p β)
  have l0 : constantCoeff l = 0 := by simp [l, typ_apply_zero]
  obtain ⟨γ, hγ⟩ := mem_iff.1 h
  obtain ⟨π, hπ⟩ := mem_iff.1 ((J.logs h2 ha).nsmul_mem (x := l) h p)
  have e : P.aeval (γ ^ 2) = π ^ 2 * Q.aeval (γ ^ 2) := map_injective (O K).subtype Subtype.val_injective <| by
    have e := congrArg (sb l) e
    simp only [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, rescale_eq_sb, substitution_substitution] at e
    simp only [map_mul, map_pow, map_aeval, hγ, hπ, e]
    simp [substitution_X, l0]
  have low (n) (hn : n < p ^ 2) : coeff n (p • l - rescale (p : K) l) = 0 := by
    rw [map_sub, map_nsmul, coeff_rescale]
    obtain rfl | n1 := eq_or_ne n 1
    exacts [by simp, by simp [l, typ_eq_zero_of_lt_sq β hn n1]]
  have lin := X_pow_dvd_iff.1 (X_pow_succ_dvd_sb_sub_linear s (by simp [l0]) (by simp [rescale_eq_sb, l0]) (X_pow_dvd_iff.2 low))
  have red (n) (hn : n ≤ p ^ 2) (k : ‖coeff n (p • l - rescale (p : K) l)‖ < 1) : coeff n (map (residue _) π) = 0 := by
    have := lin n (by omega)
    rw [J.one, map_one, one_mul, sub_sub, map_sub, sub_eq_zero, ← hπ, map_add,
      show sb (rescale (p : K) l) s = rescale (p : K) (sb l s) by simp only [rescale_eq_sb, substitution_substitution], coeff_rescale] at this
    refine (residue_O _).2 ((congrArg norm this).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ k)))
    obtain rfl | n0 := eq_or_ne n 0
    · simp [J.zero]
    · exact (norm_mul_le_of_le le_rfl (h n)).trans_lt (by simpa using pow_lt_one₀ (norm_nonneg _) m.lt n0)
  obtain ⟨w, hw⟩ := X_pow_dvd_iff.2 fun n (hn : n < p ^ 2) => red n hn.le (by rw [low n hn]; simp)
  obtain ⟨g, rfl⟩ : X ∣ γ := X_dvd_iff.2 (Subtype.ext ((congrArg constantCoeff hγ).trans (by simp [J.zero])))
  have g0 : constantCoeff g = 1 := by simpa [J.one, l, pTypical_one, h1] using congrArg (coeff 1) hγ
  have e := congrArg (map (residue (O K))) e
  simp only [map_mul, map_pow, map_aeval, hw, map_X] at e
  obtain ⟨r, w0⟩ := height_aux ⟨Polynomial.natDegree_map_le.trans hP.1, by simp [hP.2]⟩
    (show constantCoeff (map (residue _) g) = 1 from (congrArg (residue _) g0).trans (map_one _)) e
  refine ⟨r, not_lt.1 fun b => w0 ?_⟩
  have := red _ le_rfl <| by
    rw [map_sub, map_nsmul, coeff_rescale, nsmul_eq_mul, ← sub_mul,
      show coeff (p ^ 2) l = β 1 / p by simpa [l] using pTypical_pow (p := p) β 1]
    refine (norm_mul_le_of_le (sub_le le_rfl ?_) le_rfl).trans_lt (by rwa [← norm_mul, mul_div_cancel₀ _ m.ne])
    rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) m.lt.le (one_pos.trans one_lt_q).ne'
  simpa [hw, coeff_X_pow_mul'] using this

theorem euler_formalGroup_honda (odd : p ≠ 2) {D : ℤ} (hα : α ^ 2 = D) (hD : ¬ IsSquare (D : ZMod p))
    (cm : ∀ f, sb f s ∈ IntegralSeries₂ K → sb (C α * f) s ∈ IntegralSeries₂ K) {P Q : Polynomial (O K)} (L : IsMontgomeryLadderShape p P Q)
    (e : ((.X * P : Polynomial (O K)).map (O K).subtype).aeval (s ^ 2) = rescale (p : K) s ^ 2 * (Q.map (O K).subtype).aeval (s ^ 2)) :
    (∃ c : K, ‖c‖ = 1 ∧ sb (.mk (typ p fun _ => c)) s ∈ IntegralSeries₂ K) ∧ (.X * P : Polynomial (O K)).map (residue _) = .X ^ p ^ 2 ∧
      ∀ x y : K, x * P.aeval x = y * Q.aeval x → ‖y‖ < 1 → ‖x‖ < 1 := by
  let M : AddSubgroup (ℕ → K) := (J.logs h2 ha).comap (.mk' PowerSeries.mk fun _ _ => rfl)
  have mem (f) : f ∈ M ↔ sb (.mk f) s ∈ IntegralSeries₂ K := .rfl
  have q0 : p ^ 2 ≠ 0 := (one_pos.trans one_lt_q).ne'
  have H : Cartier.Logs p M := by
    refine ⟨m, odd, ?_, fun hx f hf => ?_, fun f => ?_, fun f hf => by simpa [J.one] using (mem f).1 hf 1, α, D, hα, hD, fun f hf => ?_⟩
    · show IsClosed {f | ∀ n, _}
      rw [Set.setOf_forall]
      exact isClosed_iInter fun n => isClosed_le (continuous_coeff_sb s n).norm continuous_const
    · rw [mem, ← rescale_mk, rescale_eq_sb, ← substitution_substitution]
      exact sb_mem hf (mul_mem (C_mem hx) X_mem)
    · rw [mem, show PowerSeries.mk _ = expand _ q0 (.mk f) by ext; simp [coeff_expand], expand_eq_sb, ← substitution_substitution, mem]
      refine ⟨fun h n => ?_, fun h => sb_mem h (pow_mem X_mem _)⟩
      have := h (p ^ 2 * n)
      rwa [← expand_eq_sb _ q0, coeff_expand_mul] at this
    · rw [mem, show PowerSeries.mk _ = C α * .mk f by ext; simp]
      exact cm _ hf
  obtain ⟨β, hβ, h1⟩ : ∃ β, typ p β ∈ M ∧ β 0 = 1 := by
    obtain ⟨l, hl⟩ := exists_inv s J.zero (by simp [J.one])
    refine ⟨_, H.cartierProjection_mem (f := (coeff · l)) ?_, by simpa [J.one] using congrArg (coeff 1) hl⟩
    rw [mem, show PowerSeries.mk _ = l by ext; simp, hl]; exact X_mem
  obtain ⟨-, -, hP, hQ⟩ := L
  rw [if_neg (mt hp.out.even_iff.1 odd)] at hP hQ
  obtain ⟨r, b⟩ := J.height h2 ha m hβ h1 hP e
  have G := H.ghost hβ h1
  refine ⟨G.exists_const ((G.le_one G.mem 1).antisymm b), r, fun x y e hy => ?_⟩
  lift y to O K using hy.le
  have e : (.X * P - .C y * Q : Polynomial (O K)).aeval x = 0 := by simp [e]
  obtain ⟨x, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O K)).1
    ⟨_, ((hP.sub (hQ.smul y)).cast (b := 1) (by simp) rfl rfl).monic, e⟩
  rw [Polynomial.aeval_algebraMap_eq_zero_iff_of_injective Subtype.val_injective, Polynomial.coe_aeval_eq_eval] at e
  have e := congrArg (residue (O K)) e
  rw [← Polynomial.eval_map_apply, Polynomial.map_sub, r] at e
  exact (residue_O x).1 (by simpa [(residue_O y).2 hy, hp.out.ne_zero] using e)

end Jac
end ArtinSoluble.L.Op.EllipticFunctions.Ser
