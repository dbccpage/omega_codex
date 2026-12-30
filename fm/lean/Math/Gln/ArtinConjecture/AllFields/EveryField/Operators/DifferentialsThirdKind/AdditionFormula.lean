import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.MontgomeryCoordinate
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.DifferentialsThirdKind
open PowerSeries Filter Topology PeriodPair ArtinSoluble.L.Op ArtinSoluble.L.Op.WeierstrassTaylor ArtinSoluble.L.Op.EllipticFunctions ArtinSoluble.L.Op.EllipticFunctions.Ser
variable {K : Type} [Field K] {a c : K} {S r : K⟦X⟧}

def num {R : Type} [CommRing R] (a x y ξ η : R) : R := (x + ξ) * (1 + ξ * x) + 2 * (a * ξ * x + η * y)

theorem d_nat (n : ℕ) [n.AtLeastTwo] : d⁄dX (ofNat(n) : K⟦X⟧) = 0 := Derivation.map_natCast _ n

theorem smooth (p : ℕ) (p0 : (p + 1 : K) = 0) (two : (2 : K) ≠ 0) (c0 : c ≠ 0) (S0 : constantCoeff S = 0) (dS : d⁄dX S = r * C c)
    (sq : r ^ 2 = 1 + C a * S ^ 2 + S ^ 4) : a ^ 2 ≠ 4 := fun e => by
  obtain ⟨ε, rfl⟩ := two.isUnit.dvd (a := a)
  have e : ε ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 two) (by linear_combination e)
  have ε0 : ε ≠ 0 := by rintro rfl; simp at e
  have e : C ε ^ 2 = 1 := by rw [← map_pow, e, map_one]
  obtain ⟨c, c0, dS⟩ : ∃ c ≠ 0, d⁄dX S = (1 + C ε * S ^ 2) * C c :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [sq, map_mul, map_ofNat]; linear_combination -S ^ 4 * e : r ^ 2 = (1 + C ε * S ^ 2) ^ 2)).elim
      (fun h => ⟨c, c0, h ▸ dS⟩) fun h => ⟨-c, by simpa, by rw [dS, h, map_neg]; ring⟩
  obtain ⟨q, hq⟩ : ∃ q, (1 + C ε * S ^ 2) * q = 1 := ⟨_, PowerSeries.mul_inv_cancel _ (by simp [S0])⟩
  have dq : d⁄dX q = -2 * C ε * C c * S * q := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hq) (by
    have := congr(d⁄dX $hq); simp [dS] at this; linear_combination this)
  obtain ⟨u, v, u0, du, dv⟩ : ∃ u v : K⟦X⟧, coeff 0 u = 1 ∧ d⁄dX u = C (-2 * 2 * ε * c) * v ∧ d⁄dX v = C c * u :=
    ⟨(1 - C ε * S ^ 2) * q, S * q, by simpa [S0] using congr(constantCoeff $hq), by simp [dS, dq, map_ofNat]; ring, by simp [dS, dq]; ring⟩
  simp only [PowerSeries.ext_iff, coeff_derivative, coeff_C_mul] at du dv
  have key (n) : coeff n u = 0 → coeff n v ≠ 0 := by
    induction n with
    | zero => rw [u0]; simp
    | succ n ih => exact fun a b => ih (by simpa [b, c0] using dv n) (by simpa [a, c0, ε0, two] using du n)
  exact key p (by simpa [p0, c0] using dv p) (by simpa [p0, c0, ε0, two] using du p)

theorem jets (S0 : constantCoeff S = 0) (S1 : coeff 1 S ≠ 0) (r0 : constantCoeff r ≠ 0) {ξ η : ℕ → K} (inj : Function.Injective ξ)
    (cv : ∀ m, η m ^ 2 = ξ m * (1 + a * ξ m + ξ m ^ 2)) {G : ℕ → K⟦X⟧} (hG : ∀ m, C (ξ m) * (S * r) + C (η m) * S ^ 2 = (1 - C (ξ m) * S ^ 2) * G m)
    {t : K⟦X⟧ →ₗ[K] K} {N : ℕ} (far : ∀ g, X ^ N ∣ g → t g = 0) (t1 : t 1 = 0) (tG : ∀ m, t (G m) = c) (g) : t g = 0 := by
  let P (g : K⟦X⟧) : Polynomial K := ∑ n ∈ .range N, .monomial n (t (g * (S ^ 2) ^ n))
  have ev (g z) : (P g).eval z = t (g * ∑ n ∈ .range N, (C z * S ^ 2) ^ n) := by
    simp [P, Polynomial.eval_finset_sum, Finset.mul_sum, ← smul_eq_C_mul, smul_pow, mul_comm (z ^ _)]
  have co {g} (h : P g = 0) {n} (l : n < N) : t (g * (S ^ 2) ^ n) = 0 := by simpa [P, Polynomial.coeff_monomial, l] using congr($(h).coeff n)
  clear_value P
  have key (m) : ξ m * (P (S * r)).eval (ξ m) + η m * (P (S ^ 2)).eval (ξ m) = c := by
    have sm (z g) : z * t g = t (C z * g) := by simp [← smul_eq_C_mul]
    rw [ev, ev, sm, sm, ← map_add, ← mul_assoc (C _), ← mul_assoc (C (η m)), ← add_mul, hG, mul_right_comm, mul_neg_geom_sum, one_sub_mul, map_sub, tG, sub_eq_self]
    exact far _ ((pow_dvd_pow_of_dvd (((X_dvd_iff.2 S0).pow two_ne_zero).mul_left _) _).mul_right _)
  have e : (.C c - .X * P (S * r)) ^ 2 = (.X + .C a * .X ^ 2 + .X ^ 3) * P (S ^ 2) ^ 2 := Polynomial.eq_of_infinite_eval_eq _ _ <|
    Set.infinite_of_injective_forall_mem inj fun m => by
      simp only [Set.mem_setOf_eq, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ← key m]
      linear_combination (P (S ^ 2)).eval (ξ m) ^ 2 * cv m
  have B0 : P (S ^ 2) = 0 := by_contra fun ne => by
    have d : (.X + .C a * .X ^ 2 + .X ^ 3 : Polynomial K).natDegree = 3 := by compute_degree!
    have := congr($(e).natDegree)
    rw [Polynomial.natDegree_mul (fun z => by simp [z] at d) (pow_ne_zero _ ne), d, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at this; omega
  rw [B0, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff] at e
  have A0 : P (S * r) = 0 := Polynomial.ext fun n => by simpa using congr($(e).coeff (n + 1))
  obtain ⟨w, rfl⟩ := X_dvd_iff.2 S0
  have w0 : constantCoeff w ≠ 0 := by simpa using S1
  refine Nat.decreasingInduction (motive := fun n _ => ∀ g, X ^ n ∣ g → t g = 0) ?_ far N.zero_le g (by simp)
  rintro n l ih _ ⟨g, rfl⟩
  obtain ⟨u, u0, z⟩ : ∃ u, constantCoeff u ≠ 0 ∧ t (X ^ n * u) = 0 := by
    obtain _ | n := n
    · exact ⟨1, by simpa⟩
    obtain ⟨i, rfl | rfl⟩ := n.even_or_odd'
    · exact ⟨w ^ (2 * i + 1) * r, by simp [w0, r0], .trans (congrArg t (by ring)) (co A0 (n := i) (by omega))⟩
    · exact ⟨w ^ (2 * i + 2), by simp [w0], .trans (congrArg t (by ring)) (co B0 (n := i) (by omega))⟩
  have := ih (X ^ n * (g - (constantCoeff g / constantCoeff u) • u)) (by rw [pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simp [u0])))
  rwa [mul_sub, map_sub, mul_smul_comm, map_smul, z, smul_zero, sub_zero] at this

structure Flow (a : K) (x y : K⟦X⟧) : Prop where
  sq : y ^ 2 = x * (1 + C a * x + x ^ 2)
  dx : d⁄dX x = 2 * y
  dy : d⁄dX y = 1 + 2 * C a * x + 3 * x ^ 2

variable [CharZero K]

theorem Flow.add {x y W V ξ η} (h : Flow a x y) (k : Flow a W V) (x0 : constantCoeff x = 0) (W0 : constantCoeff W = ξ) (V0 : constantCoeff V = η) :
    num (C a) x y (C ξ) (C η) = (1 - C ξ * x) ^ 2 * W ∧ ∃ G, C ξ * y + C η * x = (1 - C ξ * x) * G ∧ d⁄dX G = W - x := by
  have y0 : constantCoeff y = 0 := by simpa [x0] using congr(constantCoeff $h.sq)
  have cv := congr(C (constantCoeff $k.sq))
  simp only [map_pow, map_mul, map_add, map_one, constantCoeff_C, W0, V0] at cv
  have un : IsUnit (1 - C ξ * x) := isUnit_iff_constantCoeff.2 (by simp [x0])
  obtain ⟨Z, e⟩ := (un.pow 2).dvd (a := num (C a) x y (C ξ) (C η))
  have gen {N m : K⟦X⟧} (e : N = m ^ 2 * Z) : m ^ 4 * (d⁄dX (d⁄dX Z) - 2 * (1 + 2 * C a * Z + 3 * Z ^ 2)) = d⁄dX (d⁄dX N) * m ^ 2 - 4 * d⁄dX N * d⁄dX m * m -
      2 * N * d⁄dX (d⁄dX m) * m + 6 * N * d⁄dX m ^ 2 - 2 * (m ^ 4 + 2 * C a * N * m ^ 2 + 3 * N ^ 2) := by subst e; simp [d_nat]; ring
  have sq := h.sq
  have ode := (un.pow 4).mul_right_eq_zero.1 ((gen e).trans (by simp [num, d_nat, h.dx, h.dy]; clear * - sq cv; grind))
  have uniq {Δ F : K⟦X⟧} (h : d⁄dX (d⁄dX Δ) = F * Δ) (a : constantCoeff Δ = 0) (b : constantCoeff (d⁄dX Δ) = 0) : Δ = 0 := PowerSeries.ext fun n => by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    obtain _ | _ | n := n
    · simpa
    · exact (const_deriv Δ).symm.trans b
    have := X_pow_dvd_iff.1 ((X_pow_dvd_iff.2 ih).mul_left F) n (by omega)
    simpa only [← h, coeff_derivative, mul_eq_zero, Nat.cast_add_one_ne_zero, or_false, map_zero] using this
  obtain rfl : Z = W := sub_eq_zero.1 <| uniq (F := 4 * C a + 6 * (Z + W)) (by simp [k.dx, k.dy, d_nat]; linear_combination ode)
    (by simpa [num, x0, y0, W0, sub_eq_zero] using congr(constantCoeff $e).symm)
    (by simpa [num, x0, y0, V0, d_nat, h.dx, h.dy, k.dx, sub_eq_zero] using congr(constantCoeff (d⁄dX $e)).symm)
  obtain ⟨G, g⟩ := un.dvd (a := C ξ * y + C η * x)
  refine ⟨e, G, g, (un.pow 2).mul_left_cancel ?_⟩
  have := congr(d⁄dX $g)
  simp [h.dx, h.dy] at this
  rw [num] at e
  linear_combination e - (1 - C ξ * x) * this - 2 * C ξ * y * g + 2 * C ξ ^ 2 * sq

variable {Λ : PeriodPair} {x : ℂ → ℂ} {κ a u z : ℂ} (ι : ℂ →+* K)

def yy (x : ℂ → ℂ) (κ z : ℂ) : ℂ := κ / 2 * deriv x z
variable (κ u) in
def germ (f : ℂ → ℂ) : K⟦X⟧ := rescale (ι κ) (tay ι fun w => f (w + u))

theorem coeff_germ (f n) : coeff n (germ κ u ι f) = ι κ ^ n * (ι (iteratedDeriv n f u) / n.factorial) := by simp [germ, tay, iteratedDeriv_comp_add_const]
theorem const_germ (f) : constantCoeff (germ κ u ι f) = ι (f u) := by simpa using coeff_germ (κ := κ) (u := u) ι f 0
theorem tay_germ {f} (h : AnalyticAt ℂ f u) : Tay ι (fun w => f (κ * w + u)) (germ κ u ι f) :=
  Tay.scale (f := fun w => f (w + u)) ⟨h.fun_comp_of_eq (by fun_prop) (zero_add u), rfl⟩ κ

variable (h : IsMontgomeryCoord Λ x κ a)
include h

theorem analyticAt_yCoord (r : Reg x u) : AnalyticAt ℂ (yy x κ) u := analyticAt_const.mul (h.an u r).deriv
theorem yCoord_sq (r : Reg x u) : yy x κ u ^ 2 = x u * (1 + a * x u + x u ^ 2) := by rw [yy]; linear_combination h.ode u r / 4
theorem yy_neg_eq_neg : yy x κ (-u) = -yy x κ u := by
  have := deriv_comp_neg x u
  rw [funext h.even] at this
  simp [yy, this]

theorem germ_iff {f g : ℂ → ℂ} {F G} (hf : Tay ι (fun w => f (κ * w + u)) F) (hg : Tay ι (fun w => g (κ * w + u)) G) : F = G ↔ f =ᶠ[𝓝[≠] u] g := by
  have := ((Homeomorph.mulLeft₀ κ h.ne).trans (.addRight u)).map_punctured_nhds_eq 0
  rw [show ((Homeomorph.mulLeft₀ κ h.ne).trans (.addRight u)) 0 = u by simp] at this
  rw [hf.iff hg, ← this]; rfl

theorem flow (r : Reg x u) : Flow (ι a) (germ κ u ι x) (germ κ u ι (yy x κ)) := by
  have tx := tay_germ (κ := κ) ι (h.an u r)
  have ty := tay_germ (κ := κ) ι (analyticAt_yCoord h r)
  have sq := (germ_iff ι h (f := fun z => yy x κ z * yy x κ z) (g := fun z => x z * (1 + (a + x z) * x z)) (ty.mul ty)
    (tx.mul (.add (.const 1) (.mul (.add (.const a) tx) tx)))).2
    (eventually_nhdsWithin_of_eventually_nhds ((h.an u r).eventually_analyticAt.mono fun z an => by linear_combination yCoord_sq h (reg an)))
  have dx : d⁄dX (germ κ u ι x) = 2 * germ κ u ι (yy x κ) := PowerSeries.ext fun n => by
    unfold yy
    have : (n : K) + 1 ≠ 0 := n.cast_add_one_ne_zero
    simp [two_mul, coeff_derivative, coeff_germ, iteratedDeriv_succ', Nat.factorial_succ, map_ofNat]; field_simp; ring
  have ne : d⁄dX (germ κ u ι x) ≠ 0 := fun z => by
    obtain ⟨ω, -, po⟩ := h.pole
    have := gen_eq h.ell.mero (.const _) ((germ_iff ι h (g := fun _ => x u) tx (.const _)).1 (derivative.ext (by simpa) (by simp [const_germ]))) (-ω)
    exact (po _).1 ⟨_, tendsto_nhds_of_eventually_eq this⟩ (by simp)
  simp only [map_one] at sq
  refine ⟨by linear_combination sq, dx, mul_left_cancel₀ (dx ▸ ne) ?_⟩
  have := congr(d⁄dX $sq)
  simp [dx] at this; linear_combination this

theorem x_zero : x 0 = 0 := (h.zero 0 (h.reg_mem (zero_mem _))).2 (zero_mem _)

theorem addition (rz : Reg x z) (ru : Reg x u) (r : Reg x (z + u)) : num a (x z) (yy x κ z) (x u) (yy x κ u) = (1 - x u * x z) ^ 2 * x (z + u) := by
  have r0 := h.reg_mem (zero_mem _)
  have tx := tay_germ (κ := κ) (.id ℂ) (h.an _ r0)
  have ty := tay_germ (κ := κ) (.id ℂ) (analyticAt_yCoord h r0)
  have tu : Tay (.id ℂ) (fun w => x (κ * w + 0 + u)) (germ κ u (.id ℂ) x) := by simpa using tay_germ (κ := κ) (.id ℂ) (h.an _ ru)
  have tm (c) := Tay.add (.const 1) (.mul (.const c) tx)
  have e := ((flow (.id ℂ) h r0).add (flow _ h ru) ((const_germ ..).trans (x_zero h)) (const_germ ..) (const_germ ..)).1
  have e := (germ_iff (.id ℂ) h (f := fun z => (x z + x u) * (1 + x u * x z) + 2 * (a * x u * x z + yy x κ u * yy x κ z))
    (g := fun z => (1 + -x u * x z) * (1 + -x u * x z) * x (z + u))
    (((tx.add (.const _)).mul (tm _)).add (.mul (.const _) (.add (.mul (.const _) tx) (.mul (.const _) ty)))) (((tm _).mul (tm _)).mul tu)).1
    (by simp only [num, map_mul, map_neg, map_one, map_ofNat] at e ⊢; linear_combination e)
  have mx := h.ell.mero
  have my : Meromorphic (yy x κ) := ((ell_const _).mul h.ell.deriv).mero
  have cx := (h.an _ rz).continuousAt
  have cy := (analyticAt_yCoord h rz).continuousAt
  have cu := (h.an _ r).continuousAt
  have e := gen_eq (by fun_prop) (Meromorphic.fun_mul (by fun_prop) (h.ell.shift u).mero) e z
  have := tendsto_nhds_unique_of_eventuallyEq (WeierstrassTaylor.lim (by fun_prop)) (WeierstrassTaylor.lim (.mul (by fun_prop) (cu.comp (f := (· + u)) (by fun_prop)))) e
  simp only [Pi.mul_apply, Function.comp_apply] at this
  rw [num]; linear_combination this

end ArtinAllFields.EF.Op.DifferentialsThirdKind
