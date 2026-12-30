import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.Assembly.GlobalComparison.ParameterTwists
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.EpsilonStability
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
section
open NumberField Filter Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.gb
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc WeilDeligneTheory.F
variable {x : Pt} {n m : ℕ}

lemma parC_add {θ θ' : G → ℂ} (h : IC x n θ) (h' : IC x m θ') : parameterOfCharacter x (θ + θ') = parameterOfCharacter x θ + parameterOfCharacter x θ' :=
  Z_inj weil x (funext fun t => funext fun g => by
    rw [map_add, Pi.add_apply, Pi.add_apply, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 h), invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 h'),
      invariant_parameterOfCharacter weil x ((isWeilCharacter_iff.1 h).add (isWeilCharacter_iff.1 h'))]; rfl)
lemma parC_zero : parameterOfCharacter x 0 = 0 :=
  Z_inj weil x (funext fun t => funext fun g => by
    rw [map_zero, invariant_parameterOfCharacter weil x (IsSmoothCharacterBounded.zero (b := False))]; rfl)
lemma parC_mul_nrm {θ : G → ℂ} (h : IC x n θ) (z : ℂ) : parameterOfCharacter x (θ * nrm x.k x.P z) = AutomorphicRepresentationsGL.Gl.twP z (parameterOfCharacter x θ) :=
  Z_inj weil x (funext fun t => funext fun g => by
    rw [invariant_parameterOfCharacter weil x ((isWeilCharacter_iff.1 h).tw weil False.elim), AutomorphicRepresentationsGL.Gl.Z_tw, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 h)]; rfl)
lemma m1_eq (θ : G → ℂ) : m1 x θ = (parameterOfCharacter x θ).count ((trivialIrreducibleWeilCharacter x.k x.P, 0), 0) := by
  refine (Multiset.count_map_eq_count' (fun c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => (((c.1, 0), c.2) : IrrF x × ℝ)) _
    (fun a b e => ?_) (trivialIrreducibleWeilCharacter x.k x.P, 0)).symm
  simp only [Prod.mk.injEq, and_true] at e
  exact Prod.ext e.1 e.2
lemma mul_chQ_nu_eq_mul_nrm {θ : G → ℂ} (h : IC x n θ) (z : ℂ) : θ * chQ x (nu x z) = θ * nrm x.k x.P z := by
  have e := E.character_mul_normQuasicharacter (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) (1 : x.Kˣ →* ℂˣ) z
  rw [show (1 : x.Kˣ →* ℂˣ) * E.om x z = nu x z from MonoidHom.ext fun a => one_mul _] at e
  rw [e, ← mul_assoc]
  congr 1
  funext g
  by_cases hg : g ∈ x.W
  · simp [chQ, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [(isWeilCharacter_iff.1 h).not_mem hg]
lemma nu_inv (z : ℂ) : (nu x z)⁻¹ = nu x (-z) := by
  ext a
  simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, E.coe_normQuasicharacter]
  rw [← Complex.cpow_neg]; congr 1; ring
lemma key (a : IrrF x × ℝ) (h0 : a.1.2 = 0) (s : ℂ) :
    (((AutomorphicRepresentationsGL.Gl.twI s.im a.1.1, a.1.2), a.2 + s.re) : IrrF x × ℝ) = ((trivialIrreducibleWeilCharacter x.k x.P, 0), 0) ↔
      AutomorphicRepresentationsGL.Gl.cf a * (x.q : ℂ) ^ (-s) = 1 := by
  obtain ⟨⟨b, j⟩, r⟩ := a
  obtain rfl : j = 0 := h0
  have hq := q_ne weil x
  have hs : (s.re : ℂ) + s.im * Complex.I = s := Complex.re_add_im s
  constructor
  · intro e
    have e1 : AutomorphicRepresentationsGL.Gl.twI s.im b = trivialIrreducibleWeilCharacter x.k x.P := congrArg (·.1.1) e
    have e2 : r + s.re = 0 := congrArg (·.2) e
    have e2' : (r : ℂ) + s.re = 0 := by exact_mod_cast e2
    have u : IsUnramifiedIrreducible b := AutomorphicRepresentationsGL.Gl.unramified_twist_iff.1 (e1 ▸ fun g hg => trivialIrreducibleWeilCharacter_apply ((weil.le x).1 hg))
    have e3 := congrFun (congrArg Subtype.val e1) (Phi x.k x.P)
    simp only [AutomorphicRepresentationsGL.Gl.twI, Pi.mul_apply, P.nrm_Phi, trivialIrreducibleWeilCharacter_apply (weil.phi x).1] at e3
    simp only [AutomorphicRepresentationsGL.Gl.cf, if_pos u]
    rw [mul_assoc, ← Complex.cpow_add _ _ hq, ← e3]
    congr 2
    simp only [Nat.cast_zero, zero_div, add_zero]
    linear_combination -e2' + hs
  · intro e
    have u : IsUnramifiedIrreducible b := by
      by_contra u
      simp [AutomorphicRepresentationsGL.Gl.cf, u] at e
    simp only [AutomorphicRepresentationsGL.Gl.cf, if_pos u, Nat.cast_zero, zero_div, add_zero] at e
    have q1 := AutomorphicRepresentationsGL.Gl.one_lt_q x
    have q0 : (0 : ℝ) < x.q := by linarith
    have e2 : r + s.re = 0 := by
      have : ‖(b.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(r : ℂ)) * (x.q : ℂ) ^ (-s) : ℂ)‖ = ‖(1 : ℂ)‖ := by rw [e]
      rw [norm_mul, norm_mul, u.norm weil x, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast q0),
        Complex.norm_natCast_cpow_of_pos (by exact_mod_cast q0), one_mul, norm_one,
        ← Real.rpow_add q0, ← Real.rpow_zero (x.q : ℝ)] at this
      have := (Real.rpow_right_inj q0 q1.ne').1 this
      simp at this
      linarith
    have e2' : (r : ℂ) + s.re = 0 := by exact_mod_cast e2
    have v : (AutomorphicRepresentationsGL.Gl.twI s.im b).1 (Phi x.k x.P) = 1 := by
      simp only [AutomorphicRepresentationsGL.Gl.twI, Pi.mul_apply, P.nrm_Phi]
      rw [← e, mul_assoc, ← Complex.cpow_add _ _ hq]
      congr 2
      linear_combination e2' - hs
    have u' : IsUnramifiedIrreducible (AutomorphicRepresentationsGL.Gl.twI s.im b) := AutomorphicRepresentationsGL.Gl.unramified_twist_iff.2 u
    have e1 : AutomorphicRepresentationsGL.Gl.twI s.im b = trivialIrreducibleWeilCharacter x.k x.P := Subtype.ext (funext fun g => by
      by_cases hg : g ∈ x.W
      · rw [u'.val weil x hg, v, one_zpow, trivialIrreducibleWeilCharacter_apply hg]
      · rw [BoundedIrreducibleWeilCharacter.not_mem _ hg, BoundedIrreducibleWeilCharacter.not_mem _ hg])
    exact Prod.ext (Prod.ext e1 rfl) e2
lemma root_one (c y : ℂ) :
    (1 - C c * X : ℂ[X]).rootMultiplicity y = if c * y = 1 then 1 else 0 := by
  split_ifs with h
  · have c0 : c ≠ 0 := left_ne_zero_of_mul_eq_one h
    have e : (1 - C c * X : ℂ[X]) = C (-c) * (X - C y) := by
      rw [mul_sub, ← C_mul, neg_mul, h]; simp; ring
    rw [e, rootMultiplicity_mul (mul_ne_zero (by simpa using c0) (X_sub_C_ne_zero y)),
      rootMultiplicity_C, rootMultiplicity_X_sub_C_self, zero_add]
  · refine rootMultiplicity_eq_zero ?_
    simp only [IsRoot.def, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact fun e => h (sub_eq_zero.1 e).symm
lemma pol_zero (φ : Par x) : (AutomorphicRepresentationsGL.Gl.inverseLPolynomial φ).eval 0 = 1 := by
  rw [AutomorphicRepresentationsGL.Gl.pol_ev]; simp
lemma pol_ne (φ : Par x) : AutomorphicRepresentationsGL.Gl.inverseLPolynomial φ ≠ 0 := fun e => by
  have := pol_zero φ
  rw [e] at this; simp at this
lemma root_pol (φ : Par x) (h : ∀ a ∈ φ, a.1.2 = 0) (s : ℂ) :
    (AutomorphicRepresentationsGL.Gl.inverseLPolynomial φ).rootMultiplicity ((x.q : ℂ) ^ (-s)) =
      (AutomorphicRepresentationsGL.Gl.twP s φ).count ((trivialIrreducibleWeilCharacter x.k x.P, 0), 0) := by
  induction φ using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.Gl.inverseLPolynomial, AutomorphicRepresentationsGL.Gl.twP]
  | cons a φ ih =>
    have e : AutomorphicRepresentationsGL.Gl.inverseLPolynomial (a ::ₘ φ) = (1 - C (AutomorphicRepresentationsGL.Gl.cf a) * X) * AutomorphicRepresentationsGL.Gl.inverseLPolynomial φ := by simp [AutomorphicRepresentationsGL.Gl.inverseLPolynomial]
    have ne := pol_ne (a ::ₘ φ)
    rw [e] at ne
    have t : AutomorphicRepresentationsGL.Gl.twP s (a ::ₘ φ) = ((AutomorphicRepresentationsGL.Gl.twI s.im a.1.1, a.1.2), a.2 + s.re) ::ₘ AutomorphicRepresentationsGL.Gl.twP s φ :=
      Multiset.map_cons _ _ _
    rw [e, rootMultiplicity_mul ne, root_one, ih fun b hb => h b (Multiset.mem_cons_of_mem hb), t,
      Multiset.count_cons, add_comm (Multiset.count _ _)]
    congr 1
    exact if_congr ((key a (h a (Multiset.mem_cons_self _ _)) s).symm.trans eq_comm) rfl rfl
lemma snd_eq_zero_of_mem_parC (θ : G → ℂ) : ∀ a ∈ parameterOfCharacter x θ, a.1.2 = 0 := fun a ha => by
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  rfl
lemma m1_tw {θ : G → ℂ} (h : IC x n θ) (s : ℂ) :
    m1 x (θ * chQ x (nu x s)) = (AutomorphicRepresentationsGL.Gl.twP s (parameterOfCharacter x θ)).count ((trivialIrreducibleWeilCharacter x.k x.P, 0), 0) := by
  rw [m1_eq, mul_chQ_nu_eq_mul_nrm h, parC_mul_nrm h]
lemma root_m1 {θ : G → ℂ} (h : IC x n θ) (s : ℂ) :
    (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x θ)).rootMultiplicity ((x.q : ℂ) ^ (-s)) = m1 x (θ * chQ x (nu x s)) := by
  rw [root_pol _ (snd_eq_zero_of_mem_parC θ), m1_tw h]
end LocalLanglandsCorrespondence.gb
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.gb
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc WeilDeligneTheory.F
variable {x : Pt} {n m : ℕ}

lemma analyticAt_eval_comp₂ (Q : ℂ[X]) {h : ℂ → ℂ} {s : ℂ} (ha : AnalyticAt ℂ h s) : AnalyticAt ℂ (fun z => Q.eval (h z)) s :=
  (Q.differentiable.analyticAt (h s)).comp ha
lemma ord_eval (Q : ℂ[X]) (hQ : Q ≠ 0) {h : ℂ → ℂ} {s : ℂ} (ha : AnalyticAt ℂ h s) (hd : deriv h s ≠ 0) :
    meromorphicOrderAt (fun z => Q.eval (h z)) s = ((Q.rootMultiplicity (h s) : ℤ) : WithTop ℤ) := by
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ (h s)
  have hv : R.eval (h s) ≠ 0 := fun e0 => hR (dvd_iff_isRoot.2 e0)
  have a1 : AnalyticAt ℂ (fun z => h z - h s) s := ha.sub analyticAt_const
  have a2 := analyticAt_eval_comp₂ R ha
  have o1 : meromorphicOrderAt (fun z => h z - h s) s = 1 := by
    have := ha.analyticOrderAt_deriv_add_one
    have d0 : analyticOrderAt (deriv h) s = 0 := ha.deriv.analyticOrderAt_eq_zero.2 hd
    rw [d0, zero_add] at this
    rw [a1.meromorphicOrderAt_eq, ← this]; rfl
  have o2 : meromorphicOrderAt (fun z => R.eval (h z)) s = 0 := by
    rw [a2.meromorphicOrderAt_eq, a2.analyticOrderAt_eq_zero.2 hv]; rfl
  have f : (fun z => Q.eval (h z)) = (fun z => h z - h s) ^ Q.rootMultiplicity (h s) * fun z => R.eval (h z) := by
    funext z
    conv_lhs => rw [e]
    simp
  rw [f, meromorphicOrderAt_mul (a1.meromorphicAt.pow _) a2.meromorphicAt, o2, add_zero]
  have := meromorphicOrderAt_pow (n := Q.rootMultiplicity (h s)) a1.meromorphicAt
  rw [o1] at this
  refine Eq.trans this ?_
  simp
lemma eps_form {ψ : AddChar x.K Circle} {θ : G → ℂ} (g : GoodPsi x ψ) (h : IC x n θ) :
    ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, epsPsi x ψ (parameterOfCharacter x θ) s = c * (A : ℂ) ^ s := by
  have d := (psi'.sd x ψ g).1
  obtain ⟨-, A, a1, a2⟩ := E.sh_all ClassFieldsTheory.deligne41 (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) psi' trGood g d (θ := θ) ⟨n, h⟩
  exact ⟨_, A, E.e_ne ClassFieldsTheory.deligne41 g d ⟨n, h⟩, a1, fun s => by rw [LocalCoefficients.Stab.epsilon_parameter_eq_epsilon_mul_norm g h, a2]⟩
lemma differentiable_const_mul_cpow {A : ℝ} (h : 0 < A) (c : ℂ) : Differentiable ℂ fun s : ℂ => c * (A : ℂ) ^ s :=
  (differentiable_const _).mul (differentiable_id.const_cpow (Or.inl (by exact_mod_cast h.ne')))
lemma q_der (s : ℂ) (b : ℂ) (c : ℂ) : HasDerivAt (fun z : ℂ => (x.q : ℂ) ^ (b * z + c))
    ((x.q : ℂ) ^ (b * s + c) * Complex.log x.q * b) s := by
  have : HasDerivAt (fun z : ℂ => b * z + c) b s := by simpa using ((hasDerivAt_id s).const_mul b).add_const c
  exact this.const_cpow (Or.inl (q_ne weil x))
lemma q_ne' (b : ℂ) (hb : b ≠ 0) (c s : ℂ) : deriv (fun z : ℂ => (x.q : ℂ) ^ (b * z + c)) s ≠ 0 := by
  rw [(q_der s b c).deriv]
  have l : (Real.log x.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (AutomorphicRepresentationsGL.Gl.one_lt_q x)).ne'
  rw [Complex.natCast_log] at l
  exact mul_ne_zero (mul_ne_zero (fun e => q_ne weil x ((Complex.cpow_eq_zero_iff _ _).1 e).1) l) hb
lemma analyticAt_q_cpow_affine (b c s : ℂ) : AnalyticAt ℂ (fun z : ℂ => (x.q : ℂ) ^ (b * z + c)) s :=
  Differentiable.analyticAt (((differentiable_const b).mul differentiable_id).add_const c |>.const_cpow
    (Or.inl (q_ne weil x))) s
end LocalLanglandsCorrespondence.gb
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc WeilDeligneTheory.F LocalLanglandsCorrespondence.gb
theorem galB (A : GaloisWeilCharacterProperties) : GaloisDeligneFactorProperties := by
  intro x ψ n θ g h
  have qv : (SymplecticTransfer.qv x.v : ℂ) = x.q := by
    have : SymplecticTransfer.qv x.v = x.q := congrArg Nat.cast (weil.phi x).2.2.2.symm
    rw [this]; simp
  have Ah := (A x n n θ θ).1 h
  have hd : IC x n (dv θ) := Ah.2.2.1
  have dvt : ∀ z, dv (θ * chQ x (nu x z)) = dv θ * nrm x.k x.P (-z) := fun z => by
    have := ((A x n n θ θ).2.2.2.2.1 (nu x z) 1 (E.continuous_normQuasicharacter z)).2.2
    rw [← mul_chQ_nu_eq_mul_nrm hd, ← nu_inv, ← this]; rfl
  have dm : ∀ z, m1 x (dv θ * chQ x (nu x (-z))) = m1 x (θ * chQ x (nu x z)) := fun z => by
    have hz : IC x n (θ * chQ x (nu x z)) := by
      rw [mul_chQ_nu_eq_mul_nrm h]; exact ((isWeilCharacter_iff.1 h).tw weil False.elim).isWeilCharacter₂
    rw [mul_chQ_nu_eq_mul_nrm hd, ← dvt]
    exact ((A x n n _ 0).1 hz).2.2.2.2.2.2.1
  obtain ⟨c, B, c0, B0, ee⟩ := eps_form g h
  have gform : ∀ s, gD x ψ θ s = c * (B : ℂ) ^ s * (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x θ)).eval ((x.q : ℂ) ^ (-1 * s + 0)) /
      (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x (dv θ))).eval ((x.q : ℂ) ^ (1 * s + -1)) := fun s => by
    rw [gD, ee, ← AutomorphicRepresentationsGL.Gl.pol_L, ← AutomorphicRepresentationsGL.Gl.pol_L]
    congr 4 <;> ring
  have an0 : ∀ s, AnalyticAt ℂ (fun s : ℂ => c * (B : ℂ) ^ s) s := fun s => (differentiable_const_mul_cpow B0 c).analyticAt s
  have an1 := fun s => analyticAt_eval_comp₂ (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x θ)) (analyticAt_q_cpow_affine (x := x) (-1) 0 s)
  have an2 := fun s => analyticAt_eval_comp₂ (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x (dv θ))) (analyticAt_q_cpow_affine (x := x) 1 (-1) s)
  have gf : gD x ψ θ = ((fun s : ℂ => c * (B : ℂ) ^ s) * fun s : ℂ => (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x θ)).eval ((x.q : ℂ) ^ (-1 * s + 0))) /
      fun s : ℂ => (AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x (dv θ))).eval ((x.q : ℂ) ^ (1 * s + -1)) := funext gform
  refine ⟨fun n' θ' h' => funext fun s => ?_, funext fun s => ?_, fun z s => ?_, fun s _ => ?_, fun s => ?_, ?_, ?_, ?_⟩
  · have hd' : IC x n' (dv θ') := ((A x n' n' θ' θ').1 h').2.2.1
    have e1 : parameterOfCharacter x (dv (θ + θ')) = parameterOfCharacter x (dv θ) + parameterOfCharacter x (dv θ') := parC_add hd hd'
    simp only [gD, Pi.mul_apply, parC_add h h', e1, epsPsi, ParameterLFactorInv, Multiset.map_add, Multiset.prod_add]
    rw [mul_mul_mul_comm, mul_div_mul_comm]
  · have e0 : dv (0 : G → ℂ) = 0 := rfl
    simp [gD, e0, parC_zero, epsPsi, ParameterLFactorInv]
  · have ht : IC x n (θ * nrm x.k x.P z) := ((isWeilCharacter_iff.1 h).tw weil False.elim).isWeilCharacter₂
    rw [gD, dvt, mul_chQ_nu_eq_mul_nrm h, parC_mul_nrm h, parC_mul_nrm hd, AutomorphicRepresentationsGL.Gl.L_tw, AutomorphicRepresentationsGL.Gl.L_tw, ← parC_mul_nrm h,
      LocalCoefficients.Stab.epsilon_parameter_eq_epsilon_mul_norm g ht, gD, LocalCoefficients.Stab.epsilon_parameter_eq_epsilon_mul_norm g h, mul_assoc, ← nrm_add weil, add_comm z s]
    congr 3; ring
  · rw [gf]
    exact ((an0 s).meromorphicAt.mul (an1 s).meromorphicAt).div (an2 s).meromorphicAt
  · have o0 : meromorphicOrderAt (fun s : ℂ => c * (B : ℂ) ^ s) s = 0 := by
      rw [(an0 s).meromorphicOrderAt_eq, (an0 s).analyticOrderAt_eq_zero.2 (mul_ne_zero c0 ?_)]; rfl
      exact fun e => B0.ne' (by exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 e).1)
    rw [gf, meromorphicOrderAt_div ((an0 s).meromorphicAt.mul (an1 s).meromorphicAt) (an2 s).meromorphicAt,
      meromorphicOrderAt_mul (an0 s).meromorphicAt (an1 s).meromorphicAt, o0, zero_add,
      ord_eval _ (pol_ne _) (analyticAt_q_cpow_affine _ _ _) (q_ne' _ (by norm_num) _ _),
      ord_eval _ (pol_ne _) (analyticAt_q_cpow_affine _ _ _) (q_ne' _ (by norm_num) _ _)]
    have r1 := root_m1 h s
    have r2 := root_m1 hd (1 - s)
    rw [show (1 : ℂ) - s = -(s - 1) by ring, dm] at r2
    rw [show (-1 : ℂ) * s + 0 = -s by ring, r1, show (1 : ℂ) * s + -1 = -(-(s - 1)) by ring, r2]
    norm_cast
  · refine ⟨((parameterOfCharacter x θ).map fun a => |a.2|).sum, fun s hs => ?_⟩
    rw [m1_tw h] at hs
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 (Multiset.count_ne_zero.1 hs)
    have e2 : a.2 + s.re = 0 := congrArg (·.2) e
    have : s.re = -a.2 := by linarith
    rw [this, abs_neg]
    exact Multiset.single_le_sum (by
      intro b hb
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
      exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ ha)
  · refine ⟨AutomorphicRepresentationsGL.Gl.inverseLPolynomial (parameterOfCharacter x θ), pol_zero _, fun s => ?_⟩
    rw [evq, qv]
    exact ⟨AutomorphicRepresentationsGL.Gl.pol_L _ _, root_m1 h s⟩
  · have : epsPsi x ψ (parameterOfCharacter x θ) = fun s => c * (B : ℂ) ^ s := funext ee
    rw [this]; exact differentiable_const_mul_cpow B0 c
end LocalLanglandsCorrespondence
end
end
