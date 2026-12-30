import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Gauss
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.TameTrace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
open Filter Spectral
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω]

namespace Spectral
variable {x : Fin d → W}

theorem algebraMap_mem_degreeLE {j : ℕ} {b : W} (hb : b ∈ degreeLE x j) :
    algebraMap W Ω b ∈ degreeLE (algebraMap W Ω ∘ x) j := by
  refine (mem_sections (Set.insert_nonempty _ _).pow).2 ⟨trivial, fun z => ?_⟩
  obtain ⟨s, hs, h, hh, rfl⟩ := ((mem_sections (Set.insert_nonempty _ _).pow).1 hb).2
    (z.comap (IsScalarTower.toAlgHom Qbar W Ω))
  refine ⟨algebraMap W Ω s, ?_, _, hh, map_mul ..⟩
  have := Set.mem_image_of_mem (algebraMap W Ω) hs
  rwa [Set.image_pow, Set.image_insert_eq, map_one, ← Set.range_comp] at this

theorem algebraMap_mem_integers (hv : IsAbove v ℓ) {b : W} (hb : b ∈ integers v x) :
    algebraMap W Ω b ∈ integers v (algebraMap W Ω ∘ x) := by
  obtain ⟨f, hf, h⟩ := hb
  refine isIntegralElem_of_coeff (φ := (algebraMap W Ω).comp (algebraMap (polynomials v x) W)) _ hf
    (by rw [← Polynomial.hom_eval₂, h, map_zero]) fun i => ⟨⟨_, ?_⟩, rfl⟩
  obtain ⟨Q, hQ, he⟩ := (mem_polynomials_iff hv).1 (f.coeff i).2
  exact (mem_polynomials_iff hv).2 ⟨Q, hQ, by rw [MvPolynomial.aeval_algebraMap_apply, he]; rfl⟩

omit [Algebra Qbar Ω] [IsScalarTower Qbar W Ω] in
theorem toBase_eq_of_trace {ρ : Ω →ₗ[W] W} {P Q : MvPolynomial (Fin d) Qbar} {s : W}
    (h : MvPolynomial.aeval x P = trace x (ρ (algebraMap W Ω (MvPolynomial.aeval x Q * s)))) :
    toBase x P = toBase x Q * Algebra.trace (base x) W (s * ρ 1) := by
  rw [← smul_eq_mul, ← map_smul, Subtype.ext_iff, coe_toBase, h, Algebra.algebraMap_eq_smul_one, map_smul,
    smul_eq_mul, mul_assoc, ← coe_toBase]
  rfl

theorem apply_natCast (hv : IsAbove v ℓ) {n : ℕ} (h : ¬ ℓ ∣ n) : v n = 1 := by
  have hn := hv.isNonarchimedean
  refine le_antisymm (natCast_mem (unitBall hn) n) (not_lt.1 fun hlt => ?_)
  have hℓ : v ℓ < 1 := hv.apply_eq ▸ inv_lt_one_of_one_lt₀ (mod_cast hv.prime.one_lt)
  obtain ⟨a, b, he⟩ := (hv.prime.coprime_iff_not_dvd.2 h).cast (R := unitBall hn)
  have : 1 ∈ openBall hn := he ▸ add_mem (Ideal.mul_mem_left _ a hℓ) (Ideal.mul_mem_left _ b hlt)
  exact this.out.ne v.map_one

theorem traceBound_of_hasTestSet (C : Coordinates W d) (hv : IsAbove v ℓ) {R : ℝ} {N : ℕ} (hR : 1 < R * v N)
    (h : ∀ k : AbsoluteValue (base C.x) ℝ, IsNonarchimedean k → k.IsNontrivial → (∀ n : ℕ, k n = v n) →
      ∀ ε, 0 < ε → ε < v N → HasTestSet W k ε) : TraceBound v C.x Ω R := by
  intro j
  have hn := hv.isNonarchimedean
  have hR0 : 0 < R := pos_of_mul_pos_left (one_pos.trans hR) (v.nonneg _)
  obtain ⟨a, ha, ha'⟩ := hv.exists_btwn (inv_pos.2 hR0).le ((inv_lt_iff_one_lt_mul₀' hR0).2 hR)
  obtain ⟨k, hk, he⟩ := exists_base C (isNonarchimedean_gaussAbs hn)
  simp only [← isGauss_iff] at he
  have hC (c) : k (toBase C.x (.C c)) = v c := (hk.2 _).trans (gaussNorm_C c)
  obtain ⟨c, hc, hc'⟩ := isNontrivial hv
  obtain ⟨S, hS, H⟩ := h k hk.1 ⟨toBase C.x (.C c), k.pos_iff.1 (hC c ▸ v.pos hc), by rwa [hC]⟩
    (fun n => by simpa using hC n) _ ((inv_pos.2 hR0).trans ha) ha'
  have key (s) (hs : s ∈ S) : ∀ᶠ ρ in bounded v C.x Ω, k (Algebra.trace (base C.x) W (s * ρ 1)) ≤ 1 := by
    obtain ⟨Q, hQ, hr⟩ : ∃ Q, gaussAbs hn Q = 1 ∧ MvPolynomial.aeval C.x Q * s ∈ regular C.x := by
      obtain ⟨Q, hQ, hr⟩ := exists_mul_mem_regular C s
      obtain ⟨α, hα⟩ := exists_eq_gaussNorm v Q
      refine ⟨.C (Q.coeff α)⁻¹ * Q, ?_, by rw [map_mul, mul_assoc]; exact mul_mem (aeval_mem_regular _) hr⟩
      rw [map_mul]
      simpa [hα] using inv_mul_cancel₀ ((gaussNorm_eq_zero (v := v)).not.2 hQ)
    have hi := algebraMap_mem_integers (Ω := Ω) hv ((mem_integers_iff C hv).2 ⟨hr, fun w hw => by
      rw [map_mul, ((isGauss_iff hn).1 hw).2, hQ, one_mul]; exact hS s hs w ((he w).1 hw)⟩)
    refine mem_iInf_of_mem _ (mem_iInf_of_mem hi (mem_principal.2 fun ρ hρ => ?_))
    obtain ⟨P, hP, h⟩ := (mem_polynomials_iff hv).1 hρ
    have := congrArg k (toBase_eq_of_trace h)
    rw [map_mul, hk.2, hk.2, hQ, one_mul] at this
    exact this.ge.trans (gaussNorm_le_iff.2 hP)
  refine (((eventually_all_finset S).2 key).filter_mono inf_le_left).mono fun ρ hρ w hw => ?_
  have := H (toBase C.x (.C a) • ρ 1) (fun s hs => by
    rw [mul_smul_comm, map_smul, smul_eq_mul, map_mul, hC]
    exact mul_le_of_le_one_right (v.nonneg _) (hρ s hs)) w ((he w).1 hw)
  rw [Algebra.smul_def, map_mul, ((he w).1 hw).2, hC] at this
  exact (inv_mul_le_one₀ hR0).1 ((mul_le_mul_of_nonneg_right ha.le (w.nonneg _)).trans this)

end Spectral

theorem eventually_poleLE [Algebra.EssFiniteType Qbar W] (C : Coordinates W d) (j : ℕ) :
    ∀ᶠ ρ in ofDegree C.x Ω j, PoleLE C.x (j + 1) (ρ 1) := by
  obtain hd | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin d)
  · refine .of_forall fun ρ m b _ h => ?_
    simpa [degreeLE, Set.range_eq_empty] using (mem_regular_iff C).1 h
  have := finiteDimensional C
  have : CharZero W := charZero_of_injective_algebraMap (algebraMap Qbar W).injective
  obtain ⟨k, hk, he⟩ := exists_base C isNonarchimedean_degreeAbs
  obtain ⟨a, ha⟩ : ∃ a, k a = 2 :=
    ⟨toBase C.x (.X i), by rw [hk.2, degreeAbs_of_ne_zero (MvPolynomial.X_ne_zero i)]; simp⟩
  have hN (n : ℕ) (hn : n ≠ 0) : k n = 1 := by
    have := hk.2 (.C n)
    rw [degreeAbs_of_ne_zero (by simpa), MvPolynomial.totalDegree_C] at this
    simpa using this
  obtain ⟨S, hS, H⟩ := hasTestSet (⊥ : Subgroup (W ≃ₐ[base C.x] W)) (n := Module.finrank (base C.x) W) hk.1
    ⟨a, k.pos_iff.1 (ha ▸ two_pos), by simp [ha]⟩ (by simp) one_half_pos
    (by rw [hN _ (by simp [Nat.factorial_ne_zero])]; norm_num)
  have key (s) (hs : s ∈ S) : ∀ᶠ ρ in ofDegree C.x Ω j, k (Algebra.trace (base C.x) W (s * ρ 1)) ≤ 2 ^ j := by
    obtain ⟨Q, hQ, hr⟩ := exists_mul_mem_regular C s
    have hi := algebraMap_mem_degreeLE (Ω := Ω) (j := Q.totalDegree) ((mem_degreeLE_iff C).2 ⟨hr, fun w hw => by
      rw [map_mul, hw.2, degreeAbs_of_ne_zero hQ]
      exact mul_le_of_le_one_right (by positivity) (hS s hs w ((he w).1 hw))⟩)
    rw [← pow_one (algebraMap W Ω _)] at hi
    refine mem_iInf_of_mem _ (mem_iInf_of_mem 1 (mem_iInf_of_mem _ (mem_iInf_of_mem one_pos
      (mem_iInf_of_mem hi (mem_principal.2 ?_)))))
    rintro ρ ⟨P, hP, h⟩
    rw [← degreeAbs_le_iff, ← hk.2, toBase_eq_of_trace h, map_mul, hk.2, degreeAbs_of_ne_zero hQ, Nat.div_one,
      pow_add] at hP
    exact le_of_mul_le_mul_left hP (by positivity)
  filter_upwards [(eventually_all_finset S).2 key] with ρ hρ m b hb hr
  refine (mem_degreeLE_iff C).2 ⟨hr, fun w hw => ?_⟩
  have := H ((a ^ (j + 1))⁻¹ • ρ 1) (fun s hs => by
    rw [mul_smul_comm, map_smul, smul_eq_mul, map_mul, map_inv₀, map_pow, ha, inv_mul_le_iff₀ (by positivity)]
    exact (hρ s hs).trans_eq (by ring)) w ((he w).1 hw)
  rw [Algebra.smul_def, map_mul, ((he w).1 hw).2, map_inv₀, map_pow, ha, inv_mul_le_one₀ (by positivity)] at this
  rw [map_mul, pow_add]
  exact mul_le_mul (le_of_mem_degreeLE hb hw) this (w.nonneg _) (by positivity)

theorem traceBound_of_tower {F : Type} [Field F] [Algebra Qbar F] (X Z : IntermediateField Qbar F)
    [IsGalois X F] [Algebra.EssFiniteType Qbar Z] (C : Coordinates Z d) (hv : IsAbove v ℓ) (hXZ : X ≤ Z)
    (hx : ∀ i, (C.x i : F) ∈ X) (hX : ∀ f : F, ¬ ℓ ∣ (minpoly X f).natDegree) {R : ℝ}
    (hR : 1 < R * v ((IntermediateField.adjoin Qbar (Set.range fun i => (C.x i : F))).relfinrank X).factorial) :
    TraceBound v C.x (AlgebraicClosure Z) R := by
  have hle : base (fun i => (C.x i : F)) ≤ X := IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hx)
  have hmap : (base C.x).map Z.val = base fun i => (C.x i : F) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  let e := ((base C.x).equivMap Z.val).trans (IntermediateField.equivOfEq hmap)
  have := finiteDimensional C
  have : CharZero (base C.x) := charZero_of_injective_algebraMap (algebraMap Qbar _).injective
  refine traceBound_of_hasTestSet C hv hR fun k hk hk' hN ε hε hε' => ?_
  let _ : Algebra (base C.x) X := ((IntermediateField.inclusion hle).comp e.toAlgHom).toRingHom.toAlgebra
  let _ : Module (base C.x) X := Algebra.toModule
  have : IsScalarTower (base C.x) X F := .of_algebraMap_eq fun _ => rfl
  let j : X →ₐ[base C.x] Z := { (IntermediateField.inclusion hXZ).toRingHom with commutes' _ := rfl }
  have : FiniteDimensional (base C.x) X := .of_injective j.toLinearMap j.injective
  have hr : Module.finrank (base C.x) X = (base fun i => (C.x i : F)).relfinrank X := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hle]
    let e' : X ≃+* IntermediateField.extendScalars hle := .refl X
    exact Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv e' rfl
  exact hasTestSet_of_isGalois X (IsScalarTower.toAlgHom (base C.x) Z F) hk hk'
    (fun f => (hN _).trans (apply_natCast hv (hX f))) hε (by rwa [hN, hr])

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch
