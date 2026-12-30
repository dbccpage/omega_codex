import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.DualMultiplicities
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e22
variable {x : LF} {n : ℕ}

theorem q_pow (x : LF) (z : ℂ) : (x.q : ℂ) ^ z ≠ 0 := by simp [LocalFieldBasicFacts.q_ne x]

theorem inv_st (V : WD x n) (Φ : x.W) : ∀ v ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin v ∈ V.inertiaInvariantsKerMonodromy := by
  rintro v ⟨hv, hN⟩
  refine ⟨?_, ?_⟩
  · simp only [LocalCorrespondence.WD.inv, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv ⊢
    intro w hw
    have h0 : deg (Φ⁻¹ * w * Φ) = 0 := by
      simp [deg] at hw ⊢
      exact hw
    rw [Matrix.mulVec_mulVec, ← map_mul, show w * Φ = Φ * (Φ⁻¹ * w * Φ) by group, map_mul,
      ← Matrix.mulVec_mulVec, hv _ h0]
  · show V.N *ᵥ (V.ρ Φ *ᵥ v) = 0
    have e := rel_v V Φ v
    rw [show V.N *ᵥ v = 0 from hN, Matrix.mulVec_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (LocalFieldBasicFacts.nrm_ne (1 : ℂ) Φ)

def A (V : WD x n) (Φ : x.W) : Module.End ℂ V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict (inv_st V Φ)

def S (V : WD x n) (Φ : x.W) : Multiset ℂ := (A V Φ).charpoly.roots

theorem invLFactor_eq_prod (V : WD x n) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ((S V Φ).map fun l => 1 - (x.q : ℂ) ^ (-s) * l).prod := by
  set c := (x.q : ℂ) ^ (-s)
  have hc : c ≠ 0 := q_pow x _
  have hst : ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - c • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (inv_st V Φ a ha))
  show detOn (1 - c • V.ρ Φ) V.inertiaInvariantsKerMonodromy = _
  rw [detOn, dif_pos hst]
  have e : (1 - c • V.ρ Φ).mulVecLin.restrict hst = c • (c⁻¹ • (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy) - A V Φ) := by
    ext a
    simp [A, LinearMap.restrict_apply, smul_sub, smul_smul, hc, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [e, LinearMap.det_smul]
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  have e2 : LinearMap.det (c⁻¹ • (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy) - A V Φ) = (A V Φ).charpoly.eval c⁻¹ := by
    rw [← LinearMap.charpoly_toMatrix _ b, Matrix.eval_charpoly, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [LinearMap.toMatrix_apply, Matrix.scalar_apply, Matrix.diagonal, Finsupp.single_apply, hij, Ne.symm]
  have sp := IsAlgClosed.splits (A V Φ).charpoly
  rw [e2, ← (A V Φ).charpoly_natDegree, sp.natDegree_eq_card_roots]
  conv_lhs => arg 2; rw [sp.eq_prod_roots_of_monic (LinearMap.charpoly_monic _)]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, S,
    show c ^ (A V Φ).charpoly.roots.card = ((A V Φ).charpoly.roots.map fun _ => c).prod by simp, ← Multiset.prod_map_mul]
  congr 1
  exact Multiset.map_congr rfl fun l _ => by simp [mul_sub, hc]

theorem deg_zero_E {V : WD x n} {z : ℂ} {v : Fin n → ℂ} (hv : v ∈ V.inv) {Φ : x.W} (hΦ : deg Φ = -1)
    (h : V.ρ Φ *ᵥ v = nrm z Φ • v) : v ∈ E V.ρ (nrm z) := by
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hv
  let H : Subgroup x.W :=
    { carrier := {w | V.ρ w *ᵥ v = nrm z w • v}
      one_mem' := by simp [nrm, deg]
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ha, smul_smul, LocalFieldBasicFacts.nrm_mul, mul_comm]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        have e := congrArg (V.ρ a⁻¹ *ᵥ ·) ha
        simp only [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, Matrix.mulVec_smul] at e
        conv_rhs => rw [e, smul_smul, ← LocalFieldBasicFacts.nrm_mul, inv_mul_cancel]
        simp [nrm, deg] }
  refine mem_E.2 fun w => ?_
  have hΦ' : Φ ∈ H := h
  have h0 : deg (w * Φ ^ deg w) = 0 := by
    simp [deg] at hΦ ⊢
    rw [hΦ]; ring
  have h0' : w * Φ ^ deg w ∈ H := by
    show V.ρ _ *ᵥ v = nrm z _ • v
    rw [hv _ h0]
    simp [nrm, h0]
  have := H.mul_mem h0' (H.inv_mem (H.zpow_mem hΦ' (deg w)))
  exact (show w ∈ H by simpa [mul_assoc] using this)

theorem count_eq (V : WD x n) {Φ : x.W} (hΦ : deg Φ = -1) (z : ℂ) :
    (S V Φ).count ((x.q : ℂ) ^ (-z)) = kN V (nrm z) := by
  have hn : nrm z Φ = (x.q : ℂ) ^ (-z) := by simp [nrm, hΦ]
  rw [S, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  have hss : (A V Φ).IsSemisimple := (V.ss Φ).restrict (inv_st V Φ)
  rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace]
  rw [(Submodule.equivMapOfInjective V.inertiaInvariantsKerMonodromy.subtype Subtype.val_injective _).finrank_eq]
  have e : ((A V Φ).eigenspace ((x.q : ℂ) ^ (-z))).map V.inertiaInvariantsKerMonodromy.subtype = E V.ρ (nrm z) ⊓ LinearMap.ker V.N.mulVecLin := by
    ext v
    constructor
    · rintro ⟨⟨v, hv⟩, h, rfl⟩
      refine ⟨deg_zero_E hv.1 hΦ ?_, hv.2⟩
      have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 h)
      simpa [A, LinearMap.restrict_apply, hn] using this
    · rintro ⟨h1, h2⟩
      have hi : v ∈ V.inv := by
        simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, sub_eq_zero]
        intro w hw
        rw [mem_E.1 h1 w]
        simp [nrm, hw]
      refine ⟨⟨v, hi, h2⟩, Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_), rfl⟩
      simp [A, LinearMap.restrict_apply, mem_E.1 h1 Φ, hn]
  rw [e]
  rfl

theorem rootMultiplicity_one_linear {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    (C a * X + C b).rootMultiplicity 1 = if a + b = 0 then 1 else 0 := by
  split_ifs with h1
  · have hb : b = -a := eq_neg_of_add_eq_zero_right h1
    have ha : a ≠ 0 := by rintro rfl; simp_all
    rw [hb, show C a * X + C (-a) = C a * (X - C 1) by simp [mul_sub]; ring,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero 1)), Polynomial.rootMultiplicity_C,
      Polynomial.rootMultiplicity_X_sub_C_self]
  · exact Polynomial.rootMultiplicity_eq_zero (by simpa [IsRoot] using h1)

theorem rootMultiplicity_one_prod_eq_count (S : Multiset ℂ) (f : ℂ → ℂ) (g : ℂ → ℂ) (t : ℂ) (hne : ∀ l, f l ≠ 0 ∨ g l ≠ 0)
    (ht : ∀ l, f l + g l = 0 ↔ l = t) :
    (S.map fun l => C (f l) * X + C (g l)).prod ≠ 0 ∧
      ((S.map fun l => C (f l) * X + C (g l)).prod).rootMultiplicity 1 = S.count t := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons l S ih =>
    have h0 : C (f l) * X + C (g l) ≠ 0 := fun e => by
      have e0 := congrArg (fun p => p.coeff 0) e
      have e1 := congrArg (fun p => p.coeff 1) e
      simp at e0 e1
      rcases hne l with h | h <;> contradiction
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero h0 ih.1, ?_⟩
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h0 ih.1), ih.2, rootMultiplicity_one_linear (hne l), Multiset.count_cons, add_comm]
    simp only [ht, eq_comm (a := t)]

def P1 (S : Multiset ℂ) : ℂ[X] := (S.map fun l => C (-l) * X + C 1).prod
def P2 (q : ℂ) (S : Multiset ℂ) : ℂ[X] := (S.map fun l => C q * X + C (-l)).prod

theorem poly_id {q : ℂ} (hq : q ≠ 0) (b b' : ℂ) (hb : b ≠ 0) (hb' : b' ≠ 0) (g g' : ℤ) (S T S' T' : Multiset ℂ)
    (h : ∀ X : ℂ, X ≠ 0 → b * X ^ g * (S.map fun l => 1 - X * l).prod * (T'.map fun l => 1 - (q * X)⁻¹ * l).prod =
      b' * X ^ g' * (T.map fun l => 1 - X * l).prod * (S'.map fun l => 1 - (q * X)⁻¹ * l).prod) :
    S.count 1 + T'.count q = T.count 1 + S'.count q := by
  let K : ℕ := g.natAbs + g'.natAbs
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g + K by omega)
  obtain ⟨a', ha'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g' + K by omega)
  have r1 : ∀ S : Multiset ℂ, P1 S ≠ 0 ∧ (P1 S).rootMultiplicity 1 = S.count 1 := fun S =>
    rootMultiplicity_one_prod_eq_count S (fun l => -l) (fun _ => 1) 1 (fun l => .inr one_ne_zero) (fun l => by rw [neg_add_eq_zero])
  have r2 : ∀ S : Multiset ℂ, P2 q S ≠ 0 ∧ (P2 q S).rootMultiplicity 1 = S.count q := fun S =>
    rootMultiplicity_one_prod_eq_count S (fun _ => q) (fun l => -l) q (fun l => .inl hq) (fun l => by rw [← sub_eq_add_neg, sub_eq_zero, eq_comm])
  let M (b : ℂ) (a k : ℕ) : ℂ[X] := C (b * q ^ k) * X ^ (a + k)
  have rM : ∀ b a k, b ≠ 0 → M b a k ≠ 0 ∧ (M b a k).rootMultiplicity 1 = 0 := fun b a k hb =>
    ⟨by simp [M, hb, hq], Polynomial.rootMultiplicity_eq_zero (by simp [M, IsRoot, hb, hq])⟩
  have key : M b a S'.card * P1 S * P2 q T' = M b' a' T'.card * P1 T * P2 q S' := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun X hX => ?_)
    have hX' : X ≠ 0 := hX
    have p1 : ∀ S : Multiset ℂ, (P1 S).eval X = (S.map fun l => 1 - X * l).prod := fun S => by
      rw [P1, Polynomial.eval_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun l _ => by simp; ring)
    have p2 : ∀ S : Multiset ℂ, (P2 q S).eval X = (q * X) ^ S.card * (S.map fun l => 1 - (q * X)⁻¹ * l).prod := fun S => by
      rw [P2, Polynomial.eval_multiset_prod, Multiset.map_map,
        show (q * X) ^ S.card = (S.map fun _ => q * X).prod by simp, ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun l _ => by simp; field_simp; ring)
    have za : X ^ a = X ^ g * X ^ (K : ℤ) := by rw [← zpow_add₀ hX', ha, zpow_natCast]
    have za' : X ^ a' = X ^ g' * X ^ (K : ℤ) := by rw [← zpow_add₀ hX', ha', zpow_natCast]
    simp only [Set.mem_setOf_eq, M, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      p1, p2, pow_add, za, za', mul_pow]
    linear_combination (q ^ S'.card * X ^ S'.card * q ^ T'.card * X ^ T'.card * X ^ (K : ℤ)) * h X hX'
  have e := congrArg (Polynomial.rootMultiplicity 1) key
  have n1 := mul_ne_zero (mul_ne_zero (rM b a S'.card hb).1 (r1 S).1) (r2 T').1
  have n2 := mul_ne_zero (mul_ne_zero (rM b' a' T'.card hb').1 (r1 T).1) (r2 S').1
  rw [Polynomial.rootMultiplicity_mul n1, Polynomial.rootMultiplicity_mul n2,
    Polynomial.rootMultiplicity_mul (left_ne_zero_of_mul n1), Polynomial.rootMultiplicity_mul (left_ne_zero_of_mul n2),
    (rM b a S'.card hb).2, (rM b' a' T'.card hb').2, (r1 S).2, (r1 T).2, (r2 T').2, (r2 S').2] at e
  omega

theorem mu_id {U U' W W' : WD x n} (hU : U.IsDual U') (hW : W.IsDual W') {Φ : x.W} (hΦ : deg Φ = -1)
    (b b' : ℂ) (hb : b ≠ 0) (hb' : b' ≠ 0) (g g' : ℤ)
    (h : ∀ s, b * (x.q : ℂ) ^ (-((g : ℂ) * s)) * U.WeilDeligneLFactorInv Φ s * W'.WeilDeligneLFactorInv Φ (1 - s) =
      b' * (x.q : ℂ) ^ (-((g' : ℂ) * s)) * W.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) :
    mu U (nrm 0) + mu W (nrm 1) = mu W (nrm 0) + mu U (nrm 1) := by
  have hq := LocalFieldBasicFacts.q_ne x
  have hl : (x.q : ℂ) ≠ 1 ∧ (1 : ℕ) < x.q := by
    have : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
    exact ⟨by exact_mod_cast this.ne', this⟩
  have hlog : Complex.log (x.q : ℂ) ≠ 0 := fun e => hl.1 (by rw [← Complex.exp_log hq, e, Complex.exp_zero])
  have e := poly_id hq b b' hb hb' g g' (S U Φ) (S W Φ) (S U' Φ) (S W' Φ) (fun X hX => by
    let s := -(Complex.log X / Complex.log (x.q : ℂ))
    have hs : (x.q : ℂ) ^ (-s) = X := by
      rw [Complex.cpow_def_of_ne_zero hq, neg_neg, mul_div_cancel₀ _ hlog, Complex.exp_log hX]
    have h1 : (x.q : ℂ) ^ (-(1 - s)) = ((x.q : ℂ) * X)⁻¹ := by
      rw [← hs, show -(1 - s) = -(1 + -s) by ring, Complex.cpow_neg, Complex.cpow_add _ _ hq, Complex.cpow_one]
    have hz : ∀ g : ℤ, (x.q : ℂ) ^ (-((g : ℂ) * s)) = X ^ g := fun g => by
      rw [← hs, ← mul_neg, Complex.cpow_int_mul]
    have := h s
    rwa [invLFactor_eq_prod, invLFactor_eq_prod, invLFactor_eq_prod, invLFactor_eq_prod, hs, h1, hz, hz] at this)
  have c0 : ∀ V : WD x n, (S V Φ).count 1 = kN V (nrm 0) := fun V => by
    simpa using count_eq V hΦ 0
  have cq : ∀ V : WD x n, (S V Φ).count (x.q : ℂ) = kN V (nrm (-1)) := fun V => by
    simpa using count_eq V hΦ (-1)
  rw [c0, c0, cq, cq] at e
  have d : ∀ (V V' : WD x n), V.IsDual V' → kN V' (nrm (-1)) + mu V (nrm 0) = mu V (nrm 1) + kN V (nrm 0) :=
    fun V V' hV => dual_k hV (nrm 1) (nrm (-1)) (nrm 0) (fun w => by rw [nrm_add]; simp [nrm])
      (fun w => by rw [nrm_add, zero_add])
  have := d U U' hU
  have := d W W' hW
  omega

end ArtinGaloisProofs.e_e22
end
