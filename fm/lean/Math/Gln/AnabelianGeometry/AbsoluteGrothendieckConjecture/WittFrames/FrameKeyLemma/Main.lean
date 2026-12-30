import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.FrameChange

namespace AbsoluteGrothendieck.WittFrames.FrameKeyLemma
noncomputable section
open WittVector AbsoluteGrothendieck.WittFrames.IntegralWittVectors
variable {p : ℕ} [Fact p.Prime]

def mm (K : Type) [NormedField K] [IsUltrametricDist K] : Ideal (OO K) where
  carrier := {x : OO K | ‖(x : K)‖ < 1}
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max (a : K) b).trans_lt (max_lt ha hb)
  zero_mem' := by show ‖((0 : OO K) : K)‖ < 1; simp
  smul_mem' := fun c x hx => by
    show ‖(c : K) * x‖ < 1
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) hx

theorem openUnitBallIdeal_isMaximal (K : Type) [NormedField K] [IsUltrametricDist K] : (mm K).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x _ hx hJ => ?_⟩
  · have : ‖((1 : OO K) : K)‖ < 1 := h
    simp at this
  · have h1 : ‖(x : K)‖ = 1 := le_antisymm x.2 (not_lt.1 hx)
    have h0 : (x : K) ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    have : (⟨(x : K)⁻¹, by rw [mem_integers_iff_norm_le_one₄, norm_inv, h1, inv_one]⟩ : OO K) * x = 1 :=
      Subtype.ext (inv_mul_cancel₀ h0)
    rw [← this]; exact J.mul_mem_left _ hJ

theorem exists_res (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    [CharP K p] : ∃ (κ : Type) (_ : Field κ) (_ : CharP κ p) (_ : PerfectRing κ p) (r : OO K →+* κ),
      Function.Surjective r ∧ ∀ x : OO K, r x = 0 ↔ ‖(x : K)‖ < 1 := by
  have hp : p.Prime := Fact.out
  haveI := openUnitBallIdeal_isMaximal K
  letI : Field (OO K ⧸ mm K) := Ideal.Quotient.field _
  have hc : CharP (OO K ⧸ mm K) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (mm K)), CharP.cast_eq_zero, map_zero])
  refine ⟨OO K ⧸ mm K, inferInstance, hc, PerfectRing.ofSurjective _ p fun x => ?_, Ideal.Quotient.mk _,
    Ideal.Quotient.mk_surjective, fun x => Ideal.Quotient.eq_zero_iff_mem⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hp.pos
  have hb1 : b ∈ OO K := (pow_mem_integers_iff hp.ne_zero).1 (hb ▸ a.2)
  refine ⟨Ideal.Quotient.mk _ ⟨b, hb1⟩, ?_⟩
  rw [frobenius_def, ← map_pow]
  exact congrArg _ (Subtype.ext hb)

theorem exists_map_subtype_eq_of_wittSubringOfCoeffs {K : Type} [CommRing K] {S : Subring K} {h : ℕ}
    {M : Matrix (Fin h) (Fin h) (WittVector p K)} (hM : MatrixEntriesInSubring (WittSubringOfCoeffs p S) M) :
    ∃ N : Matrix (Fin h) (Fin h) (WittVector p S), N.map (WittVector.map S.subtype) = M := by
  have : ∀ a b : Fin h, ∃ y : WittVector p S, WittVector.map S.subtype y = M a b := fun a b => hM a b
  choose y hy using this
  exact ⟨Matrix.of y, Matrix.ext hy⟩

theorem map_frob_mat {A B : Type} [CommRing A] [CommRing B] [CharP A p] [CharP B p] (j : A →+* B) {h : ℕ}
    (M : Matrix (Fin h) (Fin h) (WittVector p A)) :
    (M.map frobenius).map (WittVector.map j) = (M.map (WittVector.map j)).map frobenius :=
  Matrix.ext fun a b => map_frob j (M a b)

theorem aut_res {E K : Type} [Field E] [NormedField K] [IsUltrametricDist K] {j : E →+* K} {i : K →+* K}
    (hR : ResOnto j) (hi : Aut j i) {x : K} (hx : ‖x‖ ≤ 1) : ‖i x - x‖ < 1 := by
  obtain ⟨a, ha⟩ := hR x hx
  have : i x - x = i (x - j a) + -(x - j a) := by rw [map_sub, hi.2]; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [hi.1]; exact ha
  · rw [norm_neg]; exact ha

theorem isIntegralWittMatrix_map_of_isometry {K : Type} [NormedField K] {i : K →+* K} (hi : Iso i) {h : ℕ}
    {M : Matrix (Fin h) (Fin h) (WittVector p K)} (hM : IsIntegralWittMatrix p M) : IsIntegralWittMatrix p (M.map (WittVector.map i)) :=
  fun a b n => by rw [Matrix.map_apply, map_coeff, hi]; exact hM a b n

theorem fr_aut {K : Type} [NormedField K] {i : K →+* K} (hi : Iso i) {h : ℕ}
    {gi : ℕ → Matrix (Fin h) (Fin h) (WittVector p K)} {f : Matrix (Fin h) (Fin h) (WittVector p K)}
    (hfix : ∀ l : ℕ, (gi l).map (WittVector.map i) = gi l) (hf : Fr p gi f) :
    Fr p gi (f.map (WittVector.map i)) := by
  have e : ∀ l : ℕ, gi l * f.map (WittVector.map i) = (gi l * f).map (WittVector.map i) := fun l => by
    rw [Matrix.map_mul, hfix]
  refine ⟨fun l => by rw [e]; exact isIntegralWittMatrix_map_of_isometry hi (hf.1 l), hf.2.congr fun l => ?_⟩
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_coeff, hi]

theorem wittFrameKeyStatement_of_finiteDimensionality (p : ℕ) [Fact p.Prime] (hF : FinitenessProperties p) : WittFrameKeyStatement p := by
  classical
  intro E _ K _ _ j h μ ξ g gi f fi hB hR S hfix hf hfi
  have := hB.ultra
  have := hB.alg
  have hfi' : fi * f = 1 := mul_eq_one_comm.1 hfi
  have hi1 : ∀ i : K →+* K, f.map (WittVector.map i) * fi.map (WittVector.map i) = 1 := fun i => by
    rw [← Matrix.map_mul, hfi, Matrix.map_one _ (map_zero _) (map_one _)]
  have hu : ∀ i : K →+* K, Aut j i → MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) (fi * f.map (WittVector.map i)) := fun i hi =>
    fr_int hf hfi _ (Filter.Eventually.of_forall fun l => isIntegralWittMatrix_iff.1 ((fr_aut hi.1 (hfix i hi) hf).1 l))
  refine ⟨fun i hi => ⟨isIntegralWittMatrix_iff.2 (hu i hi), isIntegralWittMatrix_iff.2 (fr_int (fr_aut hi.1 (hfix i hi) hf) (hi1 i) _
    (Filter.Eventually.of_forall fun l => isIntegralWittMatrix_iff.1 (hf.1 l)))⟩, fun n a b => ?_⟩
  obtain ⟨fj, hfj, -, a1, a2, -⟩ := vertexKernelSecondStep_holds₄ p K h μ ξ g gi f S hf
  obtain rfl : fj = fi := by rw [← Matrix.one_mul fj, ← hfi', Matrix.mul_assoc, hfj, Matrix.mul_one]
  obtain ⟨κ, _, _, _, r, hr, hr0⟩ := exists_res p K
  have inj : ∀ {M N : Matrix (Fin h) (Fin h) (WittVector p (OO K))},
      M.map (WittVector.map (OO K).subtype) = N.map (WittVector.map (OO K).subtype) → M = N := fun H =>
    Matrix.map_injective (map_injective _ Subtype.val_injective) H
  obtain ⟨Φ, hΦ⟩ := exists_map_subtype_eq_of_wittSubringOfCoeffs (isIntegralWittMatrix_iff.1 a1)
  obtain ⟨Φ', hΦ'⟩ := exists_map_subtype_eq_of_wittSubringOfCoeffs (isIntegralWittMatrix_iff.1 a2)
  obtain ⟨x, hx⟩ : ξ - (p : WittVector p K) ∈ WittSubringOfCoeffs p (OO K) := mem_wittSubringOfCoeffs.2 fun m => (S.xi m).le
  have hx0 : WittVector.map r x = 0 := by
    ext m
    rw [map_coeff, zero_coeff, hr0]
    have := S.xi m
    rwa [← hx, map_coeff] at this
  have hdet : (Φ.map (WittVector.map r)).det ≠ 0 := by
    have h1 : Φ * Φ' = Matrix.scalar (Fin h) (x + p) := inj (by
      rw [Matrix.map_mul, hΦ, hΦ', Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (f.map frobenius),
        ← Matrix.map_mul, hfi, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hfi']
      ext1 c d
      simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [map_add, hx, map_natCast, sub_add_cancel, mul_one]
      · rw [mul_zero, map_zero])
    have h2 := congrArg (WittVector.map r) (congrArg Matrix.det h1)
    rw [Matrix.det_mul, map_mul, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, map_pow,
      map_add, hx0, zero_add, map_natCast] at h2
    intro h0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h0
    rw [h0, zero_mul] at h2
    exact pow_ne_zero _ (p_nonzero p κ) h2.symm
  choose s hs using hr
  refine ⟨(hF κ h _ hdet n a b).toFinset.image fun y => (s y : K), fun i hi => ?_⟩
  obtain ⟨u, hu'⟩ := exists_map_subtype_eq_of_wittSubringOfCoeffs (hu i hi)
  obtain ⟨Ψ, hΨ⟩ := exists_map_subtype_eq_of_wittSubringOfCoeffs (isIntegralWittMatrix_iff.1 (isIntegralWittMatrix_map_of_isometry hi.1 a1))
  have hΨΦ : Ψ.map (WittVector.map r) = Φ.map (WittVector.map r) := Matrix.ext fun c d => by
    ext m
    rw [Matrix.map_apply, Matrix.map_apply, map_coeff, map_coeff, ← sub_eq_zero, ← map_sub, hr0]
    have e1 : ((Ψ c d).coeff m : K) = i (((fj * f.map frobenius) c d).coeff m) :=
      congrArg (fun M => (M c d).coeff m) hΨ
    have e2 : ((Φ c d).coeff m : K) = ((fj * f.map frobenius) c d).coeff m :=
      congrArg (fun M => (M c d).coeff m) hΦ
    rw [AddSubgroupClass.coe_sub, e1, e2]
    exact aut_res hR hi (a1 c d m)
  have h3 : Φ * u.map frobenius = u * Ψ := inj (by
    rw [Matrix.map_mul, Matrix.map_mul, map_frob_mat, hΦ, hu', hΨ, Matrix.map_mul, Matrix.map_mul,
      map_frob_mat, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (f.map frobenius), ← Matrix.map_mul,
      hfi, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      ← Matrix.mul_assoc (f.map (WittVector.map i)), hi1, Matrix.one_mul])
  have h4 : Φ * (u - 1).map frobenius = (u - 1) * Φ + u * (Ψ - Φ) := by
    rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, mul_sub, h3]
    noncomm_ring
  have h5 : Φ.map (WittVector.map r) * ((u - 1).map (WittVector.map r)).map frobenius
      = (u - 1).map (WittVector.map r) * Φ.map (WittVector.map r) := by
    rw [← map_frob_mat, ← Matrix.map_mul, h4]
    simp only [← RingHom.mapMatrix_apply, map_add, map_mul, map_sub]
    simp only [RingHom.mapMatrix_apply, hΨΦ, sub_self, mul_zero, add_zero]
  refine ⟨_, Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨_, h5, rfl⟩), ?_⟩
  have e3 : ((fj * f.map (WittVector.map i) - 1) a b).coeff n = (((u - 1) a b).coeff n : K) := by
    have : (u - 1).map (WittVector.map (OO K).subtype) = fj * f.map (WittVector.map i) - 1 := by
      rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply, hu']
    rw [← this]; rfl
  rw [e3, ← AddSubgroupClass.coe_sub, ← hr0, map_sub, hs]
  exact sub_self _

end
end AbsoluteGrothendieck.WittFrames.FrameKeyLemma
