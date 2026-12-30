import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.Statement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.HeckeAlgebraTwist
open ArtinGalois.Fam ArtinGalois.Fam.HeckeAlgebraTwist
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

section tw
variable {B : Base} (D : Datum B) (c : Coef B)


lemma sc_mul (n : ℕ) (u v : c.O) : sc D c n (u * v) = sc D c n u * sc D c n v := by
  simp [sc, map_mul]

lemma sc_one (n : ℕ) : sc D c n 1 = 1 := by simp [sc]

def twistGeneratorImage (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) : Gen D n → AbstractLevelHeckeAlgebra D c n
  | Sum.inl (w, j) => sc D c n ((ζ w ^ (j.val + 1) : c.Oˣ) : c.O) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))
  | Sum.inr w => sc D c n (((ζ w)⁻¹ ^ D.N : c.Oˣ) : c.O) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))

def twP (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →ₐ[LevelWeightDiamondAlgebra D c n] AbstractLevelHeckeAlgebra D c n :=
  MvPolynomial.aeval (twistGeneratorImage D c n ζ)

lemma lastN_val_add_one : (lastIndex₂ D).val + 1 = D.N := by
  have := (lastIndex₂ D).2
  show D.N - 1 + 1 = D.N
  omega

lemma twP_eq_zero_of_mem_relations (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) : ∀ x ∈ heckeRelationIdeal D c n, twP D c n ζ x = 0 := by
  intro x hx
  have hle : heckeRelationIdeal D c n ≤ RingHom.ker (twP D c n ζ) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    have hmem : (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1 :
        MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) ∈ heckeRelationIdeal D c n := Ideal.subset_span ⟨w, rfl⟩
    have h0 : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hab : ((ζ w ^ D.N : c.Oˣ) : c.O) * (((ζ w)⁻¹ ^ D.N : c.Oˣ) : c.O) = 1 := by
      rw [← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
    rw [map_sub, map_mul, map_one]
    simp only [twP, MvPolynomial.aeval_X, twistGeneratorImage]
    rw [lastN_val_add_one]
    calc sc D c n ((ζ w ^ D.N : c.Oˣ) : c.O) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) *
          (sc D c n (((ζ w)⁻¹ ^ D.N : c.Oˣ) : c.O) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) - 1
        = sc D c n (((ζ w ^ D.N : c.Oˣ) : c.O) * (((ζ w)⁻¹ ^ D.N : c.Oˣ) : c.O)) *
          (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) - 1 := by
          rw [sc_mul]; ring
      _ = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D)) * MvPolynomial.X (Sum.inr w) - 1) := by
          rw [hab, sc_one, one_mul]; simp only [AbstractLevelHeckeAlgebra.mk, map_sub, map_mul, map_one]; rfl
      _ = 0 := h0
  exact hle hx

def twT (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) : AbstractLevelHeckeAlgebra D c n →ₐ[LevelWeightDiamondAlgebra D c n] AbstractLevelHeckeAlgebra D c n :=
  Ideal.Quotient.liftₐ (heckeRelationIdeal D c n) (twP D c n ζ) (twP_eq_zero_of_mem_relations D c n ζ)

def HeckeAlgebraTwist₂ (ζ : ∀ n, PlaceOutsideLevel D n → c.Oˣ) : bT D c →+* bT D c :=
  RingHom.pi fun n => (twT D c n (ζ n)).toRingHom.comp (Pi.evalRingHom (fun n => AbstractLevelHeckeAlgebra D c n) n)

def inverseUnitFamily (ζ : ∀ n, PlaceOutsideLevel D n → c.Oˣ) : ∀ n, PlaceOutsideLevel D n → c.Oˣ := fun n w => (ζ n w)⁻¹

lemma Th_apply (ζ : ∀ n, PlaceOutsideLevel D n → c.Oˣ) (t : bT D c) (n : ℕ) : HeckeAlgebraTwist₂ D c ζ t n = twT D c n (ζ n) (t n) := rfl

lemma twT_mk (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) (P : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) :
    twT D c n ζ (AbstractLevelHeckeAlgebra.mk D c P) = twP D c n ζ P := rfl

lemma twT_scalar (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) (u : c.O) : twT D c n ζ (sc D c n u) = sc D c n u :=
  AlgHom.commutes _ _

lemma twT_mk_X_inl (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) (w : PlaceOutsideLevel D n) (j : Fin D.N) :
    twT D c n ζ (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) =
      sc D c n ((ζ w ^ (j.val + 1) : c.Oˣ) : c.O) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j))) := by
  rw [twT_mk]; simp only [twP, MvPolynomial.aeval_X, twistGeneratorImage]

lemma twT_mk_X_inr (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) (w : PlaceOutsideLevel D n) :
    twT D c n ζ (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) =
      sc D c n (((ζ w)⁻¹ ^ D.N : c.Oˣ) : c.O) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) := by
  rw [twT_mk]; simp only [twP, MvPolynomial.aeval_X, twistGeneratorImage]

lemma twT_inv_twT (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) (t : AbstractLevelHeckeAlgebra D c n) :
    twT D c n (fun w => (ζ w)⁻¹) (twT D c n ζ t) = t := by
  have hc : (twT D c n (fun w => (ζ w)⁻¹)).comp (twT D c n ζ) = AlgHom.id _ _ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro g
    show twT D c n (fun w => (ζ w)⁻¹) (twT D c n ζ (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X g))) = AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X g)
    rcases g with ⟨w, j⟩ | w
    · rw [twT_mk_X_inl, map_mul, twT_scalar, twT_mk_X_inl, ← mul_assoc, ← sc_mul, ← Units.val_mul, ← mul_pow,
        mul_inv_cancel, one_pow, Units.val_one, sc_one, one_mul]
    · rw [twT_mk_X_inr, map_mul, twT_scalar, twT_mk_X_inr, ← mul_assoc, ← sc_mul, ← Units.val_mul, ← mul_pow, inv_inv,
        inv_mul_cancel, one_pow, Units.val_one, sc_one, one_mul]
  exact congrArg (fun f => f t) hc

lemma Th_inv (ζ : ∀ n, PlaceOutsideLevel D n → c.Oˣ) (t : bT D c) : HeckeAlgebraTwist₂ D c (inverseUnitFamily D c ζ) (HeckeAlgebraTwist₂ D c ζ t) = t := by
  funext n; exact twT_inv_twT D c n (ζ n) (t n)

lemma Th_inv' (ζ : ∀ n, PlaceOutsideLevel D n → c.Oˣ) (t : bT D c) : HeckeAlgebraTwist₂ D c ζ (HeckeAlgebraTwist₂ D c (inverseUnitFamily D c ζ) t) = t := by
  have h := Th_inv D c (inverseUnitFamily D c ζ) t
  have e : inverseUnitFamily D c (inverseUnitFamily D c ζ) = ζ := by funext n w; simp [inverseUnitFamily]
  rwa [e] at h

lemma heckeAlgebraTwist_comp_levelwiseAlgebraMap (ζ : ∀ n, PlaceOutsideLevel D n → c.Oˣ) : (HeckeAlgebraTwist₂ D c ζ).comp (levelwiseAlgebraMap D c) = levelwiseAlgebraMap D c := by
  ext s
  funext n
  exact AlgHom.commutes (twT D c n (ζ n)) (s n)

lemma twT_heckeOperator (n : ℕ) (ζ : PlaceOutsideLevel D n → c.Oˣ) (w : PlaceOutsideLevel D n) (i : ℕ) (hi : i ≤ D.N) :
    twT D c n ζ (T D c n w i) = sc D c n ((ζ w ^ i : c.Oˣ) : c.O) * T D c n w i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [T, sc_one, map_one]
  · have h : 0 < i ∧ i ≤ D.N := ⟨hpos, hi⟩
    simp only [T, dif_pos h]
    rw [twT_mk_X_inl]
    congr 3
    show (ζ w) ^ (i - 1 + 1) = ζ w ^ i
    rw [Nat.sub_add_cancel hpos]
end tw

section frob
def fr {K : Fld} (w : RamanujanSelberg.Pl K) : Gal K :=
  Classical.epsilon fun f : Gal K => ∃ P : Ideal Zb, Lies P w ∧ IsFrob K P f.1

variable {B : Base} (D : Datum B) (c : Coef B)
open scoped Classical in
def zv (η : Gal D.K →* ℂˣ) (w : RamanujanSelberg.Pl D.K) : c.Oˣ :=
  if h : B.iC.symm (((η (fr w))⁻¹ : ℂˣ) : ℂ) ∈ Oof B c.Ep ∧ B.iC.symm ((η (fr w) : ℂˣ) : ℂ) ∈ Oof B c.Ep then
    ⟨⟨_, h.1⟩, ⟨_, h.2⟩, by
      apply Subtype.ext; simp only [Subring.coe_mul, Subring.coe_one]
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one], by
      apply Subtype.ext; simp only [Subring.coe_mul, Subring.coe_one]
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
  else 1

def zeta (η : Gal D.K →* ℂˣ) : ∀ n, PlaceOutsideLevel D n → c.Oˣ := fun _ w => zv D c η w.1
lemma zeta_inv (η : Gal D.K →* ℂˣ) : inverseUnitFamily D c (zeta D c η) = zeta D c η⁻¹ := by
  funext n w
  simp only [inverseUnitFamily, zeta]
  unfold zv
  split_ifs with h1 h2 h2
  · apply Units.ext
    simp [MonoidHom.inv_apply]
  · exfalso; apply h2; rw [MonoidHom.inv_apply, inv_inv]; exact ⟨h1.2, h1.1⟩
  · exfalso; apply h1; rw [MonoidHom.inv_apply, inv_inv] at h2; exact ⟨h2.2, h2.1⟩
  · rfl
end frob
end ArtinGaloisProofs.HeckeAlgebraTwist
