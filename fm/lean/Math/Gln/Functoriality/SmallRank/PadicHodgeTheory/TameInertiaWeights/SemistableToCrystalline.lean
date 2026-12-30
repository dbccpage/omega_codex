import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs

open scoped TensorProduct Matrix
open PadicHodge Polynomial

namespace LarsenPink

lemma compMap_comp {R : Type} [CommRing R] (I : Ideal R) (f g h : R →+* R) (hf hg hh)
    (e : ∀ x, h x = f (g x)) (x : AdicCompletion I R) :
    compMap I I h hh x = compMap I I f hf (compMap I I g hg x) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_compMap, evalₐ_compMap]
  simp only [compLev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [evalₐ_compMap]
  simp only [compLev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← hy, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk, e]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma extP_mul (g h : Γ p) (x) : extP (σA (g * h)) x = extP (σA g) (extP (σA h) x) := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (k := (extP (σA g)).comp (extP (σA h))) (RingHom.ext fun y => ?_)) x
  simp [ainfExtension_algebraMap, σA_mul]

lemma extA_mul (g h : Γ p) (x) :
    extA (good_σ (g * h)) x = extA (good_σ g) (extA (good_σ h) x) :=
  compMap_comp _ _ _ _ _ _ _ (fun y => Subtype.ext (extP_mul g h y)) x

lemma σB_alg (g : Γ p) (x : Acris p) :
    σB g (algebraMap _ _ x) = algebraMap _ _ (extA (good_σ g) x) := by
  unfold σB extB
  dsimp only [AlgHom.coe_mk]
  rw [IsLocalization.map_eq]

lemma σB_mul (g h : Γ p) (x) : σB (g * h) x = σB g (σB h x) := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (muMon p) (j := (σB (g * h)).toRingHom)
    (k := (σB g).toRingHom.comp (σB h).toRingHom) (RingHom.ext fun y => ?_)) x
  change σB (g * h) (algebraMap _ _ y) = σB g (σB h (algebraMap _ _ y))
  rw [σB_alg, σB_alg, σB_alg, extA_mul]

lemma σS_C (g : Γ p) (b : Bcris p) : σS g (C b) = C (σB g b) :=
  Polynomial.eval₂_C _ _

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]

lemma tensorMap_comp₂ {f g h : B →ₐ[R] B} (e : ∀ x, h x = f (g x)) (t : Qp p ⊗[R] B) :
    algClosureTensorMap h t = algClosureTensorMap f (algClosureTensorMap g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c x => simp [algClosureTensorMap, e]

lemma map_alg {A A' : Type} [CommRing A] [CommRing A'] [Algebra (Qp p) A] [Algebra (Qp p) A']
    (f : A →ₐ[Qp p] A') (M : Matrix (Fin n) (Fin n) (Qp p)) (W : Matrix (Fin n) (Fin n) A) :
    (M.map (algebraMap _ _) * W).map f = M.map (algebraMap _ _) * W.map f := by
  rw [show (M.map (algebraMap _ A) * W).map f = _ from Matrix.map_mul (f := (f : A →+* A'))]
  congr 1
  ext i j; simp

variable {σ : Γ p → B →ₐ[R] B} (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x))
include hσ

lemma act_mul {ρ : LRep p n} {a b : Γ p} (h : ρ (a * b) = ρ a * ρ b) (W) :
    act σ ρ (a * b) W = act σ ρ a (act σ ρ b W) := by
  rw [act, act, act, map_alg, h, Units.val_mul, Matrix.map_mul, mul_assoc, Matrix.map_map]
  congr 2
  ext i j; exact tensorMap_comp₂ (hσ a b) _

lemma adm_conj {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (γ : Γ p)
    (h : ∀ δ ∈ H', γ⁻¹ * δ * γ ∈ H ∧ ρ' δ = ρ (γ⁻¹ * δ * γ)) (hA : Adm σ H ρ) : Adm σ H' ρ' := by
  obtain ⟨W, hW⟩ := hA
  refine ⟨Matrix.GeneralLinearGroup.map (algClosureTensorMap (σ γ)).toRingHom W, fun δ hδ => ?_⟩
  have := congrArg (fun M => M.map (algClosureTensorMap (σ γ))) (hW _ (h δ hδ).1)
  simp only [act, map_alg] at this
  refine Eq.trans ?_ this
  rw [act, (h δ hδ).2]
  congr 1
  ext i j
  change algClosureTensorMap _ (algClosureTensorMap _ _) = algClosureTensorMap _ (algClosureTensorMap _ _)
  rw [← tensorMap_comp₂ (hσ _ _), ← tensorMap_comp₂ (hσ _ _)]
  simp [mul_assoc]

omit hσ
noncomputable def cf (i : ℕ) : Qp p ⊗[R] B[X] →ₗ[Qp p] Qp p ⊗[R] B :=
  ((lcoeff B i).restrictScalars R).baseChange _
noncomputable def cst : Qp p ⊗[R] B →ₐ[Qp p] Qp p ⊗[R] B[X] :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom R B B[X])
noncomputable def ev0 : Qp p ⊗[R] B[X] →ₐ[Qp p] Qp p ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id _ _) ((aeval (0 : B)).restrictScalars R)

lemma evalZero_const (t : Qp p ⊗[R] B) : ev0 (cst t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c x => simp [ev0, cst]

lemma expand (t : Qp p ⊗[R] B[X]) : ∃ N, ∀ M ≥ N,
    t = ∑ i ∈ Finset.range M, cst (cf i t) * (1 ⊗ₜ (X ^ i)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    refine ⟨max a b, fun M h => ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [← ha M (le_of_max_le_left h), ← hb M (le_of_max_le_right h)]
  | tmul c x =>
    refine ⟨x.natDegree + 1, fun M h => ?_⟩
    conv_lhs => rw [x.as_sum_range' M h, TensorProduct.tmul_sum]
    simp [cf, cst, C_mul_X_pow_eq_monomial]

lemma coeff_neg_derivative (t : Qp p ⊗[R] B[X]) (i : ℕ) :
    cf i ((-(derivative (R := B)).restrictScalars R).baseChange (Qp p) t) =
      -(((i + 1 : ℕ) : Qp p) • cf (i + 1) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht, smul_add, neg_add]
  | tmul c x =>
    rw [Nat.cast_smul_eq_nsmul]
    simp [cf, coeff_derivative, TensorProduct.tmul_add, add_mul,
      mul_comm (x.coeff _), ← nsmul_eq_mul, TensorProduct.tmul_smul, add_smul]

lemma const_of_der {t : Qp p ⊗[R] B[X]}
    (h : (-(derivative (R := B)).restrictScalars R).baseChange (Qp p) t = 0) : cst (ev0 t) = t := by
  obtain ⟨N, hN⟩ := expand t
  have h0 : ∀ i, cf (i + 1) t = 0 := fun i => by
    have := coeff_neg_derivative t i
    rw [h, map_zero, eq_comm, neg_eq_zero] at this
    exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 i.succ_ne_zero)).1 this
  have := hN (N + 1) N.le_succ
  simp only [Finset.sum_range_succ', h0, map_zero, zero_mul, Finset.sum_const_zero, zero_add,
    pow_zero, ← Algebra.TensorProduct.one_def, mul_one] at this
  rw [this, evalZero_const]
end

lemma act_cst (ρ : LRep p n) (g : Γ p) (W : Matrix (Fin n) (Fin n) (Qp p ⊗[ℤ_[p]] Bcris p))
    (h : act σS ρ g (W.map cst) = W.map cst) : act σB ρ g W = W := by
  have e : ∀ t : Qp p ⊗[ℤ_[p]] Bcris p, ev0 (algClosureTensorMap (σS g) (cst t)) = algClosureTensorMap (σB g) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul c x => simp [ev0, cst, algClosureTensorMap, σS_C]
  have := congrArg (fun M => M.map ev0) h
  simp only [act, map_alg, Matrix.map_map, Function.comp_def, e, evalZero_const] at this
  exact this

end LarsenPink
