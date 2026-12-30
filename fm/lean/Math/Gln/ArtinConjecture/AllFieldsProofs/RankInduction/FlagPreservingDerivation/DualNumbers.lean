import Mathlib
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.FlaggedDualDerivations
open IsLocalRing TrivSqZeroExt ArtinAllFields.Gal

section tsze
variable {R : Type} [CommRing R]

theorem trivSqZeroExt_nontrivial [Nontrivial R] : Nontrivial (TrivSqZeroExt R R) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg TrivSqZeroExt.fst h)⟩⟩

theorem trivSqZeroExt_isLocalRing₂ [IsLocalRing R] : IsLocalRing (TrivSqZeroExt R R) := by
  haveI := trivSqZeroExt_nontrivial (R := R)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a.fst with h | h
  · exact Or.inl (isUnit_iff_isUnit_fst.2 h)
  · exact Or.inr (isUnit_iff_isUnit_fst.2 (by simpa using h))

theorem trivSqZeroExt_mem_maximalIdeal_iff [IsLocalRing R] [IsLocalRing (TrivSqZeroExt R R)] {z : TrivSqZeroExt R R} :
    z ∈ maximalIdeal (TrivSqZeroExt R R) ↔ z.fst ∈ maximalIdeal R := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]

theorem isCompleteNoetherianLocal_trivSqZeroExt (B : Type) [CommRing B] [ArtinSoluble.CA.IsCNL B] : ArtinSoluble.CA.IsCNL (TrivSqZeroExt B B) := by
  haveI := trivSqZeroExt_isLocalRing₂ (R := B)
  exact ArtinSoluble.CA.isCNL_of_finite_of_isLocalRing (algebraMap B (TrivSqZeroExt B B))
    (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite B (B × B))))

theorem inl_mul_fst (a : R) (y : TrivSqZeroExt R R) : (inl a * y).fst = a * y.fst := by simp
theorem inl_mul_snd (a : R) (y : TrivSqZeroExt R R) : (inl a * y).snd = a * y.snd := by simp [smul_eq_mul]

theorem fst_mul' (x y : TrivSqZeroExt R R) : (x * y).fst = x.fst * y.fst := by simp
theorem snd_mul' (x y : TrivSqZeroExt R R) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]

theorem wt_inl {n : ℕ} (t : Fin n → R) (i k : Fin (n + 1)) : wt (fun j => (inl (t j) : TrivSqZeroExt R R)) i k = inl (wt t i k) := by
  have := (map_wt t (TrivSqZeroExt.inlHom R R) i k).symm
  simpa [Function.comp_def] using this

theorem cst_inl {n : ℕ} (t : Fin n → R) (i m k : Fin (n + 1)) : cst (fun j => (inl (t j) : TrivSqZeroExt R R)) i m k = inl (cst t i m k) := by
  have := (map_cst t (TrivSqZeroExt.inlHom R R) i m k).symm
  simpa [Function.comp_def] using this

variable {n : ℕ} (t : Fin n → R)

theorem toMat_fst (Y : Mat n (TrivSqZeroExt R R)) : (toMat (fun j => inl (t j)) Y).map fst = toMat t (Y.map fst) := by
  ext i k; simp only [Matrix.map_apply, toMat_apply, wt_inl, inl_mul_fst]

theorem toMat_snd (Y : Mat n (TrivSqZeroExt R R)) : (toMat (fun j => inl (t j)) Y).map snd = toMat t (Y.map snd) := by
  ext i k; simp only [Matrix.map_apply, toMat_apply, wt_inl, inl_mul_snd]

theorem omul_map_fst (Y Z : Mat n (TrivSqZeroExt R R)) : (triangularAlgebraMul (fun j => inl (t j)) Y Z).map fst = triangularAlgebraMul t (Y.map fst) (Z.map fst) := by
  ext i k
  simp only [Matrix.map_apply, orderMul_apply, TrivSqZeroExt.fst_sum, cst_inl, fst_mul', TrivSqZeroExt.fst_inl]

theorem omul_map_snd (Y Z : Mat n (TrivSqZeroExt R R)) : (triangularAlgebraMul (fun j => inl (t j)) Y Z).map snd =
    triangularAlgebraMul t (Y.map fst) (Z.map snd) + triangularAlgebraMul t (Y.map snd) (Z.map fst) := by
  ext i k
  simp only [Matrix.map_apply, Matrix.add_apply, orderMul_apply, TrivSqZeroExt.snd_sum, cst_inl, snd_mul', fst_mul',
    TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero, ← Finset.sum_add_distrib]

theorem map_fst_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι (TrivSqZeroExt R R)) :
    (A * B).map fst = A.map fst * B.map fst := by
  ext i k; simp only [Matrix.map_apply, Matrix.mul_apply, TrivSqZeroExt.fst_sum, fst_mul']

theorem map_snd_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι (TrivSqZeroExt R R)) :
    (A * B).map snd = A.map fst * B.map snd + A.map snd * B.map fst := by
  ext i k
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum, snd_mul', ← Finset.sum_add_distrib]
theorem mmap_add {R' ι : Type} [CommRing R'] (f : R →+* R') (A B : Matrix ι ι R) : (A + B).map f = A.map f + B.map f := by
  ext; simp
theorem mmap_sub {R' ι : Type} [CommRing R'] (f : R →+* R') (A B : Matrix ι ι R) : (A - B).map f = A.map f - B.map f := by
  ext; simp
theorem mmap_smul {R' ι : Type} [CommRing R'] (f : R →+* R') (a : R) (A : Matrix ι ι R) : (a • A).map f = f a • A.map f := by
  ext; simp
end tsze

section der
variable {O L U : Type} [CommRing O] [CommRing L] [CommRing U] [Algebra O L] [Algebra O U]

theorem der_one (f : L →ₐ[O] U) (d : L →ₗ[O] U) (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) : d 1 = 0 := by
  have := hd 1 1
  simp only [mul_one, map_one, one_mul] at this
  linear_combination -this

noncomputable def toDual (f : L →ₐ[O] U) (d : L →ₗ[O] U) (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) :
    L →ₐ[O] TrivSqZeroExt U U where
  toFun a := inl (f a) + inr (d a)
  map_one' := by ext <;> simp [der_one f d hd]
  map_mul' a b := by ext <;> simp [hd, TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp <;> ring
  commutes' c := by
    have h1 := der_one f d hd
    ext <;> simp [Algebra.algebraMap_eq_smul_one, h1, TrivSqZeroExt.algebraMap_eq_inl]

@[simp] theorem toDual_fst (f : L →ₐ[O] U) (d : L →ₗ[O] U) (hd) (a : L) : (toDual f d hd a).fst = f a := by
  simp [toDual]
@[simp] theorem toDual_snd (f : L →ₐ[O] U) (d : L →ₗ[O] U) (hd) (a : L) : (toDual f d hd a).snd = d a := by
  simp [toDual]
end der

section cont
variable {R T : Type} [CommRing R] [TopologicalSpace T]

theorem isCont_pow {h : T → R} (a : ArtinSoluble.IsCont R h) (n : ℕ) (t : T) :
    ∀ᶠ t' in nhds t, h t' - h t ∈ Ring.jacobson R ^ n := by
  obtain ⟨N, -, -, c⟩ := a
  filter_upwards [c n t] with s hs
  have := Submodule.smul_mono (le_refl (Ring.jacobson R ^ n)) (le_top : N ≤ ⊤) hs
  rwa [Ideal.smul_eq_mul, Ideal.mul_top] at this

theorem isCont_mul {h h' : T → R} (a : ArtinSoluble.IsCont R h) (b : ArtinSoluble.IsCont R h') : ArtinSoluble.IsCont R fun t => h t * h' t := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n t => ?_⟩
  filter_upwards [isCont_pow a n t, isCont_pow b n t] with s ha hb
  show h s * h' s - h t * h' t ∈ Ring.jacobson R ^ n • (⊤ : Submodule R R)
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have e : h s * h' s - h t * h' t = (h s - h t) * h' s + h t * (h' s - h' t) := by ring
  rw [e]
  exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)

theorem isCont_eval {ι : Type} (f : ι → T → R) (hf : ∀ i, ArtinSoluble.IsCont R (f i)) (P : MvPolynomial ι R) :
    ArtinSoluble.IsCont R fun t => MvPolynomial.eval (fun i => f i t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (ArtinSoluble.IsCont.const (A := R) (T := T) a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using isCont_mul hp (hf i)
end cont

end ArtinAllFieldsProofs.FlaggedDualDerivations
