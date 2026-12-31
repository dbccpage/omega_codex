import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Families.OccurrenceLocus.Main
set_option autoImplicit false
open Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63fin
open ArtinGalois.Fam

theorem eig_rel {L V Z : Type} [Field L] [AddCommGroup V] [Module L V] [CommRing Z] (ρ : Z →+* Module.End L V)
    (μ : Z →+* L) (x : V) (hx : x ≠ 0) (hg : ∀ z, ∃ k : ℕ, ((ρ z - μ z • 1) ^ k) x = 0)
    {ι : Type} (s : Finset ι) (c : ι → L) (t : ι → Z) (h : ∑ i ∈ s, c i • ρ (t i) x = 0)
    :
    ∑ i ∈ s, c i * μ (t i) = 0 := by
  let g : Z →ₐ[ℤ] Module.End L V := ρ.toIntAlgHom
  let Ψ : L ⊗[ℤ] Z →ₐ[L] Module.End L V := Algebra.TensorProduct.lift (Algebra.ofId L (Module.End L V)) g
    fun l z => Algebra.commutes l (g z)
  have hΨ : ∀ l z, Ψ (l ⊗ₜ z) = l • ρ z := fun l z => by
    simp only [Ψ, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]
    rfl
  let I : Ideal (L ⊗[ℤ] Z) :=
    { carrier := {w | Ψ w x = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_setOf_eq] at *; simp [ha, hb]
      smul_mem' := fun a b hb => by simp only [Set.mem_setOf_eq] at *; simp [hb] }
  have hI : ∀ w, w ∈ I ↔ Ψ w x = 0 := fun _ => Iff.rfl
  have hgen : ∀ z, (1 : L) ⊗ₜ[ℤ] z - algebraMap L _ (μ z) ∈ I.radical := by
    intro z
    obtain ⟨k, hk⟩ := hg z
    refine ⟨k, (hI _).2 ?_⟩
    rw [map_pow, map_sub, hΨ, one_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact hk
  set w : L ⊗[ℤ] Z := ∑ i ∈ s, c i • ((1 : L) ⊗ₜ[ℤ] t i)
  have hw : w ∈ I := (hI _).2 (by simpa [w, map_sum, map_smul, hΨ] using h)
  have hμ : algebraMap L (L ⊗[ℤ] Z) (∑ i ∈ s, c i * μ (t i)) ∈ I.radical := by
    have e : algebraMap L (L ⊗[ℤ] Z) (∑ i ∈ s, c i * μ (t i)) =
        w - ∑ i ∈ s, algebraMap L _ (c i) * ((1 : L) ⊗ₜ[ℤ] t i - algebraMap L _ (μ (t i))) := by
      have e1 : ∀ i, c i • ((1 : L) ⊗ₜ[ℤ] t i) = algebraMap L (L ⊗[ℤ] Z) (c i) * (1 : L) ⊗ₜ[ℤ] t i := fun i => by
        simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul']
      simp only [w, e1, mul_sub, Finset.sum_sub_distrib, map_sum, map_mul, sub_sub_cancel]
    rw [e]
    exact sub_mem (Ideal.le_radical hw) (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hgen _))
  obtain ⟨k, hk⟩ := hμ
  rw [hI, ← map_pow, AlgHom.commutes, Module.algebraMap_end_apply, smul_eq_zero] at hk
  exact eq_zero_of_pow_eq_zero (hk.resolve_right hx)

open ArtinGaloisProofs.f6_61 in
theorem deg_rel {B Z : Type} [CommRing B] [CommRing Z] {n m l : ℕ} (G : Deg B Z n m l) {L : Type} [Field L]
    (f : B →+* L) (θ : Z →+* B) (hF : G.Fac f θ) {ι : Type} (s : Finset ι) (c : ι → L) (t : ι → Z)
    (h : ∑ i ∈ s, c i • (G.op (t i)).map f = 0) : ∑ i ∈ s, c i * f (θ (t i)) = 0 := by
  obtain ⟨x, hP, hd, hk, hx⟩ := hF
  have hZ : x ∈ G.FixedCycles f := (G.mem_fixedCycles_iff f).2 ⟨hd, hP⟩
  let q : G.OneDegreeCohomology f := Submodule.Quotient.mk ⟨x, hZ⟩
  refine eig_rel (G.rho f) (f.comp θ) q ?_ (fun z => ?_) s c t ?_
  · exact fun hq => hx ((Submodule.Quotient.mk_eq_zero _ (x := (⟨x, hZ⟩ : G.FixedCycles f))).1 hq)
  · obtain ⟨k, hk⟩ := hk z
    obtain ⟨h', e⟩ := G.pow_mk f θ z k ⟨x, hZ⟩
    exact ⟨k, e.trans ((Submodule.Quotient.mk_eq_zero _).2 hk)⟩
  · have e : ∀ i, G.rho f (t i) q = Submodule.Quotient.mk (G.opZ f (t i) ⟨x, hZ⟩) := fun _ => rfl
    suffices h0 : (∑ i ∈ s, c i • G.opZ f (t i) ⟨x, hZ⟩) = 0 by
      simp only [e, ← Submodule.mkQ_apply]
      rw [Finset.sum_congr rfl fun i _ => (LinearMap.map_smul _ _ _).symm, ← map_sum, h0, map_zero]
    refine Subtype.ext ?_
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
    show ∑ i ∈ s, c i • ((G.op (t i)).map f *ᵥ x) = 0
    simp only [← smul_mulVec, ← Matrix.sum_mulVec, h, Matrix.zero_mulVec]

open ArtinGaloisProofs.f6_61 in
theorem eigenvalue_relation_of_operator_relation {B Z : Type} [CommRing B] [CommRing Z] (C : MatrixComplex B Z) (θ : Z →+* B) (i : ℕ) {L : Type} [Field L]
    (f : B →+* L) (x : Fin (C.rk i) → L) (hP : (C.P i).map f *ᵥ x = x) (hd : (C.d i).map f *ᵥ x = 0)
    (hk : ∀ z, ∃ k : ℕ, ((C.op z i).map f - f (θ z) • (1 : Matrix (Fin (C.rk i)) (Fin (C.rk i)) L)) ^ k *ᵥ x ∈ C.Bd f i)
    (hx : x ∉ C.Bd f i) {ι : Type} (s : Finset ι) (c : ι → L) (t : ι → Z)
    (h : ∑ j ∈ s, c j • (C.op (t j) i).map f = 0) : ∑ j ∈ s, c j * f (θ (t j)) = 0 := by
  cases i with
  | zero =>
    have e : (deg0 C).OneDegreeBoundaries f = C.Bd f 0 := by
      show LinearMap.range ((0 : Matrix (Fin (C.rk 0)) (Fin 0) B).map f).mulVecLin = ⊥
      rw [Matrix.map_zero _ (map_zero f), Matrix.mulVecLin_zero, LinearMap.range_zero]
    exact deg_rel (deg0 C) f θ ⟨x, hP, hd, fun z => e ▸ hk z, e ▸ hx⟩ s c t h
  | succ j => exact deg_rel (degreeDatumSucc C j) f θ ⟨x, hP, hd, hk, hx⟩ s c t h

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (R : ℕ → ℕ)

theorem occurring_point_relation_of_operator_relation (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) (i : ℕ) {L : Type} [Field L]
    (y : bT D c →+* L) (hy : C.OccursInDegree i y) {ι : Type} (s : Finset ι) (a : ι → L) (t : ι → bT D c)
    (h : ∑ j ∈ s, a j • (ArtinGaloisProofs.f6_61.paddedMatrixFamily (R i) (R i) fun n => C.opT n ((t j).at n) i).map y = 0) :
    ∑ j ∈ s, a j * y (t j) = 0 := by
  obtain ⟨x, ⟨hd, hk⟩, hx⟩ := hy
  refine eigenvalue_relation_of_operator_relation (ArtinGaloisProofs.f6_61.toM C R hR hb) (RingHom.id _) i y (ArtinGaloisProofs.f6_61.ev0 (R i) x) ?_ ?_ (fun z => ?_)
    (fun e => hx ((ArtinGaloisProofs.f6_61.bd_iff C R hR hb y i x).1 e)) s a t h
  · refine (ArtinGaloisProofs.f6_61.pad_one y (hR · i) _).trans (congrArg _ (funext fun a => ?_))
    exact ArtinGaloisProofs.f6_61.extendByZero_castLE (ArtinGaloisProofs.f6_61.y_ind y (hR · i)).2 x a
  · refine (ArtinGaloisProofs.f6_61.pad_mv y (hR · i) (hR · (i + 1)) _ x).trans ?_
    rw [show (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ x = 0 from hd]
    funext a; simp [ArtinGaloisProofs.f6_61.ev0]; rfl
  · obtain ⟨k, hk⟩ := hk z
    exact ⟨k, (ArtinGaloisProofs.f6_61.op_mv C R hR y i z k x).symm ▸ (ArtinGaloisProofs.f6_61.bd_iff C R hR hb y i _).2 hk⟩

end ArtinGaloisProofs.f6_63fin
