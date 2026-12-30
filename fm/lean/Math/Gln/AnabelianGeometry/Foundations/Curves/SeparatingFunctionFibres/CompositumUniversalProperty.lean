import Mathlib

namespace PadicSections
namespace G

open scoped TensorProduct

theorem dvd_eq {n d : ℕ} (h1 : d ∣ n) (h2 : d + 1 ∣ n) (hpos : 0 < n)
    (hle : n ≤ d * (d + 1)) : n = d * (d + 1) := by
  have hc : Nat.Coprime d (d + 1) := by simp
  exact le_antisymm hle (Nat.le_of_dvd hpos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h1 h2))

section Quot

variable {K A B : Type} [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B]
  (m : Ideal (A ⊗[K] B))

theorem quotient_mk_tmul_eq_mul (a : A) (b : B) :
    Ideal.Quotient.mkₐ K m (a ⊗ₜ b) =
      ((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeLeft) a *
      ((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeRight) b := by
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

theorem tensorQuotient_ringHom_ext (M' : Type) [CommRing M'] (p1 p2 : (A ⊗[K] B) ⧸ m →+* M')
    (h1 : ∀ a : A, p1 (Ideal.Quotient.mk m (a ⊗ₜ 1)) = p2 (Ideal.Quotient.mk m (a ⊗ₜ 1)))
    (h2 : ∀ b : B, p1 (Ideal.Quotient.mk m (1 ⊗ₜ b)) = p2 (Ideal.Quotient.mk m (1 ⊗ₜ b))) :
    p1 = p2 := by
  refine RingHom.ext fun x => ?_
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have e : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : B)) * ((1 : A) ⊗ₜ[K] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, map_mul, map_mul, map_mul, h1, h2]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

theorem tensorQuotient_mem_closure_range_include (x : (A ⊗[K] B) ⧸ m) :
    x ∈ Subring.closure (Set.range ((Ideal.Quotient.mkₐ K m).comp (Algebra.TensorProduct.includeLeft (R := K) (A := A) (B := B))) ∪
      Set.range ((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeRight)) := by
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mkₐ_surjective K m x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [quotient_mk_tmul_eq_mul]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨a, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨b, rfl⟩))
  | add s t hs ht => rw [map_add]; exact Subring.add_mem _ hs ht

theorem exists_compositum_universal (d : ℕ) (hd : 1 ≤ d) (hA : Module.finrank K A = d)
    (hB : Module.finrank K B = d + 1) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (g1 : A →ₐ[K] M) (g2 : B →ₐ[K] M),
      (∀ x : M, x ∈ Subring.closure (Set.range g1 ∪ Set.range g2)) ∧
      FiniteDimensional K M ∧ Module.finrank K M = d * (d + 1) ∧
      ∀ (M' : Type) [Field M'] (j1 : A →+* M') (j2 : B →+* M'),
        j1.comp (algebraMap K A) = j2.comp (algebraMap K B) →
        ∃! ph : M →+* M', ph.comp g1.toRingHom = j1 ∧ ph.comp g2.toRingHom = j2 := by
  classical
  haveI : FiniteDimensional K A := Module.finite_of_finrank_pos (by omega)
  haveI : FiniteDimensional K B := Module.finite_of_finrank_pos (by omega)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (A ⊗[K] B)
  letI : Field ((A ⊗[K] B) ⧸ m) := Ideal.Quotient.field m
  have hq : Function.Surjective (Ideal.Quotient.mkₐ K m) := Ideal.Quotient.mkₐ_surjective K m
  haveI : FiniteDimensional K ((A ⊗[K] B) ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m).toLinearMap hq
  have hT : Module.finrank K (A ⊗[K] B) = d * (d + 1) := by
    rw [Module.finrank_tensorProduct, hA, hB]
  have hle : Module.finrank K ((A ⊗[K] B) ⧸ m) ≤ d * (d + 1) :=
    hT ▸ LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.mkₐ K m).toLinearMap) hq
  have hpos : 0 < Module.finrank K ((A ⊗[K] B) ⧸ m) := Module.finrank_pos
  have hdv1 : d ∣ Module.finrank K ((A ⊗[K] B) ⧸ m) := by
    rw [← Module.finrank_mul_finrank K A ((A ⊗[K] B) ⧸ m), hA]
    exact Dvd.intro _ rfl
  have hdv2 : d + 1 ∣ Module.finrank K ((A ⊗[K] B) ⧸ m) := by
    letI : Algebra B ((A ⊗[K] B) ⧸ m) :=
      ((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
    haveI : IsScalarTower K B ((A ⊗[K] B) ⧸ m) := IsScalarTower.of_algebraMap_eq fun r =>
      (((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeRight).commutes r).symm
    rw [← Module.finrank_mul_finrank K B ((A ⊗[K] B) ⧸ m), hB]
    exact Dvd.intro _ rfl
  have hn : Module.finrank K ((A ⊗[K] B) ⧸ m) = d * (d + 1) := dvd_eq hdv1 hdv2 hpos hle
  have hinj : Function.Injective (Ideal.Quotient.mkₐ K m) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Ideal.Quotient.mkₐ K m).toLinearMap) (hT.trans hn.symm)).2 hq
  refine ⟨(A ⊗[K] B) ⧸ m, inferInstance, Ideal.Quotient.algebra K,
    (Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeLeft,
    (Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeRight, tensorQuotient_mem_closure_range_include m,
    inferInstance, hn, ?_⟩
  intro M' _ j1 j2 hj
  letI : Algebra K M' := (j1.comp (algebraMap K A)).toAlgebra
  let J1 : A →ₐ[K] M' := { j1 with commutes' := fun r => rfl }
  let J2 : B →ₐ[K] M' := { j2 with commutes' := fun r => (congrArg (fun φ => φ r) hj).symm }
  let Lf : (A ⊗[K] B) →ₐ[K] M' := Algebra.TensorProduct.lift J1 J2 (fun _ _ => Commute.all _ _)
  let ph : (A ⊗[K] B) ⧸ m →+* M' := Ideal.Quotient.lift m Lf.toRingHom (fun x hx => by
    have : Ideal.Quotient.mkₐ K m x = Ideal.Quotient.mkₐ K m 0 := by
      rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 hx
    rw [hinj this, map_zero])
  have hph1 : ph.comp ((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeLeft).toRingHom = j1 := by
    refine RingHom.ext fun a => ?_
    simp [ph, Lf, J1, J2]
  have hph2 : ph.comp ((Ideal.Quotient.mkₐ K m).comp Algebra.TensorProduct.includeRight).toRingHom = j2 := by
    refine RingHom.ext fun b => ?_
    simp [ph, Lf, J1, J2]
  refine ⟨ph, ⟨hph1, hph2⟩, fun ps ⟨h1, h2⟩ => tensorQuotient_ringHom_ext m M' ps ph (fun a => ?_) (fun b => ?_)⟩
  · have e1 := congrArg (fun φ => φ a) (h1.trans hph1.symm)
    simpa using e1
  · have e2 := congrArg (fun φ => φ b) (h2.trans hph2.symm)
    simpa using e2

end Quot

end G
end PadicSections
