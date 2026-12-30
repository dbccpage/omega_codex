import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_mul)
section
variable {K R I : Type} [Field K] [Ring R] [Algebra K R] (ξ : I → R)
def augmentationFiltration (m : ℕ) : Submodule K R := Submodule.span K (Set.range ξ) ^ m * (Algebra.adjoin K (Set.range ξ)).toSubmodule
theorem one_mem_adjoin_range_toSubmodule : (1 : R) ∈ (Algebra.adjoin K (Set.range ξ)).toSubmodule := Subalgebra.one_mem _
theorem adjoin_toSubmodule_mul_self : (Algebra.adjoin K (Set.range ξ)).toSubmodule * (Algebra.adjoin K (Set.range ξ)).toSubmodule = (Algebra.adjoin K (Set.range ξ)).toSubmodule :=
  le_antisymm (Submodule.mul_le.2 fun _ a _ b => Subalgebra.mul_mem _ a b) fun x a => mul_one x ▸ Submodule.mul_mem_mul a (Subalgebra.one_mem _)
theorem commute_span_adjoin_toSubmodule : Commute (Submodule.span K (Set.range ξ)) (Algebra.adjoin K (Set.range ξ)).toSubmodule := by
  have l := Algebra.span_le_adjoin K (Set.range ξ)
  have m := adjoin_toSubmodule_mul_self (K := K) ξ
  refine le_antisymm (Submodule.mul_le.2 fun s a b h => ?_) (Submodule.mul_le.2 fun b h s a => ?_)
  · replace a := Submodule.mul_mem_mul (one_mem_adjoin_range_toSubmodule (K := K) ξ) a
    rw [one_mul] at a
    induction h using Algebra.adjoin_induction generalizing s with
    | mem x h => exact Submodule.mul_mem_mul (m ▸ mul_le_mul' le_rfl l a) (Submodule.subset_span h)
    | algebraMap r => rw [← Algebra.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ a
    | add x y _ _ u v => rw [mul_add]; exact add_mem (u _ a) (v _ a)
    | mul x y _ _ u v => rw [← mul_assoc]; exact v _ (u _ a)
  · replace a := Submodule.mul_mem_mul a (one_mem_adjoin_range_toSubmodule (K := K) ξ)
    rw [mul_one] at a
    induction h using Algebra.adjoin_induction generalizing s with
    | mem x h => exact Submodule.mul_mem_mul (Submodule.subset_span h) (m ▸ mul_le_mul' l le_rfl a)
    | algebraMap r => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ a
    | add x y _ _ u v => rw [add_mul]; exact add_mem (u _ a) (v _ a)
    | mul x y _ _ u v => rw [mul_assoc]; exact u _ (v _ a)
theorem augmentationFiltration_add (a b : ℕ) : augmentationFiltration (K := K) ξ a * augmentationFiltration ξ b = augmentationFiltration ξ (a + b) := by
  rw [augmentationFiltration, augmentationFiltration, ((commute_span_adjoin_toSubmodule ξ).pow_left b).symm.mul_mul_mul_comm, adjoin_toSubmodule_mul_self, ← pow_add, augmentationFiltration]
theorem span_mul_adjoin_pow_eq_augmentationFiltration (m : ℕ) : (Submodule.span K (Set.range ξ) * (Algebra.adjoin K (Set.range ξ)).toSubmodule) ^ (m + 1) = augmentationFiltration ξ (m + 1) := by
  induction m with
  | zero => simp [augmentationFiltration]
  | succ m h => rw [pow_succ, h, ← augmentationFiltration_add ξ (m + 1) 1]; simp [augmentationFiltration]
variable {ξ}
theorem augmentationFiltration_le {a b : ℕ} (e : a ≤ b) : augmentationFiltration (K := K) ξ b ≤ augmentationFiltration ξ a := by
  induction e with
  | refl => rfl
  | @step m _ h =>
    refine le_trans ?_ h
    rw [augmentationFiltration, pow_succ, mul_assoc]
    exact mul_le_mul' le_rfl ((mul_le_mul' (Algebra.span_le_adjoin K _) le_rfl).trans (adjoin_toSubmodule_mul_self ξ).le)
theorem augmentationFiltration_mul_mem {a b c : ℕ} {x y} (u : x ∈ augmentationFiltration (K := K) ξ a) (v : y ∈ augmentationFiltration (K := K) ξ b) (e : c ≤ a + b) : x * y ∈ augmentationFiltration (K := K) ξ c :=
  augmentationFiltration_le e (augmentationFiltration_add (K := K) ξ a b ▸ Submodule.mul_mem_mul u v)
theorem derivation_mem_augmentationFiltration {A : Type} [Ring A] [Algebra K A] (φ : A →ₐ[K] R) (g : I → A) (k : ∀ c, φ (g c) = ξ c) (D : A →ₗ[K] R) (d : ∀ x y, D (x * y) = D x * φ y + φ x * D y)
    {e : ℕ} (h : ∀ c, D (g c) ∈ augmentationFiltration (K := K) ξ (e + 1)) {m t} (u : t ∈ augmentationFiltration (K := K) g m) : φ t ∈ augmentationFiltration (K := K) ξ m ∧ D t ∈ augmentationFiltration (K := K) ξ (m + e) := by
  let P (m : ℕ) : Submodule K A := (augmentationFiltration ξ m).comap φ.toLinearMap ⊓ (augmentationFiltration ξ (m + e)).comap D
  have mu : ∀ {a b x y}, x ∈ P a → y ∈ P b → x * y ∈ P (a + b) := fun u v => ⟨by simpa using augmentationFiltration_mul_mem u.1 v.1 le_rfl, by
    simpa [d] using add_mem (augmentationFiltration_mul_mem u.2 v.1 (by omega)) (augmentationFiltration_mul_mem u.1 v.2 (by omega))⟩
  have o : (1 : A) ∈ P 0 := ⟨by simp [augmentationFiltration], by simp [show D 1 = 0 by simpa using d 1 1]⟩
  have s : Submodule.span K (Set.range g) ≤ P 1 := Submodule.span_le.2 (Set.range_subset_iff.2 fun c => ⟨by
    simpa [k, augmentationFiltration] using Submodule.mul_mem_mul (Submodule.subset_span (R := K) (Set.mem_range_self (f := ξ) c)) (one_mem_adjoin_range_toSubmodule (K := K) ξ), add_comm e 1 ▸ h c⟩)
  have q : ∀ m, Submodule.span K (Set.range g) ^ m ≤ P m := fun m => by
    induction m with
    | zero => simpa [Submodule.one_le] using o
    | succ m i => rw [pow_succ]; exact Submodule.mul_le.2 fun x a y b => mu (i a) (s b)
  refine (Submodule.mul_le.2 fun x a y b => mu (b := 0) (q m a) ?_ : augmentationFiltration g m ≤ P m) u
  induction b using Algebra.adjoin_induction with
  | mem x h => exact have := s (Submodule.subset_span h); ⟨augmentationFiltration_le zero_le_one this.1, augmentationFiltration_le (by omega) this.2⟩
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ o
  | add x y _ _ u v => exact add_mem u v
  | mul x y _ _ u v => exact mu (a := 0) (b := 0) u v
end
theorem SA_of_SH (sh : SymbolsHomogeneousScalarInvariant) : FramedAlgebraDerivationBrackets := by
  rintro K R _ _ _ k o ξ z T _ rfl h1 h2 b hb P hP h0 v
  simp only [hP, span_mul_adjoin_pow_eq_augmentationFiltration] at h0 ⊢
  have d : ∀ v x y, T v (x * y) = T v x * y + x * T v y := fun v => by
    induction v with
    | ih1 a => exact h1 a
    | ih2 v w i j => intro x y; simp only [h2, LinearMap.sub_apply, Module.End.mul_apply, i, j, map_add, sub_mul, mul_sub]; abel
  have s : ∀ v c, sz1 o v c ∈ augmentationFiltration (K := K) (FreeAlgebra.ι K) v.length := fun v c => by
    rw [← mul_one (sz1 o v c)]; exact Submodule.mul_mem_mul (sh K k o v c).1 (one_mem_adjoin_range_toSubmodule _)
  have l : ∀ v c, b v • FreeAlgebra.lift K ξ (sz1 o v c) ∈ augmentationFiltration (K := K) ξ v.length := fun v c =>
    Submodule.smul_mem _ _ (derivation_mem_augmentationFiltration (e := 0) _ _ (by simp) 0 (by simp) (by simp) (s v c)).1
  have x : ∀ c, ξ c ∈ augmentationFiltration (K := K) ξ 1 := fun c => by
    simpa [augmentationFiltration] using Submodule.mul_mem_mul (Submodule.subset_span (R := K) (Set.mem_range_self (f := ξ) c)) (one_mem_adjoin_range_toSubmodule (K := K) ξ)
  have key : ∀ v w (U W : Fin k → R), (∀ c, T v (ξ c) = U c * ξ c - ξ c * U c) → (∀ c, U c - b v • FreeAlgebra.lift K ξ (sz1 o v c) ∈ augmentationFiltration (K := K) ξ (v.length + 1)) →
      (∀ c, W c - b w • FreeAlgebra.lift K ξ (sz1 o w c) ∈ augmentationFiltration (K := K) ξ (w.length + 1)) → ∀ c, T v (W c) + W c * U c - (b v * b w) • FreeAlgebra.lift K ξ
        (dw (fun d => sz1 o v d * .ι K d - .ι K d * sz1 o v d) (sz1 o w c) + sz1 o w c * sz1 o v c) ∈ augmentationFiltration (K := K) ξ (v.length + w.length + 1) := fun v w U W a u u' c => by
    have m : ∀ c, U c ∈ augmentationFiltration (K := K) ξ v.length := fun c => by simpa using add_mem (augmentationFiltration_le le_self_add (u c)) (l v c)
    have p1 := (derivation_mem_augmentationFiltration (ξ := ξ) (.id K R) ξ (fun _ => rfl) (T v) (d v) (fun c => a c ▸ sub_mem (augmentationFiltration_mul_mem (m c) (x c) le_rfl) (augmentationFiltration_mul_mem (x c) (m c) (by omega))) (u' c)).2
    have p2 := (derivation_mem_augmentationFiltration (ξ := ξ) (e := v.length + 1) (FreeAlgebra.lift K ξ) (.ι K) (by simp) (T v ∘ₗ (FreeAlgebra.lift K ξ).toLinearMap - b v • (FreeAlgebra.lift K ξ).toLinearMap ∘ₗ
      dw fun d => sz1 o v d * .ι K d - .ι K d * sz1 o v d) (fun x y => by simp [d, freeAlgebraDerivation_mul, mul_sub, sub_mul]; abel) (fun c => by
        convert sub_mem (augmentationFiltration_mul_mem (u c) (x c) le_rfl) (augmentationFiltration_mul_mem (x c) (u c) (by omega)) using 1
        simp [dw_generator, a, mul_sub, sub_mul, smul_sub]; abel) (s w c)).2
    convert add_mem (add_mem (augmentationFiltration_le (by omega) p1) (Submodule.smul_mem _ (b w) (augmentationFiltration_le (by omega) p2)))
      (add_mem (augmentationFiltration_mul_mem (u' c) (m c) (by omega)) (augmentationFiltration_mul_mem (l w c) (u c) (c := v.length + w.length + 1) (by omega))) using 1
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add, map_sub, map_mul, map_smul, smul_add, mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (b w)]; abel
  induction v with
  | ih1 a => exact h0 a
  | ih2 v w i j =>
    choose U u1 u2 u3 using i
    choose W w1 w2 w3 using j
    refine fun c => ⟨T v (W c) + W c * U c - (T w (U c) + U c * W c), ?_, ?_, ?_⟩
    · simp only [h2, LinearMap.sub_apply, Module.End.mul_apply, u1, w1, d]; noncomm_ring
    · simp only [h2, LinearMap.sub_apply, Module.End.mul_apply, u2, w2, d, map_sub]; noncomm_ring
    · convert sub_mem (key v w U W u2 u3 w3 c) (add_comm w.length _ ▸ key w v W U w2 w3 u3 c) using 1
      · rfl
      rw [hb, mul_comm (b w), show sz1 o (v * w) c = _ - _ - _ from rfl]
      simp only [map_sub, map_add, smul_sub, smul_add]; abel
end ProPGrothendieck.SurfaceGroupOuterActions.K
