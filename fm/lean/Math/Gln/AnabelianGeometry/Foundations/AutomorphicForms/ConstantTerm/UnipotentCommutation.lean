import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.LocalBlockFormula
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.RowVectorAction
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.IndexCount
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {I I' : Type} [Fintype I] [Fintype I']
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem average_congr_adelic {f f' : PlaceIndexedVector ka K I → Om} (h : ∀ u, AdV u → f u = f' u) : av f = av f' := by
  unfold av
  congr 1
  funext c
  refine propext (exists_congr fun D₀ => forall₄_congr fun D _ R hR => ?_)
  rw [Finset.sum_congr rfl fun (u : I → R) _ => h _ fun i => hR.1 _ (u i).2]

theorem average_comp_injective (f1 : F1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {f : PlaceIndexedVector ka K I → Om} (hf : IsInvariantModDivisorAndRational f) {r : I → I'} (hr : Function.Injective r) :
    av (fun u : PlaceIndexedVector ka K I' => f fun i => u (r i)) = av f := by
  have := (f1 ka K Om gen K0 om ψ 0 fr I f hf).2.2.2.2.2 I' (Matrix.of fun i j => if r i = j then 1 else 0) fun y =>
    ⟨Function.extend r y 0, funext fun i => by simp [Matrix.mulVec, dotProduct, hr.extend_apply]⟩
  simpa using this

theorem fubini_average_average_comm (f1 : F1) (fb : F1b) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (F : PlaceIndexedVector ka K I → PlaceIndexedVector ka K I' → Om) (D : B.HDiv ka K)
    (h : ∀ u u' y y' a a', AdV u → AdV u' → InV D a → InV D a' → F (u + cV y + a) (u' + cV y' + a') = F u u') :
    av (fun u => av fun u' => F u u') = av fun u' => av fun u => F u u' := by
  have s1 : IsInvariantModDivisorAndRational fun x : PlaceIndexedVector ka K (I ⊕ I') => F (fun i => x (.inl i)) fun i => x (.inr i) :=
    ⟨D, fun u y a hu ha => h _ _ (fun i => y (.inl i)) (fun i => y (.inr i)) _ _ (fun _ => hu _) (fun _ => hu _) (fun _ => ha _) fun _ => ha _⟩
  have s2 : IsInvariantModDivisorAndRational fun x : PlaceIndexedVector ka K (I' ⊕ I) => F (fun i => x (.inr i)) fun i => x (.inl i) :=
    ⟨D, fun u y a hu ha => h _ _ (fun i => y (.inr i)) (fun i => y (.inl i)) _ _ (fun _ => hu _) (fun _ => hu _) (fun _ => ha _) fun _ => ha _⟩
  exact ((fb ka K Om gen K0 om ψ 0 fr I I' _ s1).2.symm.trans (average_comp_injective f1 fr s1 Sum.swap_leftInverse.injective).symm).trans
    (fb ka K Om gen K0 om ψ 0 fr I' I _ s2).2

theorem average_finset_sum (f1 : F1) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {X : Type} (f : X → PlaceIndexedVector ka K I → Om) (hf : ∀ x, IsInvariantModDivisorAndRational (f x)) (s : Finset X) :
    IsInvariantModDivisorAndRational (fun u => ∑ x ∈ s, f x u) ∧ av (fun u => ∑ x ∈ s, f x u) = ∑ x ∈ s, av (f x) := by
  induction s using Finset.induction_on with
  | empty =>
    have : IsInvariantModDivisorAndRational fun _ : PlaceIndexedVector ka K I => (0 : Om) := ⟨0, fun _ _ _ _ _ => rfl⟩
    exact ⟨this, (f1 ka K Om gen K0 om ψ 0 fr I _ this).2.2.1 _ fun _ _ => rfl⟩
  | insert x s hx ih =>
    have := (f1 ka K Om gen K0 om ψ 0 fr I _ (hf x)).2.2.2.1 _ 1 ih.1
    simp only [Finset.sum_insert hx]
    rw [one_smul, one_mul, ih.2] at this
    exact ⟨this.1, this.2.2⟩

omit [Fintype I] in
theorem adV_of_inV {D : B.HDiv ka K} {u : PlaceIndexedVector ka K I} (h : InV D u) : AdV u := fun i => Submodule.subset_span (Set.mem_iUnion.2 ⟨D, h i⟩)

omit [Fintype I] in
theorem isAdelicVector_const (y : I → K) : AdV (cV y : PlaceIndexedVector ka K I) := fun i => by
  have : (fun _ => 1 : P ka K → K) ∈ PadicSections.K.RepartitionSpace ka K := Submodule.subset_span (Set.mem_iUnion.2 ⟨0, fun V t _ => by simp⟩)
  convert Submodule.smul_mem _ (y i) this using 1
  ext; simp [cV]

omit [Fintype I] in
theorem adV_add {u v : PlaceIndexedVector ka K I} (h : AdV u) (h' : AdV v) : AdV (u + v) := fun i => add_mem (h i) (h' i)

def UpperRightAdelicMatrix (j : ℕ) (u : PlaceIndexedVector ka K (Fin k × Fin k)) (V : P ka K) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun a b => if (a : ℕ) < j ∧ j ≤ b then u (a, b) V else 0

variable {i j : ℕ} {u w : PlaceIndexedVector ka K (Fin k × Fin k)} {V : P ka K}

theorem upperRightAdelicMatrix_mul_eq_zero (h : i ≤ j) : UpperRightAdelicMatrix j u V * UpperRightAdelicMatrix i w V = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [UpperRightAdelicMatrix, Matrix.of_apply]
  split_ifs with p q
  · omega
  all_goals simp

theorem upperRightAdelicMatrix_add : UpperRightAdelicMatrix j (u + w) V = UpperRightAdelicMatrix j u V + UpperRightAdelicMatrix j w V := by
  ext a b
  simp only [UpperRightAdelicMatrix, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem uj_val_eq_one_add_upperRightAdelicMatrix : (uj j u V).val = 1 + UpperRightAdelicMatrix j u V := by
  have : (Matrix.of fun a b : Fin k => if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then u (a, b) V else 0) = 1 + UpperRightAdelicMatrix j u V := by
    ext a b
    simp only [UpperRightAdelicMatrix, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply]
    split_ifs with p q
    · subst p; omega
    all_goals simp
  unfold uj
  rw [this]
  exact val_toGL_of_det_ne_zero (Matrix.det_ne_zero_of_right_inverse (B := 1 - UpperRightAdelicMatrix j u V) (by simp [add_mul, mul_sub, upperRightAdelicMatrix_mul_eq_zero]))

theorem uj_add₂ : uj j (u + w) = uj j u * uj j w := by
  funext V; ext1
  simp [uj_val_eq_one_add_upperRightAdelicMatrix, upperRightAdelicMatrix_add, add_mul, mul_add, upperRightAdelicMatrix_mul_eq_zero, add_assoc]

theorem upperUnipotent_blockUnipotent : Lo.Up (uj j u V) := fun a b h => by
  have : (b : ℕ) ≤ a := h
  rw [uj_val_eq_one_add_upperRightAdelicMatrix, Matrix.add_apply, Matrix.one_apply, UpperRightAdelicMatrix, Matrix.of_apply, if_neg (t := u (a, b) V) (by omega), add_zero]

theorem kn_uj_of_inV_neg {N : B.HDiv ka K} (hN : 0 ≤ N) (hp : ∀ V : P ka K, ∃ t, B.IsUnif V t) (h : InV (-N) u) : IsInPrincipalCongruenceLevel N (uj j u) := fun V => by
  have : ∀ t, B.IsUnif V t → ∀ a b, V.1.valuation (((uj j u V).val - 1) a b) ≤ V.1.valuation t ^ N V := fun t ht a b => by
    rw [uj_val_eq_one_add_upperRightAdelicMatrix, add_sub_cancel_left, UpperRightAdelicMatrix, Matrix.of_apply]
    split_ifs
    · simpa using h (a, b) V t ht
    · simp
  refine ⟨(mem_kx_iff_of_up upperUnipotent_blockUnipotent).2 fun a b q => ?_, this⟩
  obtain ⟨t, ht⟩ := hp V
  have := this t ht a b
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hN V)
  rw [Matrix.sub_apply, Matrix.one_apply_ne q.ne, sub_zero, hn, zpow_natCast] at this
  exact (V.1.valuation_le_one_iff _).1 (this.trans (pow_le_one' ht.1.le _))

variable (j i) in
def UpperRightTruncation (z : PlaceIndexedVector ka K (Fin k × Fin k)) : PlaceIndexedVector ka K (Fin k × Fin k) := fun p => if (p.1 : ℕ) < j ∧ i ≤ p.2 then z p else 0

theorem blockUnipotent_upperRightTruncation_eq (h : j ≤ i) : uj j (UpperRightTruncation i j u) = uj i (UpperRightTruncation i j u) := by
  funext V; ext a b
  simp only [uj_val_eq_one_add_upperRightAdelicMatrix, Matrix.add_apply, UpperRightAdelicMatrix, UpperRightTruncation, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

theorem upperRightTruncation_add : UpperRightTruncation i j (u + w) = UpperRightTruncation i j u + UpperRightTruncation i j w := by
  funext p; simp only [UpperRightTruncation, Pi.add_apply]; split_ifs <;> simp

theorem exists_upperRightTruncation_cV_eq (y : Fin k × Fin k → K) : ∃ y', UpperRightTruncation i j (cV y : PlaceIndexedVector ka K _) = cV y' :=
  ⟨fun p => if (p.1 : ℕ) < j ∧ i ≤ p.2 then y p else 0, by funext p V; simp only [UpperRightTruncation, cV]; split_ifs <;> rfl⟩

theorem adV_upperRightTruncation (h : AdV u) : AdV (UpperRightTruncation i j u) := fun p => by
  simp only [UpperRightTruncation]; split_ifs; exacts [h p, zero_mem _]

theorem upperRightTruncation_mem_adelicLattice {D} (h : InV D u) : InV D (UpperRightTruncation i j u) := fun p => by
  simp only [UpperRightTruncation]; split_ifs; exacts [h p, zero_mem _]

theorem exists_blockUnipotent_commutator (h : j ≤ i) (hu : IsAdelicFamily (uj j u)) (hw : IsAdelicFamily (uj i w)) : ∃ z, AdV z ∧ uj j u * uj i w = uj i (UpperRightTruncation i j z) * (uj i w * uj j u) := by
  refine ⟨fun p V => (UpperRightAdelicMatrix j u V * UpperRightAdelicMatrix i w V) p.1 p.2, fun p => ?_, ?_⟩
  · convert sub_mem (entry_mem_adeles_of_isAdelicFamily (adelic_mul hu hw) p.1 p.2) (entry_mem_adeles_of_isAdelicFamily (adelic_mul hw hu) p.1 p.2) using 1
    ext V
    simp [uj_val_eq_one_add_upperRightAdelicMatrix, add_mul, mul_add, upperRightAdelicMatrix_mul_eq_zero h]
    ring
  · funext V; ext1
    simp only [Pi.mul_apply, Units.val_mul, uj_val_eq_one_add_upperRightAdelicMatrix, add_mul, mul_add, upperRightAdelicMatrix_mul_eq_zero h, upperRightAdelicMatrix_mul_eq_zero le_rfl, mul_one, one_mul, add_zero]
    have : UpperRightAdelicMatrix i (UpperRightTruncation i j fun p V => (UpperRightAdelicMatrix j u V * UpperRightAdelicMatrix i w V) p.1 p.2) V = UpperRightAdelicMatrix j u V * UpperRightAdelicMatrix i w V := by
      ext a b
      by_cases p : (a : ℕ) < j <;> by_cases q : i ≤ b <;> simp [UpperRightAdelicMatrix, UpperRightTruncation, p, q, Matrix.mul_apply]
      omega
    rw [this]; abel
end PadicSections.G.FunctionFieldLanglands.B2
