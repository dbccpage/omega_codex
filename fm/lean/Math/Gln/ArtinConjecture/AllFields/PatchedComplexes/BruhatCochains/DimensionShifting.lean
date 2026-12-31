import Gln.ArtinConjecture.AllFields.Chains.Homotopy
namespace ArtinAllFields.Cx.StandardResolution₂
open Ch
variable {R P T M N : Type} [CommRing R] [AddCommGroup P] [Module R P] [DifferentialGrading P] [Module.Projective R P] [AddCommGroup T] [Module R T] [DifferentialGrading T]
  [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]

theorem lift (hP : IsDifferentialGraded R P) (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {D : M →ₗ[R] N} (hD : Deg 0 D) {e} {ψ : P →ₗ[R] N} (hψ : Deg e ψ)
    (h : ∀ x, ∃ y, D y = ψ x) (s : ℤ → ℤ) : ∃ χ : P →ₗ[R] M, Deg e χ ∧ ∀ n, ∀ x ∈ DifferentialGrading.X n, D (χ x) = s n • ψ x := by
  obtain ⟨f, hf⟩ := Module.projective_lifting_property D.rangeRestrict (ψ.codRestrict (LinearMap.range D) h) D.surjective_rangeRestrict
  have hf (x) : D (f x) = ψ x := congr(($hf x).1)
  obtain ⟨χ, k⟩ := hP.exists_glue fun n => s n • (hM.part (n + e) ∘ₗ f)
  refine ⟨χ, fun n x m => ?_, fun n x m => ?_⟩ <;> rw [k n x m, LinearMap.smul_apply, LinearMap.comp_apply]
  · exact zsmul_mem (hM.part_mem _ _) _
  · rw [map_zsmul, hD.map_part hM hN, hf, add_zero, hN.part_self (hψ m)]

theorem shift {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Module R (C k)] [∀ k, DifferentialGrading (C k)] (hP : IsDifferentialGraded R P) (hC : ∀ k, IsDifferentialGraded R (C k))
    (D : ∀ k, C k →ₗ[R] C (k + 1)) (hD : ∀ k, IsHom 0 (D k)) (ex : ∀ k x, D (k + 1) x = 0 → ∃ y, D k y = x)
    (V : ∀ k, C (k + 1) →ₗ[R] T) (deg : ∀ k : ℕ, Deg (-k) (V k)) (zero : ∀ x, V 0 (D 0 x) = 0)
    (leib : ∀ (k : ℕ) (n : ℤ), ∀ x ∈ DifferentialGrading.X n, V k (d x) = d (V k x) - ((n - k).negOnePow : ℤ) • V (k + 1) (D _ x))
    (k : ℕ) {e : ℤ} (ψ : P →ₗ[R] C (k + 1)) (hψ : IsHom e ψ) (cl : ∀ x, D _ (ψ x) = 0) : Htpy R (e - k) (fun x => V k (ψ x)) fun _ => 0 := by
  induction k generalizing e with
  | zero => exact .of_eq fun x => by obtain ⟨y, h⟩ := ex 0 _ (cl x); rw [← h, zero]
  | succ k ih =>
    obtain ⟨χ, dχ, hχ⟩ := lift hP (hC _) (hC _) (hD (k + 1)).deg hψ.deg (fun x => ex _ _ (cl x)) fun n => (n + e - k).negOnePow
    obtain ⟨ψ', h⟩ : ∃ ψ' : P →ₗ[R] C (k + 1), ∀ x, ψ' x = d (χ x) + χ (d x) :=
      ⟨⟨⟨fun x => d (χ x) + χ (d x), fun _ _ => by simp only [map_add]; abel⟩, by simp [hP.d_smul, (hC _).d_smul]⟩, fun _ => rfl⟩
    have a := ih (e := e - 1) ψ' ⟨fun n x m => by
        rw [h, ← add_sub_assoc]
        exact add_mem ((hC _).d_mem (dχ m)) (sub_add_eq_add_sub n 1 e ▸ dχ (hP.d_mem m)), by simp [h, hP.dd, (hC _).dd]⟩
      (hP.induct (fun n x m => by
        rw [h, map_add, ← (hD _).comm, hχ n x m, hχ _ _ (hP.d_mem m), map_zsmul, hψ.comm, show n + e - k = n - 1 + e - k + 1 by ring,
          Int.negOnePow_succ, Units.val_neg, neg_smul, neg_add_cancel]) (by simp +contextual))
    refine Htpy.trans ⟨V k ∘ₗ χ, ?_, hP.induct (fun n x m => ?_) fun x y p q => ?_⟩
      (show Htpy R _ (fun x => -V k (ψ' x)) _ from (a.neg.cast (by omega)).congr (by simp))
    · rw [show e - (k + 1 : ℕ) + 1 = e + -k by omega]
      exact (deg k).comp dχ
    · simp only [h, map_add, leib k _ _ (dχ m), hχ n x m, map_zsmul, smul_smul, Int.units_coe_mul_self, one_smul, LinearMap.comp_apply]
      abel
    · simp only [map_add] at p q ⊢
      linear_combination (norm := module) p + q

end ArtinAllFields.Cx.StandardResolution₂
