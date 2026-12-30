import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv

namespace GeneralLinearForms.Proofs₂.CapelliIdentityExpansion
open GeneralLinearForms.ArchimedeanModels
variable {R : Type} [Ring R] {n : ℕ}

lemma nrm_ofFn (d X : Fin n → Fin n → R) (hd : ∀ i j k l, d i j * d k l = d k l * d i j) :
    ∀ (m : ℕ) (f : Fin m → Fin n) (D : R), nrm d X (List.ofFn f) D =
      ∑ k : Fin m → Fin n, (List.ofFn fun i => X (f i) (k i)).prod * ((List.ofFn fun i => d (k i) (f i)).prod * D) := by
  intro m
  induction m with
  | zero => intro f D; simp [nrm]
  | succ m ih =>
    intro f D
    rw [List.ofFn_succ, nrm, ← (Fin.consEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have hc : Commute (d k (f 0)) (List.ofFn fun i : Fin m => d (k' i) (f i.succ)).prod := by
      apply Commute.list_prod_right
      intro z hz
      rw [List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hd _ _ _ _
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
    rw [← mul_assoc _ (d k (f 0)) D, ← hc.eq]
    simp only [mul_assoc]

lemma sum_perm_prod_rows_eq_det {S : Type} [CommRing S] (y : Fin n → Fin n → S) (k : Fin n → Fin n) :
    ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => y (k b) (σ b)).prod =
      Matrix.det (Matrix.of fun b c => y (k b) c) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp [Fin.prod_univ_def, Units.smul_def]

lemma sum_perm_prod_columns_eq_det {S : Type} [CommRing S] (y : Fin n → Fin n → S) :
    ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => y (σ b) b).prod =
      Matrix.det (Matrix.of y) := by
  rw [Matrix.det_apply]
  simp [Fin.prod_univ_def, Units.smul_def]

lemma key {S : Type} [CommRing S] (φ : S →+* R) (y : Fin n → Fin n → S) (k : Fin n → Fin n) :
    ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => φ (y (k b) (σ b))).prod =
      φ (Matrix.det (Matrix.of fun b c => y (k b) c)) := by
  rw [← sum_perm_prod_rows_eq_det]
  simp [map_sum, map_zsmul, map_list_prod, List.map_map, Function.comp_def]

lemma keyC {S : Type} [CommRing S] (φ : S →+* R) (y : Fin n → Fin n → S) :
    columnDeterminant (fun a b => φ (y a b)) = φ (Matrix.det (Matrix.of y)) := by
  rw [← sum_perm_prod_columns_eq_det, columnDeterminant]
  simp [map_sum, map_zsmul, map_list_prod, List.map_map, Function.comp_def]

lemma lift (x : Fin n → Fin n → R) (hx : ∀ i j k l, x i j * x k l = x k l * x i j) :
    ∃ (S : Type) (_ : CommRing S) (φ : S →+* R) (y : Fin n → Fin n → S), ∀ i j, φ (y i j) = x i j := by
  let s : Set R := Set.range fun p : Fin n × Fin n => x p.1 p.2
  have hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact hx _ _ _ _
  exact ⟨Subring.closure s, Subring.closureCommRingOfComm (fun a ha b hb _ => hs a ha b hb), (Subring.closure s).subtype,
    fun i j => ⟨x i j, Subring.subset_closure ⟨(i, j), rfl⟩⟩, fun i j => rfl⟩

lemma sx (x : Fin n → Fin n → R) (hx : ∀ i j k l, x i j * x k l = x k l * x i j) (k : Fin n → Fin n) :
    (¬ Function.Injective k → ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => x (k b) (σ b)).prod = 0) ∧
    ∀ τ : Perm (Fin n), k = τ → ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => x (k b) (σ b)).prod
      = (τ.sign : ℤ) • columnDeterminant x := by
  obtain ⟨S, _, φ, y, hy⟩ := lift x hx
  have hx' : x = fun a b => φ (y a b) := by funext a b; exact (hy a b).symm
  subst hx'
  rw [key, keyC]
  constructor
  · intro hk
    simp only [Function.Injective, not_forall] at hk
    obtain ⟨a, b, hab, hne⟩ := hk
    rw [Matrix.det_zero_of_row_eq hne (by funext c; simp [hab]), map_zero]
  · rintro τ rfl
    have := Matrix.det_permute τ (Matrix.of y)
    have h2 : (Matrix.of fun b c => y (τ b) c) = (Matrix.of y).submatrix τ id := rfl
    rw [h2, this]
    simp [zsmul_eq_mul]

theorem main : NormalOrderedSumEqDetMulDet := by
  intro R _ n x d hW
  obtain ⟨hx, hd, -⟩ := hW
  have hf : List.finRange n = List.ofFn id := by simp [List.ofFn_eq_map]
  have h1 : ∀ σ : Perm (Fin n), nrm d (fun b k => x k (σ b)) (List.finRange n) 1 =
      ∑ k : Fin n → Fin n, ((List.finRange n).map fun b => x (k b) (σ b)).prod * ((List.finRange n).map fun b => d (k b) b).prod := by
    intro σ
    rw [hf, nrm_ofFn d _ hd]
    simp [List.ofFn_eq_map]
  simp only [h1, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← smul_mul_assoc, ← Finset.sum_mul]
  rw [show columnDeterminant d = ∑ σ : Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map fun b => d (σ b) b).prod from rfl, Finset.mul_sum]
  symm
  apply Fintype.sum_of_injective (fun τ : Perm (Fin n) => (τ : Fin n → Fin n)) DFunLike.coe_injective
  · intro k hk
    rw [(sx x hx k).1, zero_mul]
    intro hinj
    exact hk ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.1 hinj), rfl⟩
  · intro τ
    rw [(sx x hx _).2 τ rfl, smul_mul_assoc, mul_smul_comm]

end GeneralLinearForms.Proofs₂.CapelliIdentityExpansion
