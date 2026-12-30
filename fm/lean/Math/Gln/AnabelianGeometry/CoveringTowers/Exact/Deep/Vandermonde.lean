import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Socle

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module IsLocalRing

variable {k R H : Type*} [Field k] [CommRing R] [AddCommGroup H] [Module k H] [Module R H]
  {e : End k H} {σ : R ≃+* R}

theorem pow_apply_smul (he : ∀ (a : R) η, e (a • η) = σ a • e η) (j : ℕ) (a : R) (η : H) :
    (e ^ j) (a • η) = (σ ^ j) a • (e ^ j) η := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', End.mul_apply, ih, he]; rfl

variable (σ) in
def vandermonde (l : ℕ) (a : R) : R := (Matrix.vandermonde fun j : Fin l => (σ ^ j.1) a).det

variable [IsLocalRing R] [Algebra k R] [IsScalarTower k R H]

variable (σ) in
def IsAperiodic : Prop :=
  ∀ P : Ideal R, P.IsPrime → ¬ maximalIdeal R ≤ P → ∀ l : ℕ, ∃ a,
    ∀ i j : Fin l, i < j → (σ ^ j.1) a - (σ ^ i.1) a ∉ P

variable (he : ∀ (a : R) η, e (a • η) = σ a • e η)
include he

theorem vandermonde_smul_mem {l n : ℕ} {a : R} {f : Fin l → H} (hf : ∀ i, e (f i) = f i)
    (h : ∑ i, a ^ i.1 • f i ∈ socle k R H n) (i : Fin l) :
    vandermonde σ l a • f i ∈ socle k R H n := by
  let M := Matrix.vandermonde fun j : Fin l => (σ ^ j.1) a
  have hM (j : Fin l) : ∑ i, M j i • f i ∈ socle k R H n := by
    have hj (i) : (e ^ j.1) (f i) = f i := by rw [End.pow_apply, Function.iterate_fixed (hf i)]
    simpa only [map_sum, pow_apply_smul he, hj, map_pow, M, Matrix.vandermonde_apply]
      using apply_mem_socle (pow_apply_smul he j) h
  convert sum_mem (t := .univ) fun j _ => smul_mem_socle (M.adjugate i j) (hM j)
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul]
  simp [Matrix.one_apply, vandermonde, M]

theorem finrank_le_of_vandermonde (l n : ℕ) (a : R) {V A : Submodule k H} [FiniteDimensional k A]
    (hV : ∀ η ∈ V, e η = η ∧ ∀ a : R, a • η ∈ A) :
    ∃ V' ≤ V, (∀ η ∈ V', vandermonde σ l a • η ∈ socle k R H n) ∧
      l * finrank k V + finrank k ↥(A ⊓ socle k R H n) ≤ l * finrank k V' + finrank k A := by
  have : FiniteDimensional k V :=
    Submodule.finiteDimensional_of_le (S₂ := A) fun η h => by simpa using (hV η h).2 1
  let K := (socle k R H n).comap (Algebra.lsmul k k H (vandermonde σ l a) ∘ₗ V.subtype)
  refine ⟨K.map V.subtype, Submodule.map_subtype_le _ _, by rintro _ ⟨η, h, rfl⟩; exact h, ?_⟩
  obtain ⟨C, hC⟩ := K.exists_isCompl
  let F : (Fin l → C) →ₗ[k] H :=
    ∑ i, Algebra.lsmul k k H (a ^ i.1) ∘ₗ V.subtype ∘ₗ C.subtype ∘ₗ .proj i
  have hF (f) : F f = ∑ i, a ^ i.1 • (f i).1.1 := LinearMap.sum_apply _ _ _
  have hinj : Function.Injective ((socle k R H n).mkQ ∘ₗ F) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => funext fun i => Subtype.ext ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hF] at hf
    exact Submodule.disjoint_def.1 hC.disjoint _
      (vandermonde_smul_mem he (fun i => (hV _ (f i).1.2).1) hf i) (f i).2
  have hle : LinearMap.range ((socle k R H n).mkQ ∘ₗ F) ≤ A.map (socle k R H n).mkQ := by
    rintro _ ⟨f, rfl⟩
    exact ⟨F f, hF f ▸ sum_mem fun i _ => (hV _ (f i).1.2).2 _, rfl⟩
  have h₁ := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_pi_fintype, Fin.sum_const, smul_eq_mul] at h₁
  rw [Submodule.finrank_map_subtype_eq, ← Submodule.finrank_add_eq_of_isCompl hC,
    ← finrank_inf_ker_add_finrank_map A (socle k R H n).mkQ, Submodule.ker_mkQ]
  linarith

theorem exists_mul_finrank_le [IsNoetherianRing R] [∀ n, FiniteDimensional k (socle k R H n)]
    (hσ : IsAperiodic σ) (I : Ideal R) (l : ℕ) :
    ∃ D : ℕ, ∀ (n : ℕ) (V A : Submodule k H) [FiniteDimensional k A],
      (∀ η ∈ V, e η = η ∧ ∀ a : R, a • η ∈ A) → (∀ η ∈ V, ∀ a ∈ I, a • η ∈ socle k R H n) →
      l * finrank k V + finrank k ↥(A ⊓ socle k R H n) ≤
        l * finrank k ↥(V ⊓ socle k R H (n + D)) + finrank k A := by
  induction I using IsNoetherian.induction generalizing l with | _ I ih
  by_cases hI : maximalIdeal R ≤ Ideal.radical I
  · obtain ⟨D, hD⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI (IsNoetherian.noetherian _)
    refine ⟨D, fun n V A _ _ h => add_le_add ?_ (Submodule.finrank_mono inf_le_left)⟩
    rw [inf_of_le_left fun η hη => mem_socle_add.2 fun a ha => h η hη a (hD ha)]
  rw [Ideal.radical_eq_sInf, le_sInf_iff] at hI
  push Not at hI
  obtain ⟨P, ⟨hIP, hP⟩, hmP⟩ := hI
  obtain ⟨a, ha⟩ := hσ P hP hmP (2 * l)
  have hv : vandermonde σ (2 * l) a ∉ P := by
    simpa only [vandermonde, Matrix.det_vandermonde, Ideal.IsPrime.prod_mem_iff, Finset.mem_univ,
      true_and, Finset.mem_Ioi, not_exists, not_and] using ha
  obtain ⟨D, hD⟩ := ih _ (Submodule.lt_sup_iff_notMem.2 fun h => hv (hIP h)) (2 * l)
  refine ⟨D, fun n V A _ hV hIV => ?_⟩
  obtain ⟨V', hle, hV', h₁⟩ := finrank_le_of_vandermonde he (2 * l) n a hV
  have h₂ := hD n V' A (fun η h => hV η (hle h)) fun η hη b hb => by
    obtain ⟨b, hbI, _, hc, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [add_smul, smul_assoc]
    exact add_mem (hIV η (hle hη) b hbI) (smul_mem_socle c (hV' η hη))
  have h₃ := Nat.mul_le_mul_left l (Submodule.finrank_mono (inf_le_inf_right (socle k R H (n + D)) hle))
  linarith

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
