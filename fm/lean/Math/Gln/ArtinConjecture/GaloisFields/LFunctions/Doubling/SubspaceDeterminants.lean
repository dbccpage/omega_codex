import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.IrreducibleFiniteImage
set_option autoImplicit false
open Matrix LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.SubspaceDeterminants
variable {n : ℕ}

abbrev Stab (A : LocalCorrespondence.Mat n) (S : Submodule ℂ (Fin n → ℂ)) : Prop := ∀ a ∈ S, A.mulVecLin a ∈ S

lemma detOn_def {A : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : Stab A S) :
    detOn A S = LinearMap.det (A.mulVecLin.restrict h) := dif_pos h

lemma stab_smul {A : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : Stab A S) (c : ℂ) : Stab (c • A) S := fun a ha => by
  simpa [Matrix.smul_mulVec] using S.smul_mem c (h a ha)

lemma detOn_mul {A B : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (hA : Stab A S) (hB : Stab B S) :
    detOn A S * detOn B S = detOn (A * B) S := by
  have h : Stab (A * B) S := fun a ha => by
    simpa [Matrix.mulVec_mulVec] using hA _ (hB a ha)
  rw [detOn_def hA, detOn_def hB, detOn_def h, ← LinearMap.det_comp]
  congr 1
  exact LinearMap.ext fun a => Subtype.ext (by simp [Matrix.mulVec_mulVec])

lemma detOn_one (S : Submodule ℂ (Fin n → ℂ)) : detOn (1 : LocalCorrespondence.Mat n) S = 1 := by
  rw [detOn_def (A := 1) (S := S) fun a ha => by simpa using ha]
  have : (Matrix.mulVecLin (1 : LocalCorrespondence.Mat n)).restrict (p := S) (q := S) (fun a ha => by simpa using ha) = LinearMap.id :=
    LinearMap.ext fun a => Subtype.ext (by simp)
  rw [this, LinearMap.det_id]

lemma detOn_conj {A A' : LocalCorrespondence.Mat n} (X : GL (Fin n) ℂ) (h : A' * X.val = X.val * A) {S : Submodule ℂ (Fin n → ℂ)}
    (hA : Stab A S) : detOn A' (S.map X.val.mulVecLin) = detOn A S := by
  have hX : Function.Injective X.val.mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 X.isUnit
  have e : ∀ a, A'.mulVecLin (X.val.mulVecLin a) = X.val.mulVecLin (A.mulVecLin a) := fun a => by
    simp [Matrix.mulVec_mulVec, h]
  have hA' : Stab A' (S.map X.val.mulVecLin) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hA a ha, (e a).symm⟩
  rw [detOn_def hA, detOn_def hA', ← LinearMap.det_conj (A.mulVecLin.restrict hA)
    (Submodule.equivMapOfInjective _ hX S)]
  congr 1
  refine LinearMap.ext fun b => ?_
  obtain ⟨a, rfl⟩ := (Submodule.equivMapOfInjective _ hX S).surjective b
  refine Subtype.ext ?_
  simp [Matrix.mulVec_mulVec, h]

lemma det_split {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] V) (K : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] W) (hg : ∀ a, g (K a) = K (f a))
    (h1 : ∀ a ∈ LinearMap.ker K, f a ∈ LinearMap.ker K) (h2 : ∀ b ∈ LinearMap.range K, g b ∈ LinearMap.range K) :
    LinearMap.det f = LinearMap.det (f.restrict h1) * LinearMap.det (g.restrict h2) := by
  have h1' : LinearMap.ker K ≤ (LinearMap.ker K).comap f := h1
  rw [LinearMap.det_eq_det_mul_det (LinearMap.ker K) f h1', ← LinearMap.det_conj ((LinearMap.ker K).mapQ _ f h1')
    K.quotKerEquivRange]
  congr 2
  refine LinearMap.ext fun b => ?_
  obtain ⟨a, rfl⟩ := K.quotKerEquivRange.surjective b
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine Subtype.ext ?_
  simp [LinearMap.quotKerEquivRange_apply_mk, hg]

lemma detOn_split {M N : LocalCorrespondence.Mat n} {c : ℂ} (hN : N * M = c • (M * N)) {S : Submodule ℂ (Fin n → ℂ)} (hS : Stab M S) :
    detOn M S = detOn M (S ⊓ LinearMap.ker N.mulVecLin) * detOn (c • M) (S.map N.mulVecLin) := by
  have e : ∀ a, (c • M).mulVecLin (N.mulVecLin a) = N.mulVecLin (M.mulVecLin a) := fun a => by
    simp [Matrix.mulVec_mulVec, Matrix.smul_mulVec, hN]
  have s2 : Stab (c • M) (S.map N.mulVecLin) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hS a ha, (e a).symm⟩
  have s1 : Stab M (S ⊓ LinearMap.ker N.mulVecLin) := fun a ha => ⟨hS a ha.1, by
    show N.mulVecLin (M.mulVecLin a) = 0
    rw [← e, (show N.mulVecLin a = 0 from ha.2), map_zero]⟩
  set K := N.mulVecLin.comp S.subtype with hK
  have hr : LinearMap.range K = S.map N.mulVecLin := by rw [hK, LinearMap.range_comp, Submodule.range_subtype]
  have hk : (LinearMap.ker K).map S.subtype = S ⊓ LinearMap.ker N.mulVecLin := by
    ext a; constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
    · rintro ⟨ha, hb⟩; exact ⟨⟨a, ha⟩, hb, rfl⟩
  have h1 : ∀ a ∈ LinearMap.ker K, M.mulVecLin.restrict hS a ∈ LinearMap.ker K := fun a ha =>
    (s1 a.1 ⟨a.2, ha⟩).2
  rw [detOn_def hS, detOn_def s1, detOn_def s2, det_split (M.mulVecLin.restrict hS) K (c • M).mulVecLin
    (fun a => e a.1) h1 (by rw [hr]; exact s2)]
  congr 1
  · let g : ↥(LinearMap.ker K) →ₗ[ℂ] ↥(LinearMap.ker K) := (M.mulVecLin.restrict hS).restrict h1
    let E : ↥(LinearMap.ker K) ≃ₗ[ℂ] ↥(S ⊓ LinearMap.ker N.mulVecLin) :=
      (Submodule.equivMapOfInjective S.subtype S.injective_subtype (LinearMap.ker K)).trans (LinearEquiv.ofEq _ _ hk)
    show LinearMap.det (M := ↥(LinearMap.ker K)) (A := ℂ) g = _
    refine (LinearMap.det_conj (M := ↥(LinearMap.ker K)) (N := ↥(S ⊓ LinearMap.ker N.mulVecLin)) (A := ℂ) g E).symm.trans ?_
    congr 1
    refine LinearMap.ext fun b => ?_
    obtain ⟨a, rfl⟩ := E.surjective b
    refine Subtype.ext ?_
    show (E (g (E.symm (E a)))).1 = M *ᵥ (E a).1
    rw [E.symm_apply_apply]
    rfl
  · rw [← LinearMap.det_conj ((c • M).mulVecLin.restrict (p := LinearMap.range K) (q := LinearMap.range K)
      (by rw [hr]; exact s2)) (LinearEquiv.ofEq _ _ hr)]
    congr 1

lemma detOn_range {k : ℕ} {M : LocalCorrespondence.Mat n} {J : Matrix (Fin n) (Fin k) ℂ} {a : Matrix (Fin k) (Fin k) ℂ}
    (hJ : Function.Injective J.mulVecLin) (e : M * J = J * a) : detOn M (LinearMap.range J.mulVecLin) = a.det := by
  have e' : ∀ b, M.mulVecLin (J.mulVecLin b) = J.mulVecLin (a.mulVecLin b) := fun b => by
    simp [Matrix.mulVec_mulVec, e]
  have s : Stab M (LinearMap.range J.mulVecLin) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨_, (e' b).symm⟩
  rw [detOn_def s, show a.det = LinearMap.det a.mulVecLin from (LinearMap.det_toLin' a).symm,
    ← LinearMap.det_conj a.mulVecLin (LinearEquiv.ofInjective _ hJ)]
  congr 1
  refine LinearMap.ext fun b => ?_
  obtain ⟨b, rfl⟩ := (LinearEquiv.ofInjective _ hJ).surjective b
  refine Subtype.ext ?_
  simp [Matrix.mulVec_mulVec, e]

lemma detOn_transpose {A K : LocalCorrespondence.Mat n} {r : ℂ} (hr : r ≠ 0) (h : A * K = r • (K * A)) (c : ℂ) :
    detOn (c • Aᵀ) (LinearMap.range Kᵀ.mulVecLin) = detOn ((c / r) • A) (LinearMap.range K.mulVecLin) := by
  obtain ⟨k, J, H, hJ, hH, rfl⟩ : ∃ (k : ℕ) (J : Matrix (Fin n) (Fin k) ℂ) (H : Matrix (Fin k) (Fin n) ℂ),
      Function.Injective J.mulVecLin ∧ Function.Surjective H.mulVecLin ∧ K = J * H := by
    let e := (Module.finBasis ℂ (LinearMap.range K.mulVecLin)).equivFun
    refine ⟨_, LinearMap.toMatrix' ((LinearMap.range K.mulVecLin).subtype ∘ₗ e.symm.toLinearMap),
      LinearMap.toMatrix' (e.toLinearMap ∘ₗ K.mulVecLin.rangeRestrict), ?_, ?_, ?_⟩
    · show Function.Injective (Matrix.toLin' _)
      rw [Matrix.toLin'_toMatrix']
      exact (Submodule.subtype_injective _).comp e.symm.injective
    · show Function.Surjective (Matrix.toLin' _)
      rw [Matrix.toLin'_toMatrix']
      exact e.surjective.comp K.mulVecLin.surjective_rangeRestrict
    · apply Matrix.toLin'.injective
      refine LinearMap.ext fun a => ?_
      simp [Matrix.toLin'_mul]
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 hH
  obtain ⟨a, ha⟩ : ∃ a, a = r • (H * A * R) := ⟨_, rfl⟩
  have e1 : A * J = J * a := by
    have := congrArg (fun M => M * R) h
    simp only [Matrix.mul_assoc, Matrix.smul_mul, hR, Matrix.mul_one] at this
    rw [this, ha, Matrix.mul_smul, Matrix.mul_assoc]
  have e2 : H * A = r⁻¹ • (a * H) := by
    have : J * (a * H) = J * (r • (H * A)) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← e1, ← Matrix.mul_assoc J H A, Matrix.mul_assoc, h]
    have i : a * H = r • (H * A) := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => hJ ?_
      simpa [Matrix.mulVec_mulVec, Matrix.smul_mulVec] using congrFun (congrArg Matrix.mulVec this) v
    rw [i, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have e3 : (c • Aᵀ) * Hᵀ = Hᵀ * ((c / r) • a)ᵀ := by
    rw [Matrix.smul_mul, ← Matrix.transpose_mul, e2, ← Matrix.transpose_smul, ← Matrix.transpose_mul,
      Matrix.smul_mul, smul_smul, div_eq_mul_inv]
  have e4 : ((c / r) • A) * J = J * ((c / r) • a) := by rw [Matrix.smul_mul, e1, Matrix.mul_smul]
  have hHt : Function.Injective Hᵀ.mulVecLin := by
    intro u v huv
    have := congrArg Rᵀ.mulVecLin huv
    simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hR] using this
  have hJt : Function.Surjective Jᵀ.mulVecLin := by
    obtain ⟨L', hL'⟩ := LinearMap.exists_leftInverse_of_injective J.mulVecLin (LinearMap.ker_eq_bot.2 hJ)
    obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin k) (Fin n) ℂ, L * J = 1 := ⟨LinearMap.toMatrix' L', by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, Matrix.toLin'_apply']
      exact hL'⟩
    exact fun v => ⟨Lᵀ *ᵥ v, by
      show Jᵀ *ᵥ (Lᵀ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hL, Matrix.transpose_one, Matrix.one_mulVec]⟩
  have r1 : LinearMap.range (J * H).mulVecLin = LinearMap.range J.mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hH)]
  have r2 : LinearMap.range (J * H)ᵀ.mulVecLin = LinearMap.range Hᵀ.mulVecLin := by
    rw [Matrix.transpose_mul, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hJt)]
  rw [r1, r2, detOn_range hHt e3, detOn_range hJ e4, Matrix.det_transpose]

end ArtinGaloisProofs.SubspaceDeterminants
