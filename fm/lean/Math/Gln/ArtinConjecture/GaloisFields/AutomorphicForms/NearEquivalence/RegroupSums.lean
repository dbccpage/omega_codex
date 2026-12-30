import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.nearT
open LocalCorrespondence Matrix

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem sum_single {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {n : ℕ}
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (i : ι) (b : Fin (d i) → ℂ) :
    ∑ k, j k *ᵥ (Pi.single (M := fun k => Fin (d k) → ℂ) i b) k = j i *ᵥ b := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

theorem sum_decomp {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {n : ℕ}
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) (y : Fin n → ℂ) :
    ∃ a : ∀ i, Fin (d i) → ℂ, y = ∑ i, j i *ᵥ a i := by
  have hy : y ∈ ⨆ i, LinearMap.range (j i).mulVecLin := h ▸ Submodule.mem_top
  induction hy using Submodule.iSup_induction' with
  | mem i y hy =>
    obtain ⟨b, rfl⟩ := hy
    exact ⟨Pi.single (M := fun k => Fin (d k) → ℂ) i b, by rw [sum_single]; rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by simp [ha, hb, Matrix.mulVec_add, Finset.sum_add_distrib]⟩

theorem mat_eq_of_span {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {n p : ℕ}
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    {A B : Matrix (Fin p) (Fin n) ℂ} (hAB : ∀ i, A * j i = B * j i) : A = B := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  obtain ⟨a, rfl⟩ := sum_decomp j h y
  simp only [Matrix.toLin'_apply, Matrix.mulVec_sum, Matrix.mulVec_mulVec, hAB]

theorem ext_exists {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {n p : ℕ} (hn : n = ∑ i, d i)
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    (M : ∀ i, Matrix (Fin p) (Fin (d i)) ℂ) : ∃ P : Matrix (Fin p) (Fin n) ℂ, ∀ i, P * j i = M i := by
  let L : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hL : ∀ a, L a = ∑ i, j i *ᵥ a i := by intro a; simp [L]
  have hsurj : Function.Surjective L := fun y => by
    obtain ⟨a, rfl⟩ := sum_decomp j h y
    exact ⟨a, hL a⟩
  have hdim : Module.finrank ℂ (∀ i, Fin (d i) → ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
    simp [Module.finrank_pi_fintype, hn]
  have hinj : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  let E := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  let Ml : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin p → ℂ) := ∑ i, (M i).mulVecLin ∘ₗ LinearMap.proj i
  refine ⟨LinearMap.toMatrix' (Ml ∘ₗ E.symm.toLinearMap), fun i => ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro b
  have hb : j i *ᵥ b = E (Pi.single (M := fun k => Fin (d k) → ℂ) i b) := by
    show _ = L _
    rw [hL, sum_single]
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hb,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  simp [Ml, sum_single]

theorem exists_matrix_mulVec_eq_bilinear {d m k l : ℕ} (t : (Fin d → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin k → ℂ) (hk : k = d * m)
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) (G : (Fin d → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) :
    ∃ J : Matrix (Fin l) (Fin k) ℂ, ∀ a b, J *ᵥ t a b = G a b := by
  let L := TensorProduct.lift t
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ b, by simp [L]⟩
  have hdim : Module.finrank ℂ ((Fin d → ℂ) ⊗[ℂ] (Fin m → ℂ)) = Module.finrank ℂ (Fin k → ℂ) := by
    simp [Module.finrank_tensorProduct, hk]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  let E := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  refine ⟨LinearMap.toMatrix' (TensorProduct.lift G ∘ₗ E.symm.toLinearMap), fun a b => ?_⟩
  have hab : t a b = E (a ⊗ₜ b) := (TensorProduct.lift.tmul a b).symm
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hab]
  simp

theorem mat_eq_pureTripleTensor {d m k p : ℕ} (t : (Fin d → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin k → ℂ)
    (hs : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤) {A B : Matrix (Fin p) (Fin k) ℂ}
    (h : ∀ a b, A *ᵥ t a b = B *ᵥ t a b) : A = B := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext_on hs ?_
  rintro c ⟨a, b, rfl⟩
  simp only [Matrix.toLin'_apply, h]

theorem isSum_tensor {x : LocalCorrespondence.LF} {ι : Type} [Fintype ι] [DecidableEq ι] {d e : ι → ℕ} {n m l : ℕ}
    {V : ∀ i, WD x (d i)} {U : WD x n} {C : WD x m} {T : WD x l} {Y : ∀ i, WD x (e i)}
    (hU : WD.IsSum V 0 U) (hT : U.IsTensorProductWD C T) (hY : ∀ i, (V i).IsTensorProductWD C (Y i)) : WD.IsSum Y 0 T := by
  obtain ⟨hn, j, hspan, hj⟩ := hU
  obtain ⟨hl, t, ht, htt⟩ := hT
  choose he ti hsi htti using hY
  have hj' : ∀ i, U.N * j i = j i * (V i).N ∧ ∀ w, U.ρ w * j i = j i * (V i).ρ w := by
    intro i
    refine ⟨(hj i).1, fun w => ?_⟩
    rw [(hj i).2 w]
    simp [nrm_zero]
  have hJ : ∀ i, ∃ J : Matrix (Fin l) (Fin (e i)) ℂ, ∀ a b, J *ᵥ ti i a b = t (j i *ᵥ a) b := fun i =>
    exists_matrix_mulVec_eq_bilinear (ti i) (he i) (hsi i) (t.compl₁₂ (j i).mulVecLin LinearMap.id)
  choose J hJ using hJ
  refine ⟨?_, J, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [hl, hn, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  · rw [eq_top_iff, ← ht, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    obtain ⟨a', rfl⟩ := sum_decomp j hspan a
    rw [map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← hJ]
    exact Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  · apply mat_eq_pureTripleTensor (ti i) (hsi i)
    intro a b
    rw [← Matrix.mulVec_mulVec, hJ, (htt _ _).1, ← Matrix.mulVec_mulVec, (htti i a b).1, Matrix.mulVec_add, hJ, hJ,
      Matrix.mulVec_mulVec, (hj' i).1, ← Matrix.mulVec_mulVec]
  · simp only [Pi.zero_apply, nrm_zero, one_smul]
    apply mat_eq_pureTripleTensor (ti i) (hsi i)
    intro a b
    rw [← Matrix.mulVec_mulVec, hJ, (htt _ _).2, ← Matrix.mulVec_mulVec, (htti i a b).2, hJ,
      Matrix.mulVec_mulVec, ((hj' i).2 w), ← Matrix.mulVec_mulVec]

theorem regroup {x : LocalCorrespondence.LF} {ι κ J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype J]
    [DecidableEq J] (eq : ι × J ≃ κ) {d : κ → ℕ} {V : ∀ k, WD x (d k)} {n : ℕ} {U : WD x n} (hU : WD.IsSum V 0 U)
    {dz : J → ℕ} {Z : ∀ j, WD x (dz j)} (hZ : ∀ j, WD.IsSum (fun i => V (eq (i, j))) 0 (Z j)) : WD.IsSum Z 0 U := by
  obtain ⟨hn, jU, hspan, hj⟩ := hU
  have hj' : ∀ k, U.N * jU k = jU k * (V k).N ∧ ∀ w, U.ρ w * jU k = jU k * (V k).ρ w := by
    intro k
    refine ⟨(hj k).1, fun w => ?_⟩
    rw [(hj k).2 w]
    simp [nrm_zero]
  choose hdz K hK hKj using hZ
  have hK' : ∀ j i, (Z j).N * K j i = K j i * (V (eq (i, j))).N ∧
      ∀ w, (Z j).ρ w * K j i = K j i * (V (eq (i, j))).ρ w := by
    intro j i
    refine ⟨(hKj j i).1, fun w => ?_⟩
    rw [(hKj j i).2 w]
    simp [nrm_zero]
  have hP : ∀ j, ∃ P : Matrix (Fin n) (Fin (dz j)) ℂ, ∀ i, P * K j i = jU (eq (i, j)) := fun j =>
    ext_exists (hdz j) (K j) (hK j) (fun i => jU (eq (i, j)))
  choose P hP using hP
  refine ⟨?_, P, ?_, fun j => ⟨?_, fun w => ?_⟩⟩
  · rw [hn, ← eq.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (hdz j).symm
  · rw [eq_top_iff, ← hspan]
    refine iSup_le fun k => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := eq.surjective k
    rw [← hP j i, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact le_trans (LinearMap.map_le_range) (le_iSup (fun j => LinearMap.range (P j).mulVecLin) j)
  · apply mat_eq_of_span (K j) (hK j)
    intro i
    rw [Matrix.mul_assoc, hP, (hj' _).1, Matrix.mul_assoc, (hK' j i).1, ← Matrix.mul_assoc, hP]
  · simp only [Pi.zero_apply, nrm_zero, one_smul]
    apply mat_eq_of_span (K j) (hK j)
    intro i
    rw [Matrix.mul_assoc, hP, (hj' _).2, Matrix.mul_assoc, (hK' j i).2, ← Matrix.mul_assoc, hP]

end ArtinGaloisProofs.nearT
