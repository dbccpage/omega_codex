import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {Γ A : Type} [Group Γ] [NormedCommRing A] [MulSemiringAction Γ A] (K : Subgroup Γ)
open Classical in
def normalisedCosetRep (q : Γ ⧸ K) : Γ := if q = ((1 : Γ) : Γ ⧸ K) then 1 else q.out
theorem mk_normalisedCosetRep (q : Γ ⧸ K) : ((normalisedCosetRep K q : Γ) : Γ ⧸ K) = q := by
  unfold normalisedCosetRep; split_ifs with h
  · exact h.symm
  · exact q.out_eq
theorem normalisedCosetRep_one : normalisedCosetRep K ((1 : Γ) : Γ ⧸ K) = 1 := by simp [normalisedCosetRep]
def cosetRepCocycle (q : Γ ⧸ K) (s : Γ) : Γ := (normalisedCosetRep K q)⁻¹ * s * normalisedCosetRep K (s⁻¹ • q)
theorem cosetRepCocycle_mem (q : Γ ⧸ K) (s : Γ) : cosetRepCocycle K q s ∈ K := by
  have h : ((s * normalisedCosetRep K (s⁻¹ • q) : Γ) : Γ ⧸ K) = q := by
    have : ((s * normalisedCosetRep K (s⁻¹ • q) : Γ) : Γ ⧸ K) = s • ((normalisedCosetRep K (s⁻¹ • q) : Γ) : Γ ⧸ K) := rfl
    rw [this, mk_normalisedCosetRep, smul_inv_smul]
  unfold cosetRepCocycle
  rw [mul_assoc, ← QuotientGroup.eq, h, mk_normalisedCosetRep]
theorem cosetRepCocycle_mul (q : Γ ⧸ K) (s t : Γ) : cosetRepCocycle K q (s * t) = cosetRepCocycle K q s * cosetRepCocycle K (s⁻¹ • q) t := by
  simp [cosetRepCocycle, mul_smul, mul_assoc]
theorem cosetRepCocycle_one (s : Γ) (hs : s ∈ K) : cosetRepCocycle K ((1 : Γ) : Γ ⧸ K) s = s := by
  have : s⁻¹ • ((1 : Γ) : Γ ⧸ K) = ((1 : Γ) : Γ ⧸ K) := by
    change ((s⁻¹ * 1 : Γ) : Γ ⧸ K) = _
    rw [QuotientGroup.eq]; simpa using hs
  simp [cosetRepCocycle, this, normalisedCosetRep_one]
theorem c_nrm (N : Subgroup Γ) (hN : N.Normal) (h : N ≤ K) (q : Γ ⧸ K) (s : Γ) (hs : s ∈ N) : cosetRepCocycle K q s ∈ N := by
  have h1 : (normalisedCosetRep K q)⁻¹ * s * normalisedCosetRep K q ∈ N := by simpa using hN.conj_mem s hs (normalisedCosetRep K q)⁻¹
  have : s⁻¹ • q = q := by
    conv_lhs => rw [← mk_normalisedCosetRep K q]
    conv_rhs => rw [← mk_normalisedCosetRep K q]
    change ((s⁻¹ * normalisedCosetRep K q : Γ) : Γ ⧸ K) = _
    rw [QuotientGroup.eq]; simpa [mul_assoc] using h h1
  rw [cosetRepCocycle, this]; exact h1
structure IsCosetIdempotentDecomposition (ε : A) : Prop where
  fin : K.FiniteIndex
  sq : ε * ε = ε
  fix : ∀ s ∈ K, s • ε = ε
  ort : ∀ s : Γ, s ∉ K → ε * s • ε = 0
  sep : ∀ x : A, (∀ s : Γ, s • ε * x = 0) → x = 0
def idempotentInduction (ε : A) (f : Γ → A) (s : Γ) : A := ∑ᶠ q : Γ ⧸ K, normalisedCosetRep K q • (ε * f (cosetRepCocycle K q s))
variable {K} {ε : A} (h : IsCosetIdempotentDecomposition K ε)
include h
theorem ext_of_idempotent_translates {x y : A} (e : ∀ q, normalisedCosetRep K q • ε * x = normalisedCosetRep K q • ε * y) : x = y := by
  refine sub_eq_zero.1 (h.sep _ fun s => ?_)
  have h1 : (normalisedCosetRep K (s : Γ ⧸ K))⁻¹ * s ∈ K := by rw [← QuotientGroup.eq, mk_normalisedCosetRep]
  have h2 : s • ε = normalisedCosetRep K (s : Γ ⧸ K) • ε := by
    conv_rhs => rw [← h.fix _ h1]
    rw [← mul_smul]; simp
  rw [h2, mul_sub, e, sub_self]
theorem translate_mul_idempotentInduction (f : Γ → A) (s : Γ) (q : Γ ⧸ K) : normalisedCosetRep K q • ε * idempotentInduction K ε f s = normalisedCosetRep K q • (ε * f (cosetRepCocycle K q s)) := by
  have := h.fin
  have := Fintype.ofFinite (Γ ⧸ K)
  rw [idempotentInduction, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_eq_single q]
  · rw [← smul_mul', ← mul_assoc, h.sq]
  · intro q' _ hq
    have h1 : (normalisedCosetRep K q)⁻¹ * normalisedCosetRep K q' ∉ K := by
      rw [← QuotientGroup.eq, mk_normalisedCosetRep, mk_normalisedCosetRep]; exact Ne.symm hq
    have h2 := congrArg (normalisedCosetRep K q • ·) (h.ort _ h1)
    simp only [smul_mul', ← mul_smul, mul_inv_cancel_left, smul_zero] at h2
    rw [smul_mul', ← mul_assoc, h2, zero_mul]
  · simp
theorem translate_mul_smul_idempotentInduction (f : Γ → A) (s t : Γ) (q : Γ ⧸ K) : normalisedCosetRep K q • ε * s • idempotentInduction K ε f t = normalisedCosetRep K q • (ε * cosetRepCocycle K q s • f (cosetRepCocycle K (s⁻¹ • q) t)) := by
  have h1 : s * normalisedCosetRep K (s⁻¹ • q) = normalisedCosetRep K q * cosetRepCocycle K q s := by simp [cosetRepCocycle, mul_assoc]
  have h2 := congrArg (s • ·) (translate_mul_idempotentInduction h f t (s⁻¹ • q))
  simp only [smul_mul', ← mul_smul, h1] at h2
  simp only [mul_smul, h.fix _ (cosetRepCocycle_mem K q s)] at h2
  rw [h2, smul_mul']
theorem mul_idempotentInduction_of_mem (f : Γ → A) (s : Γ) (hs : s ∈ K) : ε * idempotentInduction K ε f s = ε * f s := by
  simpa [normalisedCosetRep_one, cosetRepCocycle_one K s hs] using translate_mul_idempotentInduction h f s ((1 : Γ) : Γ ⧸ K)
theorem idempotentInduction_sub_fixed (f : Γ → A) (s : Γ) (a : A) (ha : ∀ g : Γ, g • a = a) : idempotentInduction K ε f s - a = idempotentInduction K ε (fun g => f g - a) s :=
  ext_of_idempotent_translates h fun q => by rw [mul_sub, translate_mul_idempotentInduction h, translate_mul_idempotentInduction h, mul_sub, smul_sub, smul_mul' _ ε a, ha]
theorem norm_idempotentInduction_le [IsUltrametricDist A] (iso : ∀ (g : Γ) (x : A), ‖g • x‖ = ‖x‖) (f : Γ → A) (s : Γ) (δ : ℝ) (hf : ∀ q, ‖ε * f (cosetRepCocycle K q s)‖ ≤ δ) : ‖idempotentInduction K ε f s‖ ≤ δ := by
  have := h.fin
  have := Fintype.ofFinite (Γ ⧸ K)
  rw [idempotentInduction, finsum_eq_sum_of_fintype]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hf ((1 : Γ) : Γ ⧸ K))) fun q _ => by rw [iso]; exact hf q
theorem smul_idempotentInduction_const (a : A) (ha : ∀ s ∈ K, ε * s • a = ε * a) (s : Γ) : s • idempotentInduction K ε (fun _ => a) 1 = idempotentInduction K ε (fun _ => a) 1 :=
  ext_of_idempotent_translates h fun q => by rw [translate_mul_smul_idempotentInduction h, translate_mul_idempotentInduction h, ha _ (cosetRepCocycle_mem K q s)]
theorem idempotentInduction_cocycle (k : Γ → A) (hk : ∀ s ∈ K, ∀ t ∈ K, k (s * t) = k s + s • k t) (s t : Γ) : idempotentInduction K ε k (s * t) = idempotentInduction K ε k s + s • idempotentInduction K ε k t :=
  ext_of_idempotent_translates h fun q => by rw [mul_add, translate_mul_smul_idempotentInduction h, translate_mul_idempotentInduction h, translate_mul_idempotentInduction h, cosetRepCocycle_mul, hk _ (cosetRepCocycle_mem ..) _ (cosetRepCocycle_mem ..), mul_add, smul_add]
theorem idempotentInduction_matrix_mul {n : ℕ} (u : Γ → Matrix (Fin n) (Fin n) A) (hu : ∀ s ∈ K, ∀ t ∈ K, u (s * t) = u s * (u t).map (s • ·)) (s t : Γ) :
    (Matrix.of fun i j => idempotentInduction K ε (u · i j) (s * t)) = (Matrix.of fun i j => idempotentInduction K ε (u · i j) s) * (Matrix.of fun i j => idempotentInduction K ε (u · i j) t).map (s • ·) := by
  ext i j
  refine ext_of_idempotent_translates h fun q => ?_
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [translate_mul_idempotentInduction h, cosetRepCocycle_mul, hu _ (cosetRepCocycle_mem ..) _ (cosetRepCocycle_mem ..), Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : normalisedCosetRep K q • ε = normalisedCosetRep K q • ε * normalisedCosetRep K q • ε := by rw [← smul_mul', h.sq]
  rw [h1, mul_mul_mul_comm, translate_mul_idempotentInduction h, translate_mul_smul_idempotentInduction h, ← smul_mul', mul_mul_mul_comm, h.sq, Matrix.map_apply]
theorem cn_of_invariant_approx [IsUltrametricDist A] (iso : ∀ (g : Γ) (x : A), ‖g • x‖ = ‖x‖) (he : ‖ε‖ ≤ 1) (𝒩 : Set (Subgroup Γ)) (f : Γ → A) (a : A) (ha : ∀ g : Γ, g • a = a)
    (hf : ∀ δ > 0, ∃ N ∈ 𝒩, N.Normal ∧ N ≤ K ∧ ∀ s ∈ N, ‖f s - a‖ ≤ δ) : IsContinuousAtOne 𝒩 (idempotentInduction K ε f) := by
  intro δ hδ
  obtain ⟨N, h1, h2, h3, h4⟩ := hf δ hδ
  have h5 : ∀ s ∈ N, ‖idempotentInduction K ε f s - a‖ ≤ δ := fun s hs => by
    rw [idempotentInduction_sub_fixed h f s a ha]
    refine norm_idempotentInduction_le h iso _ _ _ fun q => (norm_mul_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (h4 _ (c_nrm K N h2 h3 q s hs))
  refine ⟨N, h1, fun s hs => ?_⟩
  have : idempotentInduction K ε f s - idempotentInduction K ε f 1 = (idempotentInduction K ε f s - a) + -(idempotentInduction K ε f 1 - a) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h5 s hs) (by rw [norm_neg]; exact h5 1 N.one_mem))
end
end ProPGrothendieck.PadicSimpsonCocycles
