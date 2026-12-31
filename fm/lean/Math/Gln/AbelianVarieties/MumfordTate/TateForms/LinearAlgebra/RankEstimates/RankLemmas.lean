import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Matrix Fintype
open scoped Kronecker

noncomputable section
namespace MumfordTateTateForms.N
variable {ι κ μ ν β k : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype β]

section
variable [Field k]

theorem finrank_eq_finrank_map_add_finrank_inf_ker {V V' : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup V'] [Module k V'] (p : Submodule k V) (f : V →ₗ[k] V') :
    Module.finrank k p = Module.finrank k (p.map f) + Module.finrank k ↥(p ⊓ LinearMap.ker f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict] at h
  have h2 : Module.finrank k (LinearMap.ker (f.domRestrict p)) =
      Module.finrank k ↥(p ⊓ LinearMap.ker f) := by
    rw [← Submodule.finrank_map_subtype_eq p, LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  omega

theorem exists_rank_factorization (A : Matrix κ ι k) : ∃ (r : ℕ) (C : Matrix κ (Fin r) k) (D : Matrix (Fin r) ι k)
    (L : Matrix (Fin r) κ k) (R : Matrix ι (Fin r) k),
    A = C * D ∧ L * C = 1 ∧ D * R = 1 ∧ r = A.rank := by
  classical
  have hp : Module.finrank k (LinearMap.range A.mulVecLin) = Module.finrank k (Fin A.rank → k) := by
    rw [Module.finrank_fin_fun]; rfl
  let e : LinearMap.range A.mulVecLin ≃ₗ[k] (Fin A.rank → k) := LinearEquiv.ofFinrankEq _ _ hp
  let c : (Fin A.rank → k) →ₗ[k] (κ → k) := (LinearMap.range A.mulVecLin).subtype ∘ₗ e.symm.toLinearMap
  let d : (ι → k) →ₗ[k] (Fin A.rank → k) := e.toLinearMap ∘ₗ A.mulVecLin.rangeRestrict
  have hc : LinearMap.ker c = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (LinearMap.range A.mulVecLin).injective_subtype.comp e.symm.injective
  have hd : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact e.surjective.comp A.mulVecLin.surjective_rangeRestrict
  obtain ⟨l, hl⟩ := c.exists_leftInverse_of_injective hc
  obtain ⟨r, hr⟩ := d.exists_rightInverse_of_surjective hd
  refine ⟨A.rank, LinearMap.toMatrix' c, LinearMap.toMatrix' d, LinearMap.toMatrix' l,
    LinearMap.toMatrix' r, ?_, ?_, ?_, rfl⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ d = A.mulVecLin := LinearMap.ext fun v => by simp [c, d]
    rw [this, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

theorem matrix_rank_smul_le (c : k) (A : Matrix κ ι k) : (c • A).rank ≤ A.rank := by
  unfold Matrix.rank
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ c (LinearMap.mem_range_self _ v)

theorem rk_add (A B : Matrix κ ι k) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  simp only [Matrix.mulVecLin_apply, Matrix.add_mulVec]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)
theorem rk_neg (A : Matrix κ ι k) : (-A).rank = A.rank := by
  refine le_antisymm ?_ ?_
  · simpa using matrix_rank_smul_le (-1 : k) A
  · simpa using matrix_rank_smul_le (-1 : k) (-A)
theorem rk_smul (c : k) (A : Matrix κ ι k) : (c • A).rank ≤ A.rank := matrix_rank_smul_le c A
theorem sylvester_rank_inequality (A : Matrix μ κ k) (B : Matrix κ ι k) : A.rank + B.rank ≤ (A * B).rank + card κ := by
  have h1 := finrank_eq_finrank_map_add_finrank_inf_ker (LinearMap.range B.mulVecLin) A.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h3 : (LinearMap.range B.mulVecLin).map A.mulVecLin = LinearMap.range (A * B).mulVecLin := by
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  have h4 := Submodule.finrank_mono
    (inf_le_right : LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin ≤ LinearMap.ker A.mulVecLin)
  have h5 : Module.finrank k (κ → k) = card κ := Module.finrank_fintype_fun_eq_card k
  rw [h3] at h1
  have eA : A.rank = Module.finrank k (LinearMap.range A.mulVecLin) := rfl
  have eB : B.rank = Module.finrank k (LinearMap.range B.mulVecLin) := rfl
  have eAB : (A * B).rank = Module.finrank k (LinearMap.range (A * B).mulVecLin) := rfl
  omega
theorem rk_kron (A : Matrix κ ι k) (B : Matrix μ ν k) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  obtain ⟨r, C, D, L, R, rfl, hLC, hDR, hr⟩ := exists_rank_factorization A
  obtain ⟨r', C', D', L', R', rfl, hLC', hDR', hr'⟩ := exists_rank_factorization B
  rw [← hr, ← hr']
  apply le_antisymm
  · rw [Matrix.mul_kronecker_mul]
    refine (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans ?_)
    simp
  · have h : (L ⊗ₖ L') * ((C * D) ⊗ₖ (C' * D')) * (R ⊗ₖ R') = 1 := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc L C D, hLC,
        Matrix.one_mul, hDR, ← Matrix.mul_assoc L' C' D', hLC', Matrix.one_mul, hDR',
        Matrix.one_kronecker_one]
    calc r * r' = (1 : Matrix (Fin r × Fin r') (Fin r × Fin r') k).rank := by
          rw [Matrix.rank_one]; simp
      _ ≤ _ := by
          rw [← h]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
theorem rk_map {k' : Type} [Field k'] (f : k →+* k') (A : Matrix κ ι k) : (A.map f).rank = A.rank := by
  obtain ⟨r, C, D, L, R, rfl, hLC, hDR, hr⟩ := exists_rank_factorization A
  rw [← hr, Matrix.map_mul]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height _).trans (by simp))
  · have h0 : L * (C * D) * R = 1 := by rw [← Matrix.mul_assoc L C D, hLC, Matrix.one_mul, hDR]
    have h : L.map f * (C.map f * D.map f) * R.map f = 1 := by
      have := congrArg (fun X => X.map f) h0
      simpa [Matrix.map_mul] using this
    calc r = (1 : Matrix (Fin r) (Fin r) k').rank := by rw [Matrix.rank_one]; simp
      _ ≤ _ := by
          rw [← h]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
theorem exists_quasiInverse_rank_le [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι k) :
    ∃ B : Matrix ι κ k, (B * A - 1).rank + A.rank ≤ card ι ∧ (A * B - 1).rank + A.rank ≤ card κ := by
  obtain ⟨r, C, D, L, R, rfl, hLC, hDR, -⟩ := exists_rank_factorization A
  have e : C * D * (R * L * (C * D)) = C * D := by
    rw [show C * D * (R * L * (C * D)) = C * (D * R) * (L * C) * D by simp only [Matrix.mul_assoc],
      hDR, hLC, Matrix.mul_one, Matrix.mul_one]
  refine ⟨R * L, ?_, ?_⟩
  · have h : C * D * (R * L * (C * D) - 1) = 0 := by rw [Matrix.mul_sub, e, Matrix.mul_one, sub_self]
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
    omega
  · have h : (C * D * (R * L) - 1) * (C * D) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (C * D), e, sub_self]
    have := Matrix.rank_add_rank_le_card_of_mul_eq_zero h
    omega
theorem rank_functionMatrix_of_injective {e : ι → κ} (h : Function.Injective e) : (mx k e).rank = card ι := by
  classical
  apply le_antisymm (Matrix.rank_le_card_width _)
  have h1 : (mx k e)ᵀ * mx k e = 1 := by
    ext b b'
    simp only [mx, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_ite, ite_mul,
      one_mul, zero_mul, mul_zero]
    simp [h.eq_iff, eq_comm]
  calc card ι = (1 : Matrix ι ι k).rank := (Matrix.rank_one).symm
    _ ≤ _ := by rw [← h1]; exact Matrix.rank_mul_le_right _ _
theorem rk_cols (A : Matrix κ ι k) (s : Finset ι) (h : ∀ a, ∀ b ∉ s, A a b = 0) : A.rank ≤ s.card := by
  rw [← Matrix.rank_transpose]
  refine Matrix.rank_le_card_of_support_subset _ s ?_
  intro b hb
  by_contra hbs
  apply hb
  funext a
  exact h a b hbs

theorem matrix_rank_sub_le_add (A B : Matrix κ ι k) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  refine (rk_add _ _).trans ?_
  rw [rk_neg]

def LowDegreeTruncation (d : ι → ℕ) (c : ℕ) : (ι → k) →ₗ[k] (ι → k) :=
  LinearMap.pi fun b => if d b < c then LinearMap.proj b else 0
def DegreeProjection (d : ι → ℕ) (c : ℕ) : (ι → k) →ₗ[k] (ι → k) :=
  LinearMap.pi fun b => if d b = c then LinearMap.proj b else 0

theorem lowDegreeTruncation_apply (d : ι → ℕ) (c : ℕ) (v : ι → k) (b : ι) :
    LowDegreeTruncation d c v b = if d b < c then v b else 0 := by
  simp only [LowDegreeTruncation, LinearMap.pi_apply]; split_ifs <;> simp
theorem degreeProjection_apply (d : ι → ℕ) (c : ℕ) (v : ι → k) (b : ι) :
    DegreeProjection d c v b = if d b = c then v b else 0 := by
  simp only [DegreeProjection, LinearMap.pi_apply]; split_ifs <;> simp
theorem mem_ker_lowDegreeTruncation (d : ι → ℕ) (c : ℕ) (v : ι → k) :
    v ∈ LinearMap.ker (LowDegreeTruncation d c) ↔ ∀ b, d b < c → v b = 0 := by
  simp only [LinearMap.mem_ker, funext_iff, lowDegreeTruncation_apply, Pi.zero_apply, ite_eq_right_iff]
theorem mem_ker_degreeProjection (d : ι → ℕ) (c : ℕ) (v : ι → k) :
    v ∈ LinearMap.ker (DegreeProjection d c) ↔ ∀ b, d b = c → v b = 0 := by
  simp only [LinearMap.mem_ker, funext_iff, degreeProjection_apply, Pi.zero_apply, ite_eq_right_iff]

def DegreeFilteredKernel (T : Matrix κ ι k) (d : ι → ℕ) (c : ℕ) : Submodule k (ι → k) :=
  LinearMap.ker T.mulVecLin ⊓ LinearMap.ker (LowDegreeTruncation d c)

theorem degreeFilteredKernel_inf_ker_degreeProjection (T : Matrix κ ι k) (d : ι → ℕ) (c : ℕ) :
    DegreeFilteredKernel T d c ⊓ LinearMap.ker (DegreeProjection (k := k) d c) = DegreeFilteredKernel T d (c + 1) := by
  unfold DegreeFilteredKernel
  rw [inf_assoc]
  congr 1
  ext v
  simp only [Submodule.mem_inf, mem_ker_lowDegreeTruncation, mem_ker_degreeProjection]
  constructor
  · rintro ⟨h1, h2⟩ b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
    · exact h1 b hb
    · exact h2 b hb
  · intro h1
    exact ⟨fun b hb => h1 b (by omega), fun b hb => h1 b (by omega)⟩

theorem map_degreeFilteredKernel_le_of_triangular {d' : κ → ℕ} {d : ι → ℕ} {t t₀ : Matrix κ ι k} (h : Tri d' d t t₀) (c : ℕ) :
    (DegreeFilteredKernel t d c).map (DegreeProjection d c) ≤ (DegreeFilteredKernel t₀ d c).map (DegreeProjection d c) := by
  rintro _ ⟨v, hv, rfl⟩
  have hv1 : t *ᵥ v = 0 := by
    have h1 : v ∈ LinearMap.ker t.mulVecLin := hv.1
    rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h1
  have hv2 := (mem_ker_lowDegreeTruncation d c v).1 (hv.2 : v ∈ LinearMap.ker (LowDegreeTruncation d c))
  refine ⟨DegreeProjection d c v, ⟨?_, ?_⟩, ?_⟩
  · show DegreeProjection d c v ∈ LinearMap.ker t₀.mulVecLin
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext a
    have hta := congrFun hv1 a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hta ⊢
    by_cases ha : d' a = c
    · rw [← hta]
      apply Finset.sum_congr rfl
      intro b _
      rw [degreeProjection_apply, (h a b).2]
      rcases lt_trichotomy (d b) c with hb | hb | hb
      · simp [hv2 b hb, hb.ne]
      · simp [hb, ha]
      · have := (h a b).1 (by omega)
        simp [this, hb.ne']
    · apply Finset.sum_eq_zero
      intro b _
      rw [degreeProjection_apply, (h a b).2]
      by_cases hb : d b = c
      · simp [hb, ha]
      · simp [hb]
  · show DegreeProjection d c v ∈ LinearMap.ker (LowDegreeTruncation d c)
    rw [mem_ker_lowDegreeTruncation]
    intro b hb
    simp [degreeProjection_apply, Nat.ne_of_lt hb]
  · funext b
    simp only [degreeProjection_apply]
    split_ifs <;> rfl

theorem rk_tri {d' : κ → ℕ} {d : ι → ℕ} {t t₀ : Matrix κ ι k} (h : Tri d' d t t₀) : t₀.rank ≤ t.rank := by
  have hind : ∀ n c, (∀ b, d b < c + n) →
      Module.finrank k (DegreeFilteredKernel t d c) ≤ Module.finrank k (DegreeFilteredKernel t₀ d c) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      have hb : DegreeFilteredKernel t d c = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        funext b
        exact (mem_ker_lowDegreeTruncation d c v).1 hv.2 b (by simpa using hc b)
      rw [hb, finrank_bot]
      exact Nat.zero_le _
    | succ n ih =>
      intro c hc
      have e1 := finrank_eq_finrank_map_add_finrank_inf_ker (DegreeFilteredKernel t d c) (DegreeProjection d c)
      have e2 := finrank_eq_finrank_map_add_finrank_inf_ker (DegreeFilteredKernel t₀ d c) (DegreeProjection d c)
      rw [degreeFilteredKernel_inf_ker_degreeProjection] at e1 e2
      have h3 := ih (c + 1) (fun b => by have := hc b; omega)
      have h4 := Submodule.finrank_mono (map_degreeFilteredKernel_le_of_triangular h c)
      omega
  have h0 := hind (Finset.univ.sup d + 1) 0 (fun b => by
    have := Finset.le_sup (f := d) (Finset.mem_univ b); omega)
  have eK : DegreeFilteredKernel t d 0 = LinearMap.ker t.mulVecLin :=
    inf_eq_left.2 (fun v _ => (mem_ker_lowDegreeTruncation d 0 v).2 (fun b hb => absurd hb (Nat.not_lt_zero _)))
  have hZ : DegreeFilteredKernel t₀ d 0 ≤ LinearMap.ker t₀.mulVecLin := inf_le_left
  have r1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker t₀.mulVecLin
  have m := Submodule.finrank_mono hZ
  rw [eK] at h0
  have e1 : t.rank = Module.finrank k (LinearMap.range t.mulVecLin) := rfl
  have e2 : t₀.rank = Module.finrank k (LinearMap.range t₀.mulVecLin) := rfl
  omega
theorem sol_unique {E E' : ℝ} {P : Matrix κ β k} {T : Matrix β β k} {Q : Matrix β ι k} {θ θ' : Matrix κ ι k}
    (h : Sol E P T Q θ) (h' : Sol E' P T Q θ') : ((θ - θ').rank : ℝ) ≤ 3 * E + 2 * E' := by
  obtain ⟨hT, W, hW1, hW2⟩ := h
  obtain ⟨-, W', hW1', hW2'⟩ := h'
  have e1 : θ - θ' = (θ - P * W) - (θ' - P * W') + P * (W - W') := by rw [Matrix.mul_sub]; abel
  have e2 : T * (W - W') = (T * W - Q) - (T * W' - Q) := by rw [Matrix.mul_sub]; abel
  have r1 : (θ - θ').rank ≤ (θ - P * W).rank + (θ' - P * W').rank + (W - W').rank := by
    rw [e1]
    have a1 := rk_add ((θ - P * W) - (θ' - P * W')) (P * (W - W'))
    have a2 := matrix_rank_sub_le_add (θ - P * W) (θ' - P * W')
    have a3 := Matrix.rank_mul_le_right P (W - W')
    omega
  have r2 : (T * (W - W')).rank ≤ (T * W - Q).rank + (T * W' - Q).rank := by
    rw [e2]; exact matrix_rank_sub_le_add _ _
  have r3 := sylvester_rank_inequality T (W - W')
  have r1' : ((θ - θ').rank : ℝ) ≤ (θ - P * W).rank + (θ' - P * W').rank + (W - W').rank := by
    exact_mod_cast r1
  have r2' : ((T * (W - W')).rank : ℝ) ≤ (T * W - Q).rank + (T * W' - Q).rank := by exact_mod_cast r2
  have r3' : (T.rank : ℝ) + (W - W').rank ≤ (T * (W - W')).rank + card β := by exact_mod_cast r3
  linarith
end
section
variable {R : Type} [CommRing R]
theorem functionMatrix_mul_functionMatrix (e : κ → μ) (f : ι → κ) : mx R e * mx R f = mx R (e ∘ f) := by
  ext a b
  simp only [mx, Matrix.mul_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f b)]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem functionMatrix_id [DecidableEq ι] : mx R (id : ι → ι) = 1 := by
  ext a b
  simp only [mx, Matrix.one_apply, id]
  split_ifs <;> simp_all
theorem functionMatrix_kronecker (e : ι → κ) (f : ν → μ) : mx R e ⊗ₖ mx R f = mx R (Prod.map e f) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [mx, Matrix.kroneckerMap_apply, Prod.map_apply]
  split_ifs <;> simp_all
theorem map_functionMatrix {R' : Type} [CommRing R'] (f : R →+* R') (e : ι → κ) : (mx R e).map f = mx R' e := by
  ext a b
  simp only [mx, Matrix.map_apply]
  split_ifs <;> simp
theorem mul_functionMatrix (A : Matrix μ κ R) (e : ι → κ) : A * mx R e = A.submatrix id e := by
  ext a b
  simp only [mx, Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (e b)]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h
theorem indexMatrix_equiv_mul_eq_submatrix (e : κ ≃ μ) (A : Matrix κ ι R) : mx R e * A = A.submatrix e.symm id := by
  ext a b
  simp only [mx, Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (e.symm a)]
  · simp
  · intro c _ hc
    have : a ≠ e c := fun h' => hc (by simp [h'])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h
end

end MumfordTateTateForms.N
