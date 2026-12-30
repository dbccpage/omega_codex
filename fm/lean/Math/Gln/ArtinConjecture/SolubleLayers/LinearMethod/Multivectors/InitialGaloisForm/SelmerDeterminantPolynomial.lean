import Mathlib
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Matrix Function
variable {C n β : Type} {a : β → Type} [Field C] [Fintype n] [DecidableEq n] [Fintype β] [DecidableEq β] [∀ b, Fintype (a b)]
  [∀ b, DecidableEq (a b)]

theorem det_blocks (M : ∀ b, Matrix (a b) (a b) C) : (blockDiagonal' M).det = ∏ b, (M b).det := by
  let _ : LinearOrder β := .lift' _ (Fintype.equivFin β).injective
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype b).symm]
  congr 1; ext i j; exact blockDiagonal'_apply_eq M b i j

variable (n a) in
def rowEquiv : (n ⊕ Sigma a) ⊕ Sigma a ≃ n ⊕ Σ b, a b ⊕ a b := (Equiv.sumAssoc ..).trans (.sumCongr (.refl _) (Equiv.sigmaSumDistrib a a).symm)

variable (B : Matrix n (n ⊕ Sigma a) C) (U V : ∀ b, Matrix (a b ⊕ a b) (n ⊕ Sigma a) C) (X : ∀ b, Matrix (a b ⊕ a b) (a b) C)

def SelmerBlockDeterminant : C := ((fromBlocks B 0 (.of fun j : Σ b, a b ⊕ a b => U j.1 j.2) (blockDiagonal' X)).submatrix (rowEquiv n a) id).det

theorem exists_alt : ∃ (w : ((Σ b, a b ⊕ a b) → C) [⋀^Sigma a]→ₗ[C] C) (i : ∀ b, (a b ⊕ a b → C) →ₗ[C] (Σ b, a b ⊕ a b) → C),
    ∀ X, SelmerBlockDeterminant B U X = w fun k => i k.1 (X k.1 · k.2) := by
  let d : ((n ⊕ Σ b, a b ⊕ a b) → C) [⋀^(n ⊕ Sigma a) ⊕ Sigma a]→ₗ[C] C := detRowAlternating.compLinearMap (.funLeft C C (rowEquiv n a))
  let w : _ [⋀^Sigma a]→ₗ[C] C := ⟨d.toMultilinearMap.currySum fun c => Sum.elim (B · c) fun j => U j.1 j.2 c,
    fun x i j e ne => d.map_eq_zero_of_eq _ (i := .inr i) (j := .inr j) e (by simpa)⟩
  refine ⟨w.compLinearMap (.pi (Sum.elim 0 .proj)), fun b => .pi fun j => .proj j.2 ∘ₗ .proj j.1 ∘ₗ .single C (fun b => a b ⊕ a b → C) b,
    fun X => (det_transpose _).symm.trans (congrArg det (funext₂ fun c j => ?_))⟩
  simp only [transpose_apply, submatrix_apply, LinearMap.funLeft_apply, id]
  rcases c with c | ⟨b, c⟩ <;> rcases rowEquiv n a j with j | ⟨b', j⟩ <;> try rfl
  rcases eq_or_ne b' b with rfl | h
  · simp
  · simp [blockDiagonal'_apply_ne _ _ _ h, h]

theorem Xi_mul (N : ∀ b, Matrix (a b ⊕ a b) (a b ⊕ a b) C) (h : ∀ x, B *ᵥ x = 0 → ∀ b, U b *ᵥ x = N b *ᵥ V b *ᵥ x) :
    SelmerBlockDeterminant B U (fun b => N b * X b) = (∏ b, (N b).det) * SelmerBlockDeterminant B V X := by
  have (j : Σ b, a b ⊕ a b) := mem_span_of_iInf_ker_le_ker (L := fun i => LinearMap.proj i ∘ₗ B.mulVecLin)
    (K := LinearMap.proj j.2 ∘ₗ (U j.1 - N j.1 * V j.1).mulVecLin) fun x k => by
      simp [sub_mulVec, h x (funext (by simpa using k))]
  simp only [Submodule.mem_span_range_iff_exists_fun] at this
  choose P hP using this
  have d := det_fromBlocks_zero₁₂ (1 : Matrix n n C) (.of P) (blockDiagonal' N)
  rw [det_one, one_mul, det_blocks] at d
  rw [← d, ← det_submatrix_equiv_self (rowEquiv n a), SelmerBlockDeterminant, SelmerBlockDeterminant, ← det_mul, submatrix_mul_equiv, fromBlocks_multiply]
  congr 3 <;> try simp
  ext ⟨b, j⟩ c
  have e : ∑ i, P ⟨b, j⟩ i * B i c = U b j c - (N b * V b) j c := by
    simpa [-mulVecLin_mul] using congr($(hP ⟨b, j⟩) (Pi.single c 1))
  simp only [Matrix.add_apply, mul_apply, of_apply, e, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single b fun b' h => by simp [blockDiagonal'_apply_ne _ _ _ h.symm]]; simp

theorem Xi_inr (M : ∀ b, Matrix (a b) (a b) C) :
    SelmerBlockDeterminant B U (fun b => fromRows 0 (M b)) = (B.fromRows (.of fun k : Sigma a => U k.1 (.inl k.2))).det * ∏ b, (M b).det := by
  rw [← det_blocks, ← det_fromBlocks_zero₁₂ _ (.of fun k : Sigma a => U k.1 (.inr k.2)), SelmerBlockDeterminant]
  congr 1; ext ((i | i) | i) (j | j) <;> try rfl
  exact dite_eq_right_iff.2 fun _ => rfl

variable (C a) in
def sgn : C := ∏ b, (fromBlocks 0 1 1 0 : Matrix (a b ⊕ a b) (a b ⊕ a b) C).det

theorem sgn_ne : sgn C a ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ =>
  det_ne_zero_of_left_inverse (B := fromBlocks 0 1 1 0) (by simp [fromBlocks_multiply])

theorem Xi_inl (M : ∀ b, Matrix (a b) (a b) C) :
    SelmerBlockDeterminant B U (fun b => fromRows (M b) 0) = sgn C a * ((B.fromRows (.of fun k : Sigma a => U k.1 (.inr k.2))).det * ∏ b, (M b).det) := by
  have := Xi_mul B U (fun b => fromRows (U b).toRows₂ (U b).toRows₁) (fun b => fromRows 0 (M b)) (fun _ => fromBlocks 0 1 1 0) fun x _ b => by
    rw [mulVec_mulVec]; congr 1; simp [fromBlocks_mul_fromRows]
  rw [Xi_inr] at this
  exact Eq.trans (by simp [fromBlocks_mul_fromRows]) this

theorem exists_forms {W Γ : Type} [AddCommGroup W] [Module C W] [FiniteDimensional C W] {m : ℕ} (rk : Module.finrank C W = m + m)
    (q : W →ₗ[C] Γ → C) (inj : Injective q) {y : Fin m → W} (h : LinearIndependent C y) : ∃ c : Fin m ⊕ Fin m → Γ →₀ C,
      (∀ z, (∀ j, Finsupp.linearCombination C (q z) (c (.inl j)) = 0) ↔ z ∈ Submodule.span C (.range y)) ∧
      (∀ i j, Finsupp.linearCombination C (q (y j)) (c i) = fromRows 0 1 i j) ∧
      ∀ z, (∀ i, Finsupp.linearCombination C (q z) (c i) = 0) → z = 0 := by
  have (l : W →ₗ[C] C) : ∃ c : Γ →₀ C, ∀ z, Finsupp.linearCombination C (q z) c = l z := by
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (FiniteDimensional.mem_span_of_iInf_ker_le_ker
      (L := fun g => LinearMap.proj g ∘ₗ q) (K := l) fun z k => by rw [@inj z 0 (funext (by simpa using k))]; simp)
    exact ⟨c, fun z => by simp [Finsupp.linearCombination_apply]⟩
  choose c hc using this
  set S := Submodule.span C (.range y)
  let e : (W ⧸ S) ≃ₗ[C] Fin m → C := .ofFinrankEq _ _ (by rw [Submodule.finrank_quotient, finrank_span_eq_card h]; simp [rk])
  obtain ⟨P, hP⟩ := (Fintype.linearCombination C y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.fintypeLinearCombination_injective)
  have a (z) : (∀ j, e (S.mkQ z) j = 0) ↔ z ∈ S := (funext_iff (f := e (S.mkQ z)) (g := 0)).symm.trans (by simp)
  refine ⟨Sum.elim (fun j => c (.proj j ∘ₗ e.toLinearMap ∘ₗ S.mkQ)) fun j => c (.proj j ∘ₗ P), ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hc]
  refine ⟨a, ⟨fun i j => (a _).2 (Submodule.subset_span ⟨j, rfl⟩) i, fun i j => ?_⟩, fun z k => ?_⟩
  · simpa [Pi.single_apply, one_apply] using congr($hP (Pi.single j 1) i)
  · obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 ((a z).1 k.1)
    obtain rfl : t = 0 := congr($hP t).symm.trans (funext k.2)
    simp

theorem exists_socle {A : Type} [CommRing A] [Algebra C A] [IsLocalRing A] [Module.Finite C A] (r : A →ₐ[C] C) :
    ∃ s : A, s ≠ 0 ∧ ∀ x, x * s = r x • s := by
  have := IsArtinianRing.of_finite C A
  obtain ⟨P, h⟩ := associatedPrimes.nonempty A A
  obtain ⟨pr, s, e⟩ := isAssociatedPrime_iff.1 h
  refine ⟨s, fun z => pr.ne_top (by simp [e, z]), fun x => ?_⟩
  have : x - algebraMap C A (r x) ∈ P := by
    rw [IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime P)]; exact fun u => by simpa using u.map r
  simpa [e, sub_mul, sub_eq_zero, Algebra.smul_def] using this

end ArtinSoluble.L.Multivectors.SeedGaloisForm
