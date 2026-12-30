import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.RationalSeries
open Matrix Filter LocalFactorsTheory
open scoped Matrix.Norms.Operator Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LC
variable {σ : Type} [Fintype σ] {q : ℝ}
theorem lsum {κ : Type} (s : Finset κ) {f : κ → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, Laurent q (f i)) :
    Laurent q fun z => ∑ i ∈ s, f i z := by
  have := (LR σ q).sum_mem (t := s) (f := f) h
  rwa [Finset.sum_fn] at this
theorem laurent_finset_prod₂ {κ : Type} (s : Finset κ) {f : κ → (σ → ℂ) → ℂ} (h : ∀ i ∈ s, Laurent q (f i)) :
    Laurent q fun z => ∏ i ∈ s, f i z := by
  have := (LR σ q).prod_mem (t := s) (f := f) h
  rwa [Finset.prod_fn] at this
theorem laurent_comp_neg₂ (hq : 1 < q) {F : (σ → ℂ) → ℂ} (h : Laurent q F) : Laurent q fun z => F (-z) := by
  obtain ⟨P, N, h⟩ := h
  have := (Laurent.neg_poly hq P).mul ((laurent_finset_prod₂ (q := q) Finset.univ fun i _ =>
    Laurent.poly (MvPolynomial.X i)).pow N)
  convert this using 2 with z
  rw [← h (-z), mul_assoc, ← mul_pow, ← Finset.prod_mul_distrib]
  simp [powerPoint, Complex.cpow_neg, q_ne hq]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def IsLaurentMatrix (q : ℝ) (M : (σ → ℂ) → Matrix ι ι ℂ) : Prop := ∀ j k, Laurent q fun z => M z j k
def ev (q : ℝ) (z : σ → ℂ) : LR σ q →+* ℂ := (Pi.evalRingHom _ z).comp (LR σ q).subtype
theorem IsLaurentMatrix.of {M : (σ → ℂ) → Matrix ι ι ℂ} (M' : Matrix ι ι (LR σ q))
    (h : ∀ z, (ev q z).mapMatrix M' = M z) : IsLaurentMatrix q M := fun j k => by
  have : (fun z => M z j k) = (M' j k).1 := funext fun z => by rw [← h z]; rfl
  rw [this]; exact (M' j k).2
theorem IsLaurentMatrix.ex {M : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) :
    ∃ M' : Matrix ι ι (LR σ q), ∀ z, (ev q z).mapMatrix M' = M z :=
  ⟨Matrix.of fun j k => ⟨_, h j k⟩, fun _ => rfl⟩
theorem IsLaurentMatrix.const (A : Matrix ι ι ℂ) : IsLaurentMatrix (σ := σ) q fun _ => A := fun _ _ => Laurent.const _
theorem IsLaurentMatrix.mul {M N : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) (h' : IsLaurentMatrix q N) :
    IsLaurentMatrix q fun z => M z * N z := by
  obtain ⟨A, hA⟩ := h.ex; obtain ⟨B, hB⟩ := h'.ex
  exact .of (A * B) fun z => by rw [map_mul, hA, hB]
theorem IsLaurentMatrix.add {M N : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) (h' : IsLaurentMatrix q N) :
    IsLaurentMatrix q fun z => M z + N z := fun j k => (h j k).add (h' j k)
theorem IsLaurentMatrix.smul {M : (σ → ℂ) → Matrix ι ι ℂ} {c : (σ → ℂ) → ℂ} (hc : Laurent q c) (h : IsLaurentMatrix q M) :
    IsLaurentMatrix q fun z => c z • M z := fun j k => hc.mul (h j k)
theorem IsLaurentMatrix.one_sub {M : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) : IsLaurentMatrix q fun z => 1 - M z := by
  obtain ⟨A, hA⟩ := h.ex
  exact .of (1 - A) fun z => by rw [map_sub, map_one, hA]
theorem IsLaurentMatrix.pow {M : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) (m : ℕ) : IsLaurentMatrix q fun z => M z ^ m := by
  obtain ⟨A, hA⟩ := h.ex
  exact .of (A ^ m) fun z => by rw [map_pow, hA]
theorem IsLaurentMatrix.adj {M : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) : IsLaurentMatrix q fun z => (M z).adjugate := by
  obtain ⟨A, hA⟩ := h.ex
  exact .of A.adjugate fun z => by rw [RingHom.map_adjugate, hA]
theorem IsLaurentMatrix.det {M : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) : Laurent q fun z => (M z).det := by
  obtain ⟨A, hA⟩ := h.ex
  have : (fun z => (M z).det) = A.det.1 := funext fun z => by
    rw [← hA z, ← RingHom.map_det]; rfl
  rw [this]; exact A.det.2
theorem IsLaurentMatrix.sum {κ : Type} (s : Finset κ) {M : κ → (σ → ℂ) → Matrix ι ι ℂ} (h : ∀ i, IsLaurentMatrix q (M i)) :
    IsLaurentMatrix q fun z => ∑ i ∈ s, M i z := fun j k => by
  simpa [Matrix.sum_apply] using lsum s fun i _ => h i j k
theorem IsLaurentMatrix.ofFn (n : ℕ) : ∀ {M : Fin n → (σ → ℂ) → Matrix ι ι ℂ}, (∀ i, IsLaurentMatrix q (M i)) →
    IsLaurentMatrix q fun z => (List.ofFn fun i => M i z).prod := by
  induction n with
  | zero => intro M _; simpa using IsLaurentMatrix.const 1
  | succ n ih => intro M h; simpa using (h 0).mul (ih fun i => h i.succ)
theorem IsLaurentMatrix.dot {M : (σ → ℂ) → Matrix ι ι ℂ} (h : IsLaurentMatrix q M) {l v : (σ → ℂ) → ι → ℂ}
    (hl : ∀ j, Laurent q fun z => l z j) (hv : ∀ j, Laurent q fun z => v z j) :
    Laurent q fun z => l z ⬝ᵥ M z *ᵥ v z :=
  lsum _ fun j _ => (hl j).mul (lsum _ fun k _ => (h j k).mul (hv k))
theorem norm_le_sum (M : Matrix ι ι ℂ) : ‖M‖ ≤ ∑ j, ∑ k, ‖M j k‖ := by
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i => ∑ j, ‖M i j‖₊) ≤ ∑ j, ∑ k, ‖M j k‖₊ :=
    Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖₊)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  simpa using NNReal.coe_le_coe.2 this
theorem entry_le (M : Matrix ι ι ℂ) (j k) : ‖M j k‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have : ‖M j k‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖M i j‖₊ :=
    (Finset.single_le_sum (f := fun k => ‖M j k‖₊) (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ j))
  exact_mod_cast this
theorem one_ser (T : Matrix ι ι ℂ) (hs : Summable fun m : ℕ => ‖T ^ m‖) {φ : ℕ → ℂ} {N : ℕ} {c : ℂ}
    (h : ∀ m ≥ N, φ m = c) : (1 - T).det ≠ 0 ∧ (Summable fun m : ℕ => ‖φ m • T ^ m‖) ∧
    (1 - T).det • ∑' m : ℕ, φ m • T ^ m =
      c • (1 - T).adjugate + (1 - T).det • ∑ m ∈ Finset.range N, (φ m - c) • T ^ m := by
  have inv := hs.of_norm.one_sub_mul_tsum_pow
  have z : ∀ m ∉ Finset.range N, (φ m - c) • T ^ m = 0 := fun m hm => by
    rw [h m (by simpa using hm)]; simp
  have s2 : Summable fun m : ℕ => (φ m - c) • T ^ m := summable_of_ne_finset_zero z
  refine ⟨fun h0 => ?_, ?_, ?_⟩
  · have := congrArg Matrix.det inv
    simp [h0] at this
  · refine (summable_nat_add_iff N).1 ?_
    simp only [norm_smul, h _ (Nat.le_add_left _ _)]
    exact ((summable_nat_add_iff N).2 hs).mul_left _
  · have e : ∀ m, φ m • T ^ m = c • T ^ m + (φ m - c) • T ^ m := fun m => by
      rw [← add_smul]; simp
    have s1 : Summable fun m : ℕ => T ^ m := hs.of_norm
    simp only [e]
    rw [(s1.const_smul c).tsum_add s2, tsum_eq_sum z, s1.tsum_const_smul, smul_add, smul_comm]
    have := congrArg (adjugate (1 - T) * ·) inv
    simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_one] at this
    exact congrArg (c • · + _) this
theorem ser {n : ℕ} {T : Fin n → (σ → ℂ) → Matrix ι ι ℂ} {l v : (σ → ℂ) → ι → ℂ} {U : Set (σ → ℂ)}
    {φ : Fin n → ℕ → ℂ} (hφ : ∀ i, ∃ N c, ∀ m ≥ N, φ i m = c) (hT : ∀ i, IsLaurentMatrix q (T i))
    (hl : ∀ j, Laurent q fun z => l z j) (hv : ∀ j, Laurent q fun z => v z j)
    (hs : ∀ z ∈ U, ∀ i j k, Summable fun m : ℕ => ‖(T i z ^ m) j k‖) :
    ∃ P Q, Laurent q P ∧ Laurent q Q ∧ ∀ z ∈ U, Q z ≠ 0 ∧
      (Summable fun a : Fin n → ℕ =>
        (∏ i, φ i (a i)) * (l z ⬝ᵥ (List.ofFn fun i => T i z ^ a i).prod *ᵥ v z)) ∧
      (∑' a : Fin n → ℕ, (∏ i, φ i (a i)) *
        (l z ⬝ᵥ (List.ofFn fun i => T i z ^ a i).prod *ᵥ v z)) * Q z = P z := by
  choose N c h using hφ
  refine ⟨fun z => l z ⬝ᵥ (List.ofFn fun i => c i • (1 - T i z).adjugate + (1 - T i z).det •
      ∑ m ∈ Finset.range (N i), (φ i m - c i) • T i z ^ m).prod *ᵥ v z,
    fun z => ∏ i, (1 - T i z).det, IsLaurentMatrix.dot (IsLaurentMatrix.ofFn n fun i => ?_) hl hv,
    laurent_finset_prod₂ _ fun i _ => (hT i).one_sub.det, fun z hz => ?_⟩
  · exact (IsLaurentMatrix.smul (Laurent.const _) (hT i).one_sub.adj).add (IsLaurentMatrix.smul (hT i).one_sub.det
      (IsLaurentMatrix.sum _ fun m => IsLaurentMatrix.smul (Laurent.const _) ((hT i).pow m)))
  have k := fun i => one_ser (T i z) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => norm_le_sum _) (summable_sum fun j _ => summable_sum fun k _ => hs z hz i j k)) (h i)
  let L : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => l z ⬝ᵥ M *ᵥ v z
      map_add' := fun a b => by simp [add_mulVec]
      map_smul' := fun a b => by simp [smul_mulVec] }
  have hL : ∀ M, l z ⬝ᵥ M *ᵥ v z = L M := fun _ => rfl
  have key := tuple_sum n (fun i m => φ i m • T i z ^ m) fun i => (k i).2.1
  simp only [hL, ← smul_eq_mul, ← map_smul, ← ofFn_smul]
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => (k i).1, L.summable key.1.of_norm, ?_⟩
  rw [(L.map_tsum key.1.of_norm).symm.trans (congrArg L key.2), smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul,
    ← ofFn_smul]
  exact congrArg (fun s : Fin n → _ => L (List.ofFn s).prod) (funext fun i => (k i).2.2)
theorem ent_sum {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ e ∈ spectrum ℂ A, ‖e‖ < r) (j k) : Summable fun m : ℕ => ‖(A ^ m) j k‖ / r ^ m := by
  have r0 : (r : ℂ)⁻¹ ≠ 0 := by simp [hr.ne']
  have := geo_summable ((r : ℂ)⁻¹ • A) fun e he => by
    have := spectrum.unit_smul_eq_smul A (Units.mk0 _ r0)
    simp only [Units.smul_mk0] at this
    rw [this] at he
    obtain ⟨e', he', rfl⟩ := he
    simpa [abs_of_pos hr, inv_mul_lt_iff₀ hr] using h e' he'
  refine this.of_nonneg_of_le (fun _ => by positivity) fun m => le_of_eq_of_le ?_ (entry_le _ j k)
  simp [smul_pow, abs_of_pos hr, div_eq_inv_mul]
theorem kron_pow {κ : Type} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (m : ℕ) :
    (A ⊗ₖ B) ^ m = (A ^ m) ⊗ₖ (B ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ, ih, mul_kronecker_mul]
theorem kron_sum {D D' : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin D') (Fin D') ℂ) (x : ℂ)
    {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hA : ∀ e ∈ spectrum ℂ A, ‖e‖ ≤ α)
    (hB : ∀ e ∈ spectrum ℂ B, ‖e‖ ≤ β) (h : ‖x‖ * α * β < 1) (j k) :
    Summable fun m : ℕ => ‖((x • A ⊗ₖ B) ^ m) j k‖ := by
  set ρ := ‖x‖ * α * β with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  have t1 : 1 < 2 / (1 + ρ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  set t := 2 / (1 + ρ) with ht
  have s1 := ent_sum A (r := t * α) (by positivity)
    (fun e he => (hA e he).trans_lt (lt_mul_of_one_lt_left ha t1)) j.1 k.1
  have s2 := ent_sum B (r := t * β) (by positivity)
    (fun e he => (hB e he).trans_lt (lt_mul_of_one_lt_left hb t1)) j.2 k.2
  have le : ‖x‖ * (t * α) * (t * β) ≤ 1 := by
    have : ‖x‖ * (t * α) * (t * β) = 4 * ρ / (1 + ρ) ^ 2 := by rw [ht]; field_simp; ring
    rw [this, div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - ρ)]
  refine (s2.mul_left (∑' m : ℕ, ‖(A ^ m) j.1 k.1‖ / (t * α) ^ m)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun m => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s1.le_tsum m fun _ _ => by positivity) (by positivity))
  have : ‖((x • A ⊗ₖ B) ^ m) j k‖ = (‖x‖ * (t * α) * (t * β)) ^ m *
      (‖(A ^ m) j.1 k.1‖ / (t * α) ^ m * (‖(B ^ m) j.2 k.2‖ / (t * β) ^ m)) := by
    simp only [smul_pow, kron_pow, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, norm_mul,
      norm_pow, mul_pow]
    field_simp
  rw [this]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) le)
theorem kron_ofFn {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) : ∀ (A : Fin n → Matrix ι ι ℂ)
    (B : Fin n → Matrix κ κ ℂ), (List.ofFn fun i => A i ⊗ₖ B i).prod =
      (List.ofFn A).prod ⊗ₖ (List.ofFn B).prod := by
  induction n with
  | zero => simp
  | succ n ih => intro A B; simp [ih, mul_kronecker_mul]
theorem kron_dot {κ : Type} [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (l u : ι → ℂ)
    (l' u' : κ → ℂ) : (fun p : ι × κ => l p.1 * l' p.2) ⬝ᵥ (A ⊗ₖ B) *ᵥ (fun p => u p.1 * u' p.2) =
      (l ⬝ᵥ A *ᵥ u) * (l' ⬝ᵥ B *ᵥ u') := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
end SymplecticTransfer.LC
