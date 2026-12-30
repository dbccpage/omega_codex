import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Clifford

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Growth

open Matrix IsUltrametricDist
open MonoidAlgebra (of)

variable {K Γ F ι : Type} [Group Γ] [Group F] [Fintype ι] [DecidableEq ι]

section Algebra

variable [Field K]

theorem apply_eq_apply_single_trace {A : Type*} [Ring A] [Module K A] (ψ : Matrix ι ι A →ₗ[K] K)
    (hψ : ∀ a b, ψ (a * b) = ψ (b * a)) (i : ι) (m : Matrix ι ι A) : ψ m = ψ (single i i m.trace) := by
  induction m using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb => rw [trace_add, single_add, map_add, map_add, ← ha, ← hb]
  | h_std_basis j k a =>
    have := hψ (single j i a) (single i k 1)
    rcases eq_or_ne j k with rfl | h
    · simpa using this
    · simpa [h, h.symm] using this

theorem coeff_one_mul_comm (a b : MonoidAlgebra K Γ) : (a * b).coeff 1 = (b * a).coeff 1 := by
  simp [MonoidAlgebra.coeff_mul_apply_left a, MonoidAlgebra.coeff_mul_apply_right b, mul_comm]

@[simps]
def coeffForm (y : Γ) : MonoidAlgebra K Γ →ₗ[K] K where
  toFun a := a.coeff y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_trace_mul_eq [CharZero K] [Nonempty ι] {n : ℕ}
    {π : MonoidAlgebra K Γ → Matrix (Fin n) (Fin n) K} (hπ : ∀ a b, π a * π b = π (b * a))
    {σ : F →* Matrix (Fin n) (Fin n) K} (hσ : ∀ c a, Commute (σ c) (π a))
    {R : F →* Matrix ι ι (MonoidAlgebra K Γ)} {S : Subgroup F} [S.Normal] (hS : Submodule.span K (R '' S) = ⊤)
    (l : MonoidAlgebra K Γ →ₗ[K] K)
    (hl : ∀ b ∈ Submonoid.center _, ∀ s ∈ S, (π b * σ s).trace = l (b * (R s).trace)) (c : F) :
    ∃ κ : MonoidAlgebra K Γ →ₗ[K] K, (∀ a b, κ (a * b) = κ (b * a)) ∧
      ∀ b ∈ Submonoid.center _, ∀ s ∈ S, (π b * σ (s * c)).trace = κ (b * (R (s * c)).trace) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let r : Submonoid.center (MonoidAlgebra K Γ) × F →ₙ* Matrix (Fin n) (Fin n) K :=
    ⟨fun x => π x.1 * σ x.2, fun x y => by
      rw [(hσ _ _).mul_mul_mul_comm, hπ, ← map_mul, Submonoid.mem_center_iff.1 x.1.2]; rfl⟩
  let R' : Submonoid.center (MonoidAlgebra K Γ) × F →* Matrix ι ι (MonoidAlgebra K Γ) :=
    ⟨⟨fun x => x.1 • R x.2, by simp⟩, fun x y => by simp only [smul_mul_smul_comm, ← map_mul]; rfl⟩
  have hR (x) : (R' x).trace = x.1.1 * (R x.2).trace := trace_smul x.1 _
  obtain ⟨ψ, hψ, h⟩ := exists_trace_eq_on_coset r R' (S := S.toSubmonoid.comap (MonoidHom.snd _ _))
    (eq_top_mono (Submodule.span_mono <| Set.image_subset_iff.2 fun s hs => ⟨(1, s), hs, one_smul _ _⟩) hS)
    (l ∘ₗ traceLinearMap ι K _) (fun s hs => (hl _ s.1.2 _ hs).trans (congrArg l (hR s).symm))
    ((Group.isUnit c).map (MonoidHom.inr _ _))
    fun s hs => ⟨(s.1, c * s.2 * c⁻¹), Subgroup.Normal.conj_mem ‹_› _ hs c, by simp [Prod.ext_iff]⟩
  refine ⟨ψ ∘ₗ singleLinearMap K i i, fun a b => by simpa using hψ (single i i a) (single i i b),
    fun b hb s hs => ?_⟩
  have := h (⟨b, hb⟩, s) hs
  rwa [apply_eq_apply_single_trace ψ hψ i, hR, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one] at this

variable [Fintype Γ]

theorem sum_coeff_smul (a : MonoidAlgebra K Γ) : ∑ y, a.coeff y • of K Γ y = a := by
  simpa [Finsupp.sum_fintype] using a.sum_coeff_single

def ofFunction (f : Γ → K) : MonoidAlgebra K Γ := .ofCoeff (Finsupp.equivFunOnFinite.symm fun y => f y⁻¹)

@[simp]
theorem coeff_ofFunction (f : Γ → K) (y : Γ) : (ofFunction f).coeff y = f y⁻¹ := rfl

theorem ofFunction_mem_center {f : Γ → K} (hf : ∀ x y, f (x * y) = f (y * x)) :
    ofFunction f ∈ Submonoid.center _ := by
  refine Submonoid.mem_center_iff.2 fun a => ?_
  ext y
  simp [MonoidAlgebra.coeff_mul_apply_left a, MonoidAlgebra.coeff_mul_apply_right _ a, mul_comm, hf y⁻¹]

theorem exists_eq_sum_trace [CharZero K] [IsAlgClosed K] {b : MonoidAlgebra K Γ} (hb : b ∈ Submonoid.center _) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (θ : ∀ j, Γ →* Matrix (Fin (d j)) (Fin (d j)) K) (t : Fin m → K),
      ∀ a, (b * a).coeff 1 = ∑ j, t j * (MonoidAlgebra.lift K _ _ (θ j) a).trace := by
  obtain ⟨m, d, _, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K Γ)
  obtain ⟨ψ, h⟩ : ∃ ψ : (∀ j, Matrix (Fin (d j)) (Fin (d j)) K) →ₗ[K] K, ∀ x, ψ x = (b * e.symm x).coeff 1 :=
    ⟨coeffForm 1 ∘ₗ LinearMap.mulLeft K b ∘ₗ e.symm.toLinearMap, fun _ => rfl⟩
  have hψ (x y) : ψ (x * y) = ψ (y * x) := by
    rw [h, h, map_mul, map_mul, ← mul_assoc, coeff_one_mul_comm, ← mul_assoc, Submonoid.mem_center_iff.1 hb,
      mul_assoc]
  have key (j x) : ψ (Pi.single j x) = ψ (Pi.single j (single 0 0 1)) * trace x := by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_single, smul_eq_mul, mul_one]
    exact apply_eq_apply_single_trace (ψ ∘ₗ LinearMap.single K (fun j => Matrix (Fin (d j)) (Fin (d j)) K) j)
      (fun x y => by simpa [Pi.single_mul] using hψ (Pi.single j x) (Pi.single j y)) 0 x
  refine ⟨m, d, fun j => (MonoidAlgebra.lift K _ Γ).symm ((Pi.evalAlgHom K _ j).comp e.toAlgHom),
    fun j => ψ (Pi.single j (single 0 0 1)), fun a => ?_⟩
  rw [show (b * a).coeff 1 = ψ (e a) by simp [h], ← Finset.univ_sum_single (e a), map_sum]
  exact Finset.sum_congr rfl fun j _ => (key j _).trans (by simp)

end Algebra

variable [NormedField K] {C δ : ℝ}

structure AlmostSpans (R : F →* Matrix ι ι (MonoidAlgebra K Γ)) (S : Subgroup F) (C : ℝ) : Prop where
  norm_le : ∀ c i j y, ‖(R c i j).coeff y‖ ≤ C
  exists_eq : ∀ i j y, ∃ a : F →₀ K, (∀ c ∈ a.support, c ∈ S ∧ ‖a c‖ ≤ C) ∧
    a.sum (fun c t => t • R c) = single i j (of K Γ y)

variable {R : F →* Matrix ι ι (MonoidAlgebra K Γ)} {S : Subgroup F}

theorem AlmostSpans.span_eq_top (h : AlmostSpans R S C) : Submodule.span K (R '' S) = ⊤ := by
  refine eq_top_iff.2 fun m _ => m.induction_on' (zero_mem _) (fun _ _ => add_mem) fun i j a => ?_
  change a ∈ (Submodule.span K (R '' S)).comap (singleLinearMap K i j)
  refine a.induction_on (fun y => ?_) (fun _ _ => add_mem) fun _ _ => Submodule.smul_mem _ _
  obtain ⟨a, ha, h⟩ := h.exists_eq i j y
  exact (Finsupp.mem_span_image_iff_linearCombination K).2 ⟨a, fun c hc => (ha c hc).1, h⟩

variable [IsUltrametricDist K]

theorem AlmostSpans.norm_trace_le [Nonempty ι] (h : AlmostSpans R S C) (c : F) (y : Γ) :
    ‖(R c).trace.coeff y‖ ≤ C := by
  simpa [trace] using norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun i _ => h.norm_le c i i y

variable [Fintype Γ]

theorem norm_apply_le (l : MonoidAlgebra K Γ →ₗ[K] K) {a : MonoidAlgebra K Γ} (ha : ∀ y, ‖a.coeff y‖ ≤ C)
    (hl : ∀ y, ‖l (of K Γ y)‖ ≤ δ) : ‖l a‖ ≤ C * δ := by
  rw [← sum_coeff_smul a, map_sum]
  exact norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun y _ =>
    map_smul l .. ▸ norm_mul_le_of_le (ha y) (hl y)

theorem norm_sum_le_of_conj (N : Subgroup Γ) {f : Γ → K} (hf : ∀ n ∈ N, ∀ y, f (n * y * n⁻¹) = f y)
    (h : ∀ y, ‖(Subgroup.centralizer {y}).relIndex N * f y‖ ≤ δ) : ‖∑ y, f y‖ ≤ δ := by
  classical
  let N' : Subgroup (ConjAct Γ) := N
  rw [← (MulAction.selfEquivSigmaOrbits N' Γ).symm.sum_comp, Fintype.sum_sigma]
  refine norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 1)) fun o _ => ?_
  rw [Finset.sum_eq_card_nsmul (b := f o.out) (by rintro ⟨_, n, rfl⟩ -; exact hf n.1 n.2 _), nsmul_eq_mul]
  convert h o.out
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← MulAction.index_stabilizer]
  exact congrArg Subgroup.index <| Subgroup.ext fun n =>
    (mul_inv_eq_iff_eq_mul (G := Γ)).trans Subgroup.mem_centralizer_singleton_iff.symm

variable [Nonempty ι]

theorem AlmostSpans.norm_apply_le (h : AlmostSpans R S C) (l : MonoidAlgebra K Γ →ₗ[K] K) {c : F}
    (hl : ∀ s ∈ S, ‖l (R (s * c)).trace‖ ≤ δ) (y : Γ) : ‖l (of K Γ y)‖ ≤ C * (C * δ) := by
  obtain ⟨i⟩ := id ‹Nonempty ι›
  have key (j x) : ‖l (of K Γ x * R c j i)‖ ≤ C * δ := by
    obtain ⟨a, ha, hx⟩ := h.exists_eq i j x
    rw [← smul_eq_mul, ← trace_single_mul, ← hx, Finsupp.sum, Finset.sum_mul, trace_sum, map_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h.norm_le c i i 1))
      ((norm_nonneg _).trans (hl 1 S.one_mem))) fun s hs => ?_
    simpa using norm_mul_le_of_le (ha s hs).2 (hl s (ha s hs).1)
  rw [show of K Γ y = of K Γ y * (R c⁻¹ * R c) i i by simp [← map_mul], Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun j _ => ?_
  rw [← mul_assoc]
  exact Growth.norm_apply_le (l ∘ₗ .mulRight K (R c j i)) (fun x => by simpa using h.norm_le ..) (key j)

theorem AlmostSpans.norm_apply_mul_trace_le (h : AlmostSpans R S C) {κ : MonoidAlgebra K Γ →ₗ[K] K}
    (hκ : ∀ a b, κ (a * b) = κ (b * a)) {c : F} (h₁ : ∀ s ∈ S, ‖κ (R (s * c)).trace‖ ≤ 1)
    (h₀ : ∀ s ∈ S, κ (ofFunction 1 * (R (s * c)).trace) = 0) {Δ : Type} [Group Δ] (ν : Γ →* Δ) (hδ : 0 ≤ δ)
    (hν : ∀ y ∉ ν.ker, ‖((Subgroup.centralizer {y}).relIndex ν.ker : K)‖ ≤ δ) {f : Δ → K}
    (hf : ∀ y, ‖f y‖ ≤ 1) : ‖κ (ofFunction (f ∘ ν) * (R c).trace)‖ ≤ δ * C ^ 3 := by
  set w := ofFunction (f ∘ ν) * (R c).trace
  have hw (y) : ‖w.coeff y‖ ≤ C := (Growth.norm_apply_le (coeffForm y ∘ₗ .mulLeft K (ofFunction (f ∘ ν)))
    (h.norm_trace_le c) fun x => by simpa using hf _).trans_eq (mul_one C)
  have hC := (norm_nonneg _).trans (hw 1)
  have hwν {x y} (hxy : ν x = ν y) : w.coeff x = w.coeff y := by
    simp [w, MonoidAlgebra.coeff_mul_apply_right, hxy]
  have haug : κ (ofFunction 1) = 0 := by
    simpa [-MonoidAlgebra.of_apply] using h.norm_apply_le (κ ∘ₗ .mulLeft K (ofFunction 1))
      (fun s hs => (norm_eq_zero.2 (h₀ s hs)).le) 1
  rw [show κ w = ∑ y, (w.coeff y - w.coeff 1) * κ (of K Γ y) by
    simpa [haug, -MonoidAlgebra.of_apply] using
      congrArg κ (sum_coeff_smul (w - w.coeff 1 • ofFunction (1 : Γ → K))).symm]
  refine norm_sum_le_of_conj ν.ker (fun n (hn : ν n = 1) y => ?_) fun y => ?_
  · rw [hwν (y := y) (by simp [hn]), map_mul, hκ, ← map_mul, inv_mul_cancel_left]
  by_cases hy : y ∈ ν.ker
  · rw [hwν (hy.trans ν.map_one.symm), sub_self, zero_mul, mul_zero, norm_zero]
    positivity
  have : ‖w.coeff y - w.coeff 1‖ ≤ C := sub_eq_add_neg (w.coeff y) _ ▸
    (norm_add_le_max _ _).trans (max_le (hw y) ((norm_neg _).trans_le (hw 1)))
  exact (norm_mul_le_of_le (hν y hy) (norm_mul_le_of_le this (h.norm_apply_le κ h₁ y))).trans_eq (by ring)

theorem AlmostSpans.norm_sub_le [CharZero K] [S.Normal] (h : AlmostSpans R S C) {n : ℕ}
    {π : MonoidAlgebra K Γ → Matrix (Fin n) (Fin n) K} (hπ : ∀ a b, π a * π b = π (b * a))
    {σ : F →* Matrix (Fin n) (Fin n) K} (hσ : ∀ c a, Commute (σ c) (π a)) {T T' : MonoidAlgebra K Γ → F → K}
    {u : K} (hu : u ≠ 0) (hT : ∀ b c, (π b * σ c).trace = u * T b c)
    (hT' : ∀ b ∈ Submonoid.center _, ∀ c, T' b c = (b * (R c).trace).coeff 1)
    (hS : ∀ b ∈ Submonoid.center _, ∀ s ∈ S, T b s = (b * (R s).trace).coeff 1)
    (h₁ : ∀ c, ‖T 1 c - T' 1 c‖ ≤ 1) (h₀ : ∀ c, T (ofFunction 1) c = T' (ofFunction 1) c)
    {Δ : Type} [Group Δ] (ν : Γ →* Δ) (hδ : 0 ≤ δ)
    (hν : ∀ y ∉ ν.ker, ‖((Subgroup.centralizer {y}).relIndex ν.ker : K)‖ ≤ δ) {f : Δ → K}
    (hf : ∀ x y, f (x * y) = f (y * x)) (hf₁ : ∀ y, ‖f y‖ ≤ 1) (c : F) :
    ‖T (ofFunction (f ∘ ν)) c - T' (ofFunction (f ∘ ν)) c‖ ≤ δ * C ^ 3 := by
  obtain ⟨κ₀, hκ₀, hc⟩ := exists_trace_mul_eq hπ hσ h.span_eq_top (u • coeffForm 1)
    (fun b hb s hs => by simp [hT, hS b hb s hs]) c
  let κ := u⁻¹ • κ₀ - coeffForm 1
  have hκ {b s} (hb : b ∈ Submonoid.center _) (hs : s ∈ S) :
      κ (b * (R (s * c)).trace) = T b (s * c) - T' b (s * c) := by
    simp [κ, ← hc b hb s hs, hT, hT' b hb, hu, -map_mul]
  rw [← one_mul c, ← hκ (ofFunction_mem_center fun x y => by simpa using hf _ _) S.one_mem, one_mul]
  refine h.norm_apply_mul_trace_le (fun a b => by simp [κ, hκ₀ a, coeff_one_mul_comm a]) (fun s hs => ?_)
    (fun s hs => ?_) ν hδ hν hf₁
  · rw [← one_mul (trace _), hκ (one_mem _) hs]
    exact h₁ _
  · rw [hκ (ofFunction_mem_center fun _ _ => rfl) hs, h₀, sub_self]

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Growth
