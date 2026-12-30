import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
section
variable {Q : Type} [AddCommGroup Q] {l : ℕ}
theorem comp_mem_tk (g : AddMonoid.End Q) {x : ℕ → Q} (h : x ∈ Tk Q l) : g ∘ x ∈ Tk Q l := ⟨(congrArg g h.1).trans (map_zero g), fun n => (map_nsmul g _ _).symm.trans (congrArg g (h.2 n))⟩
variable [Fact l.Prime] {c d : (ℕ → Q) → ℂ_[l]}
theorem bounded_const_mul (a : ℂ_[l]) : Bd c → Bd fun x => a * c x := fun ⟨B, h⟩ =>
  ⟨‖a‖ * B, fun x m => ⟨(norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (h x m).1 (norm_nonneg a)), fun y n => by simp only [(h x m).2 y n, mul_add]⟩⟩
theorem bounded_add₂ : Bd c → Bd d → Bd fun x => c x + d x := fun ⟨B, h⟩ ⟨C, g⟩ =>
  ⟨B + C, fun x m => ⟨norm_add_le_of_le (h x m).1 (g x m).1, fun y n => by simp only [(h x m).2 y n, (g x m).2 y n, add_add_add_comm]⟩⟩
theorem equivariantFunctional_comp (g : AddMonoid.End Q) : Bd c → Bd fun x => c (g ∘ x) := fun ⟨B, h⟩ =>
  ⟨B, fun _ m => ⟨(h _ (comp_mem_tk g m)).1, fun _ n => (congrArg c (funext fun _ => map_add g _ _)).trans ((h _ (comp_mem_tk g m)).2 _ (comp_mem_tk g n))⟩⟩
theorem dk_mem_tk_quotient {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V} (z : Λ) : dk Λ l z ∈ Tk (V ⧸ Λ) l := ⟨by simp [dk], fun n => by
  have : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  rw [dk, dk, ← QuotientAddGroup.mk_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [pow_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ this, mul_one]⟩
variable {O : Subring ℂ} {ι : O →+* AddMonoid.End Q} {j : O →+* ℂ_[l]} {c₀ : Fin 2 → (ℕ → Q) → ℂ_[l]}
theorem exists_family_of_eigen_of_separating (b₀ : ∀ i, Bd (c₀ i)) (li : ∀ i, ∀ x ∈ Tk Q l, ∀ t, c₀ i (ι t ∘ x) = j t * c₀ i x) (sp : ∀ i, ∃ x ∈ Tk Q l, ∃ k ≠ (0 : ℂ_[l]), ∀ i', c₀ i' x = if i' = i then k else 0) : ∃ c, Fn ι j c := by
  choose C hC using b₀
  obtain ⟨a, a0, a1⟩ := NormedField.exists_norm_lt ℂ_[l] (r := (|C 0| + |C 1| + 1)⁻¹) (by positivity)
  refine ⟨fun x i => a * c₀ i x, ?_, fun x m => ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_, fun y p => ?_, fun t => ?_⟩⟩
  · rw [eq_top_iff, ← (Pi.basisFun ℂ_[l] (Fin 2)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, m, k, k0, e⟩ := sp i
    refine (Submodule.smul_mem_iff _ (mul_ne_zero (norm_pos_iff.1 a0) k0)).1 (Submodule.subset_span ⟨x, m, funext fun i' => ?_⟩)
    by_cases o : i' = i <;> simp [o, e]
  · have : ∀ i, C i ≤ |C 0| + |C 1| + 1 := by
      have := le_abs_self (C 0); have := le_abs_self (C 1); have := abs_nonneg (C 0); have := abs_nonneg (C 1)
      rw [Fin.forall_fin_two]; constructor <;> linarith
    rw [norm_mul]
    exact (mul_le_mul a1.le ((hC i x m).1.trans (this i)) (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · ext i; simp only [(hC i x m).2 y p, mul_add, Pi.add_apply]
  · ext i; rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← li i x m]
theorem exists_eq_dotProduct_of_equivariant (U : ∀ c', Bd c' → (∀ x ∈ Tk Q l, ∀ t, c' (ι t ∘ x) = j t * c' x) → ∃ m : Fin 2 → ℂ_[l], ∀ x ∈ Tk Q l, c' x = m ⬝ᵥ fun i => c₀ i x) (c c') (F : Fn ι j c) (b : Bd c')
    (h : ∀ x ∈ Tk Q l, ∀ t, c' (ι t ∘ x) = j t * c' x) : ∃ m, ∀ x ∈ Tk Q l, c' x = m ⬝ᵥ c x := by
  obtain ⟨c1, c2⟩ := F
  obtain ⟨m, hm⟩ := U c' b h
  choose M hM using fun i => U (fun x => c x i) ⟨1, fun x m => ⟨(norm_le_pi_norm (c x) i).trans (c2 x m).1, fun y p => congrFun ((c2 x m).2.1 y p) i⟩⟩ fun x m t => congrFun ((c2 x m).2.2 t) i
  obtain ⟨A, e⟩ : ∃ A : Matrix (Fin 2) (Fin 2) ℂ_[l], ∀ x ∈ Tk Q l, c x = A *ᵥ fun i => c₀ i x := ⟨.of M, fun x m => funext fun i => hM i x m⟩
  have r : LinearMap.range A.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← c1, Submodule.span_le]
    rintro _ ⟨x, p, rfl⟩
    exact ⟨fun i => c₀ i x, (mulVecLin_apply _ _).trans (e x p).symm⟩
  have : IsUnit A := mulVec_surjective_iff_isUnit.1 fun v => (LinearMap.range_eq_top.1 r v).imp fun w o => (mulVecLin_apply A w).symm.trans o
  exact ⟨m ᵥ* A⁻¹, fun x p => by rw [e x p, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 this), vecMul_one, hm x p]⟩
end
theorem seventhReduction_of_hypotheses (oe : OE) (le : LE) (lm : LM) : PA := by
  intro V _ _ Λ n B hB E O fd hO ι hn hι l _ j
  obtain ⟨o1, o2⟩ := oe E O fd hO
  obtain ⟨J, hJ⟩ := o2 _ j
  obtain ⟨l1, l2⟩ := le V Λ n B hB l
  obtain ⟨f, μ, μi, μs, hf⟩ := lm V Λ n B hB E O fd hO ι hn hι
  have df : ∀ t (z : Λ), ι t ∘ dk Λ l z = dk Λ l (f t z) := fun t z => funext fun _ => (hf t z).1 _
  have mf : ∀ (t : O) z i, μ (f t z) i = ⟨t, ((hO _).1 t.2).1⟩ * μ z i := fun t z i => Subtype.ext ((hf t z).2 i)
  choose c₀ b₀ e₀ using fun i => l1 (J.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ i).comp μ))
  replace e₀ : ∀ i (z : Λ), c₀ i (dk Λ l z) = J (μ z i) := e₀
  choose k z k0 hz using fun i : Fin 2 => μs (Pi.single i 1)
  have k1 : ∀ i, (k i : ℂ_[l]) ≠ 0 := fun i => Nat.cast_ne_zero.2 (k0 i)
  have U : ∀ c', Bd c' → (∀ x ∈ Tk (V ⧸ Λ) l, ∀ t, c' (ι t ∘ x) = j t * c' x) → ∃ m : Fin 2 → ℂ_[l], ∀ x ∈ Tk (V ⧸ Λ) l, c' x = m ⬝ᵥ fun i => c₀ i x := fun c' b h => by
    let u : Λ →+ ℂ_[l] := .mk' (fun z => c' (dk Λ l z)) fun x y => (congrArg c' (funext fun _ => by simp [dk])).trans ((b.choose_spec _ (dk_mem_tk_quotient x)).2 _ (dk_mem_tk_quotient y))
    have uf : ∀ t y, u (f t y) = j t * u y := fun t y => (congrArg c' (df t y).symm).trans (h _ (dk_mem_tk_quotient y) t)
    refine ⟨fun i => u (z i) / k i, fun x m => (l2 c' _ b (bounded_add₂ (bounded_const_mul (u (z 0) / (k 0 : ℂ_[l])) (b₀ 0)) (bounded_const_mul (u (z 1) / (k 1 : ℂ_[l])) (b₀ 1))) (fun y p => ?_) x m).trans (by simp [dotProduct])⟩
    lift y to Λ using p
    choose N t N0 ht using fun i => o1 (μ y i)
    have N1 : ∀ i, (N i : ℂ_[l]) ≠ 0 := fun i => Nat.cast_ne_zero.2 (N0 i)
    have q : ∀ i h, (⟨t i, h⟩ : E) = N i * μ y i := fun i h => Subtype.ext (ht i)
    have r : ∀ i, j (t i) = N i * J (μ y i) := fun i => by rw [← hJ (t i) (N i * μ y i) (ht i), map_mul, map_natCast]
    have := congrArg u (μi (show μ ((N 0 * N 1 * k 0 * k 1) • y) = μ ((N 1 * k 1) • f (t 0) (z 0) + (N 0 * k 0) • f (t 1) (z 1)) from funext <| Fin.forall_fin_two.2 (by
      simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, mf, q, hz]
      constructor <;> simp <;> ring)))
    simp only [map_add, map_nsmul, uf, r, nsmul_eq_mul, Nat.cast_mul] at this
    have := k1 0; have := k1 1
    show u y = _
    rw [e₀, e₀]
    field_simp
    exact mul_left_cancel₀ (mul_ne_zero (N1 0) (N1 1)) (by linear_combination ‹_ * u y = _›)
  refine ⟨exists_family_of_eigen_of_separating b₀ (fun i x m t => l2 _ _ (equivariantFunctional_comp (ι t) (b₀ i)) (bounded_const_mul (j t) (b₀ i)) (fun y p => ?_) x m) fun i => ⟨_, dk_mem_tk_quotient (z i), _, k1 i, fun i' => ?_⟩, exists_eq_dotProduct_of_equivariant U⟩
  · lift y to Λ using p
    rw [df, e₀, e₀, mf, map_mul, hJ t _ rfl]
  rw [e₀, hz]
  by_cases o : i' = i <;> simp [o]
end ProPGrothendieck.GrothendieckReductions.S
