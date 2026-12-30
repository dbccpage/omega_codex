import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace GeneralLinearForms.LanglandsGroupStatements.ArtinRepresentations₂

variable {d : ℕ}

theorem eq_one_of_trace (U : unitaryGroup (Fin d) ℂ) (h : U.val.trace = d) : U = 1 := by
  have e : U.valᴴ * U.val = 1 := U.2.1
  have : ((U.val - 1)ᴴ * (U.val - 1)).trace = 0 := by
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, e, mul_one, one_mul, trace_sub, trace_sub, trace_sub,
      trace_conjTranspose, h, trace_one]
    simp
  exact Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 this))

theorem mem_roots {A : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} : z ∈ A.charpoly.roots ↔ z ∈ spectrum ℂ A := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots A.charpoly_monic.ne_zero]

theorem pow_eq_one_iff (U : unitaryGroup (Fin d) ℂ) {m : ℕ} (hm : 0 < m) : U ^ m = 1 ↔ ∀ z ∈ U.val.charpoly.roots, z ^ m = 1 := by
  constructor
  · intro h z hz
    have h1 := spectrum.pow_mem_pow _ m (mem_roots.1 hz)
    rw [show U.val ^ m = 1 from congrArg Subtype.val h, ← mem_roots, charpoly_one] at h1
    have := Polynomial.isRoot_of_mem_roots h1
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at this
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 this).1
  · intro h
    refine eq_one_of_trace _ ?_
    have c : (U ^ m).val.charpoly.roots = Multiset.replicate d 1 := Multiset.eq_replicate.2 ⟨by
      rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin], fun z hz => by
        have hz : z ∈ spectrum ℂ (U.val ^ m) := mem_roots.1 hz
        rw [spectrum.map_pow_of_pos _ hm] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact h w (mem_roots.2 hw)⟩
    rw [trace_eq_sum_roots_charpoly, c]
    simp

theorem compactSpace : CompactSpace (unitaryGroup (Fin d) ℂ) := by
  have c : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have : IsCompact (unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    IsCompact.of_isClosed_subset (X := Matrix (Fin d) (Fin d) ℂ) c
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
      fun U hU i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hU i j)
  exact isCompact_iff_compactSpace.1 this

theorem exists_pow {H K : Type} [Group H] [Group K] (ρ : H →* K) (h : (Set.range ρ).Finite) : ∃ m, 0 < m ∧ ∀ x, ρ x ^ m = 1 := by
  have : Finite ρ.range := h
  exact ⟨Nat.card ρ.range, Nat.card_pos, fun x => congrArg Subtype.val (pow_card_eq_one' (x := (⟨ρ x, x, rfl⟩ : ρ.range)))⟩

theorem exists_root (u : ℂˣ) {m : ℕ} (hm : 0 < m) : ∃ w : ℂˣ, w ^ m = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u.val hm
  exact ⟨Units.mk0 z fun h => u.ne_zero (by rw [← hz, h, zero_pow hm.ne']), Units.ext hz⟩

theorem dirichlet {M : ℕ} (hM : M ≠ 0) (χ : DirichletCharacter ℂ M) : ∃ m, 0 < m ∧ ∀ x, χ x ≠ 0 → χ x ^ m = 1 := by
  have : NeZero M := ⟨hM⟩
  refine ⟨Nat.card (ZMod M)ˣ, Nat.card_pos, fun x hx => ?_⟩
  obtain ⟨u, rfl⟩ : IsUnit x := by_contra fun h => hx (χ.map_nonunit h)
  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]

theorem const_of_shifts {χ μ} (h : HasShifts χ μ) (hμ : ∀ m ∈ μ, m = 0 ∨ m = 1) (w) (hw : WeilReal.phase w ≠ 0) : χ w = μ.card := by
  induction h with
  | zero => simp
  | add _ _ h k =>
    rw [Pi.add_apply, h fun m hm => hμ m (Multiset.mem_add.2 (.inl hm)), k fun m hm => hμ m (Multiset.mem_add.2 (.inr hm))]; simp
  | one β =>
    have : β = 0 := by rcases hμ _ (Multiset.mem_singleton_self _) with h | h <;> simpa using congrArg im h
    simp [this]
  | sign β =>
    have : β = 0 := by rcases hμ _ (Multiset.mem_singleton_self _) with h | h <;> simpa using congrArg im h
    simp [this, hw]
  | @induced β n hn =>
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rcases hμ (n / 2 + 1 - β * I) (by simp) with h | h <;> have h' := congrArg re h <;>
      simp only [sub_re, add_re, div_ofNat_re, natCast_re, one_re, zero_re, mul_re, ofReal_re, I_re, ofReal_im, I_im] at h' <;> linarith

def Match (l μ : Multiset ℂ) : Prop := l.map (1 - ·) + l.map (2 - ·) = μ.map (2 - ·) + μ.map fun w => 1 + conj w

theorem Match.zero {n : ℕ} {μ} (h : Match (Multiset.replicate n 0) μ) : ∀ m ∈ μ, m = 0 ∨ m = 1 := fun m hm => by
  have : 2 - m ∈ μ.map (2 - ·) + μ.map fun w => 1 + conj w := Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hm))
  rw [← h, Multiset.map_replicate, Multiset.map_replicate, Multiset.mem_add] at this
  rcases this with k | k <;> have k := Multiset.eq_of_mem_replicate k
  · exact .inr (by linear_combination -k)
  · exact .inl (by linear_combination -k)

theorem Match.half {l μ} (key : Match l μ) (hμ : Half μ) : ∀ z ∈ l, ∃ j : ℤ, 2 * z.re = j := fun z hz => by
  have hm : 1 - z ∈ l.map (1 - ·) + l.map (2 - ·) := Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hz))
  rw [key, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hm
  rcases hm with ⟨w, hw, h⟩ | ⟨w, hw, h⟩ <;> obtain ⟨j, hj⟩ := hμ w hw <;> have h' := congrArg re h
  · refine ⟨j - 2, ?_⟩
    simp only [sub_re, one_re, re_ofNat] at h'
    push_cast; linarith
  · refine ⟨-j, ?_⟩
    simp only [sub_re, add_re, one_re, conj_re] at h'
    push_cast; linarith

theorem eq_zero_of_sq {l : Multiset ℂ} (h : ∀ z ∈ l, z.re = 0) (s : (l.map (· ^ 2)).sum = 0) : ∀ z ∈ l, z = 0 := fun z hz => by
  have e : (l.map fun z => z.im ^ 2).sum = 0 := by
    have := congrArg (fun x => -reAddGroupHom x) s
    simp only [map_multiset_sum, Multiset.map_map, map_zero, neg_zero] at this
    rw [← this, ← Multiset.sum_map_neg]
    refine congrArg _ (Multiset.map_congr rfl fun w hw => ?_)
    simp [sq, h w hw]
  have k := Multiset.single_le_sum (s := l.map fun z => z.im ^ 2)
    (fun x hx => by obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hx; positivity) _ (Multiset.mem_map_of_mem _ hz)
  rw [e] at k
  exact Complex.ext (h z hz) (by simpa using le_antisymm k (sq_nonneg _))

end GeneralLinearForms.LanglandsGroupStatements.ArtinRepresentations₂
