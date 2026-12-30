import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Clifford
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Module Submodule ProP.Count Density Density.Clifford
open scoped Matrix Kronecker

variable {k G : Type} [Field k] [Group G] {r : ℕ} (ρ : G →* Mat r k)

theorem span_commutator_eq_top [CharZero k] (hr : 2 ≤ r)
    (gram : HasGram (adjoint fun γ => (ρ γ).trace) (r ^ 2 - 1) .univ) : span k (ρ '' commutator G) = ⊤ := by
  classical
  have : NeZero r := ⟨by omega⟩
  have rank := finrank_traceless k r
  have irreducible : IsIrreducibleOn (adjointRep ρ) ⊤ :=
    isIrreducibleOn_of_hasGram (by simpa [trace_adjointRep, ← rank] using gram)
  have either (S : Set (Mat r k)) (one : 1 ∈ S) (stable : ∀ γ, ∀ A ∈ S, ρ γ * A * ρ γ⁻¹ ∈ span k S) :
      span k S = ⊤ ∨ ∀ A ∈ S, ∃ c : k, A = c • 1 := by
    have split (x : traceless k r × k) : splitting k r x ∈ span k S ↔ x.1.1 ∈ span k S :=
      Submodule.add_mem_iff_left _ (smul_mem _ _ (subset_span one))
    have le (γ) : span k S ≤ (span k S).comap (LinearMap.mulLeftRight k (ρ γ, ρ γ⁻¹)) := span_le.2 (stable γ)
    obtain bot | top := irreducible ((span k S).comap (traceless k r).subtype) fun γ _ _ h => le γ h
    · refine .inr ((splitting k r).surjective.forall.2 fun x h => ⟨x.2, ?_⟩)
      simp [splitting_apply, (Submodule.eq_bot_iff _).1 bot x.1 ((split x).1 (subset_span h))]
    · exact .inl <| eq_top_iff'.2 <| (splitting k r).surjective.forall.2 fun x => (split x).2 (eq_top_iff'.1 top x.1)
  have plane (A : Mat r k) : span k {1, A} ≠ ⊤ := fun top => by
    have := (finrank_span_finset_le_card (R := k) {1, A}).trans Finset.card_le_two
    rw [Set.finrank, Finset.coe_pair, top, finrank_top] at this
    simp only [finrank_matrix, Fintype.card_fin, finrank_self] at this
    nlinarith
  refine (either (ρ '' commutator G) ⟨1, (commutator G).one_mem, ρ.map_one⟩ fun γ => Set.forall_mem_image.2 fun n hn =>
    subset_span ⟨_, Subgroup.Normal.conj_mem inferInstance n hn γ, by simp⟩).resolve_right fun scalar => ?_
  refine plane 1 (eq_top_mono (span_le.2 (Set.image_subset_iff.2 fun δ _ => ?_)) (irreducible.span_eq_top (by nlinarith)))
  obtain ⟨c, hc⟩ := (either {1, ρ δ} (.inl rfl) fun γ => by
    obtain ⟨c, hc⟩ := scalar (ρ (γ * δ * γ⁻¹ * δ⁻¹))
      ⟨_, Subgroup.commutator_mem_commutator (Subgroup.mem_top γ) (Subgroup.mem_top δ), rfl⟩
    rintro _ (rfl | rfl)
    exacts [subset_span (by simp [← map_mul]),
      mem_span_pair.2 ⟨0, c, by simpa [← map_mul] using congrArg (· * ρ δ) hc.symm⟩]).resolve_left (plane _) _ (.inr rfl)
  exact mem_span_pair.2 ⟨c, 0, by simp [hc]⟩

theorem mem_roots_charpoly {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n k} {x : k} :
    x ∈ A.charpoly.roots ↔ ∃ v ≠ 0, A *ᵥ v = x • v := by
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right' ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, eq_comm]
  simp

theorem div_mem_roots {γ : G} {x y : k} (hx : x ∈ (ρ γ).charpoly.roots) (hy : y ∈ (ρ γ).charpoly.roots) (ne : y ≠ 0) :
    x / y ∈ (ρ γ ⊗ₖ ρ γ⁻¹).charpoly.roots := by
  obtain ⟨v, v0, hv⟩ := mem_roots_charpoly.1 hx
  obtain ⟨w, w0, hw⟩ := mem_roots_charpoly.1 hy
  replace hw : ρ γ⁻¹ *ᵥ w = y⁻¹ • w := by
    rw [eq_inv_smul_iff₀ ne, ← Matrix.mulVec_smul, ← hw]
    simp [← map_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w0
  refine mem_roots_charpoly.2 ⟨fun z => v z.1 * w z.2, Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩, funext fun z => ?_⟩
  simpa [Matrix.mulVec, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm, div_eq_mul_inv]
    using congrArg₂ (· * ·) (congrFun hv z.1) (congrFun hw z.2)

variable [IsAlgClosed k] [NeZero r]

theorem exists_trace_pow_eq_div {γ : G} (hγ : γ ∈ commutator G) : ∃ x : Fin r → k,
    (∀ i, x i ∈ (ρ γ ⊗ₖ ρ γ⁻¹).charpoly.roots) ∧ (ρ γ).trace ^ r = (∑ i, x i) ^ r / ∏ i, x i := by
  have enumerate : ∀ (s : Multiset k) (n), s.card = n → ∃ x : Fin n → k, s = Finset.univ.val.map x := by
    rintro ⟨l⟩ _ rfl
    exact ⟨l.get, (congrArg Multiset.ofList (List.ofFn_get l).symm).trans (Fin.univ_val_map _).symm⟩
  obtain ⟨x, hx⟩ := enumerate (ρ γ).charpoly.roots r (by simp [IsAlgClosed.card_roots_eq_natDegree])
  have trace : (ρ γ).trace = ∑ i, x i := by rw [Matrix.trace_eq_sum_roots_charpoly, hx]; rfl
  have det : ∏ i, x i = 1 := by
    rw [Finset.prod_eq_multiset_prod, ← hx, ← Matrix.det_eq_prod_roots_charpoly]
    exact congrArg Units.val (Abelianization.commutator_subset_ker (Matrix.detMonoidHom.comp ρ).toHomUnits hγ)
  have ne : x 0 ≠ 0 := Finset.prod_ne_zero_iff.1 (ne_zero_of_eq_one det) 0 (Finset.mem_univ _)
  refine ⟨fun i => x i / x 0, fun i => div_mem_roots ρ (by simp [hx]) (by simp [hx]) ne, ?_⟩
  simp [trace, det, ← Finset.sum_div, div_pow, ne]

theorem exists_trace_pow_eq [CharZero k] {γ : Fin ((r * r) ^ r + 1) → G} {δ : G} (hγ : ∀ i, γ i ∈ commutator G)
    (h : ∀ i (m : ℕ), adjoint (fun γ => (ρ γ).trace) (γ i ^ m) = adjoint (fun γ => (ρ γ).trace) (δ ^ m)) :
    ∃ i j, i < j ∧ (ρ (γ i)).trace ^ r = (ρ (γ j)).trace ^ r := by
  classical
  have pow (A B : Mat r k) (m : ℕ) : (A ⊗ₖ B) ^ m = (A ^ m) ⊗ₖ (B ^ m) := by
    induction m <;> simp [pow_succ, Matrix.mul_kronecker_mul, *]
  have same (i) : (ρ (γ i) ⊗ₖ ρ (γ i)⁻¹).charpoly = (ρ δ ⊗ₖ ρ δ⁻¹).charpoly :=
    Tower.Charpoly.eq_of_trace_pow_eq fun m => by
      simpa only [pow, Matrix.trace_kronecker, ← map_pow, inv_pow, adjoint, sub_left_inj] using h i m
  choose x mem eq using fun i => exists_trace_pow_eq_div ρ (hγ i)
  obtain ⟨i, -, j, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .univ) (f := x)
    (t := Fintype.piFinset fun _ => (ρ δ ⊗ₖ ρ δ⁻¹).charpoly.roots.toFinset)
    (by simpa [Nat.lt_succ_iff] using Nat.pow_le_pow_left
          ((Multiset.toFinset_card_le _).trans (ρ δ ⊗ₖ ρ δ⁻¹).charpoly.card_roots') r)
    fun i _ => Fintype.mem_piFinset.2 fun l => Multiset.mem_toFinset.2 (same i ▸ mem i l)
  obtain lt | lt := ne.lt_or_gt <;> exact ⟨_, _, lt, by rw [eq, eq, e]⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
