import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Remez
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.Parameters
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.Traces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
open Filter Matrix ProP.Family ProP.Count ProP.Count.Edges

variable {l g n r δ A A' ρ : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {M : Monodromy l Ω n} {κ : ℂ ≃+* ℂ_[l]}
  {S S' U V : Type} [Fintype S] [Fintype S'] {R : V → Summand Ω r} {i : V → Fin (n + 1)} {centre : V → V}

variable (M A) in
def HasRemez (x : S → Tuple l g n → ℂ_[l]) : Prop :=
  ∀ m, 0 < m → ∃ C : ℝ, ∀ᶠ j in M.filter, ∀ (a : S → ℂ_[l]) (ε : ℝ),
    (∀ γ ∈ M.powers m j, ‖∑ t, a t * x t γ‖ ≤ ε) → ∀ s, ‖a s‖ ≤ C * ((M.scale j : ℝ) ^ A * ε)

theorem HasRank.card_prod_le {y : S → U → ℂ_[l]} {x : S → S' → Tuple l g n → ℂ_[l]}
    (hy : LinearIndependent ℂ_[l] y) (hx : ∀ s, HasRemez A' M (x s)) (hA : A' < A)
    (h : HasRank M A ρ fun (s : S × S') γ => x s.1 s.2 γ.2 * y s.1 γ.1) : Fintype.card (S × S') ≤ ρ := by
  classical
  refine h.card_le hA fun m hm s => ?_
  obtain ⟨F, c, dual⟩ := exists_dual_evaluations hy s.1
  obtain ⟨C, hC⟩ := hx s.1 m hm
  refine ⟨C * ∑ u ∈ F, ‖c u‖, hC.mono fun j hj a ε ha => ?_⟩
  refine (hj (fun t => a (s.1, t)) ((∑ u ∈ F, ‖c u‖) * ε) (fun γ hγ => ?_) s.2).trans_eq (by ring)
  rw [eq_sum_of_dual dual fun s => ∑ t, a (s, t) * x s t γ, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun u _ => norm_mul_le_of_le le_rfl ?_
  simpa only [Fintype.sum_prod_type, Finset.sum_mul, mul_assoc] using ha (u, γ) hγ

variable (κ R i) in
def adicEdgeBlock (γ : Tuple l g n) (v : Edge centre) : Mat r ℂ_[l] :=
  (R v).block κ (γ (i v)).val * (R v).block κ (γ (i (centre v))).val⁻¹

theorem hasRemez_monomials [Finite V] (hr : 0 < r) (hR : ∀ v, R (centre v) = R v) (h : M.IsDenseOn κ R i) :
    ∃ Θ : ℕ, ∀ (δ N : ℕ) (e : Fin δ → Edge centre) (S : Type) [Fintype S] (s : S → Fin δ → Fin r × Fin r),
      δ ≤ N → (LinearIndependent ℂ_[l] fun μ => edgePolynomial ℂ_[l] e (s μ)) →
      HasRemez (Θ * (N * r + 1)) M fun μ γ => ∏ a, adicEdgeBlock κ R i γ (e a) (s μ a).1 (s μ a).2 := by
  obtain ⟨Θ, h⟩ := remez_of_linearIndependent h
  refine ⟨Θ, fun δ N e S _ s le hs m hm => ?_⟩
  obtain ⟨C, hC⟩ := h (N * r) m S _ hm hs fun w hw => (exists_isWeightedHomogeneous hr e w hw).imp fun D hD =>
    ⟨hD.1.trans (Nat.mul_le_mul_right r le), fun μ => hD.2 _⟩
  choose D hD using fun v => exists_norm_det_block_le κ (R v)
  refine ⟨C * ∏ a, D (e a), ?_⟩
  filter_upwards [hC, eventually_all.2 fun v => eventually_adjugate_block M κ (R v)] with j hj hadj z ε hz μ
  refine (hj z ((∏ a, D (e a)) * ε) (fun γ hγ => ?_) μ).trans_eq (by ring)
  simp only [aeval_edgePolynomial fun v => (R v).block κ (γ (i v)).val, hR,
    hadj _ γ (powers_le_group M m j hγ), Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_left_comm (z _), ← Finset.mul_sum]
  refine norm_mul_le_of_le ?_ (hz γ hγ)
  rw [norm_prod]
  gcongr
  exact hD ..

theorem hasRemez_monomials_mul_diagonal [Finite V] (o : Fin r) (hR : ∀ v, R (centre v) = R v) (h : M.IsDenseOn κ R i) :
    ∃ Θ : ℕ, ∀ (δ N : ℕ) (e : Fin δ → Edge centre) (S B : Type) [Fintype S] (s : S → Fin δ → Fin r × Fin r)
      (F : Finset B) (pad : B → Edge centre), δ + F.card ≤ N →
      (LinearIndependent ℂ_[l] fun μ => edgePolynomial ℂ_[l] e (s μ)) → HasRemez (Θ * (N * r + 1)) M fun μ γ =>
        (∏ a, adicEdgeBlock κ R i γ (e a) (s μ a).1 (s μ a).2) * ∏ b ∈ F, adicEdgeBlock κ R i γ (pad b) o o := by
  obtain ⟨Θ, h⟩ := hasRemez_monomials o.pos hR h
  refine ⟨Θ, fun δ N e S B _ s F pad le hs => ?_⟩
  let e' (a : Fin F.card) := pad (F.equivFin.symm a)
  have ne : edgePolynomial ℂ_[l] e' (fun _ => (o, o)) ≠ 0 := fun zero => by
    simpa [zero] using aeval_edgePolynomial (k := ℂ_[l]) (fun _ => (1 : Mat r ℂ_[l])) e' fun _ => (o, o)
  have := h _ N (Fin.append e e') S (fun μ => Fin.append (s μ) fun _ => (o, o)) le <| by
    simp only [edgePolynomial, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    exact hs.map_injOn (LinearMap.mulRight ℂ_[l] _) (mul_left_injective₀ ne).injOn
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] at this
  simpa only [← F.prod_coe_sort, ← F.equivFin.symm.prod_comp] using this

lemma prod_mul_mem_span {Γ I J k : Type} [Field k] (P : Fin δ → Matrix I S k) (Q : Fin δ → Matrix S' J k)
    (X : Γ → Fin δ → Matrix S S' k) (s : Fin δ → I × J) :
    (fun γ => ∏ a, (P a * X γ a * Q a) (s a).1 (s a).2) ∈ Submodule.span k
      (Set.range fun (t : Fin δ → S × S') γ => ∏ a, X γ a (t a).1 (t a).2) := by
  refine (Submodule.mem_span_range_iff_exists_fun k).2
    ⟨fun t => ∏ a, P a (s a).1 (t a).1 * Q a (t a).2 (s a).2, funext fun γ => ?_⟩
  have (a : Fin δ) (x : I) (y : J) :
      (P a * X γ a * Q a) x y = ∑ t : S × S', P a x t.1 * Q a t.2 y * X γ a t.1 t.2 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_right_comm]
  simp only [this, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

variable (κ R i) in
def columnBlock (γ : SymplecticTuple g (Edge centre) × Tuple l g n) (v : Edge centre) :
    Matrix (Fin (g + g) ⊕ Fin r) (Fin r) ℂ_[l] :=
  fromRows (((γ.1.1 v).map (Int.cast : ℤ → ℂ) * (R v).incl).map κ) (adicEdgeBlock κ R i γ.2 v)

lemma columnBlock_eq (γ : SymplecticTuple g (Edge centre) × Tuple l g n) (v : Edge centre) :
    columnBlock κ R i γ v = fromBlocks (1 : Mat (g + g) ℂ_[l]) 0 0 ((R v).proj.map κ) *
      tateColumn (fun v => i (centre v.1)) (fun v => i v.1) γ v (((R v).incl * (R v).proj).map κ) *
        (R v).incl.map κ := by
  simp only [columnBlock, adicEdgeBlock, block_mul_block_inv, tateColumn, column_apply, fromBlocks_mul_fromRows,
    fromRows_mul, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul, Matrix.mul_one]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_assoc, (R v).proj_mul_incl, Matrix.mul_one, Matrix.map_mul]
  simp [Function.comp_def]

theorem pow_le_of_hasRank [Finite V] {D : ℕ} {K : Finset (Edge centre × Fin (g + g) × Fin r)} (hr : 0 < r)
    (hc : ∀ v, centre (centre v) = centre v) (hR : ∀ v, R (centre v) = R v) (h : M.IsDenseOn κ R i)
    (hD : Nat.card (Edge centre) * (r ^ 2 - 1) = D) (hK : AreAlgebraicallyIndependentOn (orbit fun v => (R v.1).incl) K) :
    ∃ Θ : ℕ, ∀ N, ∃ e : Fin ((D + K.card) * N) → Edge centre, ∀ ρ,
      (HasRank M (Θ * ((D + K.card) * N + 1)) ρ fun s γ =>
        columnProduct (tateColumn (fun v => i (centre v.1)) (fun v => i v.1) γ ∘ e)
          (fun a => ((R (e a)).incl * (R (e a)).proj).map κ) s) → (N + 1) ^ (D + K.card) ≤ ρ := by
  classical
  have o : Fin r := ⟨0, hr⟩
  obtain ⟨Θ, remez⟩ := hasRemez_monomials_mul_diagonal o hR h
  refine ⟨Θ * r + 1, fun N => ?_⟩
  obtain ⟨e, s, hs⟩ := Edges.exists_linearIndependent ℂ_[l] hr hc hD N
  have π : Fin ((D + K.card) * N) ≃ Fin (D * N) ⊕ K × Fin N := Fintype.equivOfCardEq (by simp [add_mul])
  let edge : Fin (D * N) ⊕ K × Fin N → Edge centre := Sum.elim e fun b => b.1.1.1
  refine ⟨fun a => edge (π a), fun ρ hρ => ?_⟩
  replace hρ : HasRank M ((Θ * r + 1) * ((D + K.card) * N + 1)) ρ fun (t : _ → _ × _) γ =>
      ∏ a, columnBlock κ R i γ (edge a) (t a).1 (t a).2 := hρ.of_mem_span fun t => by
    simp only [columnBlock_eq, ← π.prod_comp]
    exact prod_mul_mem_span _ _ _ fun a => t (π a)
  have padded (μ : K → Fin (N + 1)) := remez _ ((D + K.card) * N) e _ (K × Fin N) s {b | ¬b.2.val < μ b.1}
    (fun b => b.1.1.1) ((Nat.add_le_add_left (Finset.card_le_univ _) _).trans (by simp [add_mul])) hs
  refine le_trans (by simp [pow_add, mul_comm]) (HasRank.card_prod_le
    (linearIndependent_map (hK N) (κ : ℂ →+* ℂ_[l])) padded ?_ (hρ.of_mem_span fun ⟨μ, ν⟩ => ?_))
  · generalize (D + K.card) * N = δ
    nlinarith
  refine Submodule.subset_span ⟨Sum.elim (fun a => (.inr (s ν a).1, (s ν a).2)) fun b =>
    if b.2.val < μ b.1 then (.inl b.1.1.2.1, b.1.1.2.2) else (.inr o, o), funext fun γ => ?_⟩
  dsimp only
  rw [Fintype.prod_sum_type, mul_assoc]
  refine congrArg₂ (· * ·) rfl ?_
  trans ∏ b : K × Fin N, if b.2.val < μ b.1 then κ (orbit (fun v => (R v.1).incl) γ.1 b.1) else
    adicEdgeBlock κ R i γ.2 b.1.1.1 o o
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Sum.elim_inr]
    split_ifs <;> rfl
  rw [Finset.prod_ite, mul_comm]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp [← Finset.prod_filter, Fin.card_filter_val_lt, Fin.is_le]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
