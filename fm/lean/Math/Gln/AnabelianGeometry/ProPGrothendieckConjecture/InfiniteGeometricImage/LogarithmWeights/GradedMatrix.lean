import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightVectors

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
theorem exists_basis_adapted_to_flag₂ {k : Type} [Field k] {r : ℕ} (H : ℕ → Set (Fin r → k)) (h0 : H 0 ⊆ {0}) (N : ℕ) (hN : Submodule.span k (H N) = ⊤) :
    ∃ (P : Matrix (Fin r) (Fin r) k) (o : Fin r → ℕ), IsUnit P ∧ (∀ b, o b < N ∧ Pᵀ b ∈ H (o b + 1)) ∧ ∀ s ≤ N, ∀ y, P *ᵥ y ∈ H s → ∀ a, s ≤ o a → y a = 0 := by
  obtain ⟨b, o, b1, b2, b3⟩ : ∃ (b : Set (Fin r → k)) (o : _ → ℕ), LinearIndepOn k id b ∧ (∀ x ∈ b, o x < N ∧ x ∈ H (o x + 1)) ∧ ∀ s ≤ N, H s ⊆ Submodule.span k {x ∈ b | o x < s} :=
    N.rec ⟨∅, 0, linearIndepOn_empty _ _, nofun, fun s l x m => h0 (Nat.le_zero.1 l ▸ m) ▸ zero_mem _⟩ fun n ⟨b, o, b1, b2, b3⟩ => by
      obtain ⟨c, c1, c2, c3, c4⟩ := exists_linearIndepOn_id_extension b1 (Set.subset_union_left (t := H (n + 1)))
      have : ∀ x ∈ c, (if x ∈ b then o x else n) < n + 1 ∧ x ∈ H ((if x ∈ b then o x else n) + 1) := fun x m => by
        split_ifs with w
        exacts [(b2 x w).imp_left Nat.lt_succ_of_lt, ⟨n.lt_succ_self, (c1 m).resolve_left w⟩]
      exact ⟨c, _, c4, this, fun s l => (Nat.of_le_succ l).elim (fun l => (b3 s l).trans (Submodule.span_mono fun x m => ⟨c2 m.1, (if_pos m.1).trans_lt m.2⟩))
        fun e => e ▸ (Set.subset_union_right.trans c3).trans (Submodule.span_mono fun x m => ⟨m, (this x m).1⟩)⟩
  let B := Module.Basis.mk b1 (hN.ge.trans (Submodule.span_le.2 ((b3 N le_rfl).trans (Submodule.span_mono fun x m => ⟨⟨x, m.1⟩, rfl⟩))))
  obtain ⟨B, e⟩ : ∃ B : Module.Basis (Fin r) k (Fin r → k), Set.range B = b := ⟨B.reindex (B.indexEquiv (Pi.basisFun k _)), by simp [B]⟩
  refine ⟨(of B)ᵀ, o ∘ B, linearIndependent_cols_iff_isUnit.1 B.linearIndependent, fun a => b2 _ (e.le ⟨a, rfl⟩), fun s l y m a w => by_contra fun n => w.not_gt
    ((B.mem_span_image (s := {a | o (B a) < s})).1 (Submodule.span_mono (fun x m => (e.ge m.1).imp fun a u => ⟨show o (B a) < s from u ▸ m.2, u⟩) (b3 s l m)) (Finsupp.mem_support_iff.2 ?_))⟩
  rwa [mulVec_transpose, vecMul_eq_sum, show ∑ i, y i • of B i = ∑ i, y i • B i from rfl, B.repr_sum_self]
section
variable {k : Type} [Field k] {α β : k} {r : ℕ} {μ : Fin r → k} {B g B' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)}
variable (α β) in
def hw (c : k) : Submodule k (PolynomialPowerSeries k⟦X⟧) := ⨅ (i : ℕ) (n) (j : ℕ) (_ : i * α + j * β ≠ c), LinearMap.ker (kc i n j)
theorem mem_hw_iff_coeff_eq_zero {c f} : f ∈ hw α β c ↔ ∀ (i : ℕ) n (j : ℕ), i * α + j * β ≠ c → cf i n j f = 0 := by simp only [hw, Submodule.mem_iInf]; rfl
theorem mul_mem_weightSpace {c c' d f f'} (a : f ∈ hw α β c) (b : f' ∈ hw α β c') (e : c + c' = d) : f * f' ∈ hw α β d := mem_hw_iff_coeff_eq_zero.2 fun i n j o => polynomialPowerSeries_coeff_mul.trans (Finset.sum_eq_zero fun u p => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w q =>
  mul_eq_zero.2 (or_iff_not_imp_left.2 fun x => mem_hw_iff_coeff_eq_zero.1 b _ _ _ fun y => x (mem_hw_iff_coeff_eq_zero.1 a _ _ _ fun z => o (by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 p, ← Finset.HasAntidiagonal.mem_antidiagonal.1 q]; push_cast; linear_combination y + z + e))))
theorem mem_hw_of_iterate_Tm_eq_zero [CharZero k] {κ : k} (m : ℕ) (h : (Tm α β κ μ μ)^[m] B = 0) (a b) : B a b ∈ hw α β (μ b + κ - μ a) := by
  induction m generalizing B with
  | zero => simp [show B = 0 from h]
  | succ m ih =>
    refine mem_hw_iff_coeff_eq_zero.2 fun i n j o => by_contra fun z => ?_
    obtain ⟨D, hD⟩ := exists_bound_cf_eq_zero (B a b) (j + 1)
    refine (show ∀ m, cf i (n + m) j (B a b) ≠ 0 from fun m => m.rec z fun m u v => mul_ne_zero (sub_ne_zero.2 o) u ?_) D (hD _ le_add_self i j j.lt_succ_self)
    have := mem_hw_iff_coeff_eq_zero.1 (ih h) i (n + m) j o
    simp only [Tm, of_apply, polynomialPowerSeries_coeff_add, cf_D0_eq_weight_mul_add, polynomialPowerSeries_coeff_smul, show cf i (n + m + 1) j (B a b) = 0 from v] at this
    linear_combination this
theorem good_matrix_of_triangular (φ : k →+ ℝ) (a0 : φ α < 0) (w : ∀ a b, B a b ∈ hw α β (μ b + (β - α) - μ a)) (c : Fin r → k) (c0 : α ≠ β → c = 0) (o : Fin r → ℕ) (N : ℕ) (oN : ∀ a, o a < N) (s : 0 < φ β ∨ φ α ≤ φ β)
    (h : φ α = φ β → ∀ a b, (B a b ≠ 0 → c a = c b) ∧ ∀ n, cf 0 n 0 (B a b - if a = b then c a • 1 else 0) ≠ 0 → o b < o a) (h' : φ α ≠ φ β → c = 0) (Ω : Type) [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) :
    Gd β μ φ (j (C α * X) • B.map (mp j.toRingHom)) := by
  refine ⟨fun a => j (C α * X) * algebraMap _ _ (c a), fun a => (Finset.univ.filter fun x => φ (μ x) < φ (μ a)).card * N + o a, fun a b l => ⟨fun p => by simp [h' (a0.trans p).ne], fun z => ?_⟩⟩
  obtain ⟨n, i, z⟩ : ∃ n i, cf i n l (B a b - if a = b then c a • 1 else 0) ≠ 0 := by
    by_contra! y
    rw [show _ - _ = j (C α * X) • mp j.toRingHom (B a b - if a = b then c a • 1 else 0) by
      rw [map_sub, smul_sub]; congr 1; split_ifs <;> simp [mp, Algebra.smul_def, PowerSeries.algebraMap_apply, ← j.commutes], show ∀ (t : Ω) (f : PolynomialPowerSeries Ω), coeff l (t • f) = t • coeff l f from fun _ _ => rfl, mp, coeff_map, show coeff l (B a b - if a = b then c a • 1 else 0) = 0 from Polynomial.ext fun n => PowerSeries.ext fun i => (y n i).trans (by simp)] at z
    simp at z
  have e := not_not.1 (mt (mem_hw_iff_coeff_eq_zero.1 (sub_mem (w a b) (show _ ∈ hw α β _ by
    split_ifs with u
    · obtain v | v := eq_or_ne α β
      · exact Submodule.smul_mem _ _ (mem_hw_iff_coeff_eq_zero.2 fun i n j o => by rw [← map_one io, cf_io_eq_ite]; by_cases i = 0 <;> by_cases j = 0 <;> simp_all [coeff_one])
      · simp [c0 v]
    · exact zero_mem _)) i n l) z)
  replace e := congrArg φ e
  simp only [← nsmul_eq_mul, map_add, map_sub, map_nsmul] at e ⊢
  simp only [nsmul_eq_mul] at e ⊢
  have i0 := mul_nonneg i.cast_nonneg (neg_pos.2 a0).le
  refine ⟨by linarith, fun p => ⟨?_, (em _).elim (fun q => (em (a = b)).elim (· ▸ rfl) fun u => by rw [(h q a b).1 fun v => z (by simp [u, v])]) fun q => by simp [h' q]⟩⟩
  have l0 := mul_nonneg l.cast_nonneg (neg_nonneg.2 p)
  replace s := s.resolve_left p.not_gt
  obtain u | u := (show φ (μ b) ≤ φ (μ a) by linarith).lt_or_eq
  · exact (Nat.add_lt_add_left (oN b) _).trans_le (((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ (Finset.card_lt_card ⟨fun x => by simpa using fun m => m.trans u, fun m => by simpa [u] using @m b⟩))).trans le_self_add)
  have q : φ α = φ β := by linarith
  obtain rfl : i = 0 := by simpa [a0.ne] using show i * φ α = 0 by linarith
  obtain rfl : l = 0 := by simpa [q ▸ a0.ne] using show l * φ β = 0 by linarith
  exact u ▸ Nat.add_lt_add_left ((h q a b).2 n z) _
end
end ProPGrothendieck.SO.P
