import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Topology
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {d : ℕ}

theorem exists_open_stable_subgroup_le (O : Subgroup X.Q) (h : IsOpen (O : Set X.Q)) :
    ∃ O' : Subgroup X.Q, IsOpen (O' : Set X.Q) ∧ O' ≤ O ∧ ∀ e, ∀ q ∈ O', X.κ e q ∈ O' := by
  let O' : Subgroup X.Q := ⨅ e : X.E, O.comap (X.κ e).toMonoidHom
  have m : ∀ q, q ∈ O' ↔ ∀ e, X.κ e q ∈ O := fun q => by simp [O', Subgroup.mem_iInf]
  refine ⟨O', ?_, fun q hq => by simpa using (m q).1 hq 1, fun e q hq => (m _).2 fun e' => ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds O' (g := 1)
    have t : ∀ᶠ q in 𝓝 (1 : X.Q), ∀ e ∈ (Set.univ : Set X.E), X.κ e q ∈ O := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun e _ => ?_
      have c : Continuous fun z : X.Q × X.E => X.κ z.2 z.1 := X.con.2.2.comp continuous_swap
      exact c.continuousAt.preimage_mem_nhds (h.mem_nhds (by simp))
    filter_upwards [t] with q hq using (m q).2 fun e => hq e trivial
  · have := (m q).1 hq (e' * e)
    rwa [map_mul, MulAut.mul_apply] at this

theorem exists_finsupp_coordinate_eq_point_values {φ : Fin d → X.Q → ℚ_[p]} (li : LinearIndependent ℚ_[p] φ) (i : Fin d) :
    ∃ a : X.Q →₀ ℚ_[p], ∀ z : Fin d → ℚ_[p], z i = a.sum fun q r => r * ∑ k, φ k q * z k := by
  have top : Submodule.span ℚ_[p] (Set.range fun q k => φ k q) = ⊤ := by
    by_contra ne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    apply f0
    have c := Fintype.linearIndependent_iff.1 li (fun k => f (Pi.single k 1)) (funext fun q => by
      have h0 : f (fun k => φ k q) = 0 := hf (Submodule.subset_span ⟨q, rfl⟩)
      rw [show (fun k => φ k q) = ∑ k, φ k q • (Pi.single k 1 : Fin d → ℚ_[p]) by
        ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum] at h0
      simpa [Finset.sum_apply, mul_comm] using h0)
    exact (Pi.basisFun ℚ_[p] (Fin d)).ext fun i => by simpa using c i
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (top ▸ Submodule.mem_top : (Pi.single i 1 : Fin d → ℚ_[p]) ∈ _)
  refine ⟨a, fun z => ?_⟩
  have e1 : z i = ∑ k, (Pi.single i (1 : ℚ_[p]) : Fin d → ℚ_[p]) k * z k := by simp [Pi.single_apply]
  rw [e1, ← ha, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem exists_tendsto_of_tendsto_algebraMap {u : ℕ → ℚ_[p]} {z : ℂ_[p]} (h : Tendsto (fun k => algebraMap ℚ_[p] ℂ_[p] (u k)) atTop (𝓝 z)) :
    ∃ l, Tendsto u atTop (𝓝 l) := by
  have iso : Isometry (algebraMap ℚ_[p] ℂ_[p]) := AddMonoidHomClass.isometry_of_norm _ fun x => norm_algebraMap' ℂ_[p] x
  exact cauchySeq_tendsto_of_complete (iso.isUniformInducing.cauchy_map_iff.1 (by rw [Filter.map_map]; exact h.cauchySeq))

theorem combination_baseChange_mulVec_eq_sum (φ : Fin d → X.Q → ℚ_[p]) (A : Matrix (Fin d) (Fin d) ℚ_[p]) (y : Fin d → ℂ_[p]) (q : X.Q) :
    cb φ (bc A *ᵥ y) q = ∑ k, ∑ j, algebraMap ℚ_[p] ℂ_[p] (φ k q * A k j) * y j := by
  simp [cb, mulVec, dotProduct, Algebra.smul_def, Finset.mul_sum, mul_assoc]

def liV (φ : Fin d → X.Q → ℚ_[p]) (y : Fin d → ℂ_[p]) (q : X.Q) : Matrix (Fin d) (Fin d) ℚ_[p] →ₗ[ℚ_[p]] ℂ_[p] where
  toFun A := cb φ (bc A *ᵥ y) q
  map_add' A B := by
    show cb φ (bc (A + B) *ᵥ y) q = cb φ (bc A *ᵥ y) q + cb φ (bc B *ᵥ y) q
    simp only [combination_baseChange_mulVec_eq_sum, Matrix.add_apply, mul_add, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    show cb φ (bc (r • A) *ᵥ y) q = r • cb φ (bc A *ᵥ y) q
    rw [combination_baseChange_mulVec_eq_sum, combination_baseChange_mulVec_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
    ring

theorem combination_action_eq_matrix_functional {ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {φ : Fin d → X.Q → ℚ_[p]} (tf : TransformsBy ρ φ) (y : Fin d → ℂ_[p]) (g : X.E) (q : X.Q) :
    cb φ y (X.κ g q) = liV φ y q (ρ g⁻¹) := by
  show _ = cb φ (bc (ρ g⁻¹) *ᵥ y) q
  rw [combination_baseChange_mulVec_eq_sum]
  have h : ∀ i, φ i (X.κ g q) = ∑ k, ρ g⁻¹ k i * φ k q := fun i => by
    have := (tf.2 i).2 g⁻¹ q
    rwa [inv_inv] at this
  simp only [cb, h, Algebra.smul_def, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (ρ _ _ _)]

def liM (ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]) (e : X.E) (k : ℕ) : Matrix (Fin d) (Fin d) ℚ_[p] :=
  ((p : ℚ_[p]) ^ k)⁻¹ • (ρ ((e ^ p ^ k)⁻¹) - 1)

theorem difference_quotient_eq_matrix_functional {ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {φ : Fin d → X.Q → ℚ_[p]} (tf : TransformsBy ρ φ) (y : Fin d → ℂ_[p]) (e : X.E) (q : X.Q) (k : ℕ) :
    ((p : ℂ_[p]) ^ k)⁻¹ * (cb φ y (X.κ (e ^ p ^ k) q) - cb φ y q) = liV φ y q (liM ρ e k) := by
  have one : cb φ y q = liV φ y q 1 := by
    show _ = cb φ (bc 1 *ᵥ y) q
    rw [show bc (1 : Matrix (Fin d) (Fin d) ℚ_[p]) = 1 from Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  rw [combination_action_eq_matrix_functional tf, one, liM, map_smul, map_sub, Algebra.smul_def, map_inv₀, map_pow, map_natCast]


theorem exists_tendsto_difference_quotient_matrix (an : LogarithmConvergenceBounds) {ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {φ : Fin d → X.Q → ℚ_[p]} (tf : TransformsBy ρ φ) (li : LinearIndependent ℚ_[p] φ)
    (hcv : ∀ x, cb φ x ∈ evS X) (e : X.E) : ∃ L, Tendsto (liM ρ e) atTop (𝓝 L) := by
  have ent : ∀ r i, ∃ l, Tendsto (fun k => liM ρ e k r i) atTop (𝓝 l) := by
    intro r i
    have gq : ∀ q, ∃ l, Tendsto (fun k => ∑ k', φ k' q * liM ρ e k k' i) atTop (𝓝 l) := fun q => by
      refine exists_tendsto_of_tendsto_algebraMap (z := ActionLogarithm e (cb φ (Pi.single i (1 : ℂ_[p]))) q) ?_
      have := ev_lim an e (hcv (Pi.single i (1 : ℂ_[p]))) q
      simp only [difference_quotient_eq_matrix_functional tf] at this
      refine this.congr fun k => ?_
      show cb φ (bc (liM ρ e k) *ᵥ Pi.single i 1) q = _
      rw [combination_baseChange_mulVec_eq_sum]
      simp [Pi.single_apply, map_sum]
    choose g hg using gq
    obtain ⟨a, ha⟩ := exists_finsupp_coordinate_eq_point_values li r
    refine ⟨a.sum fun q s => s * g q, ?_⟩
    have h : ∀ k, liM ρ e k r i = a.sum fun q s => s * ∑ k', φ k' q * liM ρ e k k' i := fun k => ha (fun k' => liM ρ e k k' i)
    simp only [h, Finsupp.sum]
    exact tendsto_finsetSum _ fun q _ => (hg q).const_mul _
  choose l hl using ent
  exact ⟨Matrix.of l, tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun i => hl r i⟩

section
variable {ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {L : X.E → Matrix (Fin d) (Fin d) ℚ_[p]}

theorem padic_natCast_prime_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem tendsto_rep_pow_prime_pow_one (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (e : X.E) : Tendsto (fun k => ρ (e ^ p ^ k)) atTop (𝓝 1) := by
  have eq : ∀ k, ρ (e ^ p ^ k) = 1 + ((p : ℚ_[p]) ^ k) • liM ρ e⁻¹ k := fun k => by
    rw [liM, inv_pow, inv_inv, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ padic_natCast_prime_ne_zero), one_smul, add_sub_cancel]
  have := (tendsto_const_nhds (x := (1 : Matrix (Fin d) (Fin d) ℚ_[p]))).add
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul (hL e⁻¹))
  rw [zero_smul, add_zero] at this
  exact this.congr fun k => (eq k).symm

theorem log_limit_inv (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (e : X.E) : L e⁻¹ = -L e := by
  have eq : ∀ k, liM ρ e⁻¹ k = -(ρ (e ^ p ^ k) * liM ρ e k) := fun k => by
    rw [liM, liM, inv_pow, inv_inv, Matrix.mul_smul, mul_sub, mul_one, ← map_mul, mul_inv_cancel, map_one, ← smul_neg, neg_sub]
  have t := (((tendsto_rep_pow_prime_pow_one hL e).mul (hL e)).neg).congr fun k => (eq k).symm
  rw [one_mul] at t
  exact tendsto_nhds_unique (hL e⁻¹) t

theorem log_limit_conj (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (g u : X.E) : L (g * u * g⁻¹) = ρ g * L u * ρ g⁻¹ := by
  have h1 : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have eq : ∀ k, liM ρ (g * u * g⁻¹) k = ρ g * liM ρ u k * ρ g⁻¹ := fun k => by
    rw [liM, liM, conj_pow, show (g * u ^ p ^ k * g⁻¹)⁻¹ = g * (u ^ p ^ k)⁻¹ * g⁻¹ by group, map_mul, map_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [mul_sub, sub_mul, mul_one, h1]
  exact tendsto_nhds_unique (hL _) (((tendsto_const_nhds.mul (hL u)).mul tendsto_const_nhds).congr fun k => (eq k).symm)

def liS (L : X.E → Matrix (Fin d) (Fin d) ℚ_[p]) : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) ℚ_[p]) :=
  Submodule.span ℚ_[p] (Set.range fun u : X.G => L u.1)

theorem conj_mem_log_span (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (g : X.E) : ∀ s ∈ liS L, ρ g * s * ρ g⁻¹ ∈ liS L := by
  intro s hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [← log_limit_conj hL]
    exact Submodule.subset_span ⟨⟨_, X.geo.1.conj_mem _ u.2 g⟩, rfl⟩
  | zero => simp
  | add x y _ _ a b => rw [mul_add, add_mul]; exact Submodule.add_mem _ a b
  | smul r x _ a => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ r a

theorem commutator_log_mem_log_span (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (e : X.E) : ∀ s ∈ liS L, L e * s - s * L e ∈ liS L := by
  intro s hs
  have mem : ∀ k, ((p : ℚ_[p]) ^ k)⁻¹ • (ρ ((e ^ p ^ k)⁻¹) * s * ρ (e ^ p ^ k) - s) ∈ liS L := fun k => by
    have := conj_mem_log_span hL (e ^ p ^ k)⁻¹ s hs
    rw [inv_inv] at this
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ this hs)
  have eq : ∀ k, ((p : ℚ_[p]) ^ k)⁻¹ • (ρ ((e ^ p ^ k)⁻¹) * s * ρ (e ^ p ^ k) - s) = liM ρ e k * s * ρ (e ^ p ^ k) + s * liM ρ e⁻¹ k := fun k => by
    rw [liM, liM, inv_pow, inv_inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    congr 1
    noncomm_ring
  have t : Tendsto (fun k => liM ρ e k * s * ρ (e ^ p ^ k) + s * liM ρ e⁻¹ k) atTop (𝓝 (L e * s * 1 + s * L e⁻¹)) :=
    (((hL e).mul tendsto_const_nhds).mul (tendsto_rep_pow_prime_pow_one hL e)).add (tendsto_const_nhds.mul (hL e⁻¹))
  rw [mul_one, log_limit_inv hL, mul_neg, ← sub_eq_add_neg] at t
  exact (Submodule.closed_of_finiteDimensional (liS L)).mem_of_tendsto t (Eventually.of_forall fun k => by rw [← eq k]; exact mem k)

def liW (L : X.E → Matrix (Fin d) (Fin d) ℚ_[p]) : FreeMagma X.E → Matrix (Fin d) (Fin d) ℚ_[p]
  | .of e => L e
  | .mul u v => liW L v * liW L u - liW L u * liW L v

theorem commutator_wordMatrix_mem_log_span (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (w : FreeMagma X.E) : ∀ s ∈ liS L, liW L w * s - s * liW L w ∈ liS L := by
  induction w with
  | ih1 e => exact commutator_log_mem_log_span hL e
  | ih2 u v a b =>
    intro s hs
    have := (liS L).sub_mem (b _ (a s hs)) (a _ (b s hs))
    convert this using 1
    simp only [liW]
    noncomm_ring

theorem wordMatrix_mem_log_span_of_hasGeometricLetter (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (w : FreeMagma X.E) : HasGeometricLetter w → liW L w ∈ liS L := by
  induction w with
  | ih1 e => intro h; exact Submodule.subset_span ⟨⟨e, h⟩, rfl⟩
  | ih2 u v a b =>
    rintro (h | h)
    · exact commutator_wordMatrix_mem_log_span hL v _ (a h)
    · have := commutator_wordMatrix_mem_log_span hL u _ (b h)
      show liW L v * liW L u - liW L u * liW L v ∈ _
      rw [← neg_sub]
      exact neg_mem this

theorem combination_sub₂ (φ : Fin d → X.Q → ℚ_[p]) (a b : Fin d → ℂ_[p]) : cb φ (a - b) = cb φ a - cb φ b :=
  funext fun q => by simp [cb, smul_sub, Finset.sum_sub_distrib]

theorem logOperator_combination {φ : Fin d → X.Q → ℚ_[p]} (tf : TransformsBy ρ φ) (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (e : X.E) (y : Fin d → ℂ_[p]) :
    ActionLogarithm e (cb φ y) = cb φ (bc (L e) *ᵥ y) := funext fun q => by
  unfold ActionLogarithm
  refine Tendsto.limUnder_eq ?_
  simp only [difference_quotient_eq_matrix_functional tf]
  exact ((liV φ y q).continuous_of_finiteDimensional.tendsto _).comp (hL e)

theorem word_operator_combination {φ : Fin d → X.Q → ℚ_[p]} (tf : TransformsBy ρ φ) (hL : ∀ e, Tendsto (liM ρ e) atTop (𝓝 (L e))) (w : FreeMagma X.E) :
    ∀ y, wd w (cb φ y) = cb φ (bc (liW L w) *ᵥ y) := by
  have hb : ∀ A : Matrix (Fin d) (Fin d) ℚ_[p], bc A = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix A := fun _ => rfl
  induction w with
  | ih1 e => exact logOperator_combination tf hL e
  | ih2 u v a b =>
    intro y
    show wd v (wd u (cb φ y)) - wd u (wd v (cb φ y)) = _
    simp only [a, b, liW, hb, map_sub, map_mul, sub_mulVec, mulVec_mulVec, combination_sub₂]
end

theorem words_logarithm_combinations_of_bounds (an : LogarithmConvergenceBounds) (k0 : K0) : WordsAreLogarithmCombinations := by
  intro p _ X O c w hO hw
  obtain ⟨O', o1, o2, o3⟩ := exists_open_stable_subgroup_le O hO
  obtain ⟨-, -, d, ρ, φ, tf, li, all, stab⟩ := (an p X).2 O' c o1
  have hcv : ∀ x, cb φ x ∈ evS X := fun x => mem_evS_of_polynomialOnSubgroup an o1 (stab o3 x)
  choose L hL using fun e => exists_tendsto_difference_quotient_matrix an tf li hcv e
  obtain ⟨x, hx⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (wordMatrix_mem_log_span_of_hasGeometricLetter hL w hw)
  refine ⟨x, fun f hf => ?_⟩
  obtain ⟨y, rfl⟩ := all f (polynomialOnSubgroup_mono hf o2 le_rfl)
  rw [word_operator_combination tf hL, ← hx]
  funext q
  show liV φ y q _ = _
  simp only [Finsupp.sum, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, logOperator_combination tf hL]
  rfl

end
end ProPGrothendieck.SurfaceGroupOuterActions.A
