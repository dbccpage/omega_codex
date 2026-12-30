import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.CartanClosedSubgroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm.LieDerivative

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
open Filter Topology Submodule Matrix
open Forms.Rigidity.MochizukiProPIsomorphism (IsCharacter)

variable (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] {K : Type} [NontriviallyNormedField K]

section spaces
variable {X : Type} [TopologicalSpace X] [MulAction G X] (W : Submodule K (X → K))

structure IsFiniteSpace : Prop where
  continuous_orbit (y : X) : Continuous fun γ : G => γ • y
  tendsto_pow (γ : G) (y : X) : Tendsto (fun j => γ ^ p ^ j • y) atTop (𝓝 y)
  finite : FiniteDimensional K W
  continuous {f} : f ∈ W → Continuous f
  stable (γ : G) {f} : f ∈ W → (fun y => f (γ • y)) ∈ W

structure Coordinates where
  n : ℕ
  b : X → Fin n → K
  π : G →* Matrix (Fin n) (Fin n) K
  log : G → Matrix (Fin n) (Fin n) K
  span_eq : span K (.range b) = ⊤
  mem_iff {f} : f ∈ W ↔ ∃ v, (fun y => v ⬝ᵥ b y) = f
  smul (γ : G) (y : X) : b (γ • y) = π γ *ᵥ b y
  continuous : Continuous π
  hasLog (γ : G) : HasLog p (π γ) (log γ)

variable {p G W} {U : Submodule K (X → K)} {f : X → K}

theorem IsFiniteSpace.mono (h : IsFiniteSpace p G W) (le : U ≤ W) (stable : ∀ (γ : G), ∀ f ∈ U, (fun y => f (γ • y)) ∈ U) :
    IsFiniteSpace p G U :=
  have := h.finite
  ⟨h.1, h.2, finiteDimensional_of_le le, fun hf => h.continuous (le hf), fun γ => stable γ _⟩

variable [Fact p.Prime] [CharZero K]

omit [TopologicalSpace X] in
theorem Coordinates.hasSlope (B : Coordinates p G W) (v : Fin B.n → K) (γ : G) (y : X) :
    HasSlope p (fun m => v ⬝ᵥ B.b (γ ^ m • y)) (v ⬝ᵥ B.log γ *ᵥ B.b y) :=
  ⟨_, (Continuous.tendsto (f := fun a => v ⬝ᵥ a *ᵥ B.b y) (by fun_prop) _).comp (B.hasLog γ), fun j => by
    simp [B.smul, smul_mulVec, sub_mulVec, NeZero.ne p]⟩

omit [TopologicalSpace X] in
theorem Coordinates.lie_eq (B : Coordinates p G W) (v : Fin B.n → K) (γ : G) :
    lie p γ (fun y => v ⬝ᵥ B.b y) = fun y => v ⬝ᵥ B.log γ *ᵥ B.b y :=
  funext fun y => (B.hasSlope v γ y).lie_eq fun _ => rfl

namespace IsFiniteSpace
variable [CompleteSpace K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (h : IsFiniteSpace p G W)
include h

omit [CharZero K] in
theorem nonempty_coordinates : Nonempty (Coordinates p G W) := by
  have := h.finite
  let e := Module.finBasis K W
  let b (y i) := (e i).1 y
  have top : span K (.range b) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 (e.linearIndependent.map' W.subtype W.ker_subtype)
  have iff {f} : f ∈ W ↔ ∃ v, (fun y => v ⬝ᵥ b y) = f := by
    simp [e.mem_submodule_iff', funext_iff, dotProduct, b, eq_comm]
  let E : Matrix (Fin (Module.finrank K W)) _ K →ₗ[K] X → Fin _ → K :=
    ⟨⟨fun a y => a *ᵥ b y, fun _ _ => funext fun _ => add_mulVec ..⟩, fun c a => funext fun y => smul_mulVec c a (b y)⟩
  have embedding : IsClosedEmbedding E := LinearMap.isClosedEmbedding_of_injective <| LinearMap.ker_eq_bot.2
    fun a a' eq => toLin'.injective (LinearMap.ext_on_range top (congrFun eq))
  obtain ⟨π, smul⟩ : ∃ π : G →* Matrix _ _ K, ∀ γ y, π γ *ᵥ b y = b (γ • y) := by
    choose π hπ using fun γ i => iff.1 (h.stable γ (e i).2)
    have smul (γ y) : of (π γ) *ᵥ b y = b (γ • y) := funext fun i => congrFun (hπ γ i) y
    exact ⟨⟨⟨fun γ => of (π γ), embedding.injective (by simp [E, smul])⟩,
      fun _ _ => embedding.injective (by simp [E, smul, ← mulVec_mulVec, mul_smul])⟩, smul⟩
  have cont : Continuous b := continuous_pi fun i => h.continuous (e i).2
  choose log hasLog using fun γ => exists_hasLog (p := p) (a := π γ) <| embedding.tendsto_nhds_iff.2 <|
    tendsto_pi_nhds.2 fun y => by
      simpa [E, ← map_pow, smul, Function.comp_def] using (cont.tendsto y).comp (h.tendsto_pow γ y)
  exact ⟨_, b, π, log, top, iff, fun γ y => (smul γ y).symm, embedding.continuous_iff.2 <|
    continuous_pi fun y => (cont.comp (h.continuous_orbit y)).congr fun γ => (smul γ y).symm, hasLog⟩

theorem isDifferentiable (hf : f ∈ W) : IsDifferentiable p G f := by
  obtain ⟨B⟩ := h.nonempty_coordinates
  obtain ⟨v, rfl⟩ := B.mem_iff.1 hf
  exact fun γ y => HasSlope.hasSlope_lie (f := (v ⬝ᵥ B.b ·)) (B.hasSlope v γ y)

theorem lie_mem (hf : f ∈ W) (γ : G) : lie p γ f ∈ W := by
  obtain ⟨B⟩ := h.nonempty_coordinates
  obtain ⟨v, rfl⟩ := B.mem_iff.1 hf
  exact B.mem_iff.2 ⟨v ᵥ* B.log γ, by simp only [B.lie_eq, dotProduct_mulVec]⟩

theorem lieSum_mem {k : Type} [CommRing k] [Algebra k K] (hf : f ∈ W) (ξ : G →₀ k) : lieSum p ξ f ∈ W := by
  rw [lieSum_eq]
  exact sum_mem fun γ _ => W.smul_of_tower_mem _ (h.lie_mem hf γ)

theorem eventually_mem (stable : ∀ γ : G, ∀ f ∈ W, f ∈ U → lie p γ f ∈ U) :
    ∀ᶠ γ : G in 𝓝 1, ∀ f ∈ W, f ∈ U → (fun y => f (γ • y)) ∈ U := by
  obtain ⟨B⟩ := h.nonempty_coordinates
  filter_upwards [(B.continuous.matrix_transpose.tendsto' 1 1 (by simp)).eventually eventually_isMatrixNearOne] with γ near f hf
  obtain ⟨v, rfl⟩ := B.mem_iff.1 hf
  simp only [B.smul, dotProduct_mulVec, ← mulVec_transpose]
  refine near.mulVec_mem (B.hasLog γ).transpose (W := U.comap (of B.b)ᵀ.vecMulLinear) (fun v hv => ?_) v
  have := stable γ _ (B.mem_iff.2 ⟨v, rfl⟩) hv
  simp only [B.lie_eq, dotProduct_mulVec, ← mulVec_transpose] at this
  exact this

theorem exists_sum_eq [IsTopologicalGroup G] [CompactSpace G] (cartan : Cartan p) {W₀ : Submodule ℚ_[p] (X → ℚ_[p])}
    (h₀ : IsFiniteSpace p G W₀) (s : Finset G) (c : G → K)
    (zero : ∀ f ∈ W₀, ∀ y, ∑ γ ∈ s, c γ * algebraMap _ K (lie p γ f y) = 0) :
    ∃ ν : G →₀ K, (∀ n ∈ ν.support, ∀ f ∈ W₀, ∀ y, f (n • y) = f y) ∧
      ∀ f ∈ W, ∀ y, ∑ γ ∈ s, c γ * lie p γ f y = ∑ n ∈ ν.support, ν n * (f (n • y) - f y) := by
  obtain ⟨B⟩ := h.nonempty_coordinates
  obtain ⟨B₀⟩ := h₀.nonempty_coordinates
  obtain ⟨ν, support, eq⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 <|
    cartan G K s _ _ B₀.π B.π (·) _ _ (c ·) B₀.continuous B.continuous (B₀.hasLog ·) (B.hasLog ·) <| by
      ext i j
      have : ∑ γ ∈ s, c γ • Algebra.linearMap ℚ_[p] K ∘ₗ .proj i ∘ₗ (B₀.log γ).mulVecLin = 0 :=
        LinearMap.ext_on_range B₀.span_eq fun y => by
          have := zero _ (B₀.mem_iff.2 ⟨Pi.single i 1, rfl⟩) y
          simp only [B₀.lie_eq] at this
          simpa using this
      rw [← s.sum_attach] at this
      simpa [Matrix.sum_apply] using congr($this (Pi.single j 1))
  refine ⟨ν, fun n hn f hf y => ?_, fun f hf y => ?_⟩
  · obtain ⟨v, rfl⟩ := B₀.mem_iff.1 hf
    simp [B₀.smul, show B₀.π n = 1 from support hn]
  · obtain ⟨v, rfl⟩ := B.mem_iff.1 hf
    rw [← s.sum_attach]
    simpa [B.lie_eq, B.smul, Finsupp.linearCombination_apply, Finsupp.sum, sum_mulVec, dotProduct_sum, smul_mulVec,
      sub_mulVec] using congr(v ⬝ᵥ $eq.symm *ᵥ B.b y)

end IsFiniteSpace
end spaces

variable {P : Type} [Group P] [TopologicalSpace P] [MulDistribMulAction G P] (M : Subgroup P) (K)

def polynomials : ℕ → Submodule K (P → K)
  | 0 => ⊥
  | n + 1 => (continuousSubalgebra (R := K)).toSubmodule ⊓ ⨅ x ∈ M, (polynomials n).comap (.funLeft K K (x * ·) - 1)

def characters : Submodule K (P → K) where
  carrier := {f | IsCharacter M f ∧ ∀ y ∉ M, f y = 0}
  zero_mem' := ⟨.zero, fun _ _ => rfl⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun y hy => by simp [h.2 y hy, h'.2 y hy]⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun y hy => by simp [h.2 y hy]⟩

structure IsSmallAction : Prop where
  continuous_orbit (y : P) : Continuous fun γ : G => γ • y
  tendsto_pow (γ : G) (y : P) : Tendsto (fun j => γ ^ p ^ j • y) atTop (𝓝 y)
  continuous_smul (γ : G) : Continuous fun y : P => γ • y
  inv_mul_mem (γ : G) (y : P) : y⁻¹ * γ • y ∈ M
  isOpen : IsOpen (M : Set P)
  generators : ∃ (n : ℕ) (e : Fin n → P), closure (Subgroup.closure (.range e) : Set P) = M

variable {p G K M} {N : Subgroup P} {f : P → K} {n : ℕ}

theorem mem_polynomials_succ :
    f ∈ polynomials K M (n + 1) ↔ Continuous f ∧ ∀ x ∈ M, (fun y => f (x * y) - f y) ∈ polynomials K M n := by
  simp only [polynomials, mem_inf, Submodule.mem_iInf]
  rfl

theorem mem_polynomials_of_invariant (hf : Continuous f) (h : ∀ x ∈ M, ∀ y, f (x * y) = f y) :
    f ∈ polynomials K M (n + 1) :=
  mem_polynomials_succ.2 ⟨hf, fun x hx => by simp only [h x hx, sub_self]; exact zero_mem _⟩

theorem indicator_mem_characters (h : IsCharacter M f) : (M : Set P).indicator f ∈ characters K M :=
  ⟨⟨h.1.congr Set.eqOn_indicator, fun x hx y hy => by simp [hx, hy, mul_mem hx hy, h.2]⟩,
    fun _ hy => Set.indicator_of_notMem hy _⟩

namespace IsSmallAction
variable (h : IsSmallAction p G M)
include h

theorem smul_mem_iff (le : M ≤ N) (γ : G) {y : P} : γ • y ∈ N ↔ y ∈ N :=
  (Descent.Levels.mem_iff_apply_mem (fun y => le (h.inv_mul_mem γ y)) y).symm

variable [IsTopologicalGroup P] [CompactSpace P] (K)

theorem polynomials (n : ℕ) : IsFiniteSpace p G (polynomials K M n) := by
  induction n with
  | zero =>
    exact ⟨h.1, h.2, finiteDimensional_bot _ _, fun hf => (mem_bot K).1 hf ▸ continuous_zero,
      fun _ _ hf => (mem_bot K).1 hf ▸ zero_mem _⟩
  | succ n ih =>
    refine ⟨h.1, h.2, ?_, fun hf => hf.1, fun γ f hf => mem_polynomials_succ.2
      ⟨.comp hf.1 (h.continuous_smul γ), fun x hx => ?_⟩⟩
    swap
    · simpa using ih.stable γ ((mem_polynomials_succ.1 hf).2 _ ((h.smul_mem_iff le_rfl γ).2 hx))
    obtain ⟨_, e, dense⟩ := h.generators
    have := ih.finite
    have := M.quotient_finite_of_isOpen h.isOpen
    let Δ (i) : Logarithm.polynomials K M (n + 1) →ₗ[K] Logarithm.polynomials K M n :=
      (LinearMap.funLeft K K (e i * ·) - 1).restrict fun f hf =>
        (mem_polynomials_succ.1 hf).2 _ (dense.le (subset_closure (Subgroup.subset_closure ⟨i, rfl⟩)))
    refine .of_injective ((LinearMap.pi Δ).prod (.funLeft K K (fun q : P ⧸ M => q.out⁻¹) ∘ₗ Submodule.subtype _))
      ((injective_iff_map_eq_zero _).2 fun ⟨f, hf⟩ zero => Subtype.ext (funext fun y => ?_))
    have invariant {x} (hx : x ∈ Subgroup.closure (.range e)) (y) : f (x * y) = f y := by
      induction hx using Subgroup.closure_induction generalizing y with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact sub_eq_zero.1 (congrArg (fun a => (a.1 i).1 y) zero)
      | one => rw [one_mul]
      | mul _ _ _ _ a b => rw [mul_assoc, a, b]
      | inv _ _ a => rw [← a, mul_inv_cancel_left]
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul M y⁻¹
    have value : f (↑y⁻¹ : P ⧸ M).out⁻¹ = 0 := congrArg (·.2 ↑y⁻¹) zero
    rw [hx, _root_.mul_inv_rev, inv_inv] at value
    exact (Set.EqOn.closure (f := fun x => f (x * y)) (fun _ hx => invariant hx y) (.comp hf.1 (continuous_mul_const y))
      continuous_const (dense.ge (inv_mem x.2))).symm.trans value

theorem characters (le : M ≤ N) : IsFiniteSpace p G (characters K N) := by
  classical
  refine (h.polynomials K 2).mono (fun f ⟨hf, out⟩ => ?_) fun γ f ⟨hf, out⟩ => ?_
  · have isOpen := Subgroup.isOpen_mono le h.isOpen
    have clopen : IsClopen (N : Set P) := ⟨N.isClosed_of_isOpen isOpen, isOpen⟩
    have cont : Continuous f := hf.1.continuous_of_tsupport_subset isOpen
      (closure_minimal (Function.support_subset_iff'.2 out) clopen.1)
    have sub {x} (hx : x ∈ N) (y) : f (x * y) - f y = if y ∈ N then f x else 0 := by
      split_ifs with hy
      · rw [hf.2 x hx y hy, add_sub_cancel_right]
      · rw [out y hy, out _ (mt (N.mul_mem_cancel_left hx).1 hy), sub_self]
    exact mem_polynomials_succ.2 ⟨cont, fun x hx => mem_polynomials_of_invariant (by fun_prop) fun x' hx' y => by
      simp only [sub (le hx), N.mul_mem_cancel_left (le hx')]⟩
  · have iff {y} := h.smul_mem_iff le γ (y := y)
    exact ⟨⟨hf.1.comp (h.continuous_smul γ).continuousOn fun _ => iff.2,
      fun x hx y hy => by rw [smul_mul', hf.2 _ (iff.2 hx) _ (iff.2 hy)]⟩, fun y hy => out _ (mt iff.1 hy)⟩

end IsSmallAction
end MainClauses.AnabelianReciprocity.ProP.Two.Logarithm
