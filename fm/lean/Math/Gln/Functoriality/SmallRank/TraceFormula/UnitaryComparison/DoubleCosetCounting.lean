import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.LimitsOfContractions
section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.FiniteTraceFormula
open Spec
variable {G Γ : Type} [Group G] [Group Γ] {j : Γ →* G} {U : Subgroup G} {X : Finset G}
structure Cl (j : Γ →* G) (U : Subgroup G) (X : Finset G) : Prop where
  cl : ∀ g, ∃! a, a ∈ X ∧ ∃ γ : Γ, ∃ u ∈ U, g = j γ * a * u
  stab : ∀ a : G, Finite {γ : Γ // a⁻¹ * j γ * a ∈ U}
  dc : ∀ g, (UnitaryTraceComparison.dc U g).Finite
variable (j U) in
def nn (a : G) : ℕ := Nat.card {γ : Γ // a⁻¹ * j γ * a ∈ U}
variable (j U) in
def fib (a b : G) (c : G ⧸ U) : Set Γ := {γ | ((a⁻¹ * j γ * b : G) : G ⧸ U) = c}
def stabiliserEquivFibre {a b : G} {c} {γ₀} (h : γ₀ ∈ fib j U a b c) : {γ : Γ // b⁻¹ * j γ * b ∈ U} ≃ fib j U a b c :=
  (Equiv.mulLeft γ₀).subtypeEquiv fun γ => by
    rw [fib, Set.mem_setOf_eq, ← show _ = c from h, eq_comm, QuotientGroup.eq]
    simp [mul_assoc]
def Sup {Y : Type} [Zero Y] (T : Finset (G ⧸ U)) (Φ : G → Y) : Prop := ∀ y, Φ y ≠ 0 → (y : G ⧸ U) ∈ T
theorem inv_mem_doubleCoset_inv {g y : G} (h : (y : G ⧸ U) ∈ UnitaryTraceComparison.dc U g) : ((y⁻¹ : G) : G ⧸ U) ∈ UnitaryTraceComparison.dc U g⁻¹ := by
  obtain ⟨u, hu, e⟩ := h
  rw [QuotientGroup.eq] at e
  exact ⟨_, e, QuotientGroup.eq.2 (by simpa [mul_assoc] using hu)⟩
variable (h : Cl j U X)
include h
theorem Cl.nn_pos (a : G) : 0 < nn j U a :=
  have := h.stab a
  have : Nonempty {γ : Γ // a⁻¹ * j γ * a ∈ U} := ⟨⟨1, by simp⟩⟩
  Nat.card_pos
theorem Cl.fib_fin (a b c) : (fib j U a b c).Finite := by
  rcases (fib j U a b c).eq_empty_or_nonempty with e | ⟨γ, e⟩
  · simp [e]
  · have := h.stab b
    exact Finite.of_equiv _ (stabiliserEquivFibre e)
theorem Cl.finite_mem_finset_quotient (a b) (T : Finset (G ⧸ U)) : {γ | ((a⁻¹ * j γ * b : G) : G ⧸ U) ∈ T}.Finite :=
  (T.finite_toSet.biUnion fun c _ => h.fib_fin a b c).subset fun γ hγ => Set.mem_biUnion hγ rfl
theorem Cl.supp {Y Y' : Type} [Zero Y] [Zero Y'] {T} {Φ : G → Y} (s : Sup (U := U) T Φ) (a b) {f : Γ → Y'}
    (hf : ∀ γ, Φ (a⁻¹ * j γ * b) = 0 → f γ = 0) : f.HasFiniteSupport :=
  (h.finite_mem_finset_quotient a b T).subset fun γ hγ => s _ fun e => hγ (hf γ e)
theorem Cl.count (a c) : ∑ b ∈ X, (nn j U b : ℂ)⁻¹ * (fib j U a b c).ncard = 1 := by
  obtain ⟨b, ⟨hb, γ, u, hu, e⟩, un⟩ := h.cl (a * c.out)
  have m : γ ∈ fib j U a b c := by
    rw [fib, Set.mem_setOf_eq, ← c.out_eq, ← inv_mul_cancel_left a c.out, e, ← mul_assoc, ← mul_assoc]
    exact (QuotientGroup.mk_mul_of_mem _ hu).symm
  rw [Finset.sum_eq_single_of_mem b hb fun b' hb' ne => ?_]
  · rw [← Nat.card_coe_set_eq, ← Nat.card_congr (stabiliserEquivFibre m)]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (h.nn_pos b).ne')
  · rw [show fib j U a b' c = ∅ from Set.eq_empty_of_forall_notMem fun γ' e' => ne (un b' ⟨hb', γ', _,
      QuotientGroup.eq.1 ((show _ = c from e').trans c.out_eq.symm), by group⟩)]
    simp
theorem Cl.mass {Y : Type} [AddCommGroup Y] [Module ℂ Y] {T} {Φ : G → Y} (s : Sup (U := U) T Φ)
    (r : ∀ u ∈ U, ∀ y, Φ (y * u) = Φ y) (a) :
    ∑ b ∈ X, (nn j U b : ℂ)⁻¹ • ∑ᶠ γ, Φ (a⁻¹ * j γ * b) = ∑ c ∈ T, Φ c.out := by
  have k : ∀ b, ∑ᶠ γ, Φ (a⁻¹ * j γ * b) = ∑ c ∈ T, ((fib j U a b c).ncard : ℂ) • Φ c.out := fun b => by
    rw [finsum_eq_sum_of_support_subset (s := (h.finite_mem_finset_quotient a b T).toFinset) _ fun γ hγ => by simpa using s _ hγ,
      ← Finset.sum_fiberwise_of_maps_to (t := T) (g := fun γ => ((a⁻¹ * j γ * b : G) : G ⧸ U)) fun γ hγ => by
        simpa using hγ]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_congr rfl (g := fun _ => Φ c.out) fun γ hγ => by
      obtain ⟨u, hu, e⟩ := out_mk U (a⁻¹ * j γ * b)
      rw [← (Finset.mem_filter.1 hγ).2, e, r u hu], Finset.sum_const, Nat.cast_smul_eq_nsmul, ← Set.ncard_coe_finset]
    congr 2
    ext γ
    simp only [fib, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  simp only [k, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h.count, one_smul]
theorem Cl.sym {k : G → G → ℂ} (i : ∀ γ x y, k (j γ * x) (j γ * y) = k x y)
    (r : ∀ u ∈ U, ∀ x y, k (x * u) y = k x y) (r' : ∀ u ∈ U, ∀ x y, k x (y * u) = k x y) (g : G) :
    ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ c ∈ (h.dc g).toFinset, k a (a * c.out) =
      ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ c ∈ (h.dc g⁻¹).toFinset, k (a * c.out) a := by
  have t : ∀ (g a : G) (f : G → ℂ), (∀ u ∈ U, ∀ y, f (y * u) = f y) → ∑ c ∈ (h.dc g).toFinset, f (a * c.out) =
      ∑ b ∈ X, (nn j U b : ℂ)⁻¹ * ∑ᶠ γ, if ((a⁻¹ * j γ * b : G) : G ⧸ U) ∈ UnitaryTraceComparison.dc U g then f (j γ * b) else 0 := by
    intro g a f hf
    have := h.mass (T := (h.dc g).toFinset) (Φ := fun y => if (y : G ⧸ U) ∈ UnitaryTraceComparison.dc U g then f (a * y) else 0)
      (fun y hy => by by_contra e; exact hy (if_neg (by simpa using e)))
      (fun u hu y => by rw [QuotientGroup.mk_mul_of_mem _ hu, ← mul_assoc, hf u hu]) a
    simp only [← mul_assoc, mul_inv_cancel, one_mul, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun c hc => (if_pos (by simpa using hc)).symm
  simp only [fun a => t g a (k a) (fun u hu => r' u hu a), fun a => t g⁻¹ a (k · a) (fun u hu y => r u hu y a),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, ← finsum_comp_equiv (Equiv.inv Γ)]
  congr 3
  ext γ
  refine if_congr ⟨fun e => by simpa [mul_assoc] using inv_mem_doubleCoset_inv e, fun e => by simpa [mul_assoc] using inv_mem_doubleCoset_inv e⟩ ?_ rfl
  rw [← i γ]; simp
theorem Cl.card (g : G) : (UnitaryTraceComparison.dc U g⁻¹).ncard = (UnitaryTraceComparison.dc U g).ncard := by
  have := h.sym (k := fun _ _ => 1) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) g
  simp only [Finset.sum_const, ← Finset.sum_mul, ← Set.ncard_eq_toFinset_card, nsmul_eq_mul, mul_one] at this
  obtain ⟨a, ⟨ha, -⟩, -⟩ := h.cl 1
  have p : (0 : ℝ) < ∑ a ∈ X, (nn j U a : ℝ)⁻¹ :=
    Finset.sum_pos (fun a _ => inv_pos.2 (Nat.cast_pos.2 (h.nn_pos a))) ⟨a, ha⟩
  exact_mod_cast (mul_left_cancel₀ (fun e => p.ne' (Complex.ofReal_injective (by push_cast; exact e))) this).symm
theorem Cl.sym' {k : G → G → ℂ} (i : ∀ γ x y, k (j γ * x) (j γ * y) = k x y)
    (r : ∀ u ∈ U, ∀ x y, k (x * u) y = k x y) (r' : ∀ u ∈ U, ∀ x y, k x (y * u) = k x y) (g : G) :
    ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * av U g (fun y => k a (a * y)) =
      ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * av U g⁻¹ fun y => k (a * y) a := by
  simp only [doubleCosetAverage_eq_smul_sum (h.dc _), h.card, smul_eq_mul, mul_left_comm (nn j U _ : ℂ)⁻¹, ← Finset.mul_sum]
  rw [h.sym i r r']
end UnitaryTraceComparison.FiniteTraceFormula
end
end
section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.FiniteTraceFormula
open Spec
variable {G Γ : Type} [Group G] [Group Γ] {j : Γ →* G} {U : Subgroup G} {X : Finset G}
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : Γ →* Module.End ℂ M}
variable (j U ρ) in
def FormsOfLevel₄ : Submodule ℂ (G → M) where
  carrier := {F | (∀ γ g, F (j γ * g) = ρ γ (F g)) ∧ ∀ u ∈ U, ∀ g, F (g * u) = F g}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {a b} h h' => ⟨fun γ g => by simp [h.1, h'.1], fun u hu g => by simp [h.2 u hu, h'.2 u hu]⟩
  smul_mem' := fun c a h => ⟨fun γ g => by simp [h.1], fun u hu g => by simp [h.2 u hu]⟩
variable (h : Cl j U X)
variable (ρ) in
def Cl.T (g : G) : Module.End ℂ (FormsOfLevel₄ j U ρ) where
  toFun F := ⟨fun y => av U g fun x => F.1 (y * x), fun γ y => by
    simp only [map_doubleCosetAverage (h.dc g), mul_assoc, F.2.1], fun u hu y => by
    simpa only [mul_assoc] using doubleCosetAverage_mul_left (F := fun x => F.1 (y * x))
      (fun u hu x => by rw [← mul_assoc, F.2.2 u hu]) hu⟩
  map_add' a b := Subtype.ext (funext fun y => by simp [doubleCosetAverage_eq_smul_sum (h.dc g), Finset.sum_add_distrib])
  map_smul' c a := Subtype.ext (funext fun y => by simp [doubleCosetAverage_eq_smul_sum (h.dc g), Finset.smul_sum, smul_comm c])
theorem Cl.T_val (g F y) : (h.T ρ g F).1 y = av U g fun x => F.1 (y * x) := rfl
variable (j U ρ X) in
def emb (φ : M →ₗ[ℂ] W) : FormsOfLevel₄ j U ρ →ₗ[ℂ] PiLp 2 fun _ : X => W where
  toFun F := WithLp.toLp 2 fun a => ((√(nn j U a : ℝ)⁻¹ : ℝ) : ℂ) • φ (F.1 a)
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp [smul_comm c]
variable {φ : M →ₗ[ℂ] W}
theorem emb_inner (F F') : ⟪emb j U X ρ φ F, emb j U X ρ φ F'⟫_ℂ =
    ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ⟪φ (F.1 a), φ (F'.1 a)⟫_ℂ := by
  rw [PiLp.inner_apply, ← Finset.sum_coe_sort X]
  refine Finset.sum_congr rfl fun a _ => ?_
  show ⟪_ • _, _ • _⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  simp
include h
theorem Cl.emb_inj (inj : Function.Injective φ) : Function.Injective (emb j U X ρ φ) := by
  refine (injective_iff_map_eq_zero _).2 fun F e => Subtype.ext (funext fun g => ?_)
  obtain ⟨a, ⟨ha, γ, u, hu, rfl⟩, -⟩ := h.cl g
  have : _ • φ (F.1 a) = 0 := congrArg (fun v => v.ofLp ⟨a, ha⟩) e
  have p := h.nn_pos a
  rw [smul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 (by positivity)), map_eq_zero_iff _ inj] at this
  rw [F.2.2 u hu, F.2.1, this, map_zero]; rfl
variable (iso : ∀ γ x y, ⟪φ (ρ γ x), φ (ρ γ y)⟫_ℂ = ⟪φ x, φ y⟫_ℂ)
include iso
theorem Cl.adj (g F F') : ⟪emb j U X ρ φ (h.T ρ g⁻¹ F), emb j U X ρ φ F'⟫_ℂ =
    ⟪emb j U X ρ φ F, emb j U X ρ φ (h.T ρ g F')⟫_ℂ := by
  have := h.sym' (k := fun x y => ⟪φ (F.1 x), φ (F'.1 y)⟫_ℂ) (fun γ x y => by rw [F.2.1, F'.2.1, iso])
    (fun u hu x y => by rw [F.2.2 u hu]) (fun u hu x y => by rw [F'.2.2 u hu]) g
  simp only [emb_inner, h.T_val, doubleCosetAverage_eq_smul_sum (h.dc _), map_smul, map_sum, inner_smul_left, inner_smul_right, sum_inner,
    inner_sum, map_inv₀, map_natCast, smul_eq_mul] at this ⊢
  exact this.symm
theorem Cl.nrm (g F) : ‖emb j U X ρ φ (h.T ρ g F)‖ ≤ ‖emb j U X ρ φ F‖ := by
  have := h.sym' (k := fun x y => ⟪φ (F.1 y), φ (F.1 y)⟫_ℂ) (fun γ x y => by rw [F.2.1, iso])
    (fun u hu x y => rfl) (fun u hu x y => by rw [F.2.2 u hu]) g
  simp only [doubleCosetAverage_const (h.dc _), ← emb_inner] at this
  have e := emb_inner (X := X) (φ := φ) (h.T ρ g F) (h.T ρ g F)
  simp only [doubleCosetAverage_eq_smul_sum (h.dc _), inner_self_eq_norm_sq_to_K, smul_eq_mul] at this e
  have e1 : ‖emb j U X ρ φ (h.T ρ g F)‖ ^ 2 = ∑ a ∈ X, (nn j U a : ℝ)⁻¹ * ‖φ ((h.T ρ g F).1 a)‖ ^ 2 :=
    Complex.ofReal_injective (by push_cast; exact e)
  have e2 : ‖emb j U X ρ φ F‖ ^ 2 = ∑ a ∈ X, (nn j U a : ℝ)⁻¹ * (((UnitaryTraceComparison.dc U g).ncard : ℝ)⁻¹ *
      ∑ c ∈ (h.dc g).toFinset, ‖φ (F.1 (a * c.out))‖ ^ 2) :=
    Complex.ofReal_injective (by push_cast; exact this.symm)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [e1, e2]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have p : (0 : ℝ) < (UnitaryTraceComparison.dc U g).ncard := Nat.cast_pos.2 ((Set.ncard_pos (h.dc g)).2 doubleCoset_nonempty)
  rw [h.T_val, doubleCosetAverage_eq_smul_sum (h.dc g), map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast, mul_pow, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ p).2 ?_) (by positivity)
  rw [Set.ncard_eq_toFinset_card _ (h.dc g)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
end UnitaryTraceComparison.FiniteTraceFormula
end
end
section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.FiniteTraceFormula
open Spec
variable {G Γ : Type} [Group G] [Group Γ] {j : Γ →* G} {U : Subgroup G} {X : Finset G}
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : Γ →* Module.End ℂ M}
open LinearMap
omit [FiniteDimensional ℂ M] in
theorem Aop_mul (t t' : ℕ → Module.End ℂ M) (ξ : ℕ → ℂ) (m : ℕ) (Θ : Module.End ℂ M) : Aop t t' ξ m * Θ =
    Θ - ∑ i ∈ Finset.range m, ((2 : ℂ) ^ (i + 1) * (1 + ‖ξ i‖) ^ 2)⁻¹ •
      (t' i * (t i * Θ - ξ i • Θ) - conj (ξ i) • (t i * Θ - ξ i • Θ)) := by
  simp only [Aop, sub_mul, one_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc]
variable (U ρ) in
structure Adm (χ : Γ → ℂ) (Φ : G → Module.End ℂ M) (f : G → ℂ) : Prop where
  s : ∃ T, Sup (U := U) T Φ
  l : ∀ u ∈ U, ∀ y, Φ (u * y) = Φ y
  c : ∀ γ y, Φ y * ρ γ = ρ γ * Φ y
  t : ∀ γ y, trace ℂ M (Φ y * ρ γ) = f y * χ γ
variable (j ρ) in
def kk (Φ : G → Module.End ℂ M) (b y : G) : Module.End ℂ M := ∑ᶠ γ, Φ (y⁻¹ * j γ * b) * ρ γ
variable (h : Cl j U X) {χ : Γ → ℂ}
include h
theorem Cl.ks {Φ f} (a : Adm U ρ χ Φ f) (b y) : Function.HasFiniteSupport fun γ => Φ (y⁻¹ * j γ * b) * ρ γ :=
  let ⟨T, s⟩ := a.s; h.supp s y b fun γ e => by rw [e, zero_mul]
variable (ρ χ) in
def Cl.R : Submodule ℂ ((G → ℂ) × Module.End ℂ (FormsOfLevel₄ j U ρ)) where
  carrier := {p | ∃ Φ, Adm U ρ χ Φ p.1 ∧ ∀ F y, (p.2 F).1 y = ∑ b ∈ X, (nn j U b : ℂ)⁻¹ • kk j ρ Φ b y (F.1 b)}
  zero_mem' := ⟨0, ⟨⟨∅, fun _ h => absurd rfl h⟩, fun _ _ _ => rfl, by simp, by simp⟩, by simp [kk]⟩
  add_mem' := by
    rintro p q ⟨Φ, a, b⟩ ⟨Φ', a', b'⟩
    obtain ⟨T, s⟩ := a.s
    obtain ⟨T', s'⟩ := a'.s
    refine ⟨Φ + Φ', ⟨⟨T ∪ T', fun y e => ?_⟩, fun u hu y => by simp [a.l u hu, a'.l u hu],
      fun γ y => by simp [add_mul, mul_add, a.c, a'.c], fun γ y => by simp [add_mul, a.t, a'.t]⟩, fun F y => ?_⟩
    · by_cases e' : Φ y = 0
      · exact Finset.mem_union_right _ (s' y (by simpa [e'] using e))
      · exact Finset.mem_union_left _ (s y e')
    · simp only [kk, Pi.add_apply, add_mul, finsum_add_distrib (h.ks a _ _) (h.ks a' _ _), Prod.snd_add,
        LinearMap.add_apply, Submodule.coe_add, b, b', smul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c p ⟨Φ, a, b⟩
    obtain ⟨T, s⟩ := a.s
    refine ⟨c • Φ, ⟨⟨T, fun y e => s y fun e' => e (by simp [e'])⟩, fun u hu y => by simp [a.l u hu],
      fun γ y => by simp [a.c], fun γ y => by simp [a.t, mul_assoc]⟩, fun F y => ?_⟩
    simp only [kk, Pi.smul_apply, smul_mul_assoc, ← smul_finsum' c (h.ks a _ _), Prod.smul_snd,
      LinearMap.smul_apply, Submodule.coe_smul, b, Finset.smul_sum, smul_comm c]
theorem Cl.R_tr [FiniteDimensional ℂ (FormsOfLevel₄ j U ρ)] {f Θ} (r : (f, Θ) ∈ h.R ρ χ) :
    trace ℂ _ Θ = ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ᶠ γ, f (a⁻¹ * j γ * a) * χ γ := by
  obtain ⟨Φ, a, b⟩ := r
  let K : G → M →ₗ[ℂ] FormsOfLevel₄ j U ρ := fun b => (LinearMap.pi fun y => kk j ρ Φ b y).codRestrict _ fun x =>
    ⟨fun γ y => by
      have : kk j ρ Φ b (j γ * y) = ρ γ * kk j ρ Φ b y := by
        rw [kk, kk, mul_finsum' _ _ (h.ks a b y), ← finsum_comp_equiv (Equiv.mulLeft γ)]
        refine finsum_congr fun γ' => ?_
        rw [← mul_assoc (ρ γ), ← a.c]
        simp [mul_assoc]
      simp [this], fun u hu y => by simp [kk, mul_assoc, a.l _ (inv_mem hu)]⟩
  let ev : G → FormsOfLevel₄ j U ρ →ₗ[ℂ] M := fun b => (LinearMap.proj b).comp (FormsOfLevel₄ j U ρ).subtype
  have : Θ = ∑ b ∈ X, (nn j U b : ℂ)⁻¹ • (K b ∘ₗ ev b) := LinearMap.ext fun F => Subtype.ext (funext fun y => by
    rw [show (Θ F).1 y = _ from b F y]
    simp [K, ev, LinearMap.sum_apply, Finset.sum_apply]; rfl)
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, trace_comp_comm', show ev b ∘ₗ K b = kk j ρ Φ b b from rfl, kk, map_finsum _ (h.ks a b b)]
  simp only [a.t, smul_eq_mul]
theorem Cl.hecke_mem_relation {f Θ} (r : (f, Θ) ∈ h.R ρ χ) (g : G) : (hk U g f, h.T ρ g * Θ) ∈ h.R ρ χ := by
  obtain ⟨Φ, a, b⟩ := r
  obtain ⟨T, s⟩ := a.s
  refine ⟨fun y => av U g fun x => Φ (x⁻¹ * y), ⟨⟨Finset.image₂ (fun c t => c.out • t) (h.dc g).toFinset T,
    fun y e => ?_⟩, fun u hu y => ?_, fun γ y => by simp [doubleCosetAverage_eq_smul_sum (h.dc g), Finset.sum_mul, Finset.mul_sum, a.c],
    fun γ y => ?_⟩, fun F y => ?_⟩
  · obtain ⟨c, hc, e⟩ := exists_ne_zero_of_doubleCosetAverage_ne_zero e
    exact Finset.mem_image₂.2 ⟨c, by simpa using hc, _, s _ e, by simp⟩
  · rw [← doubleCosetAverage_mul_left (fun u hu x => by rw [mul_inv_rev, mul_assoc, a.l _ (inv_mem hu)]) hu]
    simp [mul_assoc]
  · have := a.t
    simp only at this
    simp [hk, doubleCosetAverage_eq_smul_sum (h.dc g), Finset.sum_mul, this, mul_assoc]
  · have k : ∀ b, kk j ρ (fun y => av U g fun x => Φ (x⁻¹ * y)) b y = av U g fun x => kk j ρ Φ b (y * x) := fun b => by
      simp only [kk, doubleCosetAverage_eq_smul_sum (h.dc g)]
      rw [sum_finsum_comm _ _ fun c _ => h.ks a b _, smul_finsum]
      simp [mul_assoc, Finset.sum_mul]
    simp only [k]
    simp only [Module.End.mul_apply, h.T_val, show ∀ y, (Θ F).1 y = _ from b F, doubleCosetAverage_eq_smul_sum (h.dc g),
      LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum, smul_comm (nn j U _ : ℂ)⁻¹]
    exact Finset.sum_comm
theorem Cl.R_sub {p q} (a : p ∈ h.R ρ χ) (b : q ∈ h.R ρ χ) : p - q ∈ h.R ρ χ := by
  have := add_mem a (Submodule.smul_mem _ (-1 : ℂ) b)
  rwa [show p + (-1 : ℂ) • q = p - q from Prod.ext (by simp [sub_eq_add_neg]) (by ext; simp [sub_eq_add_neg])] at this
theorem Cl.R_A (s : Seq G) (m : ℕ) {f Θ} (r : (f, Θ) ∈ h.R ρ χ) :
    (s.A U m f, Aop (fun i => h.T ρ (s.g i)) (fun i => h.T ρ (s.g i)⁻¹) s.ξ m * Θ) ∈ h.R ρ χ := by
  have k := fun i => h.R_sub (h.hecke_mem_relation r (s.g i)) (Submodule.smul_mem _ (s.ξ i) r)
  have := h.R_sub r (Submodule.sum_mem _ fun i (_ : i ∈ Finset.range m) => Submodule.smul_mem _
    ((2 : ℂ) ^ (i + 1) * (1 + ‖s.ξ i‖) ^ 2)⁻¹ (h.R_sub (h.hecke_mem_relation (k i) (s.g i)⁻¹)
      (Submodule.smul_mem _ (conj (s.ξ i)) (k i))))
  refine (congrArg (· ∈ h.R ρ χ) (Prod.ext ?_ ?_)).mp this
  · simp only [A_eq, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst]
  · simp only [Prod.snd_sub, Prod.snd_sum, Prod.smul_snd]
    exact (Aop_mul _ _ _ _ _).symm
theorem Cl.R_pow (s : Seq G) (m : ℕ) {f Θ} (r : (f, Θ) ∈ h.R ρ χ) (n : ℕ) :
    ((s.A U m)^[n] f, Aop (fun i => h.T ρ (s.g i)) (fun i => h.T ρ (s.g i)⁻¹) s.ξ m ^ n * Θ) ∈ h.R ρ χ := by
  induction n with
  | zero => simpa using r
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', mul_assoc]; exact h.R_A s m ih
end UnitaryTraceComparison.FiniteTraceFormula
end
end
section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.FiniteTraceFormula
open Spec
variable {G Γ : Type} [Group G] [Group Γ] {j : Γ →* G} {U : Subgroup G} {X : Finset G}
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : Γ →* Module.End ℂ M}
open LinearMap
variable {𝒰 : Subgroup G} {τ : G →* Module.End ℂ M} {T : Finset (G ⧸ U)}
theorem sum_inv {Y : Type} [AddCommMonoid Y] (le : U ≤ 𝒰) (hT : ∀ y : G, (y : G ⧸ U) ∈ T ↔ y ∈ 𝒰) {f : G → Y}
    (hf : ∀ u ∈ U, ∀ y, f (y * u) = f y) {u} (hu : u ∈ 𝒰) : ∑ c ∈ T, f (u * c.out) = ∑ c ∈ T, f c.out := by
  have e : ∀ c : G ⧸ U, u • c = ((u * c.out : G) : G ⧸ U) := fun c => (MulAction.Quotient.mk_smul_out U u c).symm
  refine Finset.sum_equiv (MulAction.toPerm u) (fun c => ?_) fun c _ => ?_
  · rw [MulAction.toPerm_apply, e, hT, Subgroup.mul_mem_cancel_left _ hu, ← hT, QuotientGroup.out_eq']
  · obtain ⟨k, hk, e'⟩ := out_mk U (u * c.out)
    rw [MulAction.toPerm_apply, e, e', hf k hk]
theorem doubleCosetAverage_mul_comm (nm : ∀ u ∈ 𝒰, ∀ k ∈ U, u * k * u⁻¹ ∈ U) {g u : G}
    (cm : ∃ u' ∈ 𝒰, ∃ k ∈ U, u = u' * k ∧ g * u' = u' * g) {F : G → M} (hF : ∀ u ∈ U, ∀ y, F (y * u) = F y) :
    av U g (fun x => F (x * u)) = av U g fun x => F (u * x) := by
  obtain ⟨u, hu, k, hk, rfl, c⟩ := cm
  have r : ∀ v ∈ U, ∀ x, F (u * (x * v)) = F (u * x) := fun v hv x => by rw [← mul_assoc, hF v hv]
  have l : (MulAut.conj u⁻¹).toMonoidHom g = g := by simp [mul_assoc, c]
  have := doubleCosetAverage_map_eq_comp (U := U) (J := U) (MulAut.conj u⁻¹).toMonoidHom g (fun k hk => by simpa using nm _ (inv_mem hu) k hk)
    (fun k hk => ⟨_, nm u hu k hk, by rw [map_mul, l]; simp [mul_assoc]⟩)
    (fun k hk e => by simpa [mul_assoc] using nm u hu _ e) (F := fun x => F (u * x)) r
  rw [l] at this
  simp only [mul_assoc u k, doubleCosetAverage_mul_left (F := fun x => F (u * x)) r hk, this]
  simp [← mul_assoc, hF k hk]
theorem Cl.main (h : Cl j U X) {φ : M →ₗ[ℂ] W} (inj : Function.Injective φ)
    (iso : ∀ γ x y, ⟪φ (ρ γ x), φ (ρ γ y)⟫_ℂ = ⟪φ x, φ y⟫_ℂ) (le : U ≤ 𝒰) (hT : ∀ y : G, (y : G ⧸ U) ∈ T ↔ y ∈ 𝒰)
    (nm : ∀ u ∈ 𝒰, ∀ k ∈ U, u * k * u⁻¹ ∈ U) (τ1 : ∀ u ∈ U, τ u = 1) (c : ∀ γ y, τ y * ρ γ = ρ γ * τ y)
    {t : G → ℂ} {χ : Γ → ℂ} (tr : ∀ γ y, trace ℂ M (τ y * ρ γ) = t y * χ γ) (s : Seq G)
    (cm : ∀ i, ∀ u ∈ 𝒰, ∃ u' ∈ 𝒰, ∃ k ∈ U, u = u' * k ∧ s.g i * u' = u' * s.g i) :
    s.Van U (fun f => ∑ a ∈ X, (nn j U a : ℂ)⁻¹ * ∑ᶠ γ, f (a⁻¹ * j γ * a) * χ γ) (fun y => if y ∈ 𝒰 then t y else 0) ↔
      ¬ ∃ F : G → M, F ≠ 0 ∧ (∀ γ g, F (j γ * g) = ρ γ (F g)) ∧ (∀ u ∈ 𝒰, ∀ g, τ u (F (g * u)) = F g) ∧ s.Eig U F := by
  have := Module.Finite.of_injective _ (h.emb_inj (ρ := ρ) inj)
  have hN : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨_, (hT 1).2 (one_mem _)⟩).ne'
  have To : ∀ c ∈ T, c.out ∈ 𝒰 := fun c hc => (hT _).1 (by rwa [QuotientGroup.out_eq'])
  have r : ∀ (F : FormsOfLevel₄ j U ρ) y, ∀ u ∈ U, ∀ x, τ (x * u) (F.1 (y * (x * u))) = τ x (F.1 (y * x)) := fun F y u hu x => by
    rw [map_mul, τ1 u hu, mul_one, ← mul_assoc, F.2.2 u hu]
  have iv : ∀ (F : FormsOfLevel₄ j U ρ), ∀ u ∈ 𝒰, ∀ y, τ u (∑ c ∈ T, τ c.out (F.1 (y * u * c.out))) =
      ∑ c ∈ T, τ c.out (F.1 (y * c.out)) := fun F u hu y => by
    rw [← sum_inv le hT (f := fun x => τ x (F.1 (y * x))) (r F y) hu]
    simp [mul_assoc]
  let e : Module.End ℂ (FormsOfLevel₄ j U ρ) :=
    { toFun := fun F => ⟨fun y => (T.card : ℂ)⁻¹ • ∑ c ∈ T, τ c.out (F.1 (y * c.out)), fun γ y => by
        simp only [mul_assoc, F.2.1, ← Module.End.mul_apply, c]
        simp, fun u hu y => by simpa [τ1 u hu] using congrArg ((T.card : ℂ)⁻¹ • ·) (iv F u (le hu) y)⟩
      map_add' := fun a b => Subtype.ext (funext fun y => by simp [Finset.sum_add_distrib])
      map_smul' := fun a b => Subtype.ext (funext fun y => by simp [Finset.smul_sum, smul_comm a]) }
  have ev : ∀ F y, (e F).1 y = (T.card : ℂ)⁻¹ • ∑ c ∈ T, τ c.out (F.1 (y * c.out)) := fun _ _ => rfl
  have e1 : ∀ F, ∀ u ∈ 𝒰, ∀ y, τ u ((e F).1 (y * u)) = (e F).1 y := fun F u hu y => by
    rw [ev, ev, map_smul, iv F u hu]
  have e2 : ∀ F : FormsOfLevel₄ j U ρ, (∀ u ∈ 𝒰, ∀ y, τ u (F.1 (y * u)) = F.1 y) → e F = F := fun F hF =>
    Subtype.ext (funext fun y => by
      rw [ev, Finset.sum_congr rfl fun c hc => hF _ (To c hc) y, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ hN])
  have eg : ∀ (F : FormsOfLevel₄ j U ρ) i, h.T ρ (s.g i) F = s.ξ i • F ↔ ∀ x, av U (s.g i) (fun y => F.1 (x * y)) = s.ξ i • F.1 x :=
    fun F i => Subtype.ext_iff.trans funext_iff
  have R0 : ((fun y => if y ∈ 𝒰 then t y else 0), (T.card : ℂ) • e) ∈ h.R ρ χ := by
    have sp : ∀ y, y ∉ 𝒰 → (if y ∈ 𝒰 then τ y else 0) = 0 := fun y e => if_neg e
    refine ⟨fun y => if y ∈ 𝒰 then τ y else 0, ?_⟩
    have a : Adm U ρ χ (fun y => if y ∈ 𝒰 then τ y else 0) fun y => if y ∈ 𝒰 then t y else 0 :=
      ⟨⟨T, fun y e => (hT y).2 (by_contra fun n => e (sp y n))⟩,
        fun u hu y => by simp [τ1 u hu, Subgroup.mul_mem_cancel_left _ (le hu)],
        fun γ y => by split_ifs <;> simp [c], fun γ y => by split_ifs <;> simp [tr]⟩
    refine ⟨a, fun F y => ?_⟩
    have := h.mass (T := T) (Φ := fun x => (if x ∈ 𝒰 then τ x else 0) (F.1 (y * x)))
      (fun x e => (hT x).2 (by_contra fun n => e (by simp [n]))) (fun u hu x => by
        rw [Subgroup.mul_mem_cancel_right _ (le hu)]; split_ifs; exacts [r F y u hu x, rfl]) y
    rw [Finset.sum_congr (s₁ := T) rfl fun c hc => by rw [if_pos (To c hc)]] at this
    show (T.card : ℂ) • (e F).1 y = _
    rw [ev, smul_inv_smul₀ hN, ← this]
    refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
    refine Eq.trans ?_ (map_finsum (LinearMap.applyₗ (R := ℂ) (F.1 b)) (h.ks a b y)).symm
    refine finsum_congr fun γ => ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, F.2.1]; rfl
  have := fin_abs _ (h.emb_inj (ρ := ρ) inj) (fun i => h.T ρ (s.g i)) (fun i => h.T ρ (s.g i)⁻¹) s.ξ
    (fun i => h.adj iso _) (fun i => h.nrm iso _) e hN (LinearMap.ext fun F => e2 _ (e1 F)) fun F hF i =>
      (eg _ i).2 fun x => by
        have k : ∀ c ∈ T, av U (s.g i) (fun y => τ c.out (F.1 (x * y * c.out))) = s.ξ i • τ c.out (F.1 (x * c.out)) :=
          fun c hc => by
            have := doubleCosetAverage_mul_comm nm (cm i _ (To c hc)) (F := fun y => F.1 (x * y))
              fun u hu y => by rw [← mul_assoc, F.2.2 u hu]
            simp only [← mul_assoc] at this
            rw [← map_doubleCosetAverage (h.dc _), this, (eg F i).1 (hF i), map_smul]
        simp only [ev]
        rw [smul_comm, Finset.smul_sum, ← Finset.sum_congr rfl k]
        simp only [doubleCosetAverage_eq_smul_sum (h.dc _), ← Finset.smul_sum]
        rw [smul_comm, Finset.sum_comm]
  simp only [fun m r => h.R_tr (h.R_pow s m R0 r)] at this
  refine this.trans (not_congr ⟨?_, ?_⟩)
  · rintro ⟨F, a, b, d⟩
    exact ⟨F.1, fun e => a (Subtype.ext e), F.2.1, b ▸ e1 F, fun i => (eg F i).1 (d i)⟩
  · rintro ⟨F, a, b, d, f⟩
    refine ⟨⟨F, b, fun u hu g => by simpa [τ1 u hu] using d u (le hu) g⟩, fun e => a (congrArg Subtype.val e),
      e2 _ d, fun i => (eg _ i).2 (f i)⟩
end UnitaryTraceComparison.FiniteTraceFormula
end
end
