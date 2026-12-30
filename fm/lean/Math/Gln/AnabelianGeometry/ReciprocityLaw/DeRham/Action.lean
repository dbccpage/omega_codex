import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {G : OpenSubgroup (LocalGroup p)}

section
variable (τ : LocalRep p N) (g : LocalGroup p) (x y : Fin N → ℂ_[p])

def actionLinear : Module.End ℚ_[p] (Fin N → ℂ_[p]) where
  toFun := action τ g
  map_add' x y := by ext; simp [action, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [action, Finset.smul_sum, smul_comm c]

@[simp] theorem actionLinear_apply : actionLinear τ g x = action τ g x := rfl

@[simp] theorem action_zero : action τ g 0 = 0 := (actionLinear τ g).map_zero

@[simp] theorem action_add : action τ g (x + y) = action τ g x + action τ g y :=
  (actionLinear τ g).map_add x y

@[simp] theorem action_neg : action τ g (-x) = -action τ g x := (actionLinear τ g).map_neg x

@[simp] theorem action_sub : action τ g (x - y) = action τ g x - action τ g y :=
  (actionLinear τ g).map_sub x y

@[simp] theorem action_sum {ι : Type*} (s : Finset ι) (x : ι → Fin N → ℂ_[p]) :
    action τ g (∑ i ∈ s, x i) = ∑ i ∈ s, action τ g (x i) := map_sum (actionLinear τ g) x s

@[simp] theorem action_padic_smul (c : ℚ_[p]) : action τ g (c • x) = c • action τ g x :=
  (actionLinear τ g).map_smul c x

@[simp] theorem action_smul (c : ℂ_[p]) : action τ g (c • x) = act g c • action τ g x := by
  ext; simp [action, Finset.mul_sum]

variable {τ} {g}

theorem action_one (hτ : IsRep G τ) (x : Fin N → ℂ_[p]) : action τ 1 x = x := by
  ext; simp [action, hτ.map_one, Matrix.one_apply]

theorem action_mul (hτ : IsRep G τ) {h : LocalGroup p} (hg : g ∈ G) (hh : h ∈ G)
    (x : Fin N → ℂ_[p]) : action τ (g * h) x = action τ g (action τ h x) := by
  ext
  simp only [action, hτ.map_mul g hg h hh, Matrix.mul_apply, act_mul, map_sum, act_smul,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem IsRep.continuousOn_entry (hτ : IsRep G τ) (i j : Fin N) :
    ContinuousOn (fun g => τ g i j) G :=
  (continuous_id.matrix_elem i j).comp_continuousOn hτ.continuousOn

theorem continuousOn_action (hτ : IsRep G τ) (x : Fin N → ℂ_[p]) :
    ContinuousOn (action τ · x) G :=
  continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
    (hτ.continuousOn_entry i j).smul
      (continuous_act_prod.comp (continuous_id.prodMk (continuous_const (y := x j)))).continuousOn

theorem repr_action {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ_[p] (Fin N → ℂ_[p]))
    {c : ι → ℚ_[p]} (hb : ∀ i, action τ g (b i) = c i • b i) (x : Fin N → ℂ_[p]) (i : ι) :
    b.repr (action τ g x) i = c i • act g (b.repr x i) := by
  have : action τ g x = ∑ i, (c i • act g (b.repr x i)) • b i := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [action_sum, action_smul, hb, smul_assoc, smul_comm (c _)]
  rw [this, b.repr_sum_self]

end

namespace DeRhamRing
variable (P : DeRhamRing p)

instance instIsDomainB : IsDomain P.B := P.incl_injective.isDomain P.incl

instance instIsAdicCompleteBSpanSingletonSetT : IsAdicComplete (Ideal.span {P.t}) P.B := P.complete

theorem θ_surjective : Function.Surjective P.θ := fun z => by
  obtain ⟨_, -, h⟩ := P.exists_lift 0
  exact (h z).imp fun _ => And.left

@[simp] theorem θ_t : P.θ P.t = 0 := (P.θ_eq_zero _).2 dvd_rfl

@[simp] theorem t_ne_zero : P.t ≠ 0 := fun h => by
  obtain ⟨c, -, hc⟩ := P.norm_graded 1
  exact zero_lt_one.not_ge (α := ℝ) (by simpa [h] using (hc 1).1)

theorem ker_θ : RingHom.ker P.θ = Ideal.span {P.t} := by
  ext; simp [Ideal.mem_span_singleton, P.θ_eq_zero]

instance instIsMaximalBSpanSingletonSetT : (Ideal.span {P.t}).IsMaximal :=
  P.ker_θ ▸ RingHom.ker_isMaximal_of_surjective _ P.θ_surjective

instance instIsLocalRingB : IsLocalRing P.B := isLocalRing_of_isAdicComplete_maximal (Ideal.span {P.t})

theorem maximalIdeal_eq : IsLocalRing.maximalIdeal P.B = Ideal.span {P.t} :=
  (IsLocalRing.eq_maximalIdeal inferInstance).symm

theorem isUnit_iff {b : P.B} : IsUnit b ↔ P.θ b ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, maximalIdeal_eq, ← ker_θ, RingHom.mem_ker]

theorem prime_t : Prime P.t := (Ideal.span_singleton_prime P.t_ne_zero).1 inferInstance

private theorem smodEq_iff {a b : P.B} {n : ℕ} :
    a ≡ b [SMOD (Ideal.span {P.t} ^ n • ⊤ : Ideal P.B)] ↔ P.t ^ n ∣ a - b := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem eq_zero_of_forall_dvd {b : P.B} (h : ∀ n : ℕ, P.t ^ n ∣ b) : b = 0 :=
  P.complete.toIsHausdorff.haus b fun n => P.smodEq_iff.2 (by simpa using h n)

theorem exists_limit {f : ℕ → P.B} (h : ∀ n, P.t ^ n ∣ f (n + 1) - f n) :
    ∃ b, ∀ n, P.t ^ n ∣ b - f n := by
  refine (P.complete.toIsPrecomplete.prec (f := f) fun {m n} hmn => ?_).imp
    fun b hb n => P.smodEq_iff.1 (hb n).symm
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => exact ih.trans (P.smodEq_iff.2 ((pow_dvd_pow _ hmn).trans (h n))).symm

theorem exists_eq_pow_mul {b : P.B} (hb : b ≠ 0) :
    ∃ (n : ℕ) (u : P.B), b = P.t ^ n * u ∧ P.θ u ≠ 0 := by
  have : FiniteMultiplicity P.t b := not_not.1 fun h =>
    hb (P.eq_zero_of_forall_dvd (FiniteMultiplicity.not_iff_forall.1 h))
  obtain ⟨u, hu, h⟩ := this.exists_eq_pow_mul_and_not_dvd
  exact ⟨_, u, hu, mt (P.θ_eq_zero u).1 h⟩

instance instIsDiscreteValuationRingB : IsDiscreteValuationRing P.B :=
  .ofHasUnitMulPowIrreducibleFactorization ⟨P.t, P.prime_t.irreducible, fun hb => by
    obtain ⟨n, u, rfl, hu⟩ := P.exists_eq_pow_mul hb
    exact ⟨n, (P.isUnit_iff.2 hu).unit, rfl⟩⟩

theorem gal_t_pow (g : LocalGroup p) (n : ℕ) : P.gal g (P.t ^ n) = cyclotomic g ^ n • P.t ^ n := by
  rw [map_pow, P.gal_t, smul_pow]

instance instTopologicalSpaceB : TopologicalSpace P.B := (SeminormFamily.moduleFilterBasis P.norm).topology

theorem withSeminorms : WithSeminorms P.norm := ⟨rfl⟩

instance instIsTopologicalAddGroupB : IsTopologicalAddGroup P.B := AddGroupFilterBasis.isTopologicalAddGroup _

instance instContinuousSMulPadicB : ContinuousSMul ℚ_[p] P.B := P.withSeminorms.continuousSMul

theorem continuous_gal (b : P.B) : Continuous (P.gal · b) := by
  refine continuous_iff_continuousAt.2 fun g => (P.withSeminorms.tendsto_nhds _ _).2 fun n ε hε => ?_
  have : Tendsto (· * g⁻¹) (𝓝 g) (𝓝 1) := (continuous_mul_const _).tendsto' _ _ (by simp)
  simpa using ((P.tendsto_gal n (P.gal g b)).comp this).eventually_lt_const hε

theorem continuousOn_θ {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → P.B} {n : ℕ}
    (hf : ContinuousOn (P.t ^ n * f ·) s) : ContinuousOn (P.θ ∘ f) s := fun x hx => by
  obtain ⟨c, hc, h⟩ := P.norm_graded n
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [(P.withSeminorms.tendsto_nhds _ _).1 (hf x hx) n _ (div_pos hε hc)] with y hy
  rw [← mul_sub, lt_div_iff₀' hc] at hy
  simpa [dist_eq_norm] using (h _).1.trans_lt hy

section
variable {ι : Type*} (x y : ι → P.B)

@[simp] theorem θ_comp_zero : P.θ ∘ (0 : ι → P.B) = 0 := by ext; simp

@[simp] theorem θ_comp_add : P.θ ∘ (x + y) = P.θ ∘ x + P.θ ∘ y := by ext; simp

@[simp] theorem θ_comp_sub : P.θ ∘ (x - y) = P.θ ∘ x - P.θ ∘ y := by ext; simp

@[simp] theorem θ_comp_smul (b : P.B) : P.θ ∘ (b • x) = P.θ b • P.θ ∘ x := by ext; simp

@[simp] theorem θ_comp_padic_smul (c : ℚ_[p]) : P.θ ∘ (c • x) = c • P.θ ∘ x := by ext; simp

@[simp] theorem θ_comp_sum {κ : Type*} (s : Finset κ) (x : κ → ι → P.B) :
    P.θ ∘ (∑ i ∈ s, x i) = ∑ i ∈ s, P.θ ∘ x i := by ext; simp

theorem θ_comp_eq_iff : P.θ ∘ x = P.θ ∘ y ↔ ∀ i, P.t ∣ x i - y i := by
  simp [funext_iff, ← P.θ_eq_zero, sub_eq_zero]

theorem exists_θ_comp (z : ι → ℂ_[p]) : ∃ x : ι → P.B, P.θ ∘ x = z := P.θ_surjective.comp_left z

theorem span_θ_image {s : Set (ι → P.B)} (hs : Submodule.span P.B s = ⊤) :
    Submodule.span ℂ_[p] ((P.θ ∘ ·) '' s) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  obtain ⟨x, rfl⟩ := P.exists_θ_comp z
  induction Submodule.eq_top_iff'.1 hs x using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul b x _ hx => simpa using Submodule.smul_mem _ (P.θ b) hx

theorem exists_basis_of_θ (e : Module.Basis (Fin N) ℂ_[p] (Fin N → ℂ_[p]))
    {x : Fin N → Fin N → P.B} (hx : ∀ i, P.θ ∘ x i = e i) :
    ∃ b : Module.Basis (Fin N) P.B (Fin N → P.B), ⇑b = x := by
  have he := ((Pi.basisFun ℂ_[p] (Fin N)).isUnit_det e).ne_zero
  rw [Pi.basisFun_det_apply, ← funext hx] at he
  obtain ⟨h₁, h₂⟩ := ((Pi.basisFun P.B (Fin N)).is_basis_iff_det (v := x)).2 <| by
    rwa [P.isUnit_iff, Pi.basisFun_det_apply, AlgHom.map_det]
  exact ⟨.mk h₁ h₂.ge, by simp⟩

end

variable (τ : LocalRep p N) (g : LocalGroup p) (x y : Fin N → P.B)

def actionLinear : Module.End ℚ_[p] (Fin N → P.B) where
  toFun := P.action τ g
  map_add' x y := by ext; simp [action, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [action, Finset.smul_sum, smul_comm c]

@[simp] theorem actionLinear_apply : P.actionLinear τ g x = P.action τ g x := rfl

@[simp] theorem action_zero : P.action τ g 0 = 0 := (P.actionLinear τ g).map_zero

@[simp] theorem action_add : P.action τ g (x + y) = P.action τ g x + P.action τ g y :=
  (P.actionLinear τ g).map_add x y

@[simp] theorem action_neg : P.action τ g (-x) = -P.action τ g x := (P.actionLinear τ g).map_neg x

@[simp] theorem action_sub : P.action τ g (x - y) = P.action τ g x - P.action τ g y :=
  (P.actionLinear τ g).map_sub x y

@[simp] theorem action_sum {ι : Type*} (s : Finset ι) (x : ι → Fin N → P.B) :
    P.action τ g (∑ i ∈ s, x i) = ∑ i ∈ s, P.action τ g (x i) := map_sum (P.actionLinear τ g) x s

@[simp] theorem action_padic_smul (c : ℚ_[p]) : P.action τ g (c • x) = c • P.action τ g x :=
  (P.actionLinear τ g).map_smul c x

@[simp] theorem action_smul (b : P.B) : P.action τ g (b • x) = P.gal g b • P.action τ g x := by
  ext; simp [action, Finset.mul_sum]

theorem action_t_pow_smul (n : ℕ) :
    P.action τ g (P.t ^ n • x) = P.t ^ n • cyclotomic g ^ n • P.action τ g x := by
  rw [action_smul, gal_t_pow, smul_assoc, smul_comm]

@[simp] theorem θ_comp_action : P.θ ∘ P.action τ g x = DeRham.action τ g (P.θ ∘ x) := by
  ext; simp [action, DeRham.action, P.θ_gal]

variable {τ} {g}

theorem action_one (hτ : IsRep G τ) (x : Fin N → P.B) : P.action τ 1 x = x := by
  ext; simp [action, hτ.map_one, Matrix.one_apply]

theorem action_mul (hτ : IsRep G τ) {h : LocalGroup p} (hg : g ∈ G) (hh : h ∈ G)
    (x : Fin N → P.B) : P.action τ (g * h) x = P.action τ g (P.action τ h x) := by
  ext
  simp only [action, hτ.map_mul g hg h hh, Matrix.mul_apply, map_mul, AlgEquiv.mul_apply, map_sum,
    map_smul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem continuousOn_action (hτ : IsRep G τ) (x : Fin N → P.B) : ContinuousOn (P.action τ · x) G :=
  continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
    (hτ.continuousOn_entry i j).smul (P.continuous_gal _).continuousOn

theorem exists_cocycle (hτ : IsRep G τ) {w n : ℕ} {x : Fin N → P.B}
    (hx : ∀ g ∈ G, ∀ i, P.t ^ n ∣ P.action τ g x i - cyclotomic g ^ w • x i) :
    ∃ c : LocalGroup p → Fin N → P.B,
      (∀ g ∈ G, P.action τ g x - cyclotomic g ^ w • x = P.t ^ n • c g) ∧
      ContinuousOn (P.θ ∘ c ·) G ∧ ∀ g ∈ G, ∀ h ∈ G, P.θ ∘ c (g * h) =
        cyclotomic h ^ w • P.θ ∘ c g + cyclotomic g ^ n • DeRham.action τ g (P.θ ∘ c h) := by
  choose! c hc using hx
  have hc' (g) (hg : g ∈ G) : P.action τ g x - cyclotomic g ^ w • x = P.t ^ n • c g :=
    funext (hc g hg)
  refine ⟨c, hc', continuousOn_pi.2 fun i => P.continuousOn_θ (n := n) (f := (c · i)) ?_,
    fun g hg h hh => ?_⟩
  · exact ((continuousOn_pi.1 (P.continuousOn_action hτ x) i).sub
      ((continuous_cyclotomic.pow w).smul continuous_const).continuousOn).congr
      fun g hg => (hc g hg i).symm
  suffices c (g * h) = cyclotomic h ^ w • c g + cyclotomic g ^ n • P.action τ g (c h) by simp [this]
  rw [← smul_right_inj (pow_ne_zero n P.t_ne_zero), smul_add, ← action_t_pow_smul,
    smul_comm (P.t ^ n), ← hc' g hg, ← hc' h hh, ← hc' _ (mul_mem hg hh), P.action_mul hτ hg hh,
    action_sub, action_padic_smul, cyclotomic_mul]
  module

variable {P} in
theorem IsDeRham.isHodgeTate (h : P.IsDeRham τ) : IsHodgeTate τ := by
  rw [IsHodgeTate, eq_top_iff, ← P.span_θ_image h, Submodule.span_le]
  rintro _ ⟨x, ⟨w, hw, hx⟩, rfl⟩
  have : P.θ ∘ x ∈ weightPart τ w :=
    Submodule.subset_span (hx.mono fun g hg => by simpa using congrArg (P.θ ∘ ·) hg)
  interval_cases w
  exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]

end DeRhamRing
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
