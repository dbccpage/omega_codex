import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.SmoothFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarPartsDefs

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

variable {V M M' X : Type} [NormedAddCommGroup V] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup X] [Module ℂ X]

variable (V) in
structure Per where
  L : Submodule ℤ V
  kill : Set (V →₀ ℂ)
  mem : ∀ ν ∈ kill, ∀ a ∈ ν.support, a ∈ L

abbrev nil (T : Module.End ℂ M) : Submodule ℂ M := T.maxGenEigenspace 0
theorem mem_nil {T : Module.End ℂ M} {x} : x ∈ nil T ↔ ∃ r : ℕ, (T ^ r) x = 0 := by simp

abbrev sh (a : V) : Module.End ℂ (V → X) := LinearMap.funLeft ℂ X (· - a)

def cv (t : V → Module.End ℂ M) (ν : V →₀ ℂ) : Module.End ℂ M := ∑ a ∈ ν.support, ν a • t a

def good (P : Per V) (t : V → Module.End ℂ M) : Submodule ℂ M where
  carrier := {x | (∀ a ∈ P.L, ∀ᶠ m : ℕ in atTop, x ∈ nil (t (m.factorial • a) - 1)) ∧ ∀ ν ∈ P.kill, x ∈ nil (cv t ν)}
  zero_mem' := by simp
  add_mem' h k := ⟨fun a ha => ((h.1 a ha).and (k.1 a ha)).mono fun _ h => add_mem h.1 h.2, fun ν n => add_mem (h.2 ν n) (k.2 ν n)⟩
  smul_mem' c _ h := ⟨fun a ha => (h.1 a ha).mono fun _ => Submodule.smul_mem _ c, fun ν n => Submodule.smul_mem _ c (h.2 ν n)⟩

structure IsRel (R : M → M' → Prop) : Prop where
  zero : ∀ y, R 0 y ↔ y = 0
  add : ∀ {x y x' y'}, R x y → R x' y' → R (x + x') (y + y')
  smul : ∀ (c : ℂ) {x y}, R x y → R (c • x) (c • y)

variable {P : Per V} {t : V → Module.End ℂ M} {t' : V → Module.End ℂ M'} {R : M → M' → Prop} {x : M} {y : M'}

theorem IsRel.sub (h : IsRel R) {x' y'} (a : R x y) (b : R x' y') : R (x - x') (y - y') := by
  simpa [sub_eq_add_neg] using h.add a (h.smul (-1) b)

theorem IsRel.sum (h : IsRel R) {ι : Type} {s : Finset ι} {x : ι → M} {y : ι → M'} (k : ∀ i ∈ s, R (x i) (y i)) :
    R (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.cons_induction with
  | empty => exact (h.zero _).2 rfl
  | cons i s _ ih => rw [Finset.forall_mem_cons] at k; simpa only [Finset.sum_cons] using h.add k.1 (ih k.2)

theorem IsRel.nil (h : IsRel R) {T : Module.End ℂ M} {T' : Module.End ℂ M'} (k : ∀ x y, R x y → R (T x) (T' y)) (r : R x y)
    (hx : x ∈ nil T) : y ∈ nil T' := by
  obtain ⟨n, e⟩ := mem_nil.1 hx
  refine mem_nil.2 ⟨n, (h.zero _).1 (e ▸ ?_)⟩
  clear e
  induction n with
  | zero => exact r
  | succ n ih => simpa [pow_succ'] using k _ _ ih

theorem IsRel.good' (h : IsRel R) (g : V →+ V) (hL : ∀ a ∈ P.L, g a ∈ P.L) (hk : ∀ ν ∈ P.kill, ν.mapDomain g ∈ P.kill)
    (k : ∀ a ∈ P.L, ∀ x y, R x y → R (t (g a) x) (t' a y)) (r : R x y) (hx : x ∈ good P t) : y ∈ good P t' := by
  refine ⟨fun a ha => (hx.1 _ (hL a ha)).mono fun m => h.nil (fun x y r => ?_) r, fun ν n => h.nil (fun x y r => ?_) r (hx.2 _ (hk ν n))⟩
  · rw [← map_nsmul]; exact h.sub (k _ (nsmul_mem ha _) x y r) r
  · rw [show cv t (ν.mapDomain g) = cv (t ∘ g) ν from Finsupp.linearCombination_mapDomain ℂ (v' := t) g ν]
    simp only [cv, LinearMap.sum_apply]
    exact h.sum fun a ha => h.smul _ (k a (P.mem ν n a ha) x y r)

theorem IsRel.good (h : IsRel R) (k : ∀ a ∈ P.L, ∀ x y, R x y → R (t a x) (t' a y)) (r : R x y) (hx : x ∈ good P t) : y ∈ good P t' :=
  h.good' (.id V) (fun _ h => h) (fun ν h => Finsupp.mapDomain_id (v := ν) |>.symm.subst h) k r hx

theorem isRel_map (f : M →ₗ[ℂ] M') : IsRel fun x y => y = f x := ⟨by simp, by simp +contextual, by simp⟩

theorem good_map (f : M →ₗ[ℂ] M') (k : ∀ a ∈ P.L, ∀ x, t' a (f x) = f (t a x)) (hx : x ∈ good P t) : f x ∈ good P t' :=
  (isRel_map f).good (fun a ha x _ e => e ▸ k a ha x) rfl hx

theorem good_quot (f : X →ₗ[ℂ] M) (g : X →ₗ[ℂ] M') (h : ∀ x, f x = 0 → g x = 0)
    (k : ∀ a ∈ P.L, ∀ x, ∃ y, f y = t a (f x) ∧ g y = t' a (g x)) {x} (hx : f x ∈ good P t) : g x ∈ good P t' := by
  refine IsRel.good (R := fun a b => ∃ x, f x = a ∧ g x = b) ⟨fun y => ⟨fun ⟨x, a, b⟩ => b ▸ h x a, fun e => ⟨0, by simp [e]⟩⟩,
    fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by simp [a, b]⟩, fun c _ _ ⟨x, a⟩ => ⟨c • x, by simp [a]⟩⟩ ?_ ⟨x, rfl, rfl⟩ hx
  rintro a ha _ _ ⟨x, rfl, rfl⟩; exact k a ha x

def ind (U : Set V) : Module.End ℂ (V → ℂ) :=
  ⟨⟨U.indicator, indicator_add' U⟩, fun c f => funext fun z => by by_cases h : z ∈ U <;> simp [h]⟩

@[simp] theorem ind_apply {U : Set V} {f} : ind U f = U.indicator f := rfl

theorem ind_sh {U : Set V} {a} (h : ∀ z, z - a ∈ U ↔ z ∈ U) (f) : ind U (sh a f) = sh a (ind U f) := by
  ext z; by_cases k : z ∈ U <;> simp [k, h]

variable [NormedSpace ℂ V]

variable (V) in
def ops : Subalgebra ℂ (Module.End ℂ (SmoothFunctionRing V)) where
  carrier := {T | (∀ v f, T (pd v f) = pd v (T f)) ∧ ∀ a f, T (tr a f) = tr a (T f)}
  mul_mem' a b := by simp [a.1, a.2, b.1, b.2]
  add_mem' a b := by simp [a.1, a.2, b.1, b.2]
  algebraMap_mem' := by simp

variable {T : Module.End ℂ (SmoothFunctionRing V)} {f : SmoothFunctionRing V}

theorem pd_mem_ops (v : V) : pd v ∈ ops V := ⟨partialDeriv_comm₄ v, fun _ _ => translate_partialDeriv.symm⟩
theorem tr_ops (a : V) : tr a ∈ ops V := ⟨fun _ _ => translate_partialDeriv, fun _ _ => by ext; simp [sub_right_comm]⟩
theorem wd_ops (c) (v : V) : wd c v ∈ ops V := (ops V).smul_mem (add_mem (pd_mem_ops _) ((ops V).smul_mem (pd_mem_ops _) _)) _
theorem cv_mem_ops (ν) : cv tr ν ∈ ops V := sum_mem fun _ _ => (ops V).smul_mem (tr_ops _) _
theorem ops_wd (h : T ∈ ops V) (c v f) : T (wd c v f) = wd c v (T f) := map_wd T fun _ => h.1 _ _
theorem operator_convolution_comm (h : T ∈ ops V) (ν f) : T (cv tr ν f) = cv tr ν (T f) := by simp [cv, h.2]
theorem ops_good (h : T ∈ ops V) (hf : f ∈ good P tr) : T f ∈ good P tr := good_map T (fun a _ f => (h.2 a f).symm) hf

def Slow (f : V → ℂ) : Prop := ∀ κ > 0, ∃ C ≥ 0, ∀ z, ‖f z‖ ≤ C * Real.exp (κ * ‖z‖)

theorem Slow.add {f g h : V → ℂ} (a : Slow f) (b : Slow g) (e : ∀ z, h z = f z + g z) : Slow h := fun κ k =>
  let ⟨C, c, a⟩ := a κ k; let ⟨D, d, b⟩ := b κ k; ⟨C + D, by positivity, fun z => by rw [e, add_mul]; exact norm_add_le_of_le (a z) (b z)⟩

variable [FiniteDimensional ℂ V]

theorem slow_of_diff {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V) (h : ∀ i, Slow ((tr (b i) - 1) f)) : Slow f := by
  classical
  have key : ∀ s : Finset ι, Slow fun z => f z - f (z - ∑ i ∈ s, ⌊b.repr z i⌋ • b i) := fun s => by
    induction s using Finset.induction with
    | empty => exact fun _ _ => ⟨0, by simp⟩
    | insert i s hi ih =>
      refine ih.add (g := fun z => f (z - ∑ i ∈ s, ⌊b.repr z i⌋ • b i) - f (z - ∑ i ∈ s, ⌊b.repr z i⌋ • b i - ⌊b.repr z i⌋ • b i))
        (fun κ k => ?_) fun z => by rw [Finset.sum_insert hi, sub_add_sub_cancel, sub_add_eq_sub_sub_swap]
      obtain ⟨A, a, hA⟩ : ∃ A > 0, ∀ z i, ‖⌊b.repr z i⌋‖ ≤ A * (1 + ‖z‖) := by
        obtain ⟨A, a, h⟩ := b.equivFunL.toContinuousLinearMap.bound
        refine ⟨A + 1, by positivity, fun z i => ?_⟩
        have : |b.repr z i| ≤ _ := (norm_le_pi_norm _ i).trans (h z)
        rw [abs_le] at this; rw [Int.norm_eq_abs, abs_le]
        constructor <;> linarith [Int.floor_le (b.repr z i), Int.lt_floor_add_one (b.repr z i), norm_nonneg z]
      obtain ⟨η, e, hη⟩ := exists_pos_mul_lt k (2 + A * ∑ i ∈ s, ‖b i‖ + 2 * A * ‖b i‖)
      obtain ⟨C, c, hC⟩ := h i η e
      have nat : ∀ (n : ℕ) y, ‖f (y - n • b i) - f y‖ ≤ n * (C * Real.exp (η * (‖y‖ + n * ‖b i‖))) := fun n y => by
        have := Finset.sum_range_sub (fun n => f (y - n • b i)) n
        rw [zero_smul, sub_zero] at this
        rw [← this]
        refine (norm_sum_le_of_le (n := fun _ => C * Real.exp (η * (‖y‖ + n * ‖b i‖))) _ fun m hm => ?_).trans (by simp)
        rw [succ_nsmul, ← sub_sub]
        refine (hC _).trans ?_
        grw [norm_sub_le, norm_nsmul_le, (Finset.mem_range.1 hm).le]
      have int : ∀ (n : ℤ) y, ‖f y - f (y - n • b i)‖ ≤ ‖n‖ * (C * Real.exp (η * (‖y‖ + ‖n‖ * ‖b i‖ + ‖n‖ * ‖b i‖))) := fun n y => by
        obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
        · rw [norm_sub_rev, natCast_zsmul, Int.norm_natCast]; grw [nat]; gcongr; exact le_add_of_nonneg_right (by positivity)
        · have := nat n (y + n • b i)
          grw [norm_add_le y, norm_nsmul_le] at this; simpa using this
      refine ⟨A / η * C * Real.exp κ, by positivity, fun z => (int _ _).trans ?_⟩
      have : ‖∑ i ∈ s, ⌊b.repr z i⌋ • b i‖ ≤ A * (1 + ‖z‖) * ∑ i ∈ s, ‖b i‖ := by
        rw [Finset.mul_sum]; exact norm_sum_le_of_le _ fun i _ => by grw [norm_zsmul_le, hA]
      grw [norm_sub_le, this, hA z i, hA z i]
      calc _ ≤ A * (Real.exp (η * (1 + ‖z‖)) / η) * (C * Real.exp (κ + κ * ‖z‖ - η * (1 + ‖z‖))) := by
            gcongr
            · rw [le_div_iff₀' e]; linarith [Real.add_one_le_exp (η * (1 + ‖z‖))]
            · linarith [mul_le_mul_of_nonneg_right hη.le (norm_nonneg z)]
        _ = _ := by rw [Real.exp_sub, Real.exp_add]; field_simp
  refine (key .univ).add (g := fun z => f (ZSpan.fract b z)) (fun κ k => ?_) fun z => by simp [ZSpan.fract, ZSpan.floor]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V) (∑ i, ‖b i‖)).exists_bound_of_continuousOn f.cont.continuousOn
  exact ⟨|C|, abs_nonneg _, fun z => ((hC _ (mem_closedBall_zero_iff.2 (ZSpan.norm_fract_le b z))).trans (le_abs_self C)).trans
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity)))⟩

theorem slow_of_good (hL : Submodule.span ℝ (P.L : Set V) = ⊤) (hf : f ∈ good P tr) : Slow f := by
  classical
  have sp : ⊤ ≤ Submodule.span ℝ {a | f ∈ nil (tr a - 1)} := hL.ge.trans (Submodule.span_le.2 fun a ha =>
    let ⟨m, h⟩ := (hf.1 a ha).exists
    (Submodule.smul_mem_iff _ (s := (m.factorial : ℝ)) (by positivity)).1 (Submodule.subset_span (by rwa [Nat.cast_smul_eq_nsmul])))
  obtain ⟨ι, b, hb⟩ : ∃ (ι : Type) (b : Module.Basis ι ℝ V), ∀ i, ∃ r : ℕ, ((tr (b i) - 1) ^ r) f = 0 :=
    ⟨_, .ofSpan sp, fun i => mem_nil.1 (Module.Basis.ofSpan_subset sp ⟨i, rfl⟩)⟩
  have := FiniteDimensional.fintypeBasisIndex b
  choose r hr using hb
  clear sp hf
  induction r using WellFoundedLT.induction generalizing f with | _ r ih
  refine slow_of_diff b fun i => ?_
  obtain e | ⟨n, e⟩ := (eq_or_ne (r i) 0).imp_right Nat.exists_eq_add_one_of_ne_zero
  · obtain rfl : f = 0 := by simpa [e] using hr i
    exact fun _ _ => ⟨0, by simp⟩
  refine ih (Function.update r i n) (by simp [e]) fun j => ?_
  by_cases h : j = i
  · rw [h, Function.update_self, ← Module.End.mul_apply, ← pow_succ, ← e, hr]
  · simp [h, (pow_mem (sub_mem (tr_ops (b j)) (one_mem _)) (r j)).2, hr]

end ArtinSoluble.Z.K.DolbeaultComparison
