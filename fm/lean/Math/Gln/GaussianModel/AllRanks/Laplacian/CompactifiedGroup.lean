import Mathlib

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise

structure Space where
  A : Type
  X : Type
  [group : AddCommGroup A]
  [module : Module ℚ A]
  [topology : TopologicalSpace X]
  [compact : CompactSpace X]
  [t2 : T2Space X]
  shift : A → C(X, X)
  shift_zero (x) : shift 0 x = x
  shift_add (a b x) : shift (a + b) x = shift a (shift b x)
  zero : X
  inf : X
  zero_ne : zero ≠ inf
  shift_inf (a) : shift a inf = inf
  dense : Dense (insert inf (range fun a => shift a zero))
  scale : ℚˣ → C(X, X)
  scale_shift (k a x) : scale k (shift a x) = shift ((k : ℚ) • a) (scale k x)
  scale_zero (k) : scale k zero = zero
  scale_inf (k) : scale k inf = inf
  near (x) : Tendsto (fun p : A × X => shift p.1 p.2) (comap (shift · zero) (𝓝 zero) ×ˢ 𝓝 x) (𝓝 x)
  away {x} : x ≠ inf → Tendsto (fun p : A × X => shift p.1 p.2) (comap (shift · zero) (𝓝 inf) ×ˢ 𝓝 x) (𝓝 inf)

attribute [instance] Space.group Space.module Space.topology Space.compact Space.t2

namespace Space
variable (Ω : Space)

instance : Nonempty Ω.X := ⟨Ω.zero⟩

instance : AddAction Ω.A Ω.X where
  vadd a := Ω.shift a
  zero_vadd := Ω.shift_zero
  add_vadd := Ω.shift_add

def pt (a : Ω.A) : Ω.X := a +ᵥ Ω.zero

instance : TopologicalSpace Ω.A := .induced Ω.pt inferInstance

def far : Filter Ω.A := comap Ω.pt (𝓝 Ω.inf)

def Bounded (B : Set Ω.A) : Prop := Bᶜ ∈ Ω.far

variable {Ω} {B B' : Set Ω.A} {U Z : Set Ω.X}

@[simp] theorem shift_apply (a x) : Ω.shift a x = a +ᵥ x := rfl
@[simp] theorem vadd_origin (a : Ω.A) : a +ᵥ Ω.zero = Ω.pt a := rfl
@[simp] theorem vadd_pt (a b : Ω.A) : a +ᵥ Ω.pt b = Ω.pt (a + b) := (add_vadd ..).symm
@[simp] theorem pt_zero : Ω.pt 0 = Ω.zero := zero_vadd ..
@[simp] theorem vadd_inf (a : Ω.A) : a +ᵥ Ω.inf = Ω.inf := Ω.shift_inf a
@[simp] theorem vadd_eq_inf {a : Ω.A} {x} : a +ᵥ x = Ω.inf ↔ x = Ω.inf := by rw [vadd_eq_iff_eq_neg_vadd, vadd_inf]
@[simp] theorem pt_ne (a) : Ω.pt a ≠ Ω.inf := mt vadd_eq_inf.1 Ω.zero_ne
@[simp] theorem scale_vadd (k) (a : Ω.A) (x) : Ω.scale k (a +ᵥ x) = (k : ℚ) • a +ᵥ Ω.scale k x := Ω.scale_shift ..
attribute [simp] scale_zero scale_inf
@[simp] theorem scale_pt (k a) : Ω.scale k (Ω.pt a) = Ω.pt ((k : ℚ) • a) := by rw [pt, scale_vadd, scale_zero, pt]

theorem isInducing_pt : IsInducing Ω.pt := ⟨rfl⟩
@[fun_prop] theorem continuous_pt : Continuous Ω.pt := isInducing_pt.continuous

theorem of_pt (c : IsClosed Z) {x} (n : U ∈ 𝓝 x) (f : x ≠ Ω.inf) (h : ∀ a, Ω.pt a ∈ U → Ω.pt a ∈ Z) : x ∈ Z := by
  by_contra k
  obtain ⟨y, rfl | ⟨a, rfl⟩, u, z, i⟩ := Ω.dense.inter_nhds_nonempty (inter_mem n (inter_mem (c.compl_mem_nhds k) (compl_singleton_mem_nhds f)))
  exacts [i rfl, z (h a u)]

@[simp] theorem scale_scale (k k' x) : Ω.scale k (Ω.scale k' x) = Ω.scale (k * k') x := by
  by_cases f : x = Ω.inf
  · simp [f]
  exact of_pt (Z := {x | Ω.scale k (Ω.scale k' x) = Ω.scale (k * k') x}) (isClosed_eq (by fun_prop) (by fun_prop)) univ_mem f (by simp [mul_smul])

@[simp] theorem scale_one (x) : Ω.scale 1 x = x := by
  by_cases f : x = Ω.inf
  · simp [f]
  exact of_pt (Z := {x | Ω.scale 1 x = x}) (isClosed_eq (by fun_prop) (by fun_prop)) univ_mem f (by simp)

instance : ContinuousVAdd Ω.A Ω.X := ⟨continuous_iff_continuousAt.2 fun ⟨a, x⟩ => by
  have : Tendsto (-a + ·) (𝓝 a) (comap Ω.pt (𝓝 Ω.zero)) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using ((Ω.shift (-a)).continuous.comp continuous_pt).tendsto a)
  simpa [ContinuousAt, nhds_prod_eq, Function.comp_def, vadd_vadd] using
    ((Ω.shift a).continuous.tendsto x).comp ((Ω.near x).comp (this.prodMap tendsto_id))⟩

instance : IsTopologicalAddGroup Ω.A where
  continuous_add := isInducing_pt.continuous_iff.2 (by simp only [Function.comp_def, ← vadd_pt]; fun_prop)
  continuous_neg := isInducing_pt.continuous_iff.2 (by simpa [Function.comp_def] using (Ω.scale (-1)).continuous.comp continuous_pt)

instance : UniformSpace Ω.A := IsTopologicalAddGroup.rightUniformSpace _
instance : IsUniformAddGroup Ω.A := isUniformAddGroup_of_addCommGroup

theorem bounded_iff : Ω.Bounded B ↔ Ω.inf ∉ closure (Ω.pt '' B) := by
  rw [Bounded, far, compl_mem_comap, mem_closure_iff_frequently, not_frequently]; rfl

theorem Bounded.mono (b : Ω.Bounded B) (l : B' ⊆ B) : Ω.Bounded B' := mem_of_superset b (compl_subset_compl.2 l)

theorem bounded_preimage (c : IsClosed Z) (n : Ω.inf ∉ Z) : Ω.Bounded (Ω.pt ⁻¹' Z) := preimage_mem_comap (c.compl_mem_nhds n)

theorem bounded_of_compact (c : IsCompact B) : Ω.Bounded B :=
  (bounded_preimage (c.image continuous_pt).isClosed (by simp)).mono (subset_preimage_image ..)

variable (Ω) in
theorem exists_bounded : ∃ B ∈ 𝓝 0, Ω.Bounded B := by
  obtain ⟨Z, n, c, s⟩ := exists_mem_nhds_isClosed_subset (compl_singleton_mem_nhds (pt_ne (Ω := Ω) 0))
  exact ⟨_, continuous_pt.tendsto 0 n, bounded_preimage c fun h => s h rfl⟩

theorem far_vadd (c : IsClosed Z) (n : Ω.inf ∉ Z) (u : U ∈ 𝓝 Ω.inf) : ∀ᶠ a in Ω.far, ∀ x ∈ Z, a +ᵥ x ∈ U :=
  (Eventually.curry (p := fun p : Ω.A × Ω.X => p.1 +ᵥ p.2 ∈ U)
    (c.isCompact.mem_prod_nhdsSet_of_forall fun _ h => Ω.away (ne_of_mem_of_not_mem h n) u)).mono fun _ h => h.self_of_nhdsSet

theorem Bounded.far_add (b : Ω.Bounded B) (m : B' ∈ Ω.far) : ∀ᶠ a in Ω.far, ∀ b ∈ B, a + b ∈ B' := by
  obtain ⟨U, u, s⟩ := m
  filter_upwards [far_vadd isClosed_closure (bounded_iff.1 b) u] with a h b m
  exact s (by simpa using h _ (subset_closure ⟨b, m, rfl⟩))

theorem tendsto_smul_far {k : ℚ} (n : k ≠ 0) : Tendsto (k • ·) Ω.far Ω.far :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def, far] using ((Ω.scale (.mk0 k n)).continuous.tendsto Ω.inf).comp (tendsto_comap (f := Ω.pt)))

theorem Bounded.neg (b : Ω.Bounded B) : Ω.Bounded (-B) := by
  filter_upwards [tendsto_smul_far (k := -1) (by simp) b] with a h; simpa using h

theorem Bounded.add (b : Ω.Bounded B) (b' : Ω.Bounded B') : Ω.Bounded (B + B') := by
  filter_upwards [b'.neg.far_add b]
  rintro _ h ⟨x, m, y, m', rfl⟩
  exact h (-y) (by simpa) (by simpa)

theorem Bounded.union (b : Ω.Bounded B) (b' : Ω.Bounded B') : Ω.Bounded (B ∪ B') := by rw [Bounded, compl_union]; exact inter_mem b b'

theorem Bounded.near_inf (b : Ω.Bounded B) (u : U ∈ 𝓝 Ω.inf) : ∀ᶠ x in 𝓝 Ω.inf, ∀ b ∈ B, b +ᵥ x ∈ U := by
  obtain ⟨Z, n, c, s⟩ := exists_mem_nhds_isClosed_subset u
  obtain ⟨O, o, h⟩ := b.far_add (preimage_mem_comap n)
  filter_upwards [eventually_mem_nhds_iff.2 o] with x o b m
  by_cases f : x = Ω.inf
  · simpa [f] using mem_of_mem_nhds u
  exact s (of_pt (c.preimage (continuous_const_vadd b)) o f fun a i => by simpa [add_comm] using h i b m)

theorem eventually_near (g : C(Ω.X, ℝ)) {ε : ℝ} (p : 0 < ε) : ∀ᶠ a : Ω.A in 𝓝 0, ∀ x, |g (a +ᵥ x) - g x| ≤ ε := by
  have : Continuous fun p : Ω.A × Ω.X => |g (p.1 +ᵥ p.2) - g p.2| := by fun_prop
  simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : Ω.A)) (P := fun a x => |g (a +ᵥ x) - g x| ≤ ε)
    fun x _ => (this.tendsto (0, x)).eventually_le_const (by simpa)

theorem eventually_near_pt (g : C(Ω.X, ℝ)) {ε : ℝ} (p : 0 < ε) (b) : ∀ᶠ x in 𝓝 (Ω.pt b), ∀ a : Ω.A, |g (a +ᵥ x) - g (Ω.pt (a + b))| ≤ ε := by
  have := (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 b))).eventually (eventually_near g p)
  rw [isInducing_pt.nhds_eq_comap] at this
  obtain ⟨O, o, h⟩ := this
  filter_upwards [eventually_mem_nhds_iff.2 o, eventually_ne_nhds (pt_ne b)] with x o f a
  exact of_pt (Z := {x | |g (a +ᵥ x) - g (Ω.pt (a + b))| ≤ ε}) (isClosed_le (by fun_prop) (by fun_prop)) o f
    fun y i => by simpa [show y - b + (a + b) = a + y by abel] using h i (Ω.pt (a + b))

end Grand.Laplace.Space
