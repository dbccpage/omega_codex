import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Main
import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Main

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound RamanujanBound.Formal TopologicalSpace

variable {k : Type} [Field k] {p : ℕ}

namespace Component

variable {𝔛 : Rings k} {C : Opens 𝔛.Z} {U V : Opens C} {n m : ℕ} {b c : 𝔛.Z → k}

theorem regular_zero : 𝔛.Regular n 0 := fun _ => ⟨⊤, trivial, 0, zero_mem _, by simp⟩

theorem regular_mul (h : 𝔛.Regular n b) (h' : 𝔛.Regular m c) : 𝔛.Regular (n + m) (b * c) := fun x => by
  obtain ⟨U, u, f, d, e⟩ := h x
  obtain ⟨V, v, g, d', e'⟩ := h' x
  exact ⟨U ⊓ V, ⟨u, v⟩, _, SetLike.mul_mem_graded (𝔛.res_mem inf_le_left d) (𝔛.res_mem inf_le_right d'), by simp [e, e']⟩

theorem regular_pow (h : 𝔛.Regular n b) : ∀ m, 𝔛.Regular (n * m) (b ^ m)
  | 0 => fun _ => ⟨⊤, trivial, 1, SetLike.one_mem_graded (𝔛.deg ⊤), by simp⟩
  | m + 1 => pow_succ b m ▸ regular_mul (regular_pow h m) h

def up (U : Opens C) : Opens 𝔛.Z := ⟨Subtype.val '' U.1, C.2.isOpenMap_subtype_val _ U.2⟩

theorem mem_up {x : C} : x.1 ∈ up U ↔ x ∈ U := Subtype.val_injective.mem_set_image
theorem up_mono (l : V ≤ U) : up V ≤ up U := Set.image_mono l
theorem up_le : up U ≤ C := Subtype.coe_image_subset _ _

theorem exists_up {W : Opens 𝔛.Z} (l : W ≤ C) : ∃ U : Opens C, up U = W :=
  ⟨⟨_, W.2.preimage continuous_subtype_val⟩, Opens.ext (Set.image_preimage_eq_of_subset fun x m => ⟨⟨x, l m⟩, rfl⟩)⟩

theorem cover {ι : Type} {V : ι → Opens C} (c : ∀ x ∈ U, ∃ i, x ∈ V i) : ∀ x ∈ up U, ∃ i, x ∈ up (V i) := by
  rintro _ ⟨x, m, rfl⟩; exact (c x m).imp fun _ => mem_up.2

variable (C) in
abbrev rings : Rings k where
  Z := C
  O U := 𝔛.O (up U)
  deg _ := 𝔛.deg _
  res l := 𝔛.res (up_mono l)
  res_self := 𝔛.res_self
  res_res _ _ := 𝔛.res_res _ _
  res_mem _ := 𝔛.res_mem _
  locality _ _ _ c := 𝔛.locality _ (cover c)
  glue {_ _ _ V} _ _ _ c m e := 𝔛.glue _ (cover c) m fun i j => by
    have l : up (V i) ⊓ up (V j) ≤ up (V i ⊓ V j) := (Set.image_inter Subtype.val_injective).ge
    simpa using congr(𝔛.res l $(e i j))
  ev m := 𝔛.ev (mem_up.2 m)
  ev_res _ _ _ := 𝔛.ev_res _ _

theorem isBasic_iff {f : 𝔛.O (up U)} : (rings C).IsBasic f V ↔ 𝔛.IsBasic f (up V) := by
  refine ⟨fun h x => ⟨?_, ?_⟩, fun h x => mem_up.symm.trans ((h x).trans (exists_prop_congr (fun _ => .rfl) mem_up))⟩
  · rintro ⟨x, m, rfl⟩; exact ⟨_, ((h x).1 m).2⟩
  · rintro ⟨⟨x, m, rfl⟩, n⟩; exact mem_up.2 ((h x).2 ⟨m, n⟩)

theorem restrict (h : 𝔛.Regular n b) : (rings C).Regular n (b ·) := fun x => by
  obtain ⟨W, w, f, d, e⟩ := h x
  obtain ⟨U, u⟩ := exists_up (inf_le_right : W ⊓ C ≤ C)
  exact ⟨U, mem_up.1 (u.ge ⟨w, x.2⟩), _, 𝔛.res_mem (u.le.trans inf_le_left) d, by simp [e]⟩

variable (cl : IsClosed (C : Set 𝔛.Z))
include cl

theorem exists_regular {b} (h : (rings C).Regular n b) (h' : 𝔛.Regular n c) : ∃ a, 𝔛.Regular n a ∧ (fun x : C => a x) = b ∧ ∀ x ∉ C, a x = c x := by
  classical
  refine ⟨fun x => if m : x ∈ C then b ⟨x, m⟩ else c x, fun x => ?_, by simp, by simp +contextual⟩
  by_cases m : x ∈ C
  · obtain ⟨U, u, f, d, e⟩ := h ⟨x, m⟩
    exact ⟨up U, mem_up.2 u, f, d, by rintro _ ⟨y, m, rfl⟩; simpa using e y m⟩
  · obtain ⟨U, u, f, d, e⟩ := h' x
    exact ⟨U ⊓ ⟨_, cl.1⟩, ⟨u, m⟩, _, 𝔛.res_mem inf_le_left d, fun y m => by simp [e, show y ∉ C from m.2]⟩

theorem exists_global {n : ℤ} {f} (d : f ∈ 𝔛.deg (up (⊤ : Opens C)) n) :
    ∃ g ∈ 𝔛.deg ⊤ n, 𝔛.res le_top g = f ∧ ∀ x ∉ C, 𝔛.ev (Opens.mem_top x) g = 0 := by
  have z {W} (l : W ≤ up (⊤ : Opens C)) (l' : W ≤ ⟨_, cl.1⟩) : 𝔛.res l f = 𝔛.res l' 0 :=
    (𝔛.locality (V := Empty.elim) nofun (fun x m => (l' m (up_le (l m))).elim) (𝔛.res_mem l d) nofun).trans (map_zero _).symm
  obtain ⟨g, m, e⟩ := 𝔛.glue (U := ⊤) (n := n) (V := (cond · (up (⊤ : Opens C)) ⟨_, cl.1⟩)) (fun _ => le_top) (f := Bool.rec 0 f)
    (fun x _ => (em (x ∈ C)).elim (fun m => ⟨true, ⟨x, m⟩, trivial, rfl⟩) (⟨false, ·⟩)) (Bool.rec (zero_mem _) d)
    (Bool.rec (Bool.rec rfl (z _ _).symm) (Bool.rec (z _ _) rfl))
  exact ⟨g, m, e true, fun x n => (𝔛.ev_res (V := ⟨_, cl.1⟩) le_top n g).symm.trans ((congrArg _ (e false)).trans (map_zero _))⟩

end Component

variable (k p) in
structure FormalPrespace extends Rings k where
  (d r c : ℕ)
  d_eq : d = r + c
  two_le : 2 ≤ r
  [space : NoetherianSpace Z]
  [t0 : T0Space Z]
  IsChart : Opens Z → Prop
  weight : Fin c → ℕ
  weight_pos (j : Fin c) : 0 < weight j
  t (U : Opens Z) : Fin c → O U
  t_mem {U : Opens Z} (j : Fin c) : IsChart U → t U j ∈ deg U (weight j)
  t_res {U V : Opens Z} (h : V ≤ U) (j : Fin c) : IsChart U → IsChart V → res h (t U j) - t V j ∈ Ideal.span (t V '' Set.Iio j)
  exists_unit {U : Opens Z} : IsChart U → ∃ u ∈ deg U 1, IsUnit u
  noetherian {U : Opens Z} : IsChart U → IsNoetherianRing (deg U 0)
  complete {U : Opens Z} : IsChart U → IsAdicComplete ((Ideal.span (.range (t U))).comap (algebraMap (deg U 0) (O U))) (deg U 0)
  exists_basis {U : Opens Z} : IsChart U → ∃ y : Fin d → deg U 0, Formal.IsPBasis p y
  finiteType {U : Opens Z} : IsChart U →
    Algebra.FiniteType k (deg U 0 ⧸ (Ideal.span (.range (t U))).comap (algebraMap (deg U 0) (O U)))
  exists_point {U : Opens Z} (φ : deg U 0 →ₐ[k] k) : IsChart U → (∀ f : deg U 0, f.1 ∈ Ideal.span (.range (t U)) → φ f = 0) →
    ∃ x, ∃ h : x ∈ U, ∀ f : deg U 0, ev h f = φ f
  exists_basic {U : Opens Z} {f : O U} : IsChart U → f ∈ deg U 0 → ∃ V, IsChart V ∧ toRings.IsBasic f V
  exists_function {U V : Opens Z} {x : Z} (h : x ∈ U) : IsChart U → x ∈ V → ∃ f ∈ deg U 0, ev h f ≠ 0 ∧ ∀ y (h : y ∈ U), ev h f ≠ 0 → y ∈ V
  fraction {U V : Opens Z} (h : V ≤ U) {f : O U} {g : O V} (n : ℕ) : IsChart U → f ∈ deg U 0 → toRings.IsBasic f V → g ∈ deg V 0 →
    ∃ m : ℕ, ∃ a ∈ deg U 0, res h f ^ m * g - res h a ∈ Ideal.span (.range (t V)) ^ n
  kernel {U V : Opens Z} (h : V ≤ U) {f a : O U} (n : ℕ) : IsChart U → f ∈ deg U 0 → toRings.IsBasic f V → a ∈ deg U 0 →
    res h a ∈ Ideal.span (.range (t V)) ^ n → ∃ m : ℕ, f ^ m * a ∈ Ideal.span (.range (t U)) ^ n
  ample {U : Opens Z} {x : Z} : x ∈ U →
    ∃ n > 0, ∃ b, toRings.Regular n b ∧ ∃ V ≤ U, IsChart V ∧ x ∈ V ∧ ∀ y, y ∈ V ↔ b y ≠ 0
  finite : ∃ e > 0, ∃ x : Fin (r + 1) → Z → k, (∀ i, toRings.Regular e (x i)) ∧
    ∀ n > 0, ∀ b, toRings.Regular n b → IsIntegral (Algebra.adjoin k (.range fun i => onCone e (x i))) (onCone n b)
  proper {ι : Type} [Fintype ι] {e n : ℕ} {x : Z → k} {b : ι → Z → k} : 0 < e → 0 < n → toRings.Regular e x → (∀ a, toRings.Regular n (b a)) →
    (∀ z, ∃ a, b a z ≠ 0) → ∃ (m l : ℕ) (h : ι → Z → k), l + n = m * e ∧ (∀ a, toRings.Regular l (h a)) ∧ x ^ m = ∑ a, h a * b a
  jac (U : Opens Z) : deg U 0 [⋀^Fin d]→ₗ[k] O U
  jac_mem {U : Opens Z} (y) : jac U y ∈ deg U 1
  leibniz {U : Opens Z} (y i) (f g : deg U 0) :
    jac U (Function.update y i (f * g)) = f * jac U (Function.update y i g) + g * jac U (Function.update y i f)
  res_jac {U V : Opens Z} (h : V ≤ U) (y) : res h (jac U y) = jac V fun i => ⟨res h (y i), res_mem h (y i).2⟩
  exists_jac {U : Opens Z} : IsChart U → ∃ y, IsUnit (jac U y)

namespace FormalPrespace

open Component

attribute [instance] space t0

variable (𝔛 : FormalPrespace k p) (C : Opens 𝔛.Z) (cl : IsClosed (C : Set 𝔛.Z)) [ConnectedSpace C]

abbrev part : Space k p where
  toRings := rings C
  d := 𝔛.d
  r := 𝔛.r
  c := 𝔛.c
  d_eq := 𝔛.d_eq
  two_le := 𝔛.two_le
  compact := isCompact_iff_compactSpace.1 cl.isCompact
  IsChart U := 𝔛.IsChart (up U)
  weight := 𝔛.weight
  weight_pos := 𝔛.weight_pos
  t _ := 𝔛.t _
  t_mem := 𝔛.t_mem
  t_res _ := 𝔛.t_res _
  exists_unit := 𝔛.exists_unit
  noetherian := 𝔛.noetherian
  complete := 𝔛.complete
  exists_basis := 𝔛.exists_basis
  finiteType := 𝔛.finiteType
  exists_point φ c z := by obtain ⟨_, ⟨x, m, rfl⟩, e⟩ := 𝔛.exists_point φ c z; exact ⟨x, m, e⟩
  exists_basic c m := by
    obtain ⟨V, c, b⟩ := 𝔛.exists_basic c m
    obtain ⟨V, rfl⟩ := exists_up (W := V) fun x m => up_le ((b x).1 m).1
    exact ⟨V, c, isBasic_iff.2 b⟩
  exists_function u c v :=
    let ⟨f, m, n, h⟩ := 𝔛.exists_function (mem_up.2 u) c (mem_up.2 v); ⟨f, m, n, fun _ _ n => mem_up.1 (h _ _ n)⟩
  fraction _ _ _ n c m b := 𝔛.fraction _ n c m (isBasic_iff.1 b)
  kernel _ _ _ n c m b := 𝔛.kernel _ n c m (isBasic_iff.1 b)
  ample m := by
    obtain ⟨n, pos, b, r, V, l, c, m, e⟩ := 𝔛.ample (mem_up.2 m)
    obtain ⟨V, rfl⟩ := exists_up (l.trans up_le)
    exact ⟨n, pos, _, restrict r, V, fun _ m => mem_up.1 (l (mem_up.2 m)), c, mem_up.1 m, fun y => mem_up.symm.trans (e y)⟩
  finite := by
    obtain ⟨e, pos, x, r, h⟩ := 𝔛.finite
    refine ⟨e, pos, _, fun i => restrict (r i), fun n pos b r₀ => ?_⟩
    obtain ⟨b, r, rfl, -⟩ := exists_regular cl r₀ regular_zero
    let φ : (𝔛.Z → Polynomial k) →ₐ[k] C → Polynomial k := .pi fun z => Pi.evalAlgHom _ _ z.1
    have l : Algebra.adjoin k (.range fun i => onCone e (x i)) ≤ (Algebra.adjoin k (.range fun i => onCone e fun z : C => x i z)).comap φ :=
      Algebra.adjoin_le (Set.range_subset_iff.2 fun i => Algebra.subset_adjoin ⟨i, rfl⟩)
    exact (h n pos b r).map_of_comp_eq (φ.toRingHom.restrict _ (Algebra.adjoin k _) l) φ.toRingHom rfl
  proper {ι _ e n x b} pos pos' r₀ r' ne := by
    obtain ⟨j, l, y, ry, ny⟩ : ∃ (j l : ℕ) (y : Fin l → 𝔛.Z → k), (∀ i, 𝔛.Regular (j + 1) (y i)) ∧ ∀ z, ∃ i, y i z ≠ 0 := by
      choose d pos y r V _ _ m e using fun z => 𝔛.ample (Opens.mem_top z)
      obtain ⟨t, c⟩ := isCompact_univ.elim_finite_subcover (fun z => (V z : Set 𝔛.Z)) (fun z => (V z).2) fun z _ => Set.mem_iUnion.2 ⟨z, m z⟩
      obtain ⟨j, h⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := t) fun z _ => pos z).ne'
      choose o h using fun z : t => h ▸ Finset.dvd_prod_of_mem d z.2
      refine ⟨j, _, (fun z : t => y z ^ o z) ∘ t.equivFin.symm, fun i => (congrArg (𝔛.Regular · _) (h _)).mpr (regular_pow (r _) _), fun z => ?_⟩
      obtain ⟨w, a, b⟩ := Set.mem_iUnion₂.1 (c (Set.mem_univ z))
      exact ⟨t.equivFin ⟨w, a⟩, by simp [(e w z).1 b]⟩
    obtain ⟨x, r, rfl, -⟩ := exists_regular cl r₀ regular_zero
    choose B rB inner outer using fun a : ι × Fin l => exists_regular cl (regular_pow (r' a.1) (j + 1)) (mul_comm n _ ▸ regular_pow (ry a.2) n)
    simp only [funext_iff] at inner
    obtain ⟨m, d, h, eq, rh, sum⟩ := 𝔛.proper pos (by positivity) r rB fun z => by
      obtain ⟨i, n⟩ := ny z
      by_cases m : z ∈ C
      · obtain ⟨a, n⟩ := ne ⟨z, m⟩; exact ⟨(a, i), by simp [inner _ ⟨z, m⟩, n]⟩
      · exact ⟨((ne (Classical.arbitrary C)).choose, i), by simp [outer _ z m, n]⟩
    refine ⟨m, d + n * j, fun a => ∑ i, (fun z : C => h (a, i) z) * b a ^ j, by rw [← eq]; ring, fun a => ?_, funext fun z => ?_⟩
    · refine Finset.sum_induction _ ((rings C).Regular _) (fun _ _ h h' x => ?_) regular_zero fun i _ =>
        regular_mul (restrict (rh _)) (regular_pow (r' a) j)
      obtain ⟨U, u, f, d, e⟩ := h x
      obtain ⟨V, v, g, d', e'⟩ := h' x
      exact ⟨U ⊓ V, ⟨u, v⟩, _, add_mem ((rings C).res_mem inf_le_left d) ((rings C).res_mem inf_le_right d'), fun y m => by
        rw [map_add, (rings C).ev_res, (rings C).ev_res, e, e']; rfl⟩
    · simpa [Fintype.sum_prod_type, inner, Finset.sum_mul, pow_succ, mul_assoc] using congrFun sum z

def jacobian : (𝔛.part C cl).Jacobian where
  weight := 1
  jac _ := 𝔛.jac _
  mem y _ := 𝔛.jac_mem y
  leibniz y i f g _ := 𝔛.leibniz y i f g
  res _ y _ _ := 𝔛.res_jac _ y
  exists_ne _ c := (𝔛.exists_jac c).imp fun _ u => (u.map _).ne_zero

theorem exists_fractions [Fact p.Prime] [CharP k p] [IsAlgClosed k] [IsLocallyFinite k p] (z : 𝔛.Z) :
    ∃ U, z ∈ U ∧ 𝔛.IsChart U ∧ ∃ e > 0, ∃ s ∈ 𝔛.deg ⊤ (e : ℕ), 𝔛.IsBasic s U ∧ ∀ f ∈ 𝔛.deg U 0,
      ∃ m : ℕ, ∃ a ∈ 𝔛.deg ⊤ (m * e), 𝔛.res le_top s ^ m * f - 𝔛.res le_top a ∈ Ideal.span (.range (𝔛.t U)) ^ 2 := by
  have : Finite (ConnectedComponents 𝔛.Z) :=
    have := (NoetherianSpace.finite_irreducibleComponents (α := 𝔛.Z)).to_subtype
    .of_surjective (fun s : irreducibleComponents 𝔛.Z => .mk s.2.1.1.some) <| ConnectedComponents.surjective_coe.forall.2 fun x =>
      ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩,
        ConnectedComponents.coe_eq_coe'.2 (irreducibleComponent_subset_connectedComponent (Set.Nonempty.some_mem _))⟩
  let C : Opens 𝔛.Z := ⟨connectedComponent z, ConnectedComponents.discreteTopology_iff.1 inferInstance z⟩
  have cl : IsClosed (C : Set 𝔛.Z) := isClosed_connectedComponent
  have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨M⟩ := (𝔛.jacobian C cl).full.nonempty_goodModel
  obtain ⟨s, pos, c, m, -⟩ := M.exists_form (x := (⟨z, mem_connectedComponent⟩ : C)) M.isEmbedding Filter.univ_mem
  obtain ⟨e, w⟩ := Int.eq_ofNat_of_zero_le pos.le
  obtain ⟨g, d, r, zero⟩ := exists_global cl (M.ring_mem s.mem)
  refine ⟨_, mem_up.2 m, c, e, by omega, g, w ▸ d, fun x => (isBasic_iff.1 (M.isBasic s) x).trans ?_, fun f m => ?_⟩
  · simp only [← r, 𝔛.ev_res]
    exact ⟨fun h => ⟨trivial, h.2⟩, fun ⟨_, n⟩ => ⟨⟨⟨x, not_imp_comm.1 (zero x) n⟩, trivial, rfl⟩, n⟩⟩
  obtain ⟨n, a, d, h⟩ := M.fraction (g := 0) (f := f) 2 c pos (M.isBasic s) (by rwa [map_zero])
  obtain ⟨b, d, r', -⟩ := exists_global cl (M.ring_mem d)
  rw [← r, ← r'] at h
  exact ⟨n, b, by simpa [w] using d, by simpa only [Space.ideal, 𝔛.res_res] using h⟩

end FormalPrespace

end ArthurParameters.Ambient
