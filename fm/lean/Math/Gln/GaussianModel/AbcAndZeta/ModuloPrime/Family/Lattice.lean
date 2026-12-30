import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Entropy
later_mathlib

open Function Filter Topology Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {Γ Δ : Type} [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ]
  {p q u x y : CenteredFamily X Γ} {w : CenteredFamily X Δ} {ϱ θ : ℝ≥0}

class IsSelfAbsorbing (x : CenteredFamily X Γ) : Prop where
  le_self : x ≤ x
  exists_le : ∃ ϱ : ℝ≥0, x ≤ ϱ • 1

attribute [refl] IsSelfAbsorbing.le_self

instance isSelfAbsorbing_zero :
    (0 : CenteredFamily X Γ).IsSelfAbsorbing := ⟨zero_le _, 0, zero_le _⟩

instance isSelfAbsorbing_one : (1 : CenteredFamily X Γ).IsSelfAbsorbing :=
  ⟨one_le_one, 1, by simp [one_le_one]⟩

namespace IsSelfAbsorbing

variable [hx : x.IsSelfAbsorbing]

theorem le_self_coneAdd : x ≤ x ∔ y := hx.le_self.coneAdd_right y

theorem le_coneAdd_self : x ≤ y ∔ x := hx.le_self.coneAdd_left y

instance smul (c : ℝ≥0) : (c • x).IsSelfAbsorbing :=
  ⟨by gcongr, hx.exists_le.elim fun ϱ le => ⟨c * ϱ, by simpa only [mul_smul] using smul_le_smul le c⟩⟩

variable (x w) in
theorem exists_le_and [hw : w.IsSelfAbsorbing] : ∃ ϱ : ℝ≥0, x ≤ ϱ • 1 ∧ w ≤ ϱ • 1 := by
  obtain ⟨⟨ϱ, le⟩, θ, le'⟩ := And.intro hx.exists_le hw.exists_le
  exact ⟨ϱ + θ, by grw [le, ← le_self_add], by grw [le', ← le_add_self]⟩

instance add [y.IsSelfAbsorbing] : (x ∔ y).IsSelfAbsorbing := by
  obtain ⟨ϱ, le, le'⟩ := exists_le_and x y
  exact ⟨by gcongr, ϱ + ϱ, by grw [le, le', smul_coneAdd_smul]⟩

instance prod [w.IsSelfAbsorbing] : (x.prod w).IsSelfAbsorbing := by
  obtain ⟨ϱ, le, le'⟩ := exists_le_and x w
  exact ⟨by gcongr, ϱ, by grw [le, le', prod_smul_one]⟩

instance comap (f : Δ →+ Γ) (hf : IsBalanced f) : (x.comap f hf).IsSelfAbsorbing :=
  ⟨comap_le_comap hx.le_self f hf, hx.exists_le.imp fun _ le =>
    (leAlong_smul_one le f).comap_left f hf rfl⟩

theorem comap_eq_self_of_leAlong {f : Γ → Γ} (h : LeAlong f x x) (hf : IsBalanced f) :
    x.comap f hf = x :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by grw [← h.inner_le_inner_comap hx.exists_le.choose_spec hf, norm_comap, inner_self, two_mul])

theorem comap_neg (h : IsBalanced (Neg.neg : Γ → Γ)) : x.comap Neg.neg h = x :=
  comap_eq_self_of_leAlong hx.le_self.neg h

@[gcongr] theorem inner_le_inner (le : p ≤ q) : ⟪x, p⟫ ≤ ⟪x, q⟫ := by
  simpa using le.inner_le_inner_comap hx.exists_le.choose_spec isBalanced_id

theorem norm_sq_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  linarith [hx.inner_le_inner le, inner_self x, dist_sq_eq x y, sq_nonneg (dist x y)]

@[gcongr] theorem norm_le (le : x ≤ y) : ‖x‖ ≤ ‖y‖ := le_of_sq_le_sq (norm_sq_le le) (norm_nonneg y)

theorem exchange [hy : y.IsSelfAbsorbing] (le : x ≤ y) (le' : p ≤ q) :
    ⟪p, y⟫ + ⟪q, x⟫ ≤ ⟪p, x⟫ + ⟪q, y⟫ := by
  obtain ⟨ϱ, bounded⟩ := hy.exists_le
  simpa [comap_neg] using le'.inner_add_inner_le le bounded isBalanced_id

theorem eq_of_le_of_inner_one_le [hy : y.IsSelfAbsorbing] (le : x ≤ y) (mass : ⟪1, y⟫ ≤ ⟪1, x⟫) :
    x = y := by
  obtain ⟨ϱ, bounded⟩ := hy.exists_le
  have scaled : ⟪ϱ • 1, y⟫ ≤ ⟪ϱ • 1, x⟫ := by
    grw [EuclideanCone.inner_smul_left, mass, EuclideanCone.inner_smul_left]
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner
    (by linarith [exchange le bounded, inner_self y, inner_comm x y, norm_sq_le le])

end IsSelfAbsorbing

open IsSelfAbsorbing

theorem eq_of_le_of_ge [x.IsSelfAbsorbing] (le : x ≤ y) (ge : y ≤ x) : x = y :=
  have : y.IsSelfAbsorbing := ⟨le_trans ge le, exists_le.imp fun _ => le_trans ge⟩
  eq_of_le_of_inner_one_le le (inner_le_inner ge)

theorem smul_le_of_forall_lt (le : ∀ a < θ, a • u ≤ x) : θ • u ≤ x := by
  obtain rfl | pos := eq_zero_or_pos θ
  · simp [EuclideanCone.zero_smul, zero_le]
  have closed : IsClosed {a : ℝ≥0 | a • u ≤ x} :=
    isClosed_leAlong.preimage (f := (· • u, x)) (by fun_prop)
  have limit : θ ∈ closure (.Iio θ) := by simp [closure_Iio' (a := θ) ⟨0, pos⟩]
  exact closed.closure_subset_iff.2 (show Set.Iio θ ⊆ _ from le) limit

variable (x y) in
abbrev meet : CenteredFamily X Γ := x.meetAlong y (.id Γ)

theorem meet_eq_left (h : x ≤ y) : x.meet y = x :=
  (dist_le_zero.1 (LeAlong.dist_meetAlong_le (g := .id Γ) h)).symm

section Along

variable {Θ : Type} [Finite Θ] [AddCommGroup Θ] {v : CenteredFamily X Θ} {g : Δ →+ Γ}

theorem leAlong_meetAlong {f : Γ →+ Θ} (h : LeAlong f v x) (h' : LeAlong (f ∘ g) v w) :
    LeAlong f v (x.meetAlong w g) :=
  .map_right (by simpa [comp_def] using h.prod_right h')

theorem le_meetAlong (h : u ≤ x) (h' : LeAlong g u w) : u ≤ x.meetAlong w g :=
  leAlong_meetAlong h h'

theorem meetAlong_le (h : x ≤ y) : x.meetAlong w g ≤ y :=
  ((h.prod_left .zero).map_left _ _).congr (by simp)

theorem meetAlong_leAlong_right {w' : CenteredFamily X Δ} (h : w ≤ w') :
    LeAlong g (x.meetAlong w g) w' :=
  h.meetAlong

instance IsSelfAbsorbing.meetAlong [hx : x.IsSelfAbsorbing] [w.IsSelfAbsorbing] :
    (x.meetAlong w g).IsSelfAbsorbing :=
  ⟨le_meetAlong (meetAlong_le le_self) (meetAlong_leAlong_right le_self),
    hx.exists_le.imp fun _ => meetAlong_le⟩

end Along

theorem le_meet (h : u ≤ x) (h' : u ≤ y) : u ≤ x.meet y := le_meetAlong h h'

theorem meet_le_left [x.IsSelfAbsorbing] : x.meet y ≤ x := meetAlong_le le_self

theorem meet_le_right [y.IsSelfAbsorbing] : x.meet y ≤ y := meetAlong_leAlong_right le_self

theorem le_of_meet_eq [y.IsSelfAbsorbing] (eq : x.meet y = x) : x ≤ y := eq ▸ meet_le_right

theorem le_of_dist_sq_add_le [y.IsSelfAbsorbing] {s} (le : x ≤ y)
    (nearest : dist x s ^ 2 + dist s (s.meet y) ^ 2 ≤ dist x (s.meet y) ^ 2) : s ≤ y := by
  have near : dist (x.meet y) (s.meet y) ≤ dist x s := (dist_map_le ..).trans_eq dist_prod_left
  rw [meet_eq_left le] at near
  grw [near] at nearest
  exact le_of_meet_eq (by simpa [eq_comm] using nearest)

theorem exists_isLeast_mem_upperBounds {S : Set (CenteredFamily X Γ)} [y.IsSelfAbsorbing]
    (bound : y ∈ upperBounds S) : ∃ x, IsLeast {x | x.IsSelfAbsorbing ∧ x ∈ upperBounds S} x := by
  let C := {u | u ≤ u} ∩ upperBounds S
  have closed : IsClosed (upperBounds S) := by
    simpa only [upperBounds, Set.ofPred_forall] using!
      isClosed_biInter fun z _ => (isClosed_leAlong (f := id)).preimage (.prodMk_right z)
  have convex : IsConvex C := fun u hu v hv a b sum =>
    ⟨(hu.1.smul a).leAlong_coneAdd (hv.1.smul b), fun z hz => by
      simpa [smul_coneAdd_smul, sum] using! ((hu.2 hz).smul a).leAlong_coneAdd ((hv.2 hz).smul b)⟩
  replace closed : IsClosed C :=
    (isClosed_leAlong.preimage (continuous_id.prodMk continuous_id)).inter closed
  obtain ⟨x, ⟨self, above⟩, shortest⟩ := convex.exists_nearest closed ⟨y, le_self, bound⟩ 0
  have least (v) [IsSelfAbsorbing v] (hv : v ∈ upperBounds S) : x ≤ v :=
    have mem : x.meet v ∈ C :=
      ⟨le_meet (meetAlong_le self) meet_le_right, fun _ hz => le_meet (above hz) (hv hz)⟩
    le_of_dist_sq_add_le (zero_le v) (shortest _ mem)
  exact ⟨x, ⟨⟨self, exists_le.imp fun _ => le_trans (least y bound)⟩, above⟩,
    fun v ⟨_, hv⟩ => least v hv⟩

abbrev shearHom (g : Δ →+ Γ) : Γ × Δ →+ Γ × Δ := ((AddMonoidHom.id Γ).coprod g).prod (.snd Γ Δ)

omit [Finite Γ] [Finite Δ] in
theorem isBalanced_shearHom (g : Δ →+ Γ) : IsBalanced (shearHom g) := isBalanced_shear g

theorem map_coneAdd_comap [x.IsSelfAbsorbing] [hw : w.IsSelfAbsorbing] (π : Γ →+ Δ)
    (hπ : IsBalanced π) : (x ∔ w.comap π hπ).map π hπ = x.map π hπ ∔ w :=
  (isConeEmbedding_comap π hπ).nearest_coneAdd
    ((le_self.map_left π hπ).inner_le_inner_comap hw.exists_le.choose_spec hπ)

section Join

variable {Θ : Type} [Finite Θ] [Nonempty Θ] {g : Δ →+ Γ}
  {z : CenteredFamily X Θ} {φ : Θ → Δ} {ψ : Θ → Γ}

variable (x z ψ) in
def joinAlong : CenteredFamily X Θ :=
  (x.prod z ∔ x.comap _ (isBalanced_fst.comp (isBalanced_shear ψ))).map _ isBalanced_snd

variable (x g) in
abbrev restrict : CenteredFamily X Δ := x.joinAlong 0 g

theorem smul_joinAlong : θ • x.joinAlong z ψ = (θ • x).joinAlong (θ • z) ψ := by
  simp [joinAlong, ← map_smul, smul_coneAdd, smul_prod]

theorem leAlong_prod_add [x.IsSelfAbsorbing] :
    LeAlong (ψ ∘ Prod.snd) x (x.prod z ∔ x.comap _ (isBalanced_fst.comp (isBalanced_shear ψ))) :=
  (((le_self.comap_right _).coneAdd_left _).sub (le_self.prod_fst.coneAdd_right _)).congr (by simp)

theorem leAlong_joinAlong_left [x.IsSelfAbsorbing] {g : Θ → Γ} : LeAlong g x (x.joinAlong z g) :=
  leAlong_prod_add.map_right

local notation:max x:max "(S)" => comap x _ (isBalanced_coprod g)
local notation:70 u " ⊗ˢ " v:71 => comap (prod u v) _ (isBalanced_shear g)

theorem prod_add_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong (fun a => (-g (φ a), φ a)) (x.prod w ∔ x(S)) z := by
  have fixed : LeAlong (fun a => (-g (φ a), φ a)) x(S) 0 :=
    LeAlong.zero.comap_left _ _ (funext (by simp))
  simpa using! (left.neg.prod_left right).leAlong_coneAdd fixed

theorem joinAlong_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong φ (x.joinAlong w g) z :=
  (prod_add_leAlong left right).map_left (.snd Γ Δ) _

variable [hx : x.IsSelfAbsorbing] [hw : w.IsSelfAbsorbing]

omit hw in
theorem restrict_leAlong_iff : LeAlong φ (x.restrict g) z ↔ LeAlong (g ∘ φ) x z :=
  ⟨leAlong_joinAlong_left.trans, (joinAlong_leAlong · .zero_left)⟩

omit hw in
theorem restrict_eq_comap (hg : IsBalanced g) : x.restrict g = x.comap g hg :=
  (eq_of_le_of_ge (leAlong_joinAlong_left.comap_left g hg rfl)
    (restrict_leAlong_iff.2 (le_self.comap_right hg))).symm

omit hx in
theorem le_joinAlong_right : w ≤ x.joinAlong w g := (le_self.prod_snd.coneAdd_right _).map_right

instance IsSelfAbsorbing.joinAlong : (x.joinAlong w g).IsSelfAbsorbing := by
  obtain ⟨ϱ, le, le'⟩ := exists_le_and x w
  exact ⟨joinAlong_leAlong leAlong_joinAlong_left le_joinAlong_right, ϱ,
    joinAlong_leAlong (leAlong_smul_one le _) le'⟩

local notation "m" x:max w:max => meetAlong x w g
local notation "j" x:max w:max => joinAlong x w g

theorem prod_add_eq_meet_prod_join : x.prod w ∔ x(S) = (m x w ∔ x) ⊗ˢ j x w := by
  rw [meetAlong, ← map_coneAdd_comap]
  set u := x.prod w ∔ x(S)
  set y := u.map _ (isBalanced_coprod g)
  have left : LeAlong (fun (e, d) => e + g d) y u := le_self.map_left _ _
  have right : LeAlong Prod.snd (j x w) u := (le_self (x := u)).map_left (.snd Γ Δ) _
  have below : y ⊗ˢ j x w ≤ u := (left.prod_left right).comap_left (shearHom g) _ rfl
  have self : LeAlong (fun (_, d) => (-g d, d)) u u :=
    prod_add_leAlong leAlong_prod_add (le_self.prod_snd.coneAdd_right _)
  have rest : LeAlong (fun (e, d) => (e + g d, 0)) u u := (le_self.sub self).congr (by simp)
  have first : LeAlong (·, 0) u y := .map_right rest
  have second : LeAlong (fun d => (-g d, d)) u (j x w) := .map_right self
  have above : u ≤ y ⊗ˢ j x w := ((first.prod_right second).comap_right _).congr (by simp)
  exact eq_of_le_of_ge above below

variable (x w g) in
theorem norm_meetAlong_sq_add : ‖m x w‖ ^ 2 + ‖j x w‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
  have base : x(S) = x ⊗ˢ 0 := by
    rw [prod, comap_zero, coneAdd_zero, comap_comap]
    rfl
  calc _ = dist ((m x w ∔ x) ⊗ˢ j x w) (x ⊗ˢ 0) ^ 2 := by
        rw [dist_comap, dist_prod_sq, dist_coneAdd_self, ← norm_def]
    _ = _ := by rw [← prod_add_eq_meet_prod_join, ← base, dist_coneAdd_self, norm_prod_sq]

variable (x w g) in
theorem inner_one_meetAlong_add : ⟪1, m x w⟫ + ⟪1, j x w⟫ = ⟪1, x⟫ + ⟪1, w⟫ := by
  have split : ⟪1, (m x w ∔ x) ⊗ˢ j x w⟫ = ⟪1, x.prod w ∔ x(S)⟫ := by
    rw [prod_add_eq_meet_prod_join]
  simp only [inner_one_add, inner_one_comap, inner_one_prod] at split
  linarith

omit hw in
theorem prod_zero_add_comap : x.prod 0 ∔ x(S) = (m x 0 ∔ x).prod (x.restrict g) := by
  have fixed : LeAlong g (m x 0 ∔ x) (j x 0) := by
    simpa using (meetAlong_leAlong_right (zero_le 0)).leAlong_coneAdd leAlong_joinAlong_left
  rw [prod_add_eq_meet_prod_join, leAlong_iff_comap_shear_prod_eq.1 fixed]

end Join

section Excess

variable (x θ) in
def excess : CenteredFamily X Γ := (x.joinAlong (θ • 1) (AddMonoidHom.id Γ)).subSmulOne θ

theorem excess_add : x.excess θ ∔ θ • 1 = x.joinAlong (θ • 1) (AddMonoidHom.id Γ) :=
  le_joinAlong_right.subSmulOne_add injective_id

theorem excess_le (le : x ≤ u ∔ θ • 1) : x.excess θ ≤ u :=
  .of_add_smul_one (θ := θ) (excess_add (x := x) ▸ joinAlong_leAlong le le_coneAdd_self)

variable [x.IsSelfAbsorbing] [y.IsSelfAbsorbing]

theorem le_excess_add : x ≤ x.excess θ ∔ θ • 1 := excess_add (x := x) ▸ leAlong_joinAlong_left

instance : (x.excess θ).IsSelfAbsorbing :=
  ⟨excess_le le_excess_add, exists_le.imp fun _ le => excess_le (le.coneAdd_right _)⟩

local notation "m" => x.meet (θ • 1)
local notation "k" => x.excess θ

variable (x θ)

theorem norm_sq_eq_meet_add : ‖x‖ ^ 2 = ‖m‖ ^ 2 + ‖k‖ ^ 2 + 2 * (θ * ⟪k, 1⟫) := by
  have modular := norm_meetAlong_sq_add x (θ • 1) (.id Γ)
  rw [← excess_add, norm_coneAdd_sq, EuclideanCone.inner_smul_right] at modular
  linarith

theorem meet_add_excess : m ∔ k = x := by
  have exchangedPairs : ‖x‖ ^ 2 + (⟪m, k⟫ + θ * ⟪m, 1⟫) ≤ ⟪x, m⟫ + (⟪x, k⟫ + θ * ⟪x, 1⟫) := by
    simpa only [inner_self, inner_comm (_ ∔ _), inner_add_smul_one] using
      exchange (x := m) meet_le_left (le_excess_add (x := x))
  have mass : ⟪x, 1⟫ = ⟪m, 1⟫ + ⟪k, 1⟫ := by
    have modular := inner_one_meetAlong_add x (θ • 1) (.id Γ)
    rw [← excess_add, inner_one_add, ← add_assoc, add_left_inj] at modular
    simpa only [inner_comm] using modular.symm
  refine (eq_coneAdd_of_norm_sq_add_le_inner ?_).symm
  linear_combination 2 * exchangedPairs + 2 * θ * mass - norm_sq_eq_meet_add x θ

theorem inner_excess_smul_one : ⟪k, θ • 1⟫ = ⟪k, m⟫ := by
  have sum := norm_coneAdd_sq m k
  rw [meet_add_excess, norm_sq_eq_meet_add x θ, inner_comm m] at sum
  linarith [EuclideanCone.inner_smul_right θ k 1]

theorem inner_eq_inner_meet_add : ⟪y, x⟫ = ⟪y, m⟫ + ⟪y, k⟫ := by
  have additive : ⟪k, y ∔ m⟫ ≤ ⟪k, y⟫ + ⟪k, m⟫ := by
    grw [← inner_excess_smul_one, meet_le_right, inner_add_smul_one, EuclideanCone.inner_smul_right]
  rw [← inner_coneAdd_rotate (additive.antisymm (inner_add_inner_le ..)), meet_add_excess]

end Excess

end ModP.CenteredFamily
