import Gln.ForMathlib.NumberField.Prime.PadicPoint
import Gln.ForMathlib.Probability.UniformLatticeBox
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.SubtractInformation
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Lattice
later_mathlib

open Function Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {Γ Δ Θ α : Type} [Finite Γ] [AddCommGroup Γ] [Finite Δ] [Finite Θ] [Nonempty Θ]
  {x m v : CenteredFamily X Γ} {y z : CenteredFamily X Θ} {ψ ψ' : Θ → Γ} {B : SampleSpace → Γ}
  {T : SampleSpace → Θ} {Z : SampleSpace → α}

theorem _root_.ModP.dist_condProj_sq (u : X) :
    dist u (condProj Z u) ^ 2 = ‖u‖ ^ 2 - ‖condProj Z u‖ ^ 2 := by
  linarith [dist_sq_eq u (condProj Z u), inner_condProj_self Z u]

local notation:max x:max "(S)" => comap x _ (IsBalanced.comp isBalanced_fst (isBalanced_shear ψ))

variable (v z) in
theorem LeAlong.dist_joinAlong_sq_le (le : LeAlong ψ m y) :
    dist (v.joinAlong z ψ) y ^ 2 ≤ dist v m ^ 2 + dist z y ^ 2 := by
  have sheared : m.prod y ∔ v(S) = ((m ∔ v).prod (y ∔ 0)).comap _ (isBalanced_shear ψ) := by
    rw [← prod_add_prod, comap_add, leAlong_iff_comap_shear_prod_eq.1 le, prod.eq_1 v, comap_zero,
      coneAdd_zero, comap_comap]
  have value : (m.prod y ∔ v(S)).map _ isBalanced_snd = y := by
    rw [sheared, coneAdd_zero]
    exact (map_comp_comap isBalanced_snd (isBalanced_shear ψ)).trans map_snd_prod
  nth_rw 1 [← value]
  grw [joinAlong, dist_map_le, dist_coneAdd_right_le, dist_prod_sq]

theorem norm_joinAlong_zero_le : ‖x.joinAlong 0 ψ‖ ≤ ‖x‖ :=
  le_of_sq_le_sq (by simpa using! LeAlong.zero_left.dist_joinAlong_sq_le x 0 (y := 0)) dist_nonneg

theorem comap_joinAlong [Nonempty Δ] {π : Δ → Θ} (hπ : IsBalanced π) :
    (x.joinAlong z ψ).comap π hπ = x.joinAlong (z.comap π hπ) (ψ ∘ π) := by
  simp only [joinAlong, ← map_snd_comap, prod, comap_add, comap_comap]
  rfl

theorem joinAlong_zero_apply_eq [Nonempty Δ] {φ : Δ → Γ} {T'} (hT : Uniform T) (hT' : Uniform T')
    (eq : ψ ∘ T = φ ∘ T') : x.joinAlong 0 ψ T = x.joinAlong 0 φ T' := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', rfl⟩ :=
    (hT.eventually_exists_eq_comp_pattern.and hT'.eventually_exists_eq_comp_pattern).exists
  have same : ψ ∘ π = φ ∘ π' := (pattern_surjective I).injective_comp_right eq
  rw [← comap_apply _ _ hπ (uniform_pattern I), ← comap_apply _ _ hπ' (uniform_pattern I),
    comap_joinAlong, comap_joinAlong, comap_zero, comap_zero, same]

theorem joinAlong_comap [AddCommGroup Δ] (x : CenteredFamily X Δ) (f : Γ →+ Δ) (hf : IsBalanced f) :
    (x.comap f hf).joinAlong z ψ = x.joinAlong z (f ∘ ψ) := by
  refine .trans ?_ (map_comp_comap isBalanced_snd (hf.prodMap isBalanced_id))
  simp only [joinAlong, prod, comap_add, comap_comap, comp_def, map_add]
  rfl

variable (x v) in
theorem dist_joinAlong_joinAlong_le : dist (x.joinAlong z ψ) (v.joinAlong z ψ) ≤ 2 * dist x v := by
  grw [joinAlong, joinAlong, dist_map_le, dist_coneAdd_coneAdd_le, dist_prod_left, dist_comap,
    two_mul]

theorem LeAlong.dist_joinAlong_joinAlong_le (le : LeAlong (ψ - ψ') x y) :
    dist (x.joinAlong z ψ) (x.joinAlong z ψ') ≤ 2 * ‖y‖ := by
  obtain ⟨B, T, joint⟩ := exists_uniform_pair Γ Θ
  have near : dist (x (B + ψ ∘ T)) (x (B + ψ' ∘ T)) ≤ 2 * ‖y‖ := by
    simpa [Pi.sub_comp, norm_def] using le.of_dist (x' := x) (y' := 0) (joint.shear ψ')
  grw [joinAlong, joinAlong, dist_map_le, dist_coneAdd_coneAdd_le, dist_self, zero_add,
    ← dist_apply _ _ (pair B T), comap_apply _ _ _ joint, comap_apply _ _ _ joint]
  exact near

theorem neg_le_inner_joinAlong (hT : Uniform T) {o : X} (ho : IsOppositeInfo Z o) :
    -⟪1, x⟫ ≤ ⟪x.joinAlong 0 ψ T, o⟫ := by
  obtain ⟨B, hB, fresh⟩ := hT.isLocal.exists_uniform_independent Γ
  let z := x(S) ∔ x.comap _ isBalanced_fst
  calc -⟪1, x⟫ = -⟪x(S), 1⟫ := by rw [inner_comm x(S), inner_one_comap]
    _ ≤ ⟪z, .comap 1 _ isBalanced_fst⟫ - ⟪z, 1⟫ := by
        linarith [inner_add_comap_one_le isBalanced_fst x(S) x]
    _ ≤ ⟪z.map _ isBalanced_snd T, o⟫ :=
        inner_sub_le_inner_map Prod.swap_bijective _ _ z ho (uniform_pair_iff.2 ⟨hB, hT, fresh⟩)
    _ = _ := by rw [joinAlong, prod, comap_zero, coneAdd_zero, coneAdd_comm]

variable (joint : Uniform (pair B T))
include joint

theorem LeAlong.norm_sq_le_inner_coneAdd [AddCommGroup Δ] {m : CenteredFamily X Δ}
    [hm : m.IsSelfAbsorbing] {f : Γ →+ Δ} (le : LeAlong f m v) (onto : Surjective f)
    (absorbs : LeAlong (f ∘ ψ) m z) : ‖m‖ ^ 2 ≤ ⟪m (f ∘ (B + ψ ∘ T)), v B ∔ z T⟫ := by
  let s (t : Γ × Θ) := f (t.1 + ψ t.2)
  have hs : IsBalanced s :=
    .comp (.of_surjective_addMonoidHom f onto) (isBalanced_fst.comp (isBalanced_shear ψ))
  have both : LeAlong s m (v.prod z) := (le.prod_right absorbs).congr (by simp [s])
  calc ‖m‖ ^ 2 ≤ ⟪m.comap s hs, v.prod z⟫ := by
        grw [← inner_self, both.inner_le_inner_comap hm.exists_le.choose_spec hs]
    _ = ⟪m (s ∘ pair B T), v B ∔ z T⟫ := by
        rw [← inner_apply _ _ (pair B T), comap_apply _ _ _ joint, prod_pair joint]

theorem norm_condProj_le_sqrt :
    ‖condProj (B + ψ ∘ T) (v B)‖ ≤ √(‖v‖ ^ 2 - ‖v.joinAlong 0 ψ‖ ^ 2) := by
  set S := B + ψ ∘ T
  set p := condProj S (v B)
  have sheared : Uniform (pair S T) := joint.shear ψ
  have value : v.joinAlong 0 ψ T = condProj T (v B ∔ v S) := by
    simpa [prod_pair joint, joint] using! map_apply (v.prod 0 ∔ v(S)) _ isBalanced_snd joint
  have zero : condProj T (p ∔ v S) = 0 := sheared.independent.condProj_eq_zero
    ((dependsOnVar_condProj S (v B)).coneAdd (v.dependsOnVar sheared.fst))
  have far : ‖v.joinAlong 0 ψ‖ ≤ dist (v B) p := by
    grw [← norm_apply _ T, value, norm_def, ← zero, (lipschitzWith_condProj T).dist_le_mul,
      dist_coneAdd_right_le, NNReal.coe_one, one_mul]
  refine Real.le_sqrt_of_sq_le ?_
  grw [far, dist_condProj_sq, norm_apply, sub_sub_cancel]
  exact EuclideanCone.norm_nonneg _

end ModP.CenteredFamily
