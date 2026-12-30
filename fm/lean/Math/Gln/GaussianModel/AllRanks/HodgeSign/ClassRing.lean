import Gln.GaussianModel.AllRanks.HodgeSign.GenericMembers
import Gln.GaussianModel.AllRanks.HodgeSign.ClassGroups

noncomputable section
namespace Grand.Sign
open Chow (of)
open Set Filter
variable {U J : Type} [AddCommGroup U] {ω D D' : Val U → ℝ} {Z W : Set (Val U)} {ζ : Chow U} {k : ℕ}

def least (D : Fin (k + 1) → Val U → ℝ) (G : Val U) : ℝ := Finset.univ.inf' Finset.univ_nonempty (D · G)

theorem least_le (D : Fin (k + 1) → Val U → ℝ) (i G) : least D G ≤ D i G := Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_least (D : Fin (k + 1) → Val U → ℝ) (G) : ∃ i, least D G = D i G := (Finset.exists_mem_eq_inf' ..).imp fun _ => And.right

theorem isToric_least {D : Fin (k + 1) → Val U → ℝ} (t : ∀ i, IsToric (D i)) : IsToric (least D) := .fun_finsetInf' _ fun i _ => t i

theorem isPolytope_sub_least {D : Fin (k + 1) → Val U → ℝ} (p : ∀ i, IsPolytope (ω - D i)) : IsPolytope (ω - least D) := by
  convert IsPolytope.fun_finsetSup' Finset.univ_nonempty fun i _ => p i with G
  obtain ⟨i, e⟩ := exists_least D G
  exact le_antisymm (Finset.le_sup'_of_le _ (Finset.mem_univ i) (by simp [e])) (Finset.sup'_le _ _ fun i _ => sub_le_sub_left (least_le D i G) _)

theorem least_pos {D : Fin (k + 1) → Val U → ℝ} {G} (p : ∀ i, 0 ≤ D i G) : 0 ≤ least D G ∧ (least D G ≠ 0 → ∀ i, 0 < D i G) :=
  have n : 0 ≤ least D G := Finset.le_inf' _ _ fun i _ => p i
  ⟨n, fun z i => (n.lt_of_ne' z).trans_le (least_le D i G)⟩

namespace Nullity
variable (N : Nullity U)

protected def Ring : Type := Chow U ⧸ N.null univ

instance : CommRing N.Ring := inferInstanceAs (CommRing (_ ⧸ _))

instance : Algebra ℝ N.Ring := inferInstanceAs (Algebra ℝ (_ ⧸ _))

def proj : Chow U →ₐ[ℝ] N.Ring := Ideal.Quotient.mkₐ ℝ _

def cl (D : Val U → ℝ) : N.Ring := N.proj (of D)

def nullOn (Z : Set (Val U)) : Ideal N.Ring := (N.null Z).map N.proj

def kernel : Submodule ℝ N.Ring := N.zero.map N.proj.toLinearMap

theorem proj_surjective : Function.Surjective N.proj := Ideal.Quotient.mk_surjective

variable {N} {x : N.Ring}

theorem proj_eq_zero : N.proj ζ = 0 ↔ ζ ∈ N.null univ := Ideal.Quotient.eq_zero_iff_mem

theorem proj_mem : N.proj ζ ∈ N.nullOn Z ↔ ζ ∈ N.null Z := by
  refine ⟨fun m => ?_, Ideal.mem_map_of_mem _⟩
  obtain ⟨η, a, e⟩ := (Ideal.mem_map_iff_of_surjective _ N.proj_surjective).1 m
  exact (Submodule.sub_mem_iff_left _ a).1 (N.mono (proj_eq_zero.1 (by simp [e])) (subset_univ Z))

theorem proj_mem_kernel : N.proj ζ ∈ N.kernel ↔ ζ ∈ N.zero :=
  ⟨fun ⟨η, a, (e : N.proj η = _)⟩ => (Submodule.sub_mem_iff_left _ a).1 (N.mem_zero (proj_eq_zero.1 (by simp [e]))), Submodule.mem_map_of_mem⟩

theorem mem_nullOn_univ : x ∈ N.nullOn univ ↔ x = 0 := by
  obtain ⟨ζ, rfl⟩ := N.proj_surjective x
  rw [proj_mem, proj_eq_zero]

theorem nullOn_subset (h : x ∈ N.nullOn Z) (s : ∀ᶠ G in N.places, G ∈ W → G ∈ Z) : x ∈ N.nullOn W := by
  obtain ⟨ζ, rfl⟩ := N.proj_surjective x
  exact proj_mem.2 (N.subset (proj_mem.1 h) s)

theorem one_mem_nullOn : 1 ∈ N.nullOn Z ↔ ∀ᶠ G in N.places, G ∉ Z := by simp only [← map_one N.proj, proj_mem, eventually_iff, not_not]; rfl

theorem cl_mul_mem (b : IsBasic Z) (h : x ∈ N.nullOn (Z ∩ {G | D G ≠ 0})) : N.cl D * x ∈ N.nullOn Z := by
  obtain ⟨ζ, rfl⟩ := N.proj_surjective x
  rw [cl, ← map_mul]
  exact proj_mem.2 (N.mul b (proj_mem.1 h))

theorem cl_mul (h : x ∈ N.nullOn {G | D G ≠ 0}) : N.cl D * x = 0 := mem_nullOn_univ.1 (cl_mul_mem .univ (by rwa [univ_inter]))

theorem cl_mem (b : IsBasic Z) (h : ∀ᶠ G in N.places, G ∈ Z → D G = 0) : N.cl D ∈ N.nullOn Z :=
  mul_one (N.cl D) ▸ cl_mul_mem b (one_mem_nullOn.2 (h.mono fun _ e m => m.2 (e m.1)))

theorem cl_mul_cl (t : IsToric D) (h : ∀ᶠ G in N.places, D G ≠ 0 → D' G = 0) : N.cl D * N.cl D' = 0 := cl_mul (cl_mem (.ne t .zero) h)

@[simp] theorem cl_zero : N.cl 0 = 0 := by simp [cl]

theorem cl_add (a : IsToric D) (b : IsToric D') : N.cl (D + D') = N.cl D + N.cl D' := by simp only [cl, Chow.of_add a b, map_add]

theorem cl_sub (a : IsToric D) (b : IsToric D') : N.cl (D - D') = N.cl D - N.cl D' := by simp only [cl, Chow.of_sub a b, map_sub]

theorem cl_sum {s : Finset J} {D : J → Val U → ℝ} (a : ∀ j, IsToric (D j)) : N.cl (∑ j ∈ s, D j) = ∑ j ∈ s, N.cl (D j) := by
  simp only [cl, Chow.of_sum fun j _ => a j, map_sum]

theorem cl_sub_unit (a : IsToric D) (u : U) : N.cl (fun G => D G - G u) = N.cl D := congrArg N.proj (Chow.of_sub_unit a u)

theorem cl_congr (a : IsToric D) (b : IsToric D') (h : ∀ᶠ G in N.places, D G = D' G) : N.cl D = N.cl D' := by
  rw [← sub_eq_zero, ← cl_sub a b]
  exact mem_nullOn_univ.1 (cl_mem .univ (h.mono fun _ e _ => sub_eq_zero.2 e))

theorem cl_poles_sq (u : U) : N.cl (poles u) ^ 2 = 0 := by rw [cl, ← map_pow, show of (poles u) ^ 2 = 0 from Chow.of_posPart_sq u, map_zero]

theorem prod_sub_least {D : Fin (k + 1) → Val U → ℝ} (t : ∀ i, IsToric (D i)) : ∏ i, (N.cl (D i) - N.cl (least D)) = 0 := by
  simp only [← cl_sub (t _) (isToric_least t)]
  simp only [cl, ← map_prod]
  rw [Chow.prod_eq_zero fun G => (exists_least D G).imp fun i e => by simp [e], map_zero]

variable (N) in
def cone : Cone N.Ring where
  carrier := {x | ∀ᶠ n : ℕ in atTop, ∃ P, IsPolytope P ∧ N.cl P = (n.factorial : ℝ) • x}
  zero_mem' := Eventually.of_forall fun _ => ⟨0, by simp⟩
  add_mem' a b := (a.and b).mono fun _ ⟨⟨P, p, x⟩, Q, q, y⟩ => ⟨_, p.add q, by rw [cl_add p.toric q.toric, x, y, smul_add]⟩
  smul_mem' {q x} h m := by
    obtain ⟨k, P, p, e⟩ := Eventually.exists m
    lift q to ℚ≥0 using h
    refine (eventually_ge_atTop (k.factorial * q.den)).mono fun n l => ?_
    obtain ⟨c, d⟩ := Nat.dvd_factorial (by positivity) l
    refine ⟨_, p.natCast_smul (c * q.num), ?_⟩
    rw [cl, Chow.of_natCast_smul p.toric, map_smul, ← cl, e, d, Rat.cast_nnratCast, NNRat.cast_def]
    match_scalars
    field_simp

theorem cl_mem_cone (p : IsPolytope ω) : N.cl ω ∈ N.cone :=
  Eventually.of_forall fun n => ⟨_, p.natCast_smul n.factorial, by simp only [cl, Chow.of_natCast_smul p.toric, map_smul]⟩

theorem HasGenericMembers.members' (rich : N.HasGenericMembers) [Finite J] {L : J → Val U → ℝ} (p : ∀ j, IsPolytope (L j)) : ∃ l : Filter (J → U), l.NeBot ∧
    (∀ᶠ c in l, ∀ᶠ G : Val U in N.places, ∀ j, 0 ≤ L j G - G (c j)) ∧ ∀ {I : Type} [Fintype I] (e : I → J), e.Injective → ∀ {Z x}, IsBasic Z →
      (∏ i, N.cl (L (e i))) * x ∈ N.nullOn Z → ∀ᶠ c in l, x ∈ N.nullOn (Z ∩ {G | ∀ i, 0 < L (e i) G - G (c (e i))}) := by
  obtain ⟨l, n, a, b⟩ := rich.members p
  refine ⟨l, n, by simpa using a, fun e i Z x z h => ?_⟩
  obtain ⟨ζ, rfl⟩ := N.proj_surjective x
  simp only [cl, ← map_prod, ← map_mul, proj_mem] at h ⊢
  exact (b e i z h).mono fun c m => N.mono m fun G g => ⟨g.1, fun i => (sub_pos.1 (g.2 i)).ne⟩

theorem HasGenericMembers.lefschetz' (rich : N.HasGenericMembers) {φ q} (p : IsPolytope ω) (u : U) (x : (N.cl ω + N.cl (poles u)) * φ = 0)
    (y : N.cl ω * q ∈ N.nullOn {G | 0 < poles u G}) : N.cl (poles u) * q * φ ∈ N.kernel := by
  obtain ⟨φ, rfl⟩ := N.proj_surjective φ
  obtain ⟨q, rfl⟩ := N.proj_surjective q
  rw [← cl_add p.toric (isToric_poles u)] at x
  simp only [cl, ← map_mul, proj_mem, proj_eq_zero, proj_mem_kernel] at x y ⊢
  exact rich.lefschetz (p.add (isPolytope_poles u)) (isEffective_poles u) (by simpa) x (by simpa)

end Nullity
end Grand.Sign
