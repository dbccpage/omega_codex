import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Volumes

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late ev od HasPoints)
open Grand.Volume (Exact)

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {g : J' → J} {Q : ∀ j, (𝓕 j).Ruler} {δ : ℝ}

theorem Factor.Ruler.exists_eq {𝓕 : Factor} (R : 𝓕.Ruler) {P} (p : IsPolytope P) (le : R.Q ≤ P) : ∃ Q : 𝓕.Ruler, Q.Q = P :=
  have ⟨X, x, b⟩ := 𝓕.isUnits.exists_fills 𝓕.stable p (R.nonneg.trans le)
  ⟨⟨P, p, R.nonneg.trans le, R.big.trans_le (Volume.vol_mono _ R.polytope p le), X, x, b⟩, rfl⟩

structure Exponents (Q : ∀ j, (𝓕 j).Ruler) where
  E : Type
  [group : AddCommGroup E]
  [module : Module ℚ E]
  [finite : Module.Finite ℚ E]
  f : E →+ ∀ j, (𝓕 j).E
  H : J → Val E → ℝ
  polytope (j) : IsPolytope (H j)
  nonneg (j) : 0 ≤ H j
  absorbs (ψ) : ∃ c > 0, ∀ G : Val E, G ψ ≤ c * (∑ j, H j) G
  push (j) (G : Val _) : H j (G.comp f) = lift j (Q j).Q G

attribute [instance] Exponents.group Exponents.module Exponents.finite

theorem exists_exponents (R : ∀ j, (𝓕 j).Ruler) (s : Finset (∀ j, (𝓕 j).E)) : ∃ Q : ∀ j, (𝓕 j).Ruler, (∀ j, (R j).Q ≤ (Q j).Q) ∧
    ∀ {J' : Type} [Fintype J'] [DecidableEq J'] (g : J' → J), ∃ 𝔈 : Exponents fun b => Q (g b), ∀ ψ ∈ s, (fun b => ψ (g b)) ∈ Set.range 𝔈.f := by
  classical
  choose t _ vertex using fun j => isPolytope_iff.1 (R j).polytope
  let T j := s.image (· j) ∪ t j
  have le j : (R j).Q ≤ fun G => ∑ ψ : T j, |G ψ| := fun G => by
    obtain ⟨ψ, m, e⟩ := vertex j G
    exact le_trans (e ▸ le_abs_self _) (Finset.single_le_sum (f := fun ψ : T j => |G ψ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨ψ, Finset.mem_union_right _ m⟩))
  choose Q eq using fun j => (R j).exists_eq (by fun_prop) (le j)
  refine ⟨Q, fun j => eq j ▸ le j, fun {J'} _ _ g => ?_⟩
  let f := Fintype.linearCombination ℚ fun i : Σ j, T (g j) => (Pi.single i.1 i.2.1 : ∀ j, (𝓕 (g j)).E)
  have single j (ψ : T (g j)) : f (Pi.single ⟨j, ψ⟩ 1) = Pi.single (M := fun j => (𝓕 (g j)).E) j ψ.1 := by simp [f]
  refine ⟨⟨_, f.toAddMonoidHom, fun j G => ∑ ψ : T (g j), |G (Pi.single ⟨j, ψ⟩ 1)|, fun _ => by fun_prop, fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun ψ => ⟨‖ψ‖ + 1, by positivity, fun G => ?_⟩, by simp [eq, lift, single]⟩, fun ψ m =>
      ⟨∑ j, Pi.single ⟨j, ψ (g j), Finset.mem_union_left _ (Finset.mem_image_of_mem (· (g j)) m)⟩ 1, by simp [single, Finset.univ_sum_single]⟩⟩
  nth_rw 1 [← (Pi.basisFun ℚ _).sum_repr ψ, map_sum, Finset.sum_apply, ← Fintype.sum_sigma fun i => |G (Pi.single i 1)|, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm ψ i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]

omit [Fintype J] in
theorem lift_expMap (b : J') (P) (G : Val _) : lift (𝓕 := fun b => 𝓕 (g b)) b P (G.comp (expMap 𝓕 g)) = lift (g b) P G :=
  congrArg P <| AddMonoidHom.ext fun ψ => congrArg G ((Fintype.sum_eq_single b fun c n => by simp [n]).trans (by simp))

namespace Exponents
variable (𝔅 : Exponents fun b => Q (g b)) (𝔜 : Exponents Q)

abbrev both : 𝔅.E × 𝔜.E →+ ∀ j, (𝓕 j).E := ((expMap 𝓕 g).comp 𝔅.f).coprod 𝔜.f

def part (r w : ℚ) (j : J) (G : Val (𝔅.E × 𝔜.E)) : ℝ := r * 𝔜.H j (G.comp (.inr ..)) + w * ∑ b with g b = j, 𝔅.H b (G.comp (.inl ..))

theorem sum_part (r w : ℚ) (G) : (∑ j, part 𝔅 𝔜 r w j) G = r * (∑ j, 𝔜.H j) (G.comp (.inr ..)) + w * (∑ b, 𝔅.H b) (G.comp (.inl ..)) := by
  simp only [Finset.sum_apply, part, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_fiberwise]

theorem push_part (r w : ℚ) (j) (G : Val _) : part 𝔅 𝔜 r w j (G.comp (both 𝔅 𝔜)) = (r + w * Finset.card {b | g b = j}) * lift j (Q j).Q G := by
  simp only [part, both, AddMonoidHom.comp_assoc, AddMonoidHom.coprod_comp_inl, AddMonoidHom.coprod_comp_inr]
  simp only [← AddMonoidHom.comp_assoc, 𝔜.push, 𝔅.push, lift_expMap]
  rw [Finset.sum_congr rfl (g := fun _ => lift j (Q j).Q G) fun b m => by obtain rfl := (Finset.mem_filter.1 m).2; rfl, Finset.sum_const, nsmul_eq_mul]; ring

theorem isPolytope_part {r w : ℚ} (a : 0 ≤ r) (b : 0 ≤ w) (j) : IsPolytope (part 𝔅 𝔜 r w j) := by
  convert (((𝔜.polytope j).ratCast_smul a).comp (.inr 𝔅.E _)).add (((IsPolytope.sum (s := {b | g b = j}) fun b _ => 𝔅.polytope b).ratCast_smul b).comp (.inl _ 𝔜.E))
  ext; simp [part]

theorem part_nonneg {r w : ℚ} (a : 0 ≤ r) (b : 0 ≤ w) (j) : 0 ≤ part 𝔅 𝔜 r w j := fun _ =>
  add_nonneg (mul_nonneg (Rat.cast_nonneg.2 a) (𝔜.nonneg j _)) (mul_nonneg (Rat.cast_nonneg.2 b) (Finset.sum_nonneg fun b _ => 𝔅.nonneg b _))

theorem sum_nonneg (G) : 0 ≤ (∑ j, 𝔜.H j) G := Finset.sum_nonneg (fun j _ => 𝔜.nonneg j) G

theorem absorbs_part (ψ : 𝔅.E × 𝔜.E) : ∃ c > 0, ∀ G : Val _, G ψ ≤ c * (∑ j, part 𝔅 𝔜 1 1 j) G := by
  obtain ⟨b, p, u⟩ := 𝔅.absorbs ψ.1
  obtain ⟨c, q, v⟩ := 𝔜.absorbs ψ.2
  refine ⟨b + c, by positivity, fun G => ?_⟩
  rw [sum_part, Rat.cast_one, show G ψ = G.comp (.inl ..) ψ.1 + G.comp (.inr ..) ψ.2 by simp [← map_add]]
  linear_combination u _ + v _ + b * 𝔜.sum_nonneg (G.comp (.inr ..)) + c * 𝔅.sum_nonneg (G.comp (.inl ..))

end Exponents

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Flow k} {E α : Type}

def coeffs (u : E → Op Ω) (t : Set (E × Op Ω)) : Set (Op Ω) := (fun p => ev (u p.1) * od p.2) '' t

theorem Smallness.TinySet.terms {𝓣 : Smallness φ} {u : E → Op Ω} {e : α → E} {v : α → Op Ω} {s R} (h : 𝓣.TinySet (δ / 3) ((fun a => ev (u (e a)) * od (v a)) '' s))
    (r : 𝓣.TinySet (δ / 3) R) : 𝓣.TinySet δ (coeffs u (Set.image2 (fun a r => (e a, ev (v a) * od r)) s R)) := by
  obtain ⟨g, e⟩ := Variety.exists_assoc
  refine ((h.tens r).copy g).subset ?_
  rintro _ ⟨_, ⟨p, i, r, j, rfl⟩, rfl⟩; exact ⟨_, Variety.mul_mem_tens ⟨p, i, rfl⟩ j, by simp [e, mul_assoc]⟩

namespace Compositum
variable (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) {d : ℕ} (e : 𝓢.D = d)

theorem vol_pos_of_le (le : ∀ j, (R j).Q ≤ (Q j).Q) : 0 < Volume.vol (𝓚.numbers 𝓢 e) (∑ j, lift j (Q j).Q) :=
  (one_pos.trans_eq (𝓚.vol_ruler 𝓢 e).symm).trans_le (Volume.vol_mono _ (.sum fun j _ => isPolytope_lift (R j).polytope)
    (.sum fun j _ => isPolytope_lift (Q j).polytope) (Finset.sum_le_sum fun j _ _ => le j _))

omit [DecidableEq J] in
theorem exists_tinySet_weigh {t : ℚ} (t0 : 0 < t) (d : 0 < δ) :
    ∃ η > 0, ∀ {a : J → ℚ} (p : ∀ j, 0 < a j), (∀ j, t ≤ a j) → ∀ {R}, 𝓚.smallness.TinySet η R → (𝓚.weigh p).smallness.TinySet δ R :=
  (𝓚.exists_tiny_weigh t0 d).imp fun _ => .imp_right fun h _ p l _ ⟨X, A, r, o, s, t⟩ => ⟨X, A, r, o, s, h p l t⟩

include e in
theorem units_cauchy [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] (pos : 0 < d) (f : E →+ ∀ j, (𝓕 j).E) (s : Finset α)
    (ψ : α → E) {v : α → ℕ → Op Ω} (mono : ∀ a, (𝓚.monos 𝓢).Mono (f (-ψ a)) (v a)) (p : 0 < δ) :
    ∀ᶠ m in late, ∀ᶠ n in late, 𝓚.smallness.TinySet δ ((fun a => ev (𝓚.units f (ψ a) n) * od (v a m)) '' s) := by
  obtain ⟨G, _, _, _, x, _, tower, scalar, free⟩ := Variety.exists_variables (Op k.lin) (Op Ω) E
  obtain ⟨c, u, -, -, sizes⟩ := 𝓚.exists_sizes 𝓢 e pos f scalar ⟨tower, free⟩
  obtain ⟨σ, tiny⟩ := sizes 𝓚.smallness (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  simpa only [tiny, u, Set.image_image] using σ.cauchy (s.finite_toSet.image fun a => (ψ a, v a)) (Set.forall_mem_image.2 fun a _ => mono a) p

end Compositum
end FormsAsCovers.Powers
