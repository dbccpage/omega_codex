import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Count
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.UnitsWithoutHeights
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Basic

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open Grand.Volume (Exact Rep Apt sp)
open Grand.Variety (familyProduct tens)
open Grand.Variety.Cover (Row)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {δ δ' ε Λ : ℝ} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I}

local notation "K" => Op k.lin

theorem Vol.covers_of_frac {X Y : Sys Ω} {N M} (h : Frac K ε N M) (x : Rep k X N) (y : Rep k Y M) (a : 1 ∈ N) (b : 1 ∈ M) : Sys.Covers k ε Y X := by
  intro C c Λ l
  obtain rfl | p := l.eq_or_lt
  · simp
  obtain ⟨Q, S, q, r, o⟩ := Volume.exists_rep c
  obtain ⟨g, s⟩ := Volume.exists_sep S (N ∪ M)
  obtain ⟨u, v⟩ := Volume.sep_union.1 s.symm
  have key {X N} (x : Rep k X N) (a : 1 ∈ N) (u : Volume.Sep N (g • S)) : Volume.tail K Λ (N * g • S) = (X * C).hull k Λ / Λ :=
    Row.excess_eq ((x.over a).mul c) p ⟨Q, _, q, mul_assoc X C Q ▸ x.mul (r.copy g) u, by simpa using Finset.mul_mem_mul a (Finset.smul_mem_smul_finset (a := g) o), rfl⟩
  have := h.tail_le (Λ := Λ) u v
  rwa [key x a u, key y b v, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at this

namespace Smallness

variable (𝓣) in
def TinySet (δ : ℝ) (R : Set (Op Ω)) : Prop := ∃ X A, Rep k X A ∧ 1 ∈ A ∧ R ⊆ ↑A ∧ 𝓣.Tiny δ X

namespace TinySet
variable {R R' : Set (Op Ω)}

theorem finite : 𝓣.TinySet δ R → R.Finite | ⟨_, A, _, _, s, _⟩ => A.finite_toSet.subset s
theorem subset (l : R' ⊆ R) : 𝓣.TinySet δ R → 𝓣.TinySet δ R' | ⟨X, A, r, o, s, t⟩ => ⟨X, A, r, o, l.trans s, t⟩
theorem mono (l : δ ≤ δ') : 𝓣.TinySet δ R → 𝓣.TinySet δ' R | ⟨X, A, r, o, s, t⟩ => ⟨X, A, r, o, s, 𝓣.mono t l⟩

open QuaternionForms in
theorem copy (g : 𝔖) : 𝓣.TinySet δ R → 𝓣.TinySet δ ((g • ·) '' R)
  | ⟨X, _, r, o, s, t⟩ => ⟨X, _, r.copy g, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, by simpa using s, t⟩

protected theorem tens : 𝓣.TinySet (δ / 3) R → 𝓣.TinySet (δ / 3) R' → 𝓣.TinySet δ (tens R R') := by
  rintro ⟨X, A, r, o, s, t⟩ ⟨X', A', r', o', s', t'⟩
  obtain ⟨g, h, a, e⟩ := Variety.exists_familyProduct (fun _ : Unit => A) fun _ => A'
  refine ⟨_, familyProduct (fun _ => A) (fun _ => A') (), e ▸ (r.copy _).mul (r'.copy _) (a.1 ()), ?_, by simpa using Variety.tens_mono s s', 𝓣.mul t t'⟩
  rw [← Finset.mem_coe, Variety.coe_familyProduct]; exact Variety.mem_tens.2 ⟨1, o, 1, o', by simp⟩

theorem of_row {X} (t : 𝓣.Tiny (δ / 2) X) (z : 0 ≤ δ) : Row k X R → 𝓣.TinySet δ R := fun ⟨Q, A, q, r, o, e⟩ =>
  ⟨_, A, r, o, e.ge, 𝓣.covers t (r.over o) fun M m Λ l => by
    rw [mul_right_comm, Sys.hull_mul_const (Exact.rich k) ((𝓣.over t).mul m).source q l]; simp; positivity⟩

end TinySet

variable (𝓣 𝒰) in
structure IsRow (W : I → Sys Ω) : Prop where
  bounded : 𝓣.Bounded 𝒰 W
  rep : ∃ V : I → Finset (Op Ω), (∀ n, Rep k (W n) (V n)) ∧ 1 ≤ V

namespace Stable
variable {W X Y : I → Sys Ω} (𝓢 : 𝓣.Stable 𝒰 W)

omit [Products Ω] [Exact k] [Complete Ω] in
theorem hull_le_of_le (h : 𝓣.LeUpToNegligible 𝒰 X Y) (x : Systems k 𝒰 X) (y : Systems k 𝒰 Y) (l : 0 ≤ Λ) : 𝓢.hull X Λ ≤ 𝓢.hull Y Λ := by
  obtain ⟨Z, z, h⟩ := h
  obtain ⟨P, κ, -, p, pos, b⟩ := 𝓢.bases (Set.toFinite {X, Z * Y}).countable
  refine le_of_forall_pos_le_add fun ε e => let ⟨δ, q, s⟩ := 𝓢.small y l e; le_trans ?_ (s Z (z δ q))
  rw [← (b X (by simp) x).eq l, ← (b (Z * Y) (by simp) (z.systems.mul y)).eq l]
  exact (h.mul_left p.systems).hullIn_le (p.systems.mul x) (p.systems.mul (z.systems.mul y)) pos l

variable [Unbounded (𝒰 : Filter I)]

theorem small_of_tiny {α : Type} {l : Filter α} {Z : α → I → Finset (Op Ω)} (one : ∀ᶠ m in l, 1 ≤ Z m) (t : ∀ δ > 0, ∀ᶠ m in l, ∀ᶠ n in 𝒰, 𝓣.TinySet δ (Z m n)) :
    Tendsto Z l 𝓢.counter.small := by
  refine Vol.tendsto_small.2 ⟨one, fun M Λ p ε e => ?_⟩
  obtain ⟨δ, q, h⟩ := 𝓢.stableTail_small M p e
  filter_upwards [t δ q] with m t
  have this n : ∃ Y A, Rep k Y A ∧ 1 ≤ A ∧ (𝓣.TinySet δ (Z m n) → Z m n ⊆ A ∧ 𝓣.Tiny δ Y) := by
    by_cases t : 𝓣.TinySet δ (Z m n)
    · obtain ⟨X, A, r, o, s⟩ := t; exact ⟨X, A, r, by simpa, fun _ => s⟩
    · exact ⟨1, 1, .one, le_rfl, (absurd · t)⟩
  choose Y A r o le using this
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul A M
  refine (𝓢.counter.tail_mono p (N := familyProduct A M) (t.mono fun n t => Submodule.span_mono ?_)).trans (le_of_eq_of_le ?_ (h Y A r o (t.mono fun n t => (le n t).2) g a.symm))
  · simpa using Variety.tens_mono (Finset.coe_subset.2 (le n t).1) subset_rfl
  · rw [← Vol.tail_familyProduct (g := g) (h := 1) p (by simpa using a), one_smul, a.commute.eq]; rfl

theorem exists_tiny {U} (u : U ∈ 𝓢.counter.small) : ∃ δ > 0, ∀ Z : I → Finset (Op Ω), 1 ≤ Z → (∀ᶠ n in 𝒰, 𝓣.TinySet δ (Z n)) → Z ∈ U := by
  by_contra! h
  choose! Z o t n using h
  obtain ⟨δ, m, p⟩ := (((𝓢.small_of_tiny (l := 𝓝[>] (0 : ℝ)) (eventually_mem_nhdsWithin.mono o) fun δ p =>
    Eventually.mono (Ioc_mem_nhdsGT p) fun η m => (t η m.1).mono fun _ => .mono m.2).eventually_mem u).and eventually_mem_nhdsWithin).exists
  exact n δ p m

omit [Products Ω] [Exact k] [Complete Ω] [Unbounded (𝒰 : Filter I)] in
theorem hull_along_ruler (w : Systems k 𝒰 W) {t : ℚ} (p : 0 < t) (l : 0 ≤ Λ) : 𝓢.hull (φ.along t W) Λ = min ((t : ℝ) ^ 𝓢.D) Λ := by
  have q : 0 < (t : ℝ) ^ 𝓢.D := by positivity
  rw [← mul_div_cancel₀ Λ q.ne', 𝓢.flow w (by positivity) p, 𝓢.ruler (by positivity), mul_min_of_nonneg _ _ q.le, mul_one]

theorem exists_precision (p : 0 < ε) : ∃ θ > 0, ∀ {N V M v w} {X Y : I → Sys Ω}, 𝓢.counter.HasMult M v → 𝓢.counter.HasMult V w → 0 < w → 1 ≤ N → 1 ≤ V → 1 ≤ M →
    Apt N (V ⊔ M) → (∀ n, Rep k (X n) (N n)) → (∀ n, Rep k (Y n) (M n)) → (v + w) * 𝓢.counter.tail (N * V ⊔ M) (v + w) < v + θ * w →
      ∃ Z, 𝓣.Negligible 𝒰 Z ∧ ∀ᶠ n in 𝒰, Sys.Covers k ε (Y n * Z n) (X n) := by
  refine (Volume.exists_move («K» := K) (F := Op Ω) (𝒰 := 𝒰) p).imp fun θ => .imp_right fun move N V M v w X Y m m' q a b c apt x y near => ?_
  obtain ⟨Z, κ, P, r, o, neg, base⟩ := 𝓢.exists_base ![V, M, N * V ⊔ M, N]
  have apt' : Apt N P := (base 3).apart
  refine ⟨Z, neg, (move 𝓢.counter N V M P κ v w m m' q (b.trans (Volume.le_mul_of_one o V)) (Volume.separatedFamilies_sup_right.2 ⟨apt, apt'⟩) (base 0) (base 1) (base 2) near).mono
    fun n ⟨σ, _, u, s, z, l, le⟩ => Vol.covers_of_frac ⟨1, σ, z, ?_, l, u, s, fun z m => ?_⟩ (x n) ((y n).mul (r n) ((base 1).apart.1 n)) (Finset.one_subset.1 (a n))
      (Finset.one_subset.1 (c.trans (Volume.le_mul_of_one o M) n))⟩ <;> rw [one_smul]
  · exact ((Volume.separatedFamilies_sup_right.1 apt).2.symm.mul apt'.symm).symm.1 n
  · obtain ⟨x, i, _, j, e⟩ := Submodule.mem_sup.1 (le (Submodule.subset_span (Finset.mul_mem_mul m (Finset.mem_singleton_self σ))))
    exact ⟨x, i, by simpa [← e] using j⟩

theorem eventually_tiny (w : 𝓣.IsRow 𝒰 W) (p : 0 < δ) : ∀ᶠ Z in 𝓢.counter.small, ∀ᶠ n in 𝒰, 𝓣.TinySet δ (Z n : Finset (Op Ω)) := by
  obtain ⟨θ, θ0, move⟩ := 𝓢.exists_precision (half_pos p)
  obtain ⟨t, small, (t0 : 0 < t)⟩ := ((w.bounded (δ / 2 / 3) (by positivity)).and eventually_mem_nhdsWithin).exists
  obtain ⟨V, r, o⟩ := w.rep
  have sys : Systems k 𝒰 W := .of_forall fun n => (r n).over (Finset.one_subset.1 (o n))
  obtain ⟨V, r, o⟩ : ∃ V : I → Finset (Op Ω), (∀ n, Rep k (φ.along t W n) (V n)) ∧ 1 ≤ V :=
    ⟨_, fun n => rep_emb (φ.emb_mem (mod_cast t0)) (r n), fun n => Finset.one_subset.2 (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (o n), map_one _⟩)⟩
  have q : 0 < (t : ℝ) ^ 𝓢.D := by positivity
  have mult : 𝓢.counter.HasMult V ((t : ℝ) ^ 𝓢.D) := fun Λ z => (𝓢.tail_eq r o z).trans (𝓢.hull_along_ruler sys t0 z.le)
  generalize (t : ℝ) ^ 𝓢.D = v at q mult
  filter_upwards [Vol.one_le_small, (𝓢.counter.tendsto_small.1 tendsto_id).2 V (v + v) (by positivity) (θ / 4) (by positivity)] with Z one near
  obtain ⟨g, a⟩ := Volume.exists_separatedFamilies_smul Z V
  replace near := near g a.symm
  have one' := Volume.one_le_copy one g
  choose X x using fun n => Volume.exists_sys k (Z n)
  obtain ⟨P, neg, c⟩ := move mult mult q one' o o (by simpa using a) (fun n => (x n).copy (g n)) r <| by
    rw [a.commute.eq, sup_eq_left.2 (Volume.le_mul_of_one one' V)]
    have := mult (v + v) (by positivity)
    dsimp only [id] at near
    nlinarith [min_le_left v (v + v), mul_pos θ0 q]
  filter_upwards [small.mul (neg _ (by positivity)), c] with n tiny c
  have m := Finset.one_subset.1 (one n)
  exact ⟨_, _, x n, m, subset_rfl, 𝓣.covers tiny ((x n).over m) c⟩

end Stable
end Smallness
end FormsAsCovers.Powers
