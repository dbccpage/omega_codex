import Gln.GaussianModel.Varieties.WeilCohomology.Morphisms
import Gln.GaussianModel.Varieties.BlockProducts
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

noncomputable section
namespace Arakelov
open MvPolynomial GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil
variable {X Y : Factor}

structure Formula (f : Morphism X Y) where
  deg : ℕ
  pos : 0 < deg
  val : Y.Var → MvPolynomial X.Var ℤ
  homogeneous (j) : (val j).IsHomogeneous deg
  on (x : X.points Qbar) : LiesOnLine₂ (fun j => aeval x.1.rep (val j)) (f x)
  dense (p : MvPolynomial X.Var Qbar) {n} : p.IsHomogeneous n → (∀ (x : X.points Qbar) j, aeval x.1.rep (val j) * eval x.1.rep p = 0) →
    ∀ x : X.points Qbar, eval x.1.rep p = 0

def IsFormula (f : X.points Qbar → Y.points Qbar) (n : ℕ) (F : Y.Var → MvPolynomial X.Var ℤ) : Prop :=
  (∀ j, (F j).IsHomogeneous n) ∧ ∀ x, LiesOnLine₂ (fun j => aeval x.1.rep (F j)) (f x)

theorem exists_multiple {σ J : Type} [Finite J] (F : J → MvPolynomial σ ℚ) : ∃ c ≠ (0 : ℤ), ∃ G : J → _, ∀ j, map (algebraMap ℤ ℚ) (G j) = c • F j := by
  let _ := MvPolynomial.algebraMvPolynomial (R := ℤ) (S := ℚ) (σ := σ)
  obtain ⟨⟨_, c, n, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite ((nonZeroDivisors ℤ).map (C (σ := σ))) F
  choose G h using h
  exact ⟨c, nonZeroDivisors.ne_zero n, G, by simpa [Algebra.smul_def] using h⟩

theorem eventually_formula (f : Morphism X Y) (x : X.points Qbar) : ∀ᶠ n in .atTop, ∃ F, IsFormula f n F ∧ ∃ j, aeval x.1.rep (F j) ≠ 0 := by
  obtain ⟨n, F, h, z, o⟩ := f.regular x
  obtain ⟨c, p, G, e⟩ := exists_multiple F
  obtain ⟨l, k⟩ := exists_rep x
  have val (v : _ → Qbar) (j) : aeval v (G j) = c * aeval v (F j) := by rw [← aeval_map_algebraMap ℚ, e]; simp
  filter_upwards [Filter.eventually_ge_atTop n] with m le
  refine ⟨(G · * .X l ^ (m - n)), ⟨fun j => ?_, fun y => LiesOnLine₂.mul (o y) (c * y.1.rep l ^ (m - n)) fun j => by simp [val]; ring⟩, z.imp fun j z => by simp [*]⟩
  convert (IsHomogeneous.of_map (algebraMap ℤ ℚ).injective_int (e j ▸ zsmul_mem (K := homogeneousSubmodule ..) (h j) c)).mul (isHomogeneous_X_pow l _); omega

theorem exists_finite_dense (X : Factor) : ∃ s : Finset (X.points Qbar), ∀ (I : Ideal (MvPolynomial X.Var Qbar)) p, (∀ x ∈ s, ∃ f ∈ I, eval x.1.rep f ≠ 0) →
    (∀ f ∈ I, ∀ x : X.points Qbar, eval x.1.rep (f * p) = 0) → ∀ x : X.points Qbar, eval x.1.rep p = 0 := by
  let J := ⨅ x : X.points Qbar, RingHom.ker (eval x.1.rep)
  have zero (f) : Ideal.Quotient.mk J f = 0 ↔ ∀ x : X.points Qbar, eval x.1.rep f = 0 := by simp only [Ideal.Quotient.eq_zero_iff_mem, J, Ideal.mem_iInf, RingHom.mem_ker]
  have (q : associatedPrimes (MvPolynomial X.Var Qbar) (_ ⧸ J)) : ∃ x : X.points Qbar, ∀ f ∈ q.1, eval x.1.rep f = 0 := by
    obtain ⟨n, p, e⟩ := isAssociatedPrime_iff.1 q.2
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨x, n⟩ := not_forall.1 (mt (zero p).2 fun z => n.ne_top (by simp [e, z]))
    exact ⟨x, fun f m => by simpa [n] using (zero (f * p)).1 (Submodule.mem_colon_singleton.1 (e ▸ m)) x⟩
  choose x z using this
  have := (associatedPrimes.finite (MvPolynomial X.Var Qbar) (_ ⧸ J)).to_subtype
  refine ⟨(Set.finite_range x).toFinset, fun I p h k => (zero p).1 (by_contra fun n => ?_)⟩
  obtain ⟨q, m, l⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing (MvPolynomial X.Var Qbar) _ n
  obtain ⟨f, i, n⟩ := h (x ⟨q, m⟩) (Set.Finite.mem_toFinset _ |>.2 ⟨_, rfl⟩)
  exact n (z _ f (l (Submodule.mem_colon_singleton.2 ((zero (f * p)).2 (k f i)))))

instance (f : Morphism X Y) : Nonempty (Formula f) := by
  classical
  obtain ⟨s, d⟩ := exists_finite_dense X
  obtain ⟨n, pos, h⟩ := ((Filter.eventually_gt_atTop 0).and ((Filter.eventually_all_finset s).2 fun x _ => eventually_formula f x)).exists
  obtain ⟨F, ⟨a, b⟩, z⟩ : ∃ F, IsFormula f n F ∧ ∀ x ∈ s, ∃ j, aeval x.1.rep (F j) ≠ 0 := by
    clear d
    induction s using Finset.induction with
    | empty => exact ⟨0, ⟨fun _ => isHomogeneous_zero .., fun _ => ⟨0, by simp⟩⟩, by simp⟩
    | insert x s _ ih =>
      rw [Finset.forall_mem_insert] at h
      obtain ⟨⟨G, p, q⟩, h⟩ := h
      obtain ⟨F, a, b⟩ := ih h
      have gen {u v : Qbar} (h : u ≠ 0 ∨ v ≠ 0) : ∀ᶠ t : ℕ in .cofinite, u + t * v ≠ 0 :=
        Set.Subsingleton.finite fun s k t l => Nat.cast_injective (R := Qbar) (by simp at k l; grind)
      obtain ⟨t, h⟩ := ((Filter.eventually_all_finset (insert x s) (l := .cofinite) (p := fun x (t : ℕ) => ∃ j, aeval x.1.rep (F j) + t * aeval x.1.rep (G j) ≠ 0)).2
        ((Finset.forall_mem_insert ..).2 ⟨(gen (.inr q.choose_spec)).mono fun _ h => ⟨_, h⟩, fun y m => (gen (.inl (b y m).choose_spec)).mono fun _ h => ⟨_, h⟩⟩)).exists
      refine ⟨fun j => F j + t • G j, ⟨fun j => (a.1 j).add (nsmul_mem (S := homogeneousSubmodule ..) (p.1 j) t), fun y => ?_⟩, fun y m => by simpa using h y m⟩
      obtain ⟨c, u⟩ := a.2 y; obtain ⟨d, v⟩ := p.2 y
      exact ⟨c + t * d, fun j => by simp_all only [map_add, map_nsmul]; ring⟩
  refine ⟨n, pos, F, a, b, fun p _ _ h => d (.span (.range fun j => map (algebraMap ..) (F j))) p
    (fun x m => ⟨_, Ideal.subset_span ⟨(z x m).choose, rfl⟩, (eval_map ..).trans_ne (z x m).choose_spec⟩) fun f m x => ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  simp only [map_mul, map_sum, Finset.sum_mul, mul_assoc, eval_map, ← aeval_def, h, mul_zero, Finset.sum_const_zero]

end Arakelov
