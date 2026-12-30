import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.FreePart11

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

theorem isRank_rank {I : Type} {m : ℕ} (e : I ≃ Fin m) (a : PlaneConfiguration I) : IsRk a (rk e a) := by
  refine epsilon_spec (p := IsRk a) ?_
  let f : Fin m → Lex (ℝ × ℝ) := fun k => lx (a.1 (e.symm k))
  have hf : Function.Injective f := fun k l h => by
    have h' := Prod.ext_iff.1 (toLex.injective h)
    exact e.symm.injective (a.2 (Complex.ext h'.1 h'.2))
  have s := (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Equiv.injective _))
  refine ⟨e.trans (Tuple.sort f).symm, fun i j => ?_⟩
  rw [← s.lt_iff_lt]
  simp [f]

theorem exists_sorted_list_prefixWord {I : Type} [Finite I] (a : PlaneConfiguration I) : ∃ L : List I, (∀ i, i ∈ L) ∧
    L.Pairwise (fun i j => lx (a.1 i) < lx (a.1 j)) ∧
    ∀ z, xp a z = ((L.filter fun i => lx (a.1 i) < lx z).map FreeGroup.of).prod :=
  ⟨_, fun i => List.mem_ofFn.2 ((Equiv.surjective _) i),
    List.pairwise_ofFn.2 fun i j h => (isRank_rank (Finite.equivFin I) a _ _).1 (by simpa using h),
    fun _ => rfl⟩

theorem prefixWord_eq_mul_of {I : Type} [Finite I] (a : PlaneConfiguration I) (z w : ℂ) (i : I)
    (h : ∀ k, k ≠ i → (lx (a.1 k) < lx z ↔ lx (a.1 k) < lx w)) (h1 : ¬ lx (a.1 i) < lx z)
    (h2 : lx (a.1 i) < lx w) : xp a w = xp a z * FreeGroup.of i := by
  obtain ⟨L, me, s, e⟩ := exists_sorted_list_prefixWord a
  obtain ⟨A, B, rfl⟩ := List.append_of_mem (me i)
  obtain ⟨-, s1, s2⟩ := List.pairwise_append.1 s
  have s3 := (List.pairwise_cons.1 s1).1
  have b1 : ∀ k ∈ B, ¬ lx (a.1 k) < lx z := fun k hk g => h1 ((s3 k hk).trans g)
  have b2 : ∀ k ∈ B, ¬ lx (a.1 k) < lx w := fun k hk g =>
    b1 k hk ((h k (by rintro rfl; exact lt_irrefl _ (s3 _ hk))).2 g)
  have c : A.filter (fun k => decide (lx (a.1 k) < lx z)) =
      A.filter (fun k => decide (lx (a.1 k) < lx w)) :=
    List.filter_congr fun k hk => by
      simp only [h k (by rintro rfl; exact lt_irrefl _ (s2 _ hk _ List.mem_cons_self))]
  rw [e, e, List.filter_append, List.filter_append, List.filter_cons_of_pos (by simpa using h2),
    List.filter_cons_of_neg (by simpa using h1), c,
    (List.filter_eq_nil_iff (l := B)).2 (by simpa using b2),
    (List.filter_eq_nil_iff (l := B)).2 (by simpa using b1)]
  simp

theorem exists_loop_freeWord_eq_prefixWord (hFrV : FrV) {I : Type} [Finite I] (a : PlaneConfiguration I) (ha : ∀ i, (a.1 i).im = 0)
    (u : PuncturedLine a) (x y : ℝ) (hu : u.1 = y) (h : x ≤ y) (hx : ∀ i, (a.1 i).re ≠ x) :
    ∃ g ∈ DiscretePathClasses u u, fw a g = (xp a x)⁻¹ * xp a y := by
  let z : ℂ := ((x + y) / 2 : ℝ)
  have n : ‖u.1 - z‖ = (y - x) / 2 := by
    rw [hu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
  let f : unitInterval → ℂ := fun s =>
    z + Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) * (u.1 - z)
  have fc : Continuous f := by fun_prop
  have fm : ∀ s, f s ∉ range a.1 := by
    rintro t ⟨k, hk⟩
    have e1 : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))‖ = 1 := by
      rw [← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)]; congr 2; push_cast; ring
    have e2 : ‖a.1 k - z‖ = (y - x) / 2 := by
      rw [hk]; simp only [f, add_sub_cancel_left, norm_mul, e1, n, one_mul]
    have e3 : a.1 k = ((a.1 k).re : ℝ) := Complex.ext (by simp) (by simp [ha])
    rw [e3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_eq (by linarith)] at e2
    rcases e2 with g | g
    · exact u.2 ⟨k, by rw [e3, hu]; congr 1; linarith⟩
    · exact hx k (by linarith)
  let γ : Path u u := ⟨⟨fun s => ⟨f s, fm s⟩, fc.subtype_mk _⟩, Subtype.ext (by simp [f]),
    Subtype.ext (by simp [f, Complex.exp_two_pi_mul_I])⟩
  refine ⟨_, ⟨γ, rfl⟩, ?_⟩
  rw [(hFrV I a z u γ fun _ => rfl).2.2 ha (Complex.ofReal_im _) (by simp [hu]), n,
    ← Complex.ofReal_sub, ← Complex.ofReal_add]
  congr 3
  · congr 1; ring
  · ring

end PadicSections.GrothendieckTeichmullerTheory.T
