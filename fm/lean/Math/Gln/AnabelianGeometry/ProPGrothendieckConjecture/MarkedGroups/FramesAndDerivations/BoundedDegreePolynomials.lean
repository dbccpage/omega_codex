import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.SymplecticAlgebraAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.CoordinateVector

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw freeAlgebraDerivation_mul dw_generator freeAlgebraDerivation_one)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {g k : ℕ} {n : Type} [Fintype n] [DecidableEq n] {Y : HandleIndex g → Matrix n n ℂ_[p]}
theorem derivation_eq_add_lie_of_generators {δ ε : HandleIndex g → HandleFreeAlgebra p g} {u : HandleFreeAlgebra p g} (h : ∀ i, ε i = δ i + ⁅u, ia i⁆) (x : HandleFreeAlgebra p g) : dw ε x = dw δ x + ⁅u, x⁆ := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, freeAlgebraDerivation_one, Ring.lie_def]
  | grade1 i => rw [dw_generator, dw_generator, h]
  | mul a b ha hb => simp only [freeAlgebraDerivation_mul, ha, hb, Ring.lie_def]; noncomm_ring
  | add a b ha hb => simp only [map_add, ha, hb, lie_add]; abel
theorem bracket_eq_bracket_zero_add_lie {σ τ : Fin (k + 1) → HandleIndex g → HandleFreeAlgebra p g} {c} {u v : HandleFreeAlgebra p g} (h : ∀ i, σ c i = σ 0 i + ⁅u, ia i⁆) (h' : ∀ i, τ c i = τ 0 i + ⁅v, ia i⁆) (i) :
    br σ τ c i = br σ τ 0 i + ⁅dw (σ 0) v - dw (τ 0) u + ⁅u, v⁆, ia i⁆ := by
  rw [br, br, derivation_eq_add_lie_of_generators h, derivation_eq_add_lie_of_generators h', h, h']
  simp only [map_add, dw_lie₂, dw_generator]
  simp only [Ring.lie_def]; noncomm_ring
theorem mem_of_one_mem_of_lie_mem (sy : ScalarCommutantNonzeroTrace Y) (N : Submodule ℂ_[p] (Matrix n n ℂ_[p])) (h1 : 1 ∈ N) (h : ∀ j X, ⁅Y j, X⁆ ∈ N) (X) : X ∈ N := by
  by_contra hX
  obtain ⟨f, f0, hf⟩ := N.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 fun e => hX (e ▸ trivial))
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix n n ℂ_[p], ∀ X, f X = (Z * X).trace := by
    refine ⟨of fun b a => f (single a b 1), fun X => ?_⟩
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add _ _ a b => simp [a, b, mul_add]
    | h_std_basis a b x => rw [trace_mul_single, show single a b x = x • single a b (1 : ℂ_[p]) by simp, map_smul]; simp [mul_comm]
  obtain ⟨s, rfl⟩ := sy.1 Z fun j => ext_iff_trace_mul_right.2 fun X => by
    have : f _ = 0 := hf (h j X)
    rw [hZ, Ring.lie_def, mul_sub, trace_sub, sub_eq_zero] at this
    rw [mul_assoc, this, ← mul_assoc, trace_mul_cycle]
  obtain ⟨j, hj⟩ := sy.2
  have : Nonempty n := not_isEmpty_iff.1 fun _ => hj (by simp [trace])
  have e : f 1 = 0 := hf h1
  rw [hZ] at e
  have : s = 0 := by simpa using e
  exact f0 (LinearMap.ext fun X => by simp [hZ, this])
def polynomialTuples (la : Fin (k + 1) → ℚ_[p]) (q : ℕ) : Submodule ℚ_[p] (Fin (k + 1) → HandleFreeAlgebra p g) := Submodule.span ℚ_[p] {u | ∃ r < q, ∃ t, u = fun c => la c ^ r • t}
theorem pow_smul_map_mem_polynomialTuples_succ {la : Fin (k + 1) → ℚ_[p]} {q} (φ : HandleFreeAlgebra p g →ₗ[ℚ_[p]] HandleFreeAlgebra p g) (e : ℕ) (e1 : e ≤ 1) {u} (h : u ∈ polynomialTuples la q) : (fun c => la c ^ e • φ (u c)) ∈ polynomialTuples la (q + 1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r, l, t, rfl⟩ := h
    exact Submodule.subset_span ⟨e + r, by omega, φ t, by simp [pow_add, mul_smul]⟩
  | zero => simpa using! zero_mem _
  | add _ _ _ _ a b => simpa using! add_mem a b
  | smul r _ _ a => simpa [smul_comm _ r] using! Submodule.smul_mem _ r a
theorem v2_holds : V2 := by
  classical
  intro p _ g k 𝔖 sa ⟨la, li, _, hw⟩ n _ _ Y i sy m0 hz
  choose w w1 w2 using hw
  refine ⟨sy, ?_⟩
  let E := FreeAlgebra.lift ℚ_[p] Y
  have El : ∀ a b, E ⁅a, b⁆ = ⁅E a, E b⁆ := fun a b => by simp only [Ring.lie_def, map_sub, map_mul]
  have Ei : ∀ j, E (ia j) = Y j := FreeAlgebra.lift_ι_apply _
  set W := Submodule.span ℂ_[p] {ζ : Fin (k + 1) → HandleIndex g → Matrix n n ℂ_[p] | (True ∧ ∀ j, ∃ s, ∀ c, ζ c j = scalar n s) ∨ ∃ σ ∈ Br 𝔖 i, ζ = fun c j => FreeAlgebra.lift ℚ_[p] Y (σ c j)}
  have k0 : ∀ ξ, mu Y ξ + mu ξ Y = 0 → (fun _ => ξ) ∈ W := fun ξ e => by
    refine (Submodule.span_le (p := W.comap (LinearMap.pi fun _ => LinearMap.id))).2 ?_ (hz ξ e)
    rintro ζ (h | ⟨m, l, δ, d, rfl⟩)
    · exact Submodule.subset_span (.inl ⟨trivial, fun j => (h j).imp fun _ e _ => e⟩)
    · exact Submodule.subset_span (.inr ⟨_, cot_mono l.le d.2, rfl⟩)
  have ad : ∀ X : Matrix n n ℂ_[p], mu Y (fun j => ⁅Y j, X⁆) + mu (fun j => ⁅Y j, X⁆) Y = 0 := fun X => by
    rw [← zero_lie (L := Matrix n n ℂ_[p]) X, ← m0, mu, mu, mu, sum_lie, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Ring.lie_def]; noncomm_ring
  let V : Submodule ℂ_[p] (Fin (k + 1) → Matrix n n ℂ_[p]) := W.comap (⟨⟨fun U c j => ⁅U c, Y j⁆, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ : _ →ₗ[ℂ_[p]] _)
  have hV : ∀ U, U ∈ V ↔ (fun c j => ⁅U c, Y j⁆) ∈ W := fun _ => Iff.rfl
  clear_value V
  let N : ℕ → Submodule ℂ_[p] (Matrix n n ℂ_[p]) := fun q => Submodule.span ℂ_[p]
    {X | X = 1 ∨ ∃ σ ∈ Br 𝔖 i, ∃ u ∈ polynomialTuples la (q + 1), ∃ t, (∀ c j, σ c j = σ 0 j + ⁅u c + la c ^ (q + 1) • t, ia j⁆) ∧ X = E t}
  have n1 : ∀ q, 1 ∈ N q := fun q => Submodule.subset_span (.inl rfl)
  have k1 : ∀ q X, X ∈ N q := fun q => by
    induction q with
    | zero =>
      refine mem_of_one_mem_of_lie_mem sy _ (n1 _) fun j X => (Submodule.span_le (p := (N 0).comap (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : HandleIndex g => Matrix n n ℂ_[p]) j))).2 ?_ (hz _ (ad X))
      rintro ζ (h | ⟨m, l, δ, d, rfl⟩)
      · obtain ⟨s, e⟩ := h j
        change ζ j ∈ N 0
        convert (N 0).smul_mem s (n1 0) using 1
        simp [e, smul_eq_diagonal_mul]
      · refine Submodule.subset_span (.inr ⟨_, ⟨m, 1, by omega, _, d.1, _, w1 j, rfl⟩, 0, zero_mem _, δ j, fun c a => ?_, rfl⟩)
        rw [bracket_eq_bracket_zero_add_lie (u := 0) (v := la c • ia j) (by simp) (by simpa using w2 j c)]
        simp [dw_generator]
    | succ q ih =>
      refine mem_of_one_mem_of_lie_mem sy _ (n1 _) fun j X => (Submodule.span_le (p := (N (q + 1)).comap (LieAlgebra.ad ℂ_[p] _ (Y j)))).2 ?_ (ih X)
      rintro _ (rfl | ⟨σ, s, u, hu, t, e, rfl⟩)
      · change ⁅Y j, 1⁆ ∈ N _
        simp [Ring.lie_def]
      obtain ⟨m, l, s⟩ := exists_degree_mem_of_mem_bracketsOfDegreeGe sa s
      refine Submodule.subset_span (.inr ⟨_, ⟨1, m, by omega, _, w1 j, _, s, rfl⟩, _, add_mem (add_mem (pow_smul_map_mem_polynomialTuples_succ (dw (w j 0)) 0 zero_le_one hu) (pow_smul_map_mem_polynomialTuples_succ (LieAlgebra.ad ℚ_[p] _ (ia j)) 1 le_rfl hu))
        (sub_mem (Submodule.subset_span ⟨q + 1, by omega, dw (w j 0) t, rfl⟩) (Submodule.subset_span ⟨1, by omega, σ 0 j, rfl⟩)), ⁅ia (p := p) j, t⁆, fun c a => ?_, by rw [El, Ei]; rfl⟩)
      rw [bracket_eq_bracket_zero_add_lie (u := la c • ia j) (by simpa using w2 j c) (e c)]
      congr 2
      simp [dw_generator, pow_succ _ (q + 1), mul_smul]
      abel
  have k2 : ∀ q X, (fun c => la c ^ q • X) ∈ V := fun q => by
    induction q using Nat.strong_induction_on with | _ q ih =>
    rcases q with _ | q
    · intro X
      simpa [hV] using k0 _ (ad (-X))
    intro X
    let φ : Matrix n n ℂ_[p] →ₗ[ℂ_[p]] Fin (k + 1) → Matrix n n ℂ_[p] := ⟨⟨fun X c => la c ^ (q + 1) • X, fun _ _ => funext fun _ => smul_add _ _ _⟩, fun _ _ => funext fun _ => smul_comm _ _ _⟩
    refine (Submodule.span_le (p := V.comap φ)).2 ?_ (k1 q X)
    rintro _ (rfl | ⟨σ, s, u, hu, t, e, rfl⟩)
    · refine (hV _).2 ?_
      convert W.zero_mem
      simp [Ring.lie_def, φ]
    have a : (fun c => E (u c)) ∈ V := by
      clear e
      induction hu using Submodule.span_induction with
      | mem _ h => obtain ⟨r, l, t, rfl⟩ := h; simpa using! ih r l (E t)
      | zero => simpa only [Pi.zero_apply, map_zero] using! V.zero_mem
      | add _ _ _ _ a b => simpa using! V.add_mem a b
      | smul r _ _ a => simpa using! V.smul_of_tower_mem r a
    obtain ⟨m, -, s'⟩ := exists_degree_mem_of_mem_bracketsOfDegreeGe sa s
    have b := congrArg E ((sa.2 m).2 σ s').2.2.1
    have := W.sub_mem (Submodule.subset_span (.inr ⟨σ, s, rfl⟩)) (k0 (fun j => E (σ 0 j)) (by
      rw [add_comm]; simpa only [mu, map_add, map_sum, map_sub, map_mul, map_zero, Ei] using b))
    refine (V.add_mem_iff_right a).1 ((hV _).2 ?_)
    convert this using 3 with c j
    change _ = E _ - E _
    rw [e c, map_add, El, Ei]
    simp [φ]
  have k3 : ∀ (f : Polynomial ℚ_[p]) X, (fun c => f.eval (la c) • X) ∈ V := fun f X => by
    induction f using Polynomial.induction_on' with
    | add _ _ a b => simpa [add_smul] using! V.add_mem a b
    | monomial r a => simpa [mul_smul] using! V.smul_of_tower_mem a (k2 r X)
  intro ξ U e _
  refine W.add_mem (k0 ξ e) ((hV U).1 ?_)
  convert V.sum_mem (t := Finset.univ) fun d _ => k3 (Lagrange.basis Finset.univ la d) (U d)
  funext c
  rw [Finset.sum_apply, Finset.sum_eq_single c (fun d _ h => by rw [Lagrange.eval_basis_of_ne h (Finset.mem_univ _), zero_smul]) (by simp),
    Lagrange.eval_basis_self li.injOn (Finset.mem_univ _), one_smul]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
