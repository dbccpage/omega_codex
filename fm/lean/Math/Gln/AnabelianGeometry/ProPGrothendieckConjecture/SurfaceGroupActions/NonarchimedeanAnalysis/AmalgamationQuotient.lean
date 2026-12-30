import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.CompleteClosedHull
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.RealSize

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem exists_ultrametric_normedField_quotient (R : Type) [CommRing R] (N : R → ℝ) (h0 : ∀ x, 0 ≤ N x) (h1 : N 1 = 1) (hz : N 0 = 0) (hm : ∀ x y, N (x * y) = N x * N y) (ha : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hu : ∀ x, N x ≠ 0 → IsUnit x) : ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (q : R →+* K), ∀ x, ‖q x‖ = N x := by
  let J : Ideal R :=
    { carrier := {x | N x = 0}
      zero_mem' := hz
      add_mem' := fun {a b} (h : N a = 0) (h' : N b = 0) => le_antisymm (by simpa [h, h'] using ha a b) (h0 _)
      smul_mem' := fun c a (h : N a = 0) => show N (c * a) = 0 by rw [hm, h, mul_zero] }
  have hJ : ∀ x, x ∈ J ↔ N x = 0 := fun _ => Iff.rfl
  have : J.IsMaximal := Ideal.isMaximal_iff.2 ⟨by rw [hJ, h1]; exact one_ne_zero, fun I x _ hx hx' => by
    obtain ⟨y, hy⟩ := (hu x hx).exists_left_inv
    exact hy ▸ I.mul_mem_left y hx'⟩
  have hle : ∀ x y, x - y ∈ J → N x ≤ N y := fun x y h => by
    have := ha (x - y) y
    rwa [sub_add_cancel, (hJ _).1 h, max_eq_right (h0 y)] at this
  have hs := Ideal.Quotient.mk_surjective (I := J)
  let n : R ⧸ J → ℝ := fun y => N (hs y).choose
  have hn : ∀ x, n (Ideal.Quotient.mk J x) = N x := fun x =>
    have := (hs (Ideal.Quotient.mk J x)).choose_spec
    le_antisymm (hle _ _ (Ideal.Quotient.eq.1 this)) (hle _ _ (Ideal.Quotient.eq.1 this.symm))
  let : Field (R ⧸ J) := Ideal.Quotient.field J
  have hna : ∀ x y, n (x + y) ≤ max (n x) (n y) := fun x y => by
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [← map_add, hn, hn, hn]; exact ha x y
  let v : AbsoluteValue (R ⧸ J) ℝ :=
    { toFun := n
      map_mul' := fun x y => by
        obtain ⟨x, rfl⟩ := hs x
        obtain ⟨y, rfl⟩ := hs y
        rw [← map_mul, hn, hn, hn, hm]
      nonneg' := fun _ => h0 _
      eq_zero' := fun x => by
        obtain ⟨x, rfl⟩ := hs x
        show n _ = 0 ↔ _
        rw [hn, Ideal.Quotient.eq_zero_iff_mem, hJ]
      add_le' := fun x y => (hna x y).trans (max_le_add_of_nonneg (h0 _) (h0 _)) }
  let : NormedField (R ⧸ J) := v.toNormedField
  exact ⟨R ⧸ J, this, IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hna, Ideal.Quotient.mk J, hn⟩

theorem rankOnePartOfValuation_holds : RankOnePartOfValuation := by
  intro E _ V w ρ w0 w1 r0 r1
  have wV : w ∈ V := (V.valuation_le_one_iff w).1 w1.le
  have g0 : V.valuation w ≠ 0 := by simpa using w0
  obtain ⟨N, n0, n1, ng, nu, nm⟩ := exists_real_multiplicative_monotone_size g0 w1 r0 r1
  let R : Subring E :=
    { carrier := {x | ∃ n : ℕ, w ^ n * x ∈ V}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨n, h⟩ => ⟨n, by rw [mul_neg]; exact neg_mem h⟩
      add_mem' := fun {a b} ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, by
        have : w ^ (n + m) * (a + b) = w ^ m * (w ^ n * a) + w ^ n * (w ^ m * b) := by ring
        rw [this]; exact add_mem (mul_mem (pow_mem wV _) h) (mul_mem (pow_mem wV _) h')⟩
      mul_mem' := fun {a b} ⟨n, h⟩ ⟨m, h'⟩ => ⟨n + m, by
        rw [pow_add, mul_mul_mul_comm]; exact mul_mem h h'⟩ }
  have hR : ∀ x : R, ∃ n : ℕ, V.valuation w ^ n * V.valuation x.1 ≤ 1 := fun x => by
    obtain ⟨n, h⟩ := x.2
    exact ⟨n, by rw [← map_pow, ← map_mul, V.valuation_le_one_iff]; exact h⟩
  have hz : N 0 = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := nu 0 h
    exact pow_ne_zero n g0 (le_zero_iff.1 hn)
  obtain ⟨K, _, _, q, hq⟩ := exists_ultrametric_normedField_quotient R (fun x => N (V.valuation x.1)) (fun _ => n0 _) (by simpa using n1) (by simpa using hz)
    (fun x y => by simpa using (nm _ _ (hR x) (hR y)).1)
    (fun x y => by
      rcases le_max_iff.1 (V.valuation.map_add x.1 y.1) with h | h
      · exact le_max_of_le_left ((nm _ _ (hR (x + y)) (hR x)).2 h)
      · exact le_max_of_le_right ((nm _ _ (hR (x + y)) (hR y)).2 h))
    (fun x hx => by
      obtain ⟨n, hn⟩ := nu _ hx
      have x0 : x.1 ≠ 0 := fun h => hx (by simpa [h] using hz)
      have v0 : V.valuation x.1 ≠ 0 := by simpa using x0
      refine IsUnit.of_mul_eq_one ⟨x.1⁻¹, n, ?_⟩ (Subtype.ext (mul_inv_cancel₀ x0))
      rw [← V.valuation_le_one_iff, map_mul, map_pow, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 v0), one_mul]
      exact hn)
  have hw : ∀ x : R, x.1 = w → ‖q x‖ = ρ := fun x h => by rw [hq, h, ng]
  have hw' := hw ⟨w, 0, by simpa using wV⟩ rfl
  obtain ⟨F, a, b, c, d, e, he⟩ := exists_complete_isAlgClosed_of_nontrivial_norm K _ (hw' ▸ r0) (hw' ▸ r1)
  refine ⟨F, a, b, c, d, R, e.comp q, fun _ => Iff.rfl, fun x h => (he _).trans (hw x h), fun x h => ?_⟩
  rw [RingHom.comp_apply, he, hq, ← n1]
  exact (nm _ _ (hR x) ⟨0, by simp⟩).2 ((V.valuation_le_one_iff _).2 h)
end ProPGrothendieck.SurfaceActionLimitTower.A
