import Mathlib

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section
open Polynomial IntermediateField

theorem e3_coord {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] (M : IntermediateField (RatFunc K) L) [FiniteDimensional (RatFunc K) M]
    (y : L) (hyM : y ∈ M) (hy : Transcendental K y) :
    ∃ φ : RatFunc K →ₐ[K] L, φ RatFunc.X = y ∧ ∃ B : Finset L, ∀ P : L → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ M, P z := by
  classical
  let y0 : M := ⟨y, hyM⟩
  let j : M →ₐ[K] L := M.val.restrictScalars K
  have hy0 : Transcendental K y0 := fun h => hy (h.algHom j)
  have hfd : FiniteDimensional K⟮y0⟯ M := FunctionField.finiteDimensional_of_adjoin_transcendental hy0
  let e := RatFunc.algEquivOfTranscendental y0 hy0
  refine ⟨j.comp (K⟮y0⟯.val.comp e.toAlgHom), ?_, ?_⟩
  · have h : ((e RatFunc.X : K⟮y0⟯) : M) = y0 := RatFunc.algEquivOfTranscendental_X y0 hy0
    show j ((e RatFunc.X : K⟮y0⟯) : M) = y
    rw [h]; rfl
  · obtain ⟨s, hs⟩ := hfd.fg_top
    refine ⟨s.image j, fun P h1 h0 ha hm z hz => ?_⟩
    have hz' : (⟨z, hz⟩ : M) ∈ Submodule.span K⟮y0⟯ (s : Set M) := by rw [hs]; trivial
    have key : ∀ u ∈ Submodule.span K⟮y0⟯ (s : Set M), P (j u) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => exact h1 _ (Finset.mem_image_of_mem _ hu)
      | zero => rw [map_zero]; exact h0
      | add a b _ _ k1 k2 => rw [map_add]; exact ha _ _ k1 k2
      | smul r a _ k =>
        obtain ⟨r0, rfl⟩ := e.surjective r
        have := hm r0 _ k
        rw [Algebra.smul_def, map_mul]
        exact this
    exact key _ hz'

theorem ratFunc_ringHom_ext_const_X {K L : Type} [Field K] [Field L] (f g : RatFunc K →+* L)
    (h0 : ∀ c : K, f (algebraMap K _ c) = g (algebraMap K _ c)) (h1 : f RatFunc.X = g RatFunc.X) : f = g := by
  apply IsFractionRing.ringHom_ext (A := K[X])
  intro q
  have : f.comp (algebraMap K[X] (RatFunc K)) = g.comp (algebraMap K[X] (RatFunc K)) := by
    apply Polynomial.ringHom_ext
    · intro a; simpa using h0 a
    · simpa using h1
  exact congrArg (fun φ : K[X] →+* L => φ q) this

theorem e3_fixed_tr {K L G : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Group G]
    (ac : G →* RingAut L) (x : L) (hx : Transcendental K x) (hfin : (Set.range fun g => ac g x).Finite) :
    ∃ y : L, Transcendental K y ∧ ∀ g, ac g y = y := by
  classical
  by_contra hc
  push Not at hc
  let s := hfin.toFinset
  have hs : ∀ z, z ∈ s ↔ ∃ g, ac g x = z := fun z => by simp [s]
  let Q : L[X] := ∏ z ∈ s, (X - C z)
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun z _ => monic_X_sub_C z
  have hQx : Q.eval x = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero ((hs x).2 ⟨1, by simp⟩) (by simp)
  have hQg : ∀ g, Q.map (ac g : L →+* L) = Q := by
    intro g
    rw [Polynomial.map_prod]
    refine Finset.prod_nbij (fun z => ac g z) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨g', rfl⟩ := (hs z).1 hz
      exact (hs _).2 ⟨g * g', by rw [map_mul]; rfl⟩
    · intro a _ b _ hab; exact (ac g).injective hab
    · intro z hz
      obtain ⟨g', rfl⟩ := (hs z).1 hz
      refine ⟨ac (g⁻¹ * g') x, (hs _).2 ⟨_, rfl⟩, ?_⟩
      show (ac g * ac (g⁻¹ * g')) x = _
      rw [← map_mul, mul_inv_cancel_left]
    · intro z _; simp
  have hl : Q ∈ lifts (algebraMap K L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have ha : IsAlgebraic K (Q.coeff n) := by
      by_contra ht
      obtain ⟨g, hg⟩ := hc _ ht
      apply hg
      have := congrArg (fun q => q.coeff n) (hQg g)
      simpa using this
    exact minpoly.mem_range_of_degree_eq_one K _
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha.isIntegral))
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hQm
  apply hx
  refine IsIntegral.isAlgebraic ⟨q, hqm, ?_⟩
  rw [eval₂_eq_eval_map, hq, hQx]

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
