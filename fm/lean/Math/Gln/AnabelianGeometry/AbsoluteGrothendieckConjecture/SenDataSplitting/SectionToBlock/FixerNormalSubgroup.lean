import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.CocycleAveraging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.AlgebraicGenerators

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC]

theorem poly_fix (K : Subfield CC) (σ : RingAut CC) (hσ : ∀ a ∈ K, σ a = a) (q : Polynomial CC)
    (hq : ∀ n, q.coeff n ∈ K) (r : CC) : q.eval (σ r) = σ (q.eval r) := by
  have hm : q.map (σ : CC →+* CC) = q := by
    ext n; rw [Polynomial.coeff_map]; exact hσ _ (hq n)
  have h := Polynomial.eval₂_at_apply (p := q) (σ : CC →+* CC) r
  rw [Polynomial.eval₂_eq_eval_map, hm] at h
  exact h

theorem exists_normal_finite_index_fixing_finset (K : Subfield CC) (T0 : Finset CC) (hT : finsetAlgebraicOver K T0) :
    ∃ N : Subgroup (isometricAutFixing K), N.Normal ∧ Finite (isometricAutFixing K ⧸ N) ∧ ∀ σ ∈ N, ∀ t ∈ T0, σ.1 t = t := by
  classical
  choose! q hq0 hqK hqt using hT
  set S : Finset CC := T0.biUnion fun t => (q t).roots.toFinset with hS
  have hmemS : ∀ r, r ∈ S ↔ ∃ t ∈ T0, (q t).eval r = 0 := by
    intro r
    rw [hS, Finset.mem_biUnion]
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq0 t ht), Polynomial.IsRoot.def]
  have hmap : ∀ (σ : isometricAutFixing K) (r : CC), r ∈ S → σ.1 r ∈ S := by
    intro σ r hr
    obtain ⟨t, ht, h0⟩ := (hmemS r).1 hr
    refine (hmemS _).2 ⟨t, ht, ?_⟩
    rw [poly_fix K σ.1 σ.2.2 (q t) (hqK t ht), h0, map_zero]
  let act : MulAction (isometricAutFixing K) S :=
    { smul := fun σ r => ⟨σ.1 r.1, hmap σ r.1 r.2⟩
      one_smul := fun r => rfl
      mul_smul := fun σ τ r => rfl }
  let φ := MulAction.toPermHom (isometricAutFixing K) S
  refine ⟨φ.ker, inferInstance, ?_, fun σ hσ t ht => ?_⟩
  · have e := QuotientGroup.quotientKerEquivRange φ
    exact Finite.of_equiv _ e.toEquiv.symm
  · have htS : t ∈ S := (hmemS t).2 ⟨t, ht, hqt t ht⟩
    have h1 : φ σ = 1 := hσ
    have h2 := congrArg (fun g : Equiv.Perm S => (g ⟨t, htS⟩ : CC)) h1
    exact h2

end
end AbsoluteGrothendieck.W71.Pn
