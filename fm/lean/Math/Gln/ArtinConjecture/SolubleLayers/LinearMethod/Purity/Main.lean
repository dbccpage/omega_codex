import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.GeneralTwist
namespace ArtinSoluble.L.Purity₂.Site
variable {p : ℕ} [Fact p.Prime] {C ι κ σ : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [Fintype ι] [DecidableEq ι] [Fintype σ] {Z : Sys p C} {E : Site Z ι} {N M L : Subgroup (𝔾 p)} {χ : 𝔾 p → Cˣ}
  {y : 𝔾 p → σ → ℤ_[p]} {X : Set (Disc p C σ)} {θ₀ : Disc p C σ} [Fintype κ] [DecidableEq κ] {w : κ → Marked p}

theorem exists_lead (f : E.Fld N) (t : E.Thru χ) (le : N ≤ L) (ok : Z.Ok L) (r : E.Reps L w) {x} (hx : Inv L x) : ∃! A, E.IsLead L χ w x A := by
  refine existsUnique_of_exists_of_unique ((f.mono le ok).exists_lead t r hx) fun A B h k => funext fun J => ?_
  induction J using Finset.strongInduction with | _ J ih => ?_
  obtain ⟨y, a, e⟩ := (f.mono le ok).exists_arc r fun i => if i ∈ J then 1 else 0
  have := sub_eq_zero.2 ((h y a).unique (k y a))
  simp only [G.ev, ← Finset.sum_sub_distrib, ← sub_mul, e] at this
  rw [Fintype.sum_eq_single J fun I n => ?_] at this
  · simpa +contextual [sub_eq_zero] using this
  by_cases s : I ⊆ J
  · simp [ih I (s.ssubset_of_ne n)]
  obtain ⟨i, m, n⟩ := Finset.not_subset.1 s
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero m (by simp [n]))

theorem exists_pairs (a : E.Aux N M) (t : E.Thru χ) (f : E.Full y) (d : Chars.GermDense {θ | θ₀ * θ ∈ X})
    (s : ∀ θ ∈ X, ∃ x, E.Sees N (χ * tw y θ) x) : ∃ θ ∈ X, ∀ x, E.Sees N (χ * tw y θ) x → E.Pairs N (χ * tw y θ) x := by
  have := Gen.charZero p C
  obtain ⟨N, rfl⟩ := PurityLeadingForms.exists_up a.galois.1
  obtain ⟨M, rfl⟩ := PurityLeadingForms.exists_up a.galoisM.1
  obtain ⟨θ, m, h⟩ := PurityLeadingForms.exists_mem d (a.ev_lifted t f θ₀)
  exact ⟨θ₀ * θ, m, fun x s => (h x s).elim fun U l => l.pairs U a.toFld s⟩

theorem gauss (a : E.Aux N M) (t : E.Thru χ) (f : E.Full y) (d : Chars.GermDense {θ | θ₀ * θ ∈ X})
    (s : ∀ θ ∈ X, ∃ x, E.Sees N (χ * tw y θ) x) (le : N ≤ L) (ok : Z.Ok L) (r : E.Reps L w) (θ) : E.Gauss L (χ * tw y θ) w := by
  have := Gen.charZero p C
  obtain ⟨N, rfl⟩ := PurityLeadingForms.exists_up a.galois.1
  obtain ⟨M, rfl⟩ := PurityLeadingForms.exists_up a.galoisM.1
  have fL := a.toFld.mono le ok
  obtain ⟨L, rfl⟩ := PurityLeadingForms.exists_up fL.le
  have t' := t.mul (f.toral θ)
  obtain ⟨U⟩ := a.un t'
  refine fL.gauss U r (by_contra fun n => ?_)
  obtain ⟨η, m, h, no⟩ := PurityLeadingForms.exists_mem d ((a.ev_lifted t f θ₀).and ((fL.near_not U t' f n).ev'
    (A := fun χ => ∀ V : PurityLeadingForms.NonvanishingEigenfunction Z.B Z.K.toSubgroup χ, ¬ (V.ext E.Q).Gaussian L 1 .univ (E.F χ L 1)) θ₀))
  obtain ⟨x, s⟩ := s (θ₀ * η) m
  obtain ⟨V, t, G, -, l⟩ := h x s
  have re := PurityLeadingForms.reach_up.1 (Z.reach ok)
  rw [PurityLeadingForms.up_mono] at le
  exact no V (PurityLeadingForms.gaussian_of (StableLifts.form t le re) (PurityLeadingForms.inv_blk ((s.inv _).mono PurityLeadingForms.up_le)) (l L le re))

end ArtinSoluble.L.Purity₂.Site
