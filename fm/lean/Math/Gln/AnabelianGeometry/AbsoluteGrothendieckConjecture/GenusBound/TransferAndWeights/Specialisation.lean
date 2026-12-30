import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem multiset_sum_map_finset_sum_comm {α β ι : Type} [AddCommMonoid β] (s : Finset ι) (l : Multiset α) (F : α → ι → β) :
    (l.map fun x => ∑ i ∈ s, F x i).sum = ∑ i ∈ s, (l.map fun x => F x i).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

theorem multiset_sum_eq_zero_transfer {K CC : Type} [Field K] [Algebra (Qb p) K] [Field CC] (ioC : ℂ_[p] →+* CC)
    (io io' : K →+* CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) K s) = ioC (algebraMap (Qb p) ℂ_[p] s))
    (hio' : ∀ s : Qb p, io' (algebraMap (Qb p) K s) = ioC (algebraMap (Qb p) ℂ_[p] s))
    (hind : ∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → K), LinearIndependent (Qb p) g →
      ∑ i, ioC (a i) * io (g i) = 0 → a = 0)
    (l : Multiset (ℂ_[p] × K)) (h : (l.map fun x => ioC x.1 * io x.2).sum = 0) :
    (l.map fun x => ioC x.1 * io' x.2).sum = 0 := by
  classical
  let S : Submodule (Qb p) K := Submodule.span (Qb p) ((l.map Prod.snd).toFinset : Set K)
  let b := Module.finBasis (Qb p) S
  let R : K → Fin (Module.finrank (Qb p) S) → Qb p := fun t => if ht : t ∈ S then b.repr ⟨t, ht⟩ else 0
  have hR : ∀ x ∈ l, x.2 = ∑ i, R x.2 i • (b i : K) := by
    intro x hx
    have ht : x.2 ∈ S := Submodule.subset_span
      (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem Prod.snd hx)))
    have h1 := congrArg Subtype.val (b.sum_repr ⟨x.2, ht⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    simp only [R, dif_pos ht]
    exact h1.symm
  have hexp : ∀ f : K →+* CC, (∀ s : Qb p, f (algebraMap (Qb p) K s) = ioC (algebraMap (Qb p) ℂ_[p] s)) →
      (l.map fun x => ioC x.1 * f x.2).sum =
        ∑ i, ioC ((l.map fun x => x.1 * algebraMap (Qb p) ℂ_[p] (R x.2 i)).sum) * f (b i) := by
    intro f hf
    rw [Multiset.map_congr rfl (fun x hx => show ioC x.1 * f x.2 =
        ∑ i, ioC (x.1 * algebraMap (Qb p) ℂ_[p] (R x.2 i)) * f (b i) from by
      conv_lhs => rw [hR x hx]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, hf, map_mul]; ring)]
    rw [multiset_sum_map_finset_sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
    rfl
  have hli : LinearIndependent (Qb p) (fun i => (b i : K)) :=
    b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  rw [hexp io hio] at h
  have hz := hind _ _ _ hli h
  rw [hexp io' hio']
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (l.map fun x => x.1 * algebraMap (Qb p) ℂ_[p] (R x.2 i)).sum = 0 from congrFun hz i, map_zero,
    zero_mul]

theorem specialisation_of_linearIndependent_transfer {K : Type} [Field K] [Algebra (Qb p) K] {n : ℕ} (G : GaussField₂ p n) (io io' : K →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) K s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hio' : ∀ s : Qb p, io' (algebraMap (Qb p) K s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hind : ∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → K), LinearIndependent (Qb p) g →
      ∑ i, G.io (a i) * io (g i) = 0 → a = 0) {m : ℕ} (g : Fin m → K) :
    Spec p (fun j => io (g j)) (fun j => io' (g j)) := by
  intro k f _ h0
  have he : ∀ ff : K →+* G.CC, MvPolynomial.aeval (fun j => ff (g j)) f =
      ((f.support.val.map fun d => (MvPolynomial.coeff d f, ∏ j, g j ^ d j)).map
        fun x => G.io x.1 * ff x.2).sum := by
    intro ff
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_eq_multiset_sum, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun d _ => ?_)
    simp only [Function.comp, map_prod, map_pow]
    rfl
  rw [he io] at h0
  rw [he io']
  exact multiset_sum_eq_zero_transfer G.io io io' hio hio' hind _ h0

end
end AbsoluteGrothendieck.W83.TransferAndWeights
