import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}
variable {I : Type} [Fintype I] {F : I → Fld E} (ex : ∀ i, IsInGaloisPExtension K (F i)) (unr : ∀ i, UnramOutside K.G (F i).G S.set)
include unr

theorem inductive_of_values [Ints p R] (h : Small S x) {ψ₀ : K.G →* Rˣ} (has : (wildLev K).Has ψ₀) (one : ∀ g, (ψ₀ g).1 - 1 ∈ maximalIdeal R)
    {S₁ : ∀ i, (F i).Lev} (m : ∀ i, Mod (S₁ i) (S.above (ex i).le)) {θ : ∀ i, Sys (F i) R}
    (val : ∀ i, HasValues B (ψ₀.comp (Fld.res (ex i).le).toMonoidHom) X.set (S₁ i) (x.pull (Fld.res (ex i).le).toMonoidHom) (θ i)) :
    Inductive K X.set (fun i => S.above (ex i).le) fun i => θ i _ := by
  intro k χ η fin _ rel
  obtain ⟨e, he⟩ := (eventually_all.2 fun i => eventually_all.2 fun a => (Val.pow_eq_one (fin i a).1).and (Val.pow_eq_one (fin i a).2.1)).exists
  have := Val.prod_evFin (fun j : Σ i, Fin (k i) => (ex j.1).le) (fun j => unr j.1) h.isRep.3
    (fun g m => has g (Fld.Lev.clKer_anti (S := wildLev K) S.isLevel.2 m)) one (fun j => m j.1) (fun j => val j.1) e
    (fun b j => cond b (χ j.1 j.2 * η j.1 j.2) (χ j.1 j.2)) ⟨fun b j g => ?_, fun b j w m g d => ?_, fun b g => ?_⟩
  · simpa only [Fintype.prod_sigma, cond_true, cond_false] using this
  · cases b <;> simp [mul_pow] <;> simp [← Units.val_pow_eq_pow_val, he]
  · cases b; rfl
    exact congrArg Units.val (mul_eq_left.2 ((fin j.1 j.2).2.2.triv w m g d))
  · cases b; rfl
    refine sub_eq_zero.1 (.trans ?_ (congrFun rel g))
    simp only [Fintype.sum_sigma, Finset.sum_apply, ind, @finsum_eq_sum_of_fintype _ _ _ Val.cosets, ← Finset.sum_sub_distrib]
    congr! 3; split_ifs <;> simp [mul_sub]

end ArtinAllFields.EF.MC
