import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.Limits

namespace ArtinSoluble.R.HeckeFamilyGluing

open Polynomial IsLocalRing Filter

variable {G n m B α : Type} [Group G] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing B]

theorem exists_det (P : G → B[X]) (M : Matrix m m (MonoidAlgebra ℤ G)) : ∃ d : B, ∀ (R : Type) (_ : CommRing R) (f : B →+* R)
    (V : MatRep G n R), (∀ g, (V g).charpolyRev = (P g).map f) → (V.block M).det = f d := by
  by_contra! h
  choose R _ f V hV h using h
  let W : MonoidAlgebra ℤ G →+* Matrix n n (∀ d, R d) := Matrix.piRingEquiv.symm.toRingHom.comp (RingHom.pi fun d => (V d).alg)
  obtain ⟨d, hd⟩ := Amitsur.det_comp_mem W (RingHom.pi f).range (Amitsur.charpolyRev_mem _ _ fun z => by
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | single g a =>
      refine AddSubmonoid.subset_closure fun k => ⟨(P g).coeff k * (a : B) ^ k, funext fun d => ?_⟩
      change f d _ = Pi.evalRingHom R d ((W (.single g a)).charpolyRev.coeff k)
      have : (W (.single g a)).map (Pi.evalRingHom R d) = (a : R d) • V d g :=
        (MonoidAlgebra.lift_single (V d) g a).trans (Int.cast_smul_eq_zsmul _ _ _).symm
      rw [← coeff_map, ← Amitsur.charpolyRev_map, this, Amitsur.charpolyRev_smul, comp_C_mul_X_coeff, hV]
      simp) M
  exact h d ((congr_fun hd d).trans ((Pi.evalRingHom R d).map_det _)).symm

theorem tends_det {A R : Type} [CommRing A] [CommRing R] [Algebra A R] {l : Filter α} {f : α → Matrix n n R}
    {x : Matrix n n R} (h : ∀ i j, Tends A l (fun t => f t i j) (x i j)) : Tends A l (fun t => (f t).det) x.det := by
  simp only [Matrix.det_apply']
  refine .sum _ fun σ => .mul (.const _) ?_
  induction (Finset.univ : Finset n) using Finset.induction with
  | empty => exact .const _
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h _ _).mul ih

variable [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)]

theorem exists_lim (l : Ultrafilter α) (d : α → B) : ∃ x, ∀ k : ℕ, ∀ᶠ t in l, d t - x ∈ maximalIdeal B ^ k := by
  have h (k : ℕ) : ∃ x, ∀ᶠ t in l, d t - x ∈ maximalIdeal B ^ k := by
    have : Finite (B ⧸ maximalIdeal B) := ‹Finite (ResidueField B)›
    have := Ideal.finite_quotient_pow (I := maximalIdeal B) (IsNoetherian.noetherian _) k
    obtain ⟨x, hx⟩ := (Ultrafilter.eventually_exists_iff (f := l)
      (P := fun x t => Ideal.Quotient.mk (maximalIdeal B ^ k) (d t) = x)).1 (.of_forall fun t => ⟨_, rfl⟩)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x, hx.mono fun _ => Ideal.Quotient.eq.1⟩
  choose y hy using h
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := maximalIdeal B) y fun {a b} hab => by
    obtain ⟨t, h1, h2⟩ := ((hy a).and (hy b)).exists
    simpa [SModEq.sub_mem] using sub_mem (Ideal.pow_le_pow_right hab h2) h1
  refine ⟨x, fun k => (hy k).mono fun t h => ?_⟩
  simpa using add_mem h (show y k - x ∈ _ by simpa [SModEq.sub_mem] using hx k)

theorem exists_selmerDet {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S Z : Set (Place p)}
    (hZ : IsBalanced E K S Z) {H : Subgroup K.toSubgroup} (hH : Net.QuotientIsVirtuallyProP p H) (hI : inertiaOff K.toSubgroup S ⊆ H)
    (P : K.toSubgroup → B[X]) : ∃ Ξ : B, ∀ (A R : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
      (f : B →+* A) [IsLocalHom f] (V : MatRep K.toSubgroup n R), V.IsRep A S → H ≤ MonoidHom.ker V →
      (∀ g, (V g).charpolyRev = (P g).map ((algebraMap A R).comp f)) →
      V.selmerDetIdeal A S Z = Ideal.span {algebraMap A R (f Ξ)} := by
  obtain ⟨k, M, u, hM⟩ := hZ.exists_model hH hI
  choose d hd using fun s => exists_det (n := n) P (M s)
  obtain ⟨Ξ, hΞ⟩ := exists_lim (Net.stages H) d
  refine ⟨Ξ, fun A R _ _ _ _ f _ V hV hk hP => ?_⟩
  have h1 : Tends A (Net.stages H) (fun s => f (d s)) (f Ξ) := Tends.self_iff.2 fun k => (hΞ k).mono fun s h => by
    rw [← map_sub]
    exact Ideal.le_comap_pow f k (by rwa [maximalIdeal_comap])
  have h2 : Tends A (Net.stages H) (fun s => (V.block (M s)).det) (V.limMat A (Net.stages H) M).det := tends_det fun i j =>
    (hV.cont.tends_lim hV.p_mem _ fun s => M s i.1 j.1).map (Matrix.entryLinearMap A R i.2 j.2)
  simp only [hd _ R _ _ V hP] at h2
  rw [hZ.selIdeal_eq_lim hM hV hk, h2.unique (h1.map (Algebra.linearMap A R))]
  rfl

end ArtinSoluble.R.HeckeFamilyGluing
