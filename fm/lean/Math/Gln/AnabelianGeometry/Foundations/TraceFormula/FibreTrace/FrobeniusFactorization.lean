import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.ResidueFieldProduct

noncomputable section

namespace PadicSections
namespace G
namespace TrFibE

open Polynomial PadicSections.G.TrFibA PadicSections.G.TrFibB PadicSections.G.TrFibD

variable {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {G : R[X]}

lemma frob_factor (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) (p Q : ℕ)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (hQ : Nat.card (IsLocalRing.ResidueField R) = Q) [Fintype (AdjoinRoot G →ₐ[R] R)] :
    ∃ W : AdjoinRoot G, IsUnit W ∧ ∃ d : AdjoinRoot G,
      AdjoinRoot.root G ^ Q - AdjoinRoot.root G =
        (∏ x : AdjoinRoot G →ₐ[R] R, (AdjoinRoot.root G - algebraMap R _ (rt x))) * W +
          (p : AdjoinRoot G) * d := by
  classical
  haveI : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ (IsLocalRing.residue_surjective (R := R))
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hQ' : Fintype.card (IsLocalRing.ResidueField R) = Q := by
    rw [← Nat.card_eq_fintype_card]; exact hQ
  set L := Function.surjInv (IsLocalRing.residue_surjective (R := R)) with hL
  have hLe : ∀ a, IsLocalRing.residue R (L a) = a := Function.surjInv_eq _
  set θ := AdjoinRoot.root G
  obtain ⟨w, hw⟩ := exists_X_pow_sub_X_sub_prod_residue_lifts p Q hm hQ'
  have h1 := congrArg (aeval θ) hw
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, map_prod, map_natCast] at h1
  let ρ : (AdjoinRoot G →ₐ[R] R) → IsLocalRing.ResidueField R := fun x => IsLocalRing.residue R (rt x)
  set S := Finset.univ.image ρ
  set f : IsLocalRing.ResidueField R → AdjoinRoot G := fun a => θ - algebraMap R _ (L a)
  have hsplit := Finset.prod_mul_prod_compl S f
  have hinj : ∀ x ∈ (Finset.univ : Finset (AdjoinRoot G →ₐ[R] R)), ∀ y ∈ Finset.univ,
      ρ x = ρ y → x = y := by
    intro x _ y _ hxy
    exact eq_of_mem hu x y (Ideal.Quotient.eq.mp hxy.symm)
  rw [Finset.prod_image hinj] at hsplit
  have hW : IsUnit (∏ a ∈ Sᶜ, f a) := by
    refine Finset.prod_induction f IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro a ha
    apply unit_sub
    apply eval_unit_of_no_pt hu
    intro x hx
    have h2 : IsLocalRing.residue R (rt x) = IsLocalRing.residue R (L a) := Ideal.Quotient.eq.mpr hx
    rw [hLe] at h2
    apply (Finset.mem_compl.mp ha)
    rw [← h2]
    exact Finset.mem_image_of_mem ρ (Finset.mem_univ x)
  have hI : (∏ x : AdjoinRoot G →ₐ[R] R, f (ρ x)) - ∏ x : AdjoinRoot G →ₐ[R] R, (θ - algebraMap R _ (rt x))
      ∈ Ideal.span {(p : AdjoinRoot G)} := by
    apply Ideal.Quotient.eq.mp
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    apply Ideal.Quotient.eq.mpr
    have h3 : rt x - L (ρ x) ∈ IsLocalRing.maximalIdeal R := Ideal.Quotient.eq.mp (hLe (ρ x)).symm
    rw [hm, Ideal.mem_span_singleton'] at h3
    obtain ⟨c, hc⟩ := h3
    rw [Ideal.mem_span_singleton']
    refine ⟨algebraMap R _ c, ?_⟩
    simp only [f]
    rw [show θ - algebraMap R (AdjoinRoot G) (L (ρ x)) - (θ - algebraMap R (AdjoinRoot G) (rt x)) =
      algebraMap R _ (rt x - L (ρ x)) by rw [map_sub]; ring, ← hc, map_mul, map_natCast]
  rw [Ideal.mem_span_singleton'] at hI
  obtain ⟨e, he⟩ := hI
  refine ⟨∏ a ∈ Sᶜ, f a, hW, e * (∏ a ∈ Sᶜ, f a) + aeval θ w, ?_⟩
  have h4 : ∏ a, f a = ∏ a : IsLocalRing.ResidueField R, (θ - algebraMap R _ (L a)) := rfl
  rw [← h4, ← hsplit] at h1
  linear_combination h1 - (∏ a ∈ Sᶜ, f a) * he
end TrFibE
end G
end PadicSections
