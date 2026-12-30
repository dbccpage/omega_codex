import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.NonFixedPoints

noncomputable section

namespace PadicSections
namespace G
namespace TrFib2C

open Polynomial PadicSections.G.TrFibA PadicSections.G.TrFibB PadicSections.G.TrFibD PadicSections.G.TrFib2A PadicSections.G.TrFib2B

variable {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {G : R[X]}

lemma frob_factor2 (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) (p f e : ℕ)
    (hp : p.Prime) (hf : 1 ≤ f) (he : 1 ≤ e)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    (hQ : Nat.card (IsLocalRing.ResidueField R) = (p ^ f) ^ e)
    (φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G)
    (hφ : ∃ c, φ (AdjoinRoot.root G) - AdjoinRoot.root G ^ (p ^ f) = p * c)
    [Fintype (AdjoinRoot G →ₐ[R] R)] [DecidableEq (AdjoinRoot G →ₐ[R] R)] :
    ∃ W : AdjoinRoot G, IsUnit W ∧ ∃ d : AdjoinRoot G,
      AdjoinRoot.root G ^ (p ^ f) - AdjoinRoot.root G =
        (∏ x ∈ Finset.univ.filter (fun x : AdjoinRoot G →ₐ[R] R => x.comp φ.toAlgHom = x),
          (AdjoinRoot.root G - algebraMap R _ (rt x))) * W + (p : AdjoinRoot G) * d := by
  classical
  haveI : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_surjective _ (IsLocalRing.residue_surjective (R := R))
  letI : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hQ' : Fintype.card (IsLocalRing.ResidueField R) = (p ^ f) ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact hQ
  have hQ1 : 1 < p ^ f := Nat.one_lt_pow (by omega) hp.one_lt
  have hP0 : (X ^ (p ^ f) - X : (IsLocalRing.ResidueField R)[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ hQ1
  set T := (X ^ (p ^ f) - X : (IsLocalRing.ResidueField R)[X]).roots.toFinset with hT
  have hmemT : ∀ a, a ∈ T ↔ a ^ (p ^ f) - a = 0 := by
    intro a
    rw [hT, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
    simp
  set L := Function.surjInv (IsLocalRing.residue_surjective (R := R)) with hL
  have hLe : ∀ a, IsLocalRing.residue R (L a) = a := Function.surjInv_eq _
  set θ := AdjoinRoot.root G
  obtain ⟨w, hw⟩ := X_pow_sub_X_sub_prod_subfield_lifts (R := R) p f e hp hf he hm hQ'
  have h1 := congrArg (aeval θ) hw
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C, map_prod, map_natCast] at h1
  set Fx := Finset.univ.filter (fun x : AdjoinRoot G →ₐ[R] R => x.comp φ.toAlgHom = x)
  let ρ : (AdjoinRoot G →ₐ[R] R) → IsLocalRing.ResidueField R :=
    fun x => IsLocalRing.residue R (rt x)
  have hres : ∀ x : AdjoinRoot G →ₐ[R] R, ρ x ^ (p ^ f) - ρ x =
      IsLocalRing.residue R (rt x ^ (p ^ f) - rt x) := by
    intro x; simp [ρ]
  set S := Fx.image ρ
  have hST : S ⊆ T := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [hmemT, hres, IsLocalRing.residue_eq_zero_iff]
    exact pow_of_fixed p (p ^ f) hm φ hφ x (Finset.mem_filter.mp hx).2
  set g : IsLocalRing.ResidueField R → AdjoinRoot G := fun a => θ - algebraMap R _ (L a)
  have hsplit := Finset.prod_sdiff (f := g) hST
  have hinj : ∀ x ∈ Fx, ∀ y ∈ Fx, ρ x = ρ y → x = y := by
    intro x _ y _ hxy
    exact eq_of_mem hu x y (Ideal.Quotient.eq.mp hxy.symm)
  rw [Finset.prod_image hinj] at hsplit
  have hW : IsUnit (∏ a ∈ T \ S, g a) := by
    refine Finset.prod_induction g IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro a ha
    obtain ⟨haT, haS⟩ := Finset.mem_sdiff.mp ha
    apply unit_sub
    apply eval_unit_of_no_pt hu
    intro x hx
    have h2 : IsLocalRing.residue R (rt x) = IsLocalRing.residue R (L a) :=
      Ideal.Quotient.eq.mpr hx
    rw [hLe] at h2
    apply haS
    have hfx : x.comp φ.toAlgHom = x := by
      apply fixed_of_pow hu p (p ^ f) hm φ hφ x
      rw [← IsLocalRing.residue_eq_zero_iff, ← hres]
      show ρ x ^ (p ^ f) - ρ x = 0
      rw [show ρ x = a from h2]
      exact (hmemT a).mp haT
    rw [← show ρ x = a from h2]
    exact Finset.mem_image_of_mem ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
  have hI : (∏ x ∈ Fx, g (ρ x)) - ∏ x ∈ Fx, (θ - algebraMap R _ (rt x))
      ∈ Ideal.span {(p : AdjoinRoot G)} := by
    apply Ideal.Quotient.eq.mp
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    apply Ideal.Quotient.eq.mpr
    have h3 : rt x - L (ρ x) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.Quotient.eq.mp (hLe (ρ x)).symm
    rw [hm, Ideal.mem_span_singleton'] at h3
    obtain ⟨c, hc⟩ := h3
    rw [Ideal.mem_span_singleton']
    refine ⟨algebraMap R _ c, ?_⟩
    simp only [g]
    rw [show θ - algebraMap R (AdjoinRoot G) (L (ρ x)) - (θ - algebraMap R (AdjoinRoot G) (rt x)) =
      algebraMap R _ (rt x - L (ρ x)) by rw [map_sub]; ring, ← hc, map_mul, map_natCast]
  rw [Ideal.mem_span_singleton'] at hI
  obtain ⟨e', he'⟩ := hI
  refine ⟨∏ a ∈ T \ S, g a, hW, e' * (∏ a ∈ T \ S, g a) + aeval θ w, ?_⟩
  have h4 : ∏ a ∈ T, g a = ∏ a ∈ T, (θ - algebraMap R _ (L a)) := rfl
  rw [← h4, ← hsplit] at h1
  linear_combination h1 - (∏ a ∈ T \ S, g a) * he'

end TrFib2C
end G
end PadicSections
