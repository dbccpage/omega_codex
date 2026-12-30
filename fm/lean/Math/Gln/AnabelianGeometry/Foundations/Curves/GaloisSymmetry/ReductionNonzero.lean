import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Divisibility

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] [CharP X.k p] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ)

theorem red_algebraMap_mem_range_algebraMap (hom : IsAdditiveModMaximalIdeal om) (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hL : B.IsFunField X.k Kt) (κ : ℕ) (w : Wkk X om (κ + 1)) :
    rd κ (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) w) ∈ Set.range (algebraMap X.k Kt) := by
  obtain ⟨-, -, -, hrdker, -⟩ := hG κ
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨φ, -, hφk, -⟩ := residueMapTeichmullerCompat_holds p X.k om hom
  set g : WittRingOfSource X om →+* Kt := ((rd κ).comp (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)))).comp
    (Ideal.Quotient.mk _) with hg
  have hgp : g (p : WittRingOfSource X om) = 0 := by
    simp only [hg, RingHom.comp_apply]
    rw [hrdker]; exact Ideal.mem_span_singleton_self _
  have hq : w' ^ (qq X) - w' ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_pow]
    haveI := Fintype.ofFinite X.k
    rw [show qq X = Fintype.card X.k from Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  rw [hφk, Ideal.mem_span_singleton] at hq
  obtain ⟨r, hr⟩ := hq
  have hx : (g w') ^ (qq X) - g w' = 0 := by
    rw [← map_pow, ← map_sub, hr, map_mul, hgp, zero_mul]
  have halg : IsAlgebraic X.k (g w') := by
    haveI := Fintype.ofFinite X.k
    refine ⟨Polynomial.X ^ (qq X) - Polynomial.X, ?_, ?_⟩
    · rw [show qq X = Fintype.card X.k from Nat.card_eq_fintype_card]
      exact FiniteField.X_pow_card_sub_X_ne_zero X.k Fintype.one_lt_card
    · simpa using hx
  exact hL.2.2 _ halg

theorem red_eval_ne_zero_of_isUnit_coeff (hom : IsAdditiveModMaximalIdeal om) (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hL : B.IsFunField X.k Kt) (htr : Transcendental X.k yt) (κ : ℕ)
    (D : Polynomial (Wkk X om (κ + 1))) (hD : ∃ j, IsUnit (D.coeff j)) :
    rd κ ((D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) ≠ 0 := by
  obtain ⟨-, hrdy, -⟩ := hG κ
  set f : Wkk X om (κ + 1) →+* Kt := (rd κ).comp (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))) with hf
  have e1 : rd κ ((D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) = (D.map f).eval yt := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hrdy, Polynomial.eval_map]
  rw [e1]
  have hl : D.map f ∈ Polynomial.lifts (algebraMap X.k Kt) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact red_algebraMap_mem_range_algebraMap X om Gt Kt yt Fs ht ist b rd act hu hom hG hL κ _
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 hl
  obtain ⟨j, hj⟩ := hD
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP
    have := congrArg (fun q => Polynomial.coeff q j) hP
    simp only [Polynomial.coeff_zero, Polynomial.coeff_map] at this
    exact (hj.map f).ne_zero this.symm
  rw [← hP, Polynomial.eval_map_algebraMap]
  intro h
  exact htr ⟨P, hP0, h⟩

end

end Hzk
end G
end PadicSections
