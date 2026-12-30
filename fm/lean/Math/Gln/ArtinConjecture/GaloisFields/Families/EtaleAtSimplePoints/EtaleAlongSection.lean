import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.Section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam

section
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {b : Bse D c}
  {B' : Type} [CommRing B'] [Algebra b.A B'] {A2 : Type} [CommRing A2] {f2 : A2 →+* B'} {I : Ideal A2}
  {θ : bT D c →+* A2 ⧸ I} {e : List (bT D c × A2)} {s2 : bS D c →+* A2}

theorem fac (hC : C.FamilyComplexHypotheses) (hF : OccurringPointsClosed) (hs2 : ∀ s, f2 (s2 s) = algebraMap b.A B' (b.s s))
    (hb : SimplePointSectionHypotheses C θ e s2) (hI0 : ∀ x ∈ I, f2 x = 0)
    (Θb : b.X C →ₐ[b.A] B') (hΘb : ∀ t, Θb (Ideal.Quotient.mk _ (b.incl t)) = Ideal.Quotient.lift I f2 hI0 (θ t))
    (K : Type) [Field K] (z : B' ⊗[b.A] b.X C →+* K) (hz : z (Eel C b f2 e) ≠ 0) (w : B' ⊗[b.A] b.X C) :
    z w = z (Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (sig C b Θb w)) := by
  set iL := Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (A := B') (B := b.X C)
  obtain ⟨ψ, hψ1, hψ2, -⟩ := pt_fac hC hF hs2 hb K z hz
  have hψ : ∀ u, ψ u = z (iL (Ideal.Quotient.lift I f2 hI0 u)) := by
    intro u
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [hψ1, Ideal.Quotient.lift_mk]
  have hx : ∀ x : b.X C, z (Algebra.TensorProduct.includeRight x) = z (iL (Θb x)) := by
    intro x
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a t =>
      have e1 : (a ⊗ₜ[bS D c] t : b.T) = algebraMap b.A b.T a * b.incl t := by
        show _ = (a ⊗ₜ[bS D c] (1 : bT D c)) * ((1 : b.A) ⊗ₜ t)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e1, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      congr 1
      · show z (Algebra.TensorProduct.includeRight (algebraMap b.A (b.X C) a)) = z (iL (Θb (algebraMap b.A (b.X C) a)))
        rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]; rfl
      · rw [hΘb, ← hψ]
        have := congrArg (fun f => f t) hψ2
        exact this.symm
    | add u v hu hv => simp only [map_add, hu, hv]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul z' x =>
    have e1 : (z' ⊗ₜ[b.A] x : B' ⊗[b.A] b.X C) = iL z' * Algebra.TensorProduct.includeRight x := by
      show _ = (z' ⊗ₜ[b.A] (1 : b.X C)) * ((1 : B') ⊗ₜ x)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hl : sig C b Θb (iL z') = z' := by
      show sig C b Θb (z' ⊗ₜ 1) = z'
      rw [sig, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
    have hr : sig C b Θb (Algebra.TensorProduct.includeRight x) = Θb x := by
      show sig C b Θb (1 ⊗ₜ x) = _
      rw [sig, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [e1, map_mul, map_mul, hl, hr, map_mul, map_mul, hx]
  | add u v hu hv => simp only [map_add, hu, hv]

theorem sect_et (hC : C.FamilyComplexHypotheses) (hF : OccurringPointsClosed) (hs2 : ∀ s, f2 (s2 s) = algebraMap b.A B' (b.s s))
    (hb : SimplePointSectionHypotheses C θ e s2) (hI0 : ∀ x ∈ I, f2 x = 0)
    (hesum : (e.map fun p => (Ideal.Quotient.mk I) p.2 * θ p.1).sum = 1)
    (Θb : b.X C →ₐ[b.A] B') (hΘb : ∀ t, Θb (Ideal.Quotient.mk _ (b.incl t)) = Ideal.Quotient.lift I f2 hI0 (θ t))
    [IsReduced (B' ⊗[b.A] b.X C)] : Algebra.Etale B' (Localization.Away (Eel C b f2 e)) := by
  refine sect_etale' (sig C b Θb) _ (sig_E hI0 hesum Θb hΘb) fun K _ z hz w hw => ?_
  have := fac hC hF hs2 hb hI0 Θb hΘb K z hz w
  rw [hw, map_zero, map_zero] at this
  exact this

end
end ArtinGaloisProofs.f6_63v
