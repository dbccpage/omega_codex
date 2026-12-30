import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.Points
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam

section
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (b : Bse D c)
  {B' : Type} [CommRing B'] [Algebra b.A B'] {A2 : Type} [CommRing A2] (f2 : A2 →+* B') {I : Ideal A2}
  (θ : bT D c →+* A2 ⧸ I) (e : List (bT D c × A2)) (s2 : bS D c →+* A2)

def Eel : B' ⊗[b.A] b.X C := (e.map fun p => Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (f2 p.2) *
  Algebra.TensorProduct.includeRight (Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl p.1))).sum

def sig (Θb : b.X C →ₐ[b.A] B') : B' ⊗[b.A] b.X C →ₐ[B'] B' :=
  Algebra.TensorProduct.lift (AlgHom.id B' B') Θb (fun _ _ => Commute.all _ _)

def SimplePointSectionHypotheses : Prop := ∀ (K : Type) [Field K] (yt : bT D c →+* K) (yb : A2 →+* K), yt.comp (levelwiseAlgebraMap D c) = yb.comp s2 →
  (e.map fun p => yb p.2 * yt p.1).sum ≠ 0 → (C.OccursInDegree D.β yt ↔ PointFactorsThroughQuotient θ yt yb) ∧ (PointFactorsThroughQuotient θ yt yb → C.Simple D.β yt)

variable {C b f2 θ e s2}

theorem pt_fac (hC : C.FamilyComplexHypotheses) (hF : OccurringPointsClosed) (hs2 : ∀ s, f2 (s2 s) = algebraMap b.A B' (b.s s))
    (hb : SimplePointSectionHypotheses C θ e s2) (K : Type) [Field K] (z : B' ⊗[b.A] b.X C →+* K) (hz : z (Eel C b f2 e) ≠ 0) :
    ∃ ψ : A2 ⧸ I →+* K, (∀ x, ψ (Ideal.Quotient.mk I x) = z (Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (f2 x))) ∧
      ψ.comp θ = b.pt C (z.comp (Algebra.TensorProduct.includeRight).toRingHom) ∧
      C.Simple D.β (b.pt C (z.comp (Algebra.TensorProduct.includeRight).toRingHom)) := by
  set iL := Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (A := B') (B := b.X C)
  have h1 : (b.pt C (z.comp (Algebra.TensorProduct.includeRight).toRingHom)).comp (levelwiseAlgebraMap D c) =
      (z.comp (iL.toRingHom.comp f2)).comp s2 := by
    refine RingHom.ext fun s => ?_
    show z (Algebra.TensorProduct.includeRight (Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl (levelwiseAlgebraMap D c s)))) = z (iL (f2 (s2 s)))
    rw [mk_incl_levelwiseAlgebraMap_eq, AlgHom.commutes, hs2, Algebra.TensorProduct.algebraMap_apply]; rfl
  have h2 : (e.map fun p => (z.comp (iL.toRingHom.comp f2)) p.2 *
      (b.pt C (z.comp (Algebra.TensorProduct.includeRight).toRingHom)) p.1).sum ≠ 0 := by
    convert hz using 1
    rw [Eel, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, map_mul, RingHom.comp_apply]; rfl
  have hocc : C.OccursInDegree D.β (b.pt C (z.comp (Algebra.TensorProduct.includeRight).toRingHom)) :=
    occurs_comp_incl_of_le_ker C hF hC b ((z.comp (Algebra.TensorProduct.includeRight).toRingHom).comp (Ideal.Quotient.mk (b.OccurringPointsIdeal C)))
      (fun u hu => by rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hu, map_zero])
  obtain ⟨ho, hsi⟩ := hb K _ _ h1 h2
  obtain ⟨ψ, hψ1, hψ2⟩ := ho.1 hocc
  exact ⟨ψ, fun x => congrArg (fun f => f x) hψ1, hψ2, hsi ⟨ψ, hψ1, hψ2⟩⟩

theorem theta_exists [IsDomain B'] (hC : C.FamilyComplexHypotheses) (hF : OccurringPointsClosed) (hI0 : ∀ x ∈ I, f2 x = 0)
    (hθS : θ.comp (levelwiseAlgebraMap D c) = (Ideal.Quotient.mk I).comp s2) (hs2 : ∀ s, f2 (s2 s) = algebraMap b.A B' (b.s s))
    (hesum : (e.map fun p => (Ideal.Quotient.mk I) p.2 * θ p.1).sum = 1) (hb : SimplePointSectionHypotheses C θ e s2) :
    ∃ Θb : b.X C →ₐ[b.A] B', ∀ t, Θb (Ideal.Quotient.mk _ (b.incl t)) = Ideal.Quotient.lift I f2 hI0 (θ t) := by
  classical
  set liftI := Ideal.Quotient.lift I f2 hI0 with hliftI
  set θ' : bT D c →+* B' := liftI.comp θ with hθ'
  have hθ'S : ∀ s, θ' (levelwiseAlgebraMap D c s) = algebraMap b.A B' (b.s s) := by
    intro s
    have := congrArg (fun f => f s) hθS
    simp only [RingHom.comp_apply] at this
    rw [hθ', RingHom.comp_apply, this, hliftI, Ideal.Quotient.lift_mk, hs2]
  letI : Algebra (bS D c) B' := ((algebraMap b.A B').comp b.s).toAlgebra
  haveI : IsScalarTower (bS D c) b.A B' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let gT : bT D c →ₐ[bS D c] B' := { θ' with commutes' := fun s => hθ'S s }
  let Θ : b.T →ₐ[b.A] B' := Algebra.TensorProduct.lift (Algebra.ofId b.A B') gT (fun _ _ => Commute.all _ _)
  have hΘr : ∀ t, Θ (b.incl t) = θ' t := by
    intro t
    show Θ ((1 : b.A) ⊗ₜ t) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hXI : ∀ u ∈ b.OccurringPointsIdeal C, Θ u = 0 := by
    intro u hu
    have hmem : RingHom.ker ((algebraMap B' (FractionRing B')).comp Θ.toRingHom) ∈
        {P | ∃ (L : Type) (_ : Field L) (y : b.T →+* L), RingHom.ker y = P ∧ C.OccursInDegree D.β (y.comp b.incl)} := by
      refine ⟨FractionRing B', inferInstance, _, rfl, ?_⟩
      have hyt : ((algebraMap B' (FractionRing B')).comp Θ.toRingHom).comp b.incl =
          (algebraMap B' (FractionRing B')).comp θ' := RingHom.ext fun t => by
        simp only [RingHom.comp_apply]; rw [← hΘr t]; rfl
      rw [hyt]
      refine ((hb (FractionRing B') _ ((algebraMap B' (FractionRing B')).comp f2) ?_ ?_).1).2 ?_
      · refine RingHom.ext fun s => ?_
        simp only [RingHom.comp_apply]
        rw [hθ'S, hs2]
      · have : (e.map fun p => ((algebraMap B' (FractionRing B')).comp f2) p.2 *
            ((algebraMap B' (FractionRing B')).comp θ') p.1).sum =
            (algebraMap B' (FractionRing B')) (liftI ((e.map fun p => (Ideal.Quotient.mk I) p.2 * θ p.1).sum)) := by
          rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
          congr 1; refine List.map_congr_left fun p _ => ?_
          simp [hθ', hliftI]
        rw [this, hesum, map_one, map_one]; exact one_ne_zero
      · exact ⟨(algebraMap B' (FractionRing B')).comp liftI, RingHom.ext fun x => by simp [hliftI], rfl⟩
    have := (Ideal.mem_sInf.1 hu) hmem
    rw [RingHom.mem_ker, RingHom.comp_apply] at this
    exact (IsFractionRing.injective B' (FractionRing B')) (by rw [map_zero]; exact this)
  exact ⟨Ideal.Quotient.liftₐ (b.OccurringPointsIdeal C) Θ hXI, fun t => hΘr t⟩

theorem sig_E (hI0 : ∀ x ∈ I, f2 x = 0) (hesum : (e.map fun p => (Ideal.Quotient.mk I) p.2 * θ p.1).sum = 1)
    (Θb : b.X C →ₐ[b.A] B') (hΘb : ∀ t, Θb (Ideal.Quotient.mk _ (b.incl t)) = Ideal.Quotient.lift I f2 hI0 (θ t)) :
    sig C b Θb (Eel C b f2 e) = 1 := by
  rw [Eel, map_list_sum, List.map_map, ← map_one (Ideal.Quotient.lift I f2 hI0), ← hesum, map_list_sum, List.map_map]
  congr 1; refine List.map_congr_left fun p _ => ?_
  show (sig C b Θb) ((f2 p.2) ⊗ₜ 1 * 1 ⊗ₜ _) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sig, Algebra.TensorProduct.lift_tmul, hΘb]
  simp

end
end ArtinGaloisProofs.f6_63v
