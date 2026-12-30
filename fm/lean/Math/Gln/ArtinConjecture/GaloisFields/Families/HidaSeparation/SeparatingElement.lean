import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.FiniteFibre
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.MinimalPrimeLifting
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem qs1 : ArtinGalois.Fam.PointSeparation.HeckeElementSeparatesFibre := by
  intro _ hH _ _ _ B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hy
  obtain ⟨hUp, -, hS, -⟩ := hH
  obtain ⟨H, C, rfl, hC, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  obtain ⟨l, -, hl⟩ := (hS B D c).2.1
  let bb : Bse D c :=
    { A := WeightIwasawaAlgebra D b.c', s := f.comp l,
      kind := Or.inr ⟨b, RingEquiv.refl _, f, hf, Or.inl fun u z h => by simp [(hl u z).1 h]⟩ }
  let x : WeightIwasawaAlgebra D b.c' →+* Ql B.p := y.comp Z.bB
  let y0 : bT D c →+* Ql B.p := y.comp (Z.bT.comp 𝓕.π)
  let S : Set (bT D c →+* Ql B.p) := {y' | C.OccursInDegree D.β y' ∧ ∀ u, y' (levelwiseAlgebraMap D c u) = x (f (l u))}
  have hfin : S.Finite := by
    haveI : Module.Finite bb.A (bb.X C) := ArtinGalois.Fam.heckeSupportFiniteOverBase_holds B D c H C hC bb
    refine ((fin_pts (X := bb.X C) (A := bb.A) x).image (bb.pt C)).subset ?_
    rintro y' ⟨hocc, hcomp⟩
    obtain ⟨Φ, ha, hi⟩ := ArtinGaloisProofs.F8F_rec.lift_base bb x y' (fun u => hcomp u)
    have hΦ : Φ.comp bb.incl = y' := RingHom.ext hi
    have hle : bb.OccurringPointsIdeal C ≤ RingHom.ker Φ := sInf_le ⟨Ql B.p, inferInstance, Φ, rfl, by rw [hΦ]; exact hocc⟩
    let ψ : bb.X C →+* Ql B.p := Ideal.Quotient.lift (bb.OccurringPointsIdeal C) Φ (fun a ha => RingHom.mem_ker.1 (hle ha))
    refine ⟨ψ, ?_, ?_⟩
    · refine RingHom.ext fun a => ?_
      show ψ (Ideal.Quotient.mk _ (algebraMap bb.A bb.T a)) = x a
      rw [Ideal.Quotient.lift_mk]
      exact ha a
    · refine RingHom.ext fun t => ?_
      show ψ (Ideal.Quotient.mk _ (bb.incl t)) = y' t
      rw [Ideal.Quotient.lift_mk]
      exact hi t
  let S' : Set (bT D c →+* Ql B.p) := S \ {y0}
  have hfin' : S'.Finite := hfin.sdiff
  have hne : ∀ y' ∈ S', ∃ t, y' t ≠ y0 t := fun y' hy' => by
    by_contra h
    push Not at h
    exact hy'.2 (RingHom.ext h)
  choose! T hT using hne
  let lst := hfin'.toFinset.toList
  let m := lst.length
  let tt : ℕ → bT D c := fun k => if h : k < m then T (lst.get ⟨k, h⟩) else 0
  obtain ⟨N, hN⟩ := ArtinGaloisProofs.JointCharacterSeparation.exists_nat_sep S' hfin' m (fun y' k => y' (tt k) - y0 (tt k)) (fun y' hy' => by
    have hmem : y' ∈ lst := by simp [lst, hy']
    obtain ⟨k, hk⟩ := List.mem_iff_get.1 hmem
    refine ⟨k, k.2, ?_⟩
    have e : tt k = T y' := by
      show (if h : (k : ℕ) < m then T (lst.get ⟨k, h⟩) else 0) = T y'
      rw [dif_pos k.2]
      exact congrArg T hk
    rw [e]
    exact sub_ne_zero.2 (hT y' hy'))
  refine ⟨∑ k ∈ Finset.range m, (N : bT D c) ^ k * tt k, ?_⟩
  intro y' hocc hcomp heq
  by_contra hne
  have hy'S : y' ∈ S' := ⟨⟨hocc, fun u => hcomp f hf u (l u) ((hl u (l u)).2 rfl)⟩, hne⟩
  apply hN y' hy'S
  have h1 : y' (∑ k ∈ Finset.range m, (N : bT D c) ^ k * tt k) - y0 (∑ k ∈ Finset.range m, (N : bT D c) ^ k * tt k) = 0 := by
    rw [heq]
    exact sub_self _
  rw [← h1, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, map_natCast]
  ring

end ArtinGaloisProofs.MinimalPrimeLifting
