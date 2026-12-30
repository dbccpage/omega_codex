import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.MinimalPrimes
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.MinimalPrimeLifting
open ArtinGalois.Fam ArtinGaloisProofs.PointUniqueness
open DworkFamily.St (Ql)

theorem qs4 : ArtinGalois.Fam.PointSeparation.EtaleAtApproximantPoint := by
  intro _ hH _ h13one _ B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hy _
  obtain ⟨hUp, -, hS, -⟩ := hH
  obtain ⟨H, C, rfl, hC, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  obtain ⟨d, hd⟩ := hC1
  obtain ⟨-, -, hμ, -, ⟨g, hg, -⟩, hinv⟩ := hy
  filter_upwards [hd, hg, hinv] with n hn hgn hinvn
  intro yn hOn Q _ hQ
  have h₁ := hn.1
  have hρ := h₁.2.2.1 f hf
  obtain ⟨Φ, ha, hi, hsurj⟩ := exists_Phi (sN (Zn n) f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply (Zn n) f hρ) (Zn n) hρ
  let bb := bN (sN (Zn n) f hρ) f hf h₁.1 h₁.2.1 (indexedMap_apply (Zn n) f hρ)
  have hmin : RingHom.ker Φ ∈ (bb.OccurringPointsIdeal C).minimalPrimes := ArtinGaloisProofs.AnchorFamilyExistence.min_of_good (C := C) hC hUp.f64 _ Φ
    (fun u v h => (Zn n).inj ((ha u).symm.trans (h.trans (ha v)))) (by
      have he : ((algebraMap (Zn n).Z (FractionRing (Zn n).Z)).comp Φ).comp bb.incl =
          (algebraMap (Zn n).Z (FractionRing (Zn n).Z)).comp ((Zn n).ρ.comp (prT D c n)) := RingHom.ext fun t => by
        exact congrArg (algebraMap (Zn n).Z (FractionRing (Zn n).Z)) (hi t)
      rw [he]
      exact h₁.2.2.2)
  have hXI : ∀ a ∈ bb.OccurringPointsIdeal C, Φ a = 0 := fun a ha => RingHom.mem_ker.1 (hmin.1.2 ha)
  let Φ' : bb.X C →+* (Zn n).Z := Ideal.Quotient.lift (bb.OccurringPointsIdeal C) Φ hXI
  have hΦ' : ∀ a, Φ' (Ideal.Quotient.mk _ a) = Φ a := fun a => Ideal.Quotient.lift_mk _ _ _
  let Q0 : Ideal (bb.X C) := RingHom.ker Φ'
  have hminimalPrime : Q0 ∈ minimalPrimes (bb.X C) := min_lift (bb.OccurringPointsIdeal C) Φ hXI hmin
  let ψ : bb.X C →+* Ql B.p := (yn.comp (algebraMap (Zn n).Z (Zn n).bar)).comp Φ'
  have hpt : bb.pt C ψ = (yn.comp (Zn n).bT).comp (prT D c n) := RingHom.ext fun t => by
    show yn (algebraMap _ _ (Φ' (Ideal.Quotient.mk _ (bb.incl t)))) = yn (algebraMap _ _ ((Zn n).ρ (prT D c n t)))
    rw [hΦ', hi]
  have hform : IsForm n χ (Fs n) := hgn.1
  have h71 := (hUp.f71 B D c H C hC).1 n χ (Fs n) (yn.comp (Zn n).bT) hμ hform
    (ArtinGaloisProofs.F8F_rec.sph_of_form hform) hOn.2
  have hsimp : C.Simple D.β (bb.pt C ψ) := by rw [hpt]; exact h71.1
  have hunob : C.IsUnobstructed₂ D.β (bb.pt C ψ) := by rw [hpt]; exact h71.2 𝓕.ok.2 hinvn
  obtain ⟨g0, hg0, hEt, -⟩ := hUp.f63 B D c H C hC bb (Ql B.p) ψ hsimp (Or.inl hunob)
  haveI := RingHom.ker_isPrime ψ
  have het : Algebra.IsEtaleAt bb.A (RingHom.ker ψ) :=
    ArtinGaloisProofs.FamilyInductionBase.isEtaleAt_of_away g0 hEt (RingHom.ker ψ) (by rwa [RingHom.mem_ker])
  have hminPrimeLe : Q0 ≤ RingHom.ker ψ := fun a ha => by
    rw [RingHom.mem_ker] at ha ⊢
    simp [ψ, ha]
  have hΦa : ∀ r, Φ' (algebraMap bb.A (bb.X C) r) = algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z r := fun r => by
    show Φ' (Ideal.Quotient.mk _ (algebraMap bb.A bb.T r)) = _
    rw [hΦ']
    exact ha r
  have hinj : Function.Injective ((Ideal.Quotient.mk Q0).comp (algebraMap bb.A (bb.X C))) := by
    intro u v huv
    simp only [RingHom.comp_apply, Ideal.Quotient.eq] at huv
    have h0 : Φ' (algebraMap bb.A (bb.X C) u - algebraMap bb.A (bb.X C) v) = 0 := huv
    rw [map_sub, hΦa, hΦa, sub_eq_zero] at h0
    exact (Zn n).inj h0
  have huniq := (h13one B D c H C hC bb (Ql B.p) ψ hsimp Q0 hminimalPrime hminPrimeLe hinj).1
  haveI := x_reduced C bb
  letI : Algebra bb.A (Zn n).Z := (Zn n).alg
  have hsurj' : Function.Surjective Φ' := fun z => by
    obtain ⟨a, rfl⟩ := hsurj z
    exact ⟨Ideal.Quotient.mk _ a, hΦ' a⟩
  have key : Algebra.IsEtaleAt bb.A Q :=
    ArtinGaloisProofs.FamilyInductionStep.etale_quot' (RingHom.ker ψ) Q0 huniq het Φ' hsurj' (fun a => RingHom.mem_ker.symm)
      (fun r => (hΦa r).symm) Q (fun a => by
        rw [hQ, RingHom.mem_ker, RingHom.mem_ker]
        rfl)
  exact key

end ArtinGaloisProofs.MinimalPrimeLifting
