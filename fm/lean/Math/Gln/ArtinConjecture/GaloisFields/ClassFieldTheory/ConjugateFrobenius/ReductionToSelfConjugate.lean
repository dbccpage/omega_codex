import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.SelfConjugatePrimes
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep Ql)

lemma cc_sq {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [hφ, hφ, star_star]

lemma cc_inv {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_right (cc_sq hc)

theorem primes_of (hA : IdealSelfConjugate) : ArtinGaloisProofs.RankOneReciprocity.N_Primes := by
  unfold ArtinGaloisProofs.RankOneReciprocity.N_Primes
  intro h0 B D A L hL hKt P f hP hp hf i j hij hx c hc
  rcases hA h0 B D A L hL hKt P f hP hp hf i j hij hx c hc with ⟨σ, hσ, e⟩ | ⟨⟨σ, hσ, e⟩, -⟩
  · left
    refine ⟨σ, hσ, ?_⟩
    rw [DworkFamily.St.DecompositionGroupAt, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, e, smul_inv_smul]
  · right
    refine ⟨σ, hσ, ?_⟩
    rw [DworkFamily.St.DecompositionGroupAt, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, e, smul_inv_smul]

theorem recip_of (hA : IdealSelfConjugate) : ArtinGaloisProofs.RankOneReciprocity.N_Recip := by
  unfold ArtinGaloisProofs.RankOneReciprocity.N_Recip
  intro h0 B D A L hL hKt P f hP hp hf i j hij hx c hc χ hχ hun
  have hf' : f ∈ Gal A.TildeCompositumField := ArtinGaloisProofs.F10_two.gal_anti hKt hf.1
  have hci := cc_inv hc
  have hcc := cc_sq hc
  have gmem : ∀ a : Fin B.p, (A.t a)⁻¹ * f * A.t a ∈ Gal (D.kF ⊔ A.M) := fun a =>
    ArtinGaloisProofs.F10_two.conj_G A hf' (A.cos.1 a)
  have cmem : ∀ {g : AbsGaloisRat}, g ∈ Gal (D.kF ⊔ A.M) → c * g * c ∈ Gal (D.kF ⊔ A.M) := fun {g} hg => by
    have := ArtinGaloisProofs.EmbeddingWeightRotation.conj_G A hc hg
    rwa [hci] at this
  have pw : ∀ a : Fin B.p, ActsAsPowerModIdeal ((A.t a)⁻¹ • P) (DworkFamily.St.qN L P) ((A.t a)⁻¹ * f * A.t a) := fun a => by
    have := powerCongruence_conj (R := P) (q := DworkFamily.St.qN L P) (g := f) hf.2 (A.t a)⁻¹
    rwa [inv_inv] at this
  have cpw : ∀ a : Fin B.p, ActsAsPowerModIdeal (c • ((A.t a)⁻¹ • P)) (DworkFamily.St.qN L P) (c * ((A.t a)⁻¹ * f * A.t a) * c) := fun a => by
    have := powerCongruence_conj (pw a) c
    rwa [hci] at this
  have mx : ∀ a : Fin B.p, ((A.t a)⁻¹ • P).IsMaximal := fun a => smul_max _ hP
  have cmx : ∀ a : Fin B.p, (c • ((A.t a)⁻¹ • P)).IsMaximal := fun a => smul_max _ (mx a)
  have np : ∀ a : Fin B.p, (B.p : Zb) ∉ (A.t a)⁻¹ • P := fun a => p_not_mem _ hp
  have cnp : ∀ a : Fin B.p, (B.p : Zb) ∉ c • ((A.t a)⁻¹ • P) := fun a => p_not_mem _ (np a)
  rcases hA h0 B D A L hL hKt P f hP hp hf i j hij hx c hc with ⟨σ, hσ, e⟩ | ⟨⟨σ, hσ, e⟩, ⟨τ, hτ, e'⟩⟩
  · have e1 := chi_eq hχ hun (mx i) (np i) (gmem i) (gmem j) (pw i) (pw j) hσ e
    have e2 := chi_eq hχ hun (cmx i) (cnp i) (cmem (gmem i)) (cmem (gmem j)) (cpw i) (cpw j) (cmem hσ)
      (by rw [mul_smul, mul_smul, ← mul_smul c c, hcc, one_smul, e])
    rw [e1, e2, mul_inv_cancel, mul_inv_cancel]
  · have e1 := chi_eq hχ hun (mx i) (np i) (gmem i) (cmem (gmem i)) (pw i) (cpw i) hσ e
    have e2 := chi_eq hχ hun (mx j) (np j) (gmem j) (cmem (gmem j)) (pw j) (cpw j) hτ e'
    rw [e1, e2]

end ArtinGaloisProofs.RamifiedPrimeReciprocity
