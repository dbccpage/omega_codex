import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.EtaleDescent
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63u
open ArtinGalois.Fam

section
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {b : Bse D c}
  {B' : Type} [CommRing B'] [Algebra b.A B'] {A2 : Type} [CommRing A2] {f2 : A2 →+* B'} {I : Ideal A2}
  {θ : bT D c →+* A2 ⧸ I} {e : List (bT D c × A2)} {s2 : bS D c →+* A2}

theorem dom_I0 [IsDomain B'] [Algebra.Etale b.A B'] (hC : C.FamilyComplexHypotheses) (hF : OccurringPointsClosed)
    (hs2 : ∀ s, f2 (s2 s) = algebraMap b.A B' (b.s s)) (hb : SectionHypotheses C θ e s2)
    (Kq : Type) [Field Kq] (z0 : B' ⊗[b.A] b.X C →+* Kq) (hz0 : z0 (Eel C b f2 e) ≠ 0)
    (Q : Ideal (b.X C)) [Q.IsPrime] (hQ : ∀ x, x ∈ Q → z0 (Algebra.TensorProduct.includeRight x) = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C)))) : ∀ x ∈ I, f2 x = 0 := by
  classical
  set κ := Algebra.TensorProduct.comm b.A B' (b.X C)
  have hir : (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom =
      (κ.symm.toRingEquiv.toRingHom).comp (algebraMap (b.X C) (b.X C ⊗[b.A] B')) := by
    refine RingHom.ext fun x => ?_
    show (1 : B') ⊗ₜ[b.A] x = κ.symm (algebraMap (b.X C) (b.X C ⊗[b.A] B') x)
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [AlgEquiv.eq_symm_apply]; rfl
  set 𝔓 := RingHom.ker (z0.comp κ.symm.toRingEquiv.toRingHom)
  haveI : 𝔓.IsPrime := RingHom.ker_isPrime _
  have hle : Q ≤ 𝔓.under (b.X C) := by
    intro x hx
    rw [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply]
    have := RingHom.congr_fun hir x
    simp only [RingHom.comp_apply] at this
    change z0 (κ.symm.toRingEquiv.toRingHom (algebraMap (b.X C) (b.X C ⊗[b.A] B') x)) = 0
    rw [← this]; exact hQ x hx
  obtain ⟨P0, hyp241, hP0, hP0Q⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := b.X C) (S := b.X C ⊗[b.A] B') (p := Q) (q := 𝔓.under (b.X C)) 𝔓 hle
  obtain ⟨K, _, z, hz⟩ := exists_point P0
  have hzE : (z.comp κ.toRingEquiv.toRingHom) (Eel C b f2 e) ≠ 0 := by
    intro h
    have h1 : κ (Eel C b f2 e) ∈ 𝔓 := hyp241 ((hz _).1 h)
    rw [RingHom.mem_ker, RingHom.comp_apply] at h1
    exact hz0 (by simpa using h1)
  obtain ⟨ψ, hψ, -, -⟩ := pt_fac hC hF hs2 hb K (z.comp κ.toRingEquiv.toRingHom) hzE
  set p0 := P0.comap (Algebra.TensorProduct.includeRight (R := b.A) (A := b.X C) (B := B')).toRingHom
  haveI : p0.IsPrime := Ideal.comap_isPrime _ _
  have hp0 : p0.under b.A = ⊥ := by
    refine le_bot_iff.1 fun a ha => ?_
    rw [Ideal.under, Ideal.mem_comap] at ha
    have h1 : Algebra.TensorProduct.includeLeft (R := b.A) (S := b.X C) (A := b.X C) (B := B')
        (algebraMap b.A (b.X C) a) ∈ P0 := by
      have : (Algebra.TensorProduct.includeRight (R := b.A) (A := b.X C) (B := B')).toRingHom (algebraMap b.A B' a) =
          Algebra.TensorProduct.includeLeft (R := b.A) (S := b.X C) (A := b.X C) (B := B') (algebraMap b.A (b.X C) a) := by
        show (1 : b.X C) ⊗ₜ[b.A] algebraMap b.A B' a = algebraMap b.A (b.X C) a ⊗ₜ[b.A] (1 : B')
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [← this]; exact ha
    have h2 : algebraMap b.A (b.X C) a ∈ Q := by
      rw [hP0Q.over]; exact h1
    have h3 : ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C))) a =
        ((Ideal.Quotient.mk Q).comp (algebraMap b.A (b.X C))) 0 := by
      rw [map_zero, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact h2
    rw [hinj h3]; exact Submodule.zero_mem _
  have hbot := fiber0 p0 hp0
  intro x hx
  have h1 : z (κ (Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (f2 x))) = 0 := by
    have := hψ x
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero] at this
    exact this.symm
  have h2 : f2 x ∈ p0 := by
    rw [Ideal.mem_comap]
    have : κ (Algebra.TensorProduct.includeLeft (R := b.A) (S := B') (f2 x)) =
        (Algebra.TensorProduct.includeRight (R := b.A) (A := b.X C) (B := B')).toRingHom (f2 x) := by
      show κ (f2 x ⊗ₜ 1) = 1 ⊗ₜ f2 x
      rw [Algebra.TensorProduct.comm_tmul]
    rw [← this]; exact (hz _).1 h1
  rw [hbot] at h2
  exact h2

end
end ArtinGaloisProofs.f6_63u
