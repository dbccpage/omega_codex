import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.ConjugateWeights
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Uniqueness

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedFormWeight
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open ArtinGalois.Fam.CuspidalInduction

variable {B : Base} {D : Datum B} (A : F0 D)

theorem main (hI : AutomorphicInputs) (h1 : CompositumCyclicOfDegreeP) (h2 : PHk) (h3 : NotInvariantOfWeights) (h4 : CuspidalInduction.InducedFormUnramifiedAwayFromP) {η : A.Wax →* (Ql B.p)ˣ}
    (hη : A.Ari η) {k : (Qb →+* Ql B.p) → ℤ} (hk : WtK A η k)
    (hk3 : ∀ g ∈ Gal D.kF, A.ω g = 1 → A.cc g ≠ 0 → ∃ τ, k (τ.comp (g : Qb →+* Qb)) ≠ k τ)
    {K : Fld} [NumberField K] (hK : A.Mid K) (hω : ∀ g ∈ Gal K, A.ω g = 1) :
    ∃ φ, A.IsDescE η K φ ∧ ∀ σ0 : Qb →+* Ql B.p,
      HasEmbeddingParameter ((B.iC.toRingHom.comp σ0).comp (algebraMap K Qb)) φ
        (Finset.univ.val.map fun a => ((2 * k (σ0.comp (A.t a : Qb →+* Qb)), 0) : ℤ × ℂ)) := by
  obtain ⟨hTC, hFD, hTCL, hKL, hML, hCyc, ⟨σ, hσK, hσL, hσkF, hσω, hσcc⟩, η', hη'⟩ := h1 B D A K hK hω
  let _ : NumberField ↥(K ⊔ A.Mt) := ⟨⟩
  have : IsTotallyComplex ↥(K ⊔ A.Mt) := hTCL
  obtain ⟨χ, hχ, hχE, hχW⟩ := h2 hI B D A η hη k hk (K ⊔ A.Mt) hML
  have hnc : ¬ IsGaloisConjugateForm σ χ χ := h3 hI.tw hI.smo B k (K ⊔ A.Mt) σ (fun x hx => hCyc.2.2.2.1 σ hσK x hx)
    (hk3 σ hσkF hσω hσcc) χ hχ hχE
  have hex := (hI.bc K (K ⊔ A.Mt) hKL B.p σ η' B.fp.out hCyc hσK hσL hη' 1 one_pos).2.2.2 χ hχ hnc
  rw [Nat.mul_one] at hex
  obtain ⟨φ, hφ, hAI⟩ := hex
  refine ⟨φ, ArtinGaloisProofs.DescentsExistUnique.descE_of_good A hη hK (h4 hI B D A η hη K hK hω _ rfl χ hχ hχW φ hφ hAI), fun σ0 => ?_⟩
  set e : K →+* ℂ := (B.iC.toRingHom.comp σ0).comp (algebraMap K Qb) with he
  have galF : ∀ g ∈ Gal K, g ∈ Gal D.F := fun g hg =>
    ArtinGaloisProofs.F10_two.gal_anti (le_trans le_sup_right hK.1.1) hg
  have galkF : ∀ g ∈ Gal K, g ∈ Gal D.kF := fun g hg => ArtinGaloisProofs.F10_two.gal_anti hK.1.1 hg
  have cos := ArtinGaloisProofs.DescendedBaseChange.cosets_kF_sup_M A
  have hp : ∀ i : Fin B.p, σ ^ i.val ∈ Gal K := fun i => pow_mem hσK _
  choose r hr using fun i : Fin B.p => cos.2.2 (σ ^ i.val) (galkF _ (hp i))
  have inM : ∀ g ∈ Gal K, g ∈ Gal (D.kF ⊔ A.M) ↔ A.cc g = 0 := fun g hg =>
    ⟨fun h => ((A.hM g).1 (ArtinGaloisProofs.F10_two.mem_sup.1 h).2).2,
      fun h => ArtinGaloisProofs.F10_two.mem_sup.2 ⟨galkF g hg, (A.hM g).2 ⟨galF g hg, h⟩⟩⟩
  have rinj : Function.Injective r := fun i j h => by
    have hm : (σ ^ i.val)⁻¹ * σ ^ j.val ∈ Gal (D.kF ⊔ A.M) := by
      have h5 := mul_mem (inv_mem (hr i)) (hr j)
      rw [h, show ((A.t (r j))⁻¹ * σ ^ i.val)⁻¹ * ((A.t (r j))⁻¹ * σ ^ j.val) = (σ ^ i.val)⁻¹ * σ ^ j.val by group] at h5
      exact h5
    have hz : (σ ^ i.val)⁻¹ * σ ^ j.val ∈ Gal K := mul_mem (inv_mem (hp i)) (hp j)
    have hc := A.cocyc _ (galF _ (hp i)) _ (galF _ hz)
    rw [mul_inv_cancel_left, (inM _ hz).1 hm, mul_zero, add_zero,
      (ArtinGaloisProofs.DescendedBaseChange.cc_pow A (galF _ hσK) hσω _).1, (ArtinGaloisProofs.DescendedBaseChange.cc_pow A (galF _ hσK) hσω _).1] at hc
    have := mul_right_cancel₀ hσcc hc
    have h6 := congrArg ZMod.val this
    rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at h6
    exact Fin.ext h6.symm
  have rbij : Function.Bijective r := Finite.injective_iff_bijective.1 rinj
  let em : Fin B.p → (↥(K ⊔ A.Mt) →+* ℂ) := fun i =>
    (B.iC.toRingHom.comp (σ0.comp ((σ ^ i.val : AbsGaloisRat) : Qb →+* Qb))).comp (algebraMap ↥(K ⊔ A.Mt) Qb)
  have emK : ∀ i, rs hKL (em i) = e := fun i => RingHom.ext fun x => by
    show B.iC (σ0 ((σ ^ i.val) (x : Qb))) = B.iC (σ0 (x : Qb))
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 (hp i) x x.2]
  have eminj : Function.Injective em := fun i j h => rinj <| by
    have hm : (σ ^ i.val)⁻¹ * σ ^ j.val ∈ Gal (K ⊔ A.Mt) := by
      refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
      have h5 : (σ ^ i.val) x = (σ ^ j.val) x :=
        σ0.injective (B.iC.injective (RingHom.congr_fun h (⟨x, hx⟩ : ↥(K ⊔ A.Mt))))
      rw [mul_app, ← h5, ← mul_app, inv_mul_cancel]
      rfl
    have hm' := ArtinGaloisProofs.F10_two.gal_anti hML hm
    refine cos.2.1 _ _ ?_
    rw [show (A.t (r i))⁻¹ * A.t (r j) =
      ((A.t (r i))⁻¹ * σ ^ i.val) * ((σ ^ i.val)⁻¹ * σ ^ j.val) * ((A.t (r j))⁻¹ * σ ^ j.val)⁻¹ by group]
    exact mul_mem (mul_mem (hr i) hm') (inv_mem (hr j))
  have emsurj : ∀ e', rs hKL e' = e → ∃ i, em i = e' := fun e' he' => by
    obtain ⟨σ', hσ'⟩ := exists_lift (B := B) e'
    obtain ⟨g, hg⟩ := exists_aut σ0 σ'
    subst hg
    have hgK : g ∈ Gal K := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      have h5 := RingHom.congr_fun he' ⟨x, hx⟩
      rw [← hσ'] at h5
      exact σ0.injective (B.iC.injective h5)
    obtain ⟨a, ha⟩ := cos.2.2 g (galkF g hgK)
    obtain ⟨i, rfl⟩ := rbij.2 a
    have hm : (σ ^ i.val)⁻¹ * g ∈ Gal (D.kF ⊔ A.M) := by
      have h5 := mul_mem (inv_mem (hr i)) ha
      rwa [show ((A.t (r i))⁻¹ * σ ^ i.val)⁻¹ * ((A.t (r i))⁻¹ * g) = (σ ^ i.val)⁻¹ * g by group] at h5
    have hz : (σ ^ i.val)⁻¹ * g ∈ Gal K := mul_mem (inv_mem (hp i)) hgK
    have hL : (σ ^ i.val)⁻¹ * g ∈ Gal (K ⊔ A.Mt) :=
      ArtinGaloisProofs.F10_two.mem_sup.2 ⟨hz, (A.hMt _).2 ⟨galF _ hz, (inM _ hz).1 hm, hω _ hz⟩⟩
    refine ⟨i, ?_⟩
    rw [← hσ']
    refine RingHom.ext fun x => ?_
    show B.iC (σ0 ((σ ^ i.val) (x : Qb))) = B.iC (σ0 (g (x : Qb)))
    have h5 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hL x x.2
    rw [mul_app] at h5
    conv_lhs => rw [← h5, ← mul_app, mul_inv_cancel]
    rfl
  let P : (↥(K ⊔ A.Mt) →+* ℂ) → Multiset (ℤ × ℂ) := fun e' => {((2 * k (exists_lift (B := B) e').choose, 0) : ℤ × ℂ)}
  have hP : ∀ e', rs hKL e' = e → HasEmbeddingParameter e' χ (P e') := fun e' _ => by
    have h5 := hχE (exists_lift (B := B) e').choose
    rwa [(exists_lift (B := B) e').choose_spec] at h5
  have hsum := (hI.loc K (K ⊔ A.Mt) hKL B.p σ η' B.fp.out hCyc hσK hσL hη' _).2 1 χ φ hχ hφ hAI e P hP
  have hS : ({e' | rs hKL e' = e} : Finset (↥(K ⊔ A.Mt) →+* ℂ)) = Finset.univ.image em := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨emsurj e', by rintro ⟨i, rfl⟩; exact emK i⟩
  rw [hS, Finset.sum_image fun i _ j _ h => eminj h] at hsum
  convert hsum using 1
  have e1 : ∀ i, P (em i) = {((2 * k (σ0.comp (A.t (r i) : Qb →+* Qb)), 0) : ℤ × ℂ)} := fun i => by
    show ({((2 * k (exists_lift (B := B) (em i)).choose, 0) : ℤ × ℂ)} : Multiset (ℤ × ℂ)) = _
    rw [k_const A hI h2 hη hk (σ := (exists_lift (B := B) (em i)).choose)
      (σ' := σ0.comp (A.t (r i) : Qb →+* Qb)) fun x hx => ?_]
    have h5 := RingHom.congr_fun (exists_lift (B := B) (em i)).choose_spec (⟨x, hML hx⟩ : ↥(K ⊔ A.Mt))
    refine (B.iC.injective h5).trans ?_
    show σ0 ((σ ^ i.val) x) = σ0 (A.t (r i) x)
    have h6 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hr i) x hx
    rw [mul_app] at h6
    conv_rhs => rw [← h6, ← mul_app, mul_inv_cancel]
    rfl
  have e2 : (Finset.univ.val.map fun a => ((2 * k (σ0.comp (A.t a : Qb →+* Qb)), 0) : ℤ × ℂ)) =
      ∑ a, {((2 * k (σ0.comp (A.t a : Qb →+* Qb)), 0) : ℤ × ℂ)} := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map _), Multiset.map_map]
    rfl
  rw [e2]
  exact (Fintype.sum_bijective r rbij _ _ e1).symm

end ArtinGaloisProofs.DescendedFormWeight
