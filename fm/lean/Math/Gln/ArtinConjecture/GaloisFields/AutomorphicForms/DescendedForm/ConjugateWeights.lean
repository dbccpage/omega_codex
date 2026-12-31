import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.WeightStatement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.CoordinateImage
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.ArchimedeanUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.QuadraticStep

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescendedFormWeight
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam

theorem mul_app (g h : AbsGaloisRat) (x : Qb) : (g * h) x = g (h x) := rfl

theorem exists_aut {p : ℕ} [Fact p.Prime] (σ σ' : Qb →+* Ql p) : ∃ g : AbsGaloisRat, σ' = σ.comp (g : Qb →+* Qb) := by
  letI := σ.toAlgebra
  haveI : IsScalarTower ℚ Qb (Ql p) := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => by simp)
  let ψ : Qb →ₐ[ℚ] Ql p := σ'.toRatAlgHom
  refine ⟨AlgEquiv.ofBijective (ψ.restrictNormal' Qb) (Algebra.IsAlgebraic.algHom_bijective _), RingHom.ext fun x => ?_⟩
  exact (AlgHom.restrictNormal_commutes ψ Qb x).symm

theorem exists_lift {B : Base} {L : Fld} (e : L →+* ℂ) :
    ∃ σ : Qb →+* Ql B.p, (B.iC.toRingHom.comp σ).comp (algebraMap L Qb) = e := by
  letI := e.toAlgebra
  haveI : Algebra.IsAlgebraic L Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  let s : Qb →ₐ[L] ℂ := IsAlgClosed.lift
  refine ⟨B.iC.symm.toRingHom.comp s.toRingHom, RingHom.ext fun x => ?_⟩
  show B.iC (B.iC.symm (s (algebraMap L Qb x))) = e x
  rw [RingEquiv.apply_symm_apply]
  exact s.commutes x

variable {B : Base} {D : Datum B} (A : F0 D)

theorem isTotallyComplex_of_E_le {K : Fld} [NumberField K] (h : B.E ≤ K) : IsTotallyComplex K := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2
    (IsTotallyComplex.isComplex (w.comap (IntermediateField.inclusion h).toRingHom)) (hw.comap _)

theorem k_const (hI : AutomorphicInputs) (hH : CuspidalInduction.PHk) {η : A.Wax →* (Ql B.p)ˣ} (hη : A.Ari η)
    {k : (Qb →+* Ql B.p) → ℤ} (hk : CuspidalInduction.WtK A η k) {σ σ' : Qb →+* Ql B.p}
    (h : ∀ x ∈ D.kF ⊔ A.M, σ x = σ' x) : k σ = k σ' := by
  have := ArtinGaloisProofs.DescendedBaseChange.finiteDimensional_kF_sup_M A
  let _ : NumberField ↥(D.kF ⊔ A.M) := ⟨⟩
  have hE : B.E ≤ D.kF ⊔ A.M := le_sup_of_le_left le_sup_left
  have := isTotallyComplex_of_E_le (B := B) hE
  obtain ⟨χ, hχ, hp, -⟩ := hH hI B D A η hη k hk (D.kF ⊔ A.M) le_rfl
  have e : (B.iC.toRingHom.comp σ).comp (algebraMap ↥(D.kF ⊔ A.M) Qb) =
      (B.iC.toRingHom.comp σ').comp (algebraMap ↥(D.kF ⊔ A.M) Qb) :=
    RingHom.ext fun x => congrArg B.iC (h x x.2)
  have h1 := hp σ
  rw [e] at h1
  rcases ArtinGaloisProofs.CuspidalInduction.archimedean_parameter_unique_up_to_sign hI.smo χ hχ _ _ _ h1 (hp σ') with h2 | h2
  · simpa using h2
  · simpa using h2

theorem exists_small (τ : D.F →+* Ql B.p) {v : RamanujanSelberg.Pl D.F} (hv : v ∈ D.P) (hτ : Ind τ v) {σ : Qb →+* Ql B.p}
    (hE : ∀ x ∈ B.E, σ x = B.jp x) (hF : ∀ x : D.F, σ x = τ x) :
    ∃ a P, DworkFamily.St.Ind (σ.comp (A.t a : Qb →+* Qb)) P ∧ LieOverSamePlace A.Gv P A.Pv := by
  unfold Datum.P at hv
  rw [if_pos A.usesPlaceSet] at hv
  obtain ⟨w, ⟨Pa, hPa, hPa1, hPa2⟩, ⟨e, ⟨Pe, hPe, hPe1, hPe2⟩, he⟩, ⟨Pb, hPb, hPb1, hPb2⟩⟩ := hv
  have hkk : D.kk ≤ D.kF := D.hkk
  have hpp : (B.p : Zb) ∈ Pb := (ArtinGaloisProofs.F10_two.over_p_of_lies_vv (D := D) ⟨hPb, hPb2⟩).2
  have hab : LieOverSamePlace D.kF Pa Pb := hPa1.trans hPb1.symm
  have hpa : (B.p : Zb) ∈ Pa := by
    have h1 : (B.p : 𝓞 D.kF) ∈ Pb.under (𝓞 D.kF) := by simpa using hpp
    rw [← show Pa.under (𝓞 D.kF) = Pb.under (𝓞 D.kF) from hab] at h1
    simpa using h1
  haveI := hPa.isPrime
  obtain ⟨σa, hσa⟩ := AutomorphyLifting.KrasnerCrystalline.exInd (l := B.p) hPa hpa
  obtain ⟨g, hg⟩ := exists_aut σa σ
  have hσQ : DworkFamily.St.Ind σ (g⁻¹ • Pa) := fun x => by
    rw [Ideal.mem_inv_pointwise_smul_iff, hσa, hg]
    rfl
  set Q := g⁻¹ • Pa with hQdef
  have hQ : Q.IsMaximal := by
    rw [hQdef, Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
  haveI := hQ.isPrime
  have hQF : LieOverSamePlace D.F Pa Q := by
    show Pa.under (𝓞 D.F) = Q.under (𝓞 D.F)
    rw [hPa2]
    ext x
    rw [hτ x, ← hF, Ideal.under_def, Ideal.mem_comap, hσQ]
    rfl
  have hQE : LieOverSamePlace B.E Pa Q := by
    show Pa.under (𝓞 B.E) = Q.under (𝓞 B.E)
    have h1 : LieOverSamePlace B.E Pa Pe := ArtinGaloisProofs.F10_two.under_mono le_sup_left (hPa1.trans hPe1.symm)
    rw [show Pa.under (𝓞 B.E) = Pe.under (𝓞 B.E) from h1, hPe2]
    ext x
    rw [he x]
    rw [Ideal.under_def, Ideal.mem_comap, hσQ]
    show ‖B.jp ((x : B.E) : Qb)‖ < 1 ↔ _
    rw [← hE _ (x : B.E).2]
    rfl
  obtain ⟨h, hh, hhQ⟩ := CharactersWithLocalConditions.trans_primes D.F Pa Q hQF
  have hhkF : LieOverSamePlace D.kF Pa Q := by
    rcases ArtinGaloisProofs.F10_two.E_two (B := B) A.hc0 h with h1 | h1
    · rw [hhQ]
      exact (ArtinGaloisProofs.F10_two.smul_same (show h ∈ Gal D.kF from ArtinGaloisProofs.F10_two.mem_sup.2 ⟨h1, hh⟩) Pa).symm
    · exfalso
      have hm : ((A.c0⁻¹ * h) • Pa).IsMaximal := by
        rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
      refine ArtinGaloisProofs.F10_two.cc_moves (B := B) A.hc0 hm ?_ ?_
      · have : (A.c0⁻¹ * h) • (B.p : Zb) ∈ (A.c0⁻¹ * h) • Pa := Ideal.smul_mem_pointwise_smul_iff.2 hpa
        rwa [show (A.c0⁻¹ * h) • (B.p : Zb) = (B.p : Zb) from
          map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb _) B.p] at this
      · rw [← mul_smul, mul_inv_cancel_left, ← hhQ]
        exact (ArtinGaloisProofs.F10_two.smul_same h1 Pa).trans hQE
  have hQvv : Lies Q D.vv := ⟨hQ, (ArtinGaloisProofs.F10_two.under_mono hkk (hhkF.symm.trans hab)).trans hPb2⟩
  obtain ⟨P', hP', hP'Q, hP'v, -⟩ := A.small Q hQvv
  haveI := hP'.isPrime
  obtain ⟨u, hu, huQ⟩ := CharactersWithLocalConditions.trans_primes D.kF P' Q hP'Q.symm
  obtain ⟨a, ha⟩ := (ArtinGaloisProofs.DescendedBaseChange.cosets_kF_sup_M A).2.2 u hu
  refine ⟨a, (A.t a)⁻¹ • Q, fun x => ?_, ?_⟩
  · rw [Ideal.mem_inv_pointwise_smul_iff, hσQ]
    rfl
  · rw [huQ, ← mul_smul]
    refine Eq.trans ?_ hP'v
    exact ArtinGaloisProofs.F10_two.smul_same (ArtinGaloisProofs.F10_two.gal_anti A.hGv.2 ha) P'

theorem wt_count (χ : Arith D) {k : (Qb →+* Ql B.p) → ℤ}
    (hk : ∀ σ : Qb →+* Ql B.p, (∀ x ∈ B.E, σ x = B.jp x) → k σ = A.w σ -
      if ∃ P, DworkFamily.St.Ind σ P ∧ LieOverSamePlace A.Gv P A.Pv then (χ.m (σ.comp (algebraMap D.F Qb)) : ℤ) else 0)
    {τ : D.F →+* Ql B.p} {σ : Qb →+* Ql B.p} (hE : ∀ x ∈ B.E, σ x = B.jp x) (hF : ∀ x : D.F, σ x = τ x) :
    (Finset.univ.val.map fun a => ((2 * k (σ.comp (A.t a : Qb →+* Qb)), 0) : ℤ × ℂ)) = parOf (lamOf χ) τ := by
  set f : Fin B.p → ℤ := fun a => A.w (σ.comp (A.t a : Qb →+* Qb)) with hf
  set m : ℤ := (χ.m τ : ℤ) with hm
  set x0 : ℤ := -((B.b : ℤ) * B.κ) with hx0
  have hdist : Finset.univ.val.map f = ArtinGalois.Data.stepWeights B.b B.κ := A.dist σ hE
  have hκ : (B.κ : ℤ) ≠ 0 := by have := B.hκ; omega
  have hnd : (ArtinGalois.Data.stepWeights B.b B.κ).Nodup :=
    Multiset.Nodup.map (fun x y h => mul_right_cancel₀ hκ h) (Finset.Icc _ _).nodup
  have hinj : Function.Injective f := fun x y h =>
    Multiset.inj_on_of_nodup_map (hdist ▸ hnd) x (Finset.mem_univ x) y (Finset.mem_univ y) h
  have hK : ∀ a, A.t a ∈ Gal D.K := A.cos.1
  have key : ∀ a, k (σ.comp (A.t a : Qb →+* Qb)) = if f a = x0 then f a - m else f a := by
    intro a
    have hEa : ∀ x ∈ B.E, σ.comp (A.t a : Qb →+* Qb) x = B.jp x := fun x hx => by
      show σ (A.t a x) = _
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 (hK a) x (D.hEK hx)]
      exact hE x hx
    have hτa : (σ.comp (A.t a : Qb →+* Qb)).comp (algebraMap D.F Qb) = τ := RingHom.ext fun x => by
      show σ (A.t a (x : Qb)) = _
      rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 (hK a) x (D.hFK x.2)]
      exact hF x
    rw [hk _ hEa, hτa]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by obtain ⟨P, hP, hP'⟩ := h1; exact A.least _ P hP hP') h2
    · rcases eq_or_ne (χ.m τ) 0 with h0 | h0
      · simp [hm, h0, hf]
      · exfalso
        have : ∃ v ∈ D.P, Ind τ v := by
          by_contra hc
          exact h0 (χ.m0 τ fun v hv hi => hc ⟨v, hv, hi⟩)
        obtain ⟨v, hv, hi⟩ := this
        obtain ⟨a', P, hP, hP'⟩ := exists_small A τ hv hi hE hF
        have e : f a' = x0 := A.least _ P hP hP'
        exact h1 (hinj (h2.trans e.symm) ▸ ⟨P, hP, hP'⟩)
    · simp [hf]
  have L : (Finset.univ.val.map fun a => ((2 * k (σ.comp (A.t a : Qb →+* Qb)), 0) : ℤ × ℂ)) =
      (Finset.univ.val.map f).map fun x => ((2 * (if x = x0 then x - m else x), 0) : ℤ × ℂ) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => by rw [Function.comp_apply, key a]
  have hp := B.hp
  have R : (Finset.univ : Finset (Fin B.p)).val.map (fun i => ((B.b : ℤ) - i.val) * B.κ) = ArtinGalois.Data.stepWeights B.b B.κ := by
    unfold ArtinGalois.Data.stepWeights
    have e : (Finset.univ : Finset (Fin B.p)).val.map (fun i => (B.b : ℤ) - i.val) = (Finset.Icc (-(B.b : ℤ)) B.b).val := by
      have e2 : (Finset.univ : Finset (Fin B.p)).image (fun i => (B.b : ℤ) - i.val) = Finset.Icc (-(B.b : ℤ)) B.b := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · rintro ⟨i, rfl⟩
          have := i.2
          omega
        · intro h
          exact ⟨⟨((B.b : ℤ) - x).toNat, by omega⟩, by simp; omega⟩
      rw [← e2, Finset.image_val, Multiset.dedup_eq_self.2]
      exact Multiset.Nodup.map (fun i j h => Fin.ext (by simp at h; omega)) Finset.univ.nodup
    rw [← e, Multiset.map_map]
    rfl
  rw [L, hdist, ← R, Multiset.map_map]
  unfold parOf
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, and_true, mul_eq_mul_left_iff]
  left
  have hi : ((B.b : ℤ) - i.val) * B.κ = x0 ↔ i.val + 1 = D.N := by
    rw [hx0, ← neg_mul, mul_left_inj' hκ]
    show _ ↔ i.val + 1 = B.p
    have := i.2
    omega
  simp only [RegularWeightTuple.a, lamOf, basic]
  split_ifs with a1 a2 a2
  · ring
  · exact absurd (hi.1 a1) a2
  · exact absurd (hi.2 a2) a1
  · ring

end ArtinGaloisProofs.DescendedFormWeight
