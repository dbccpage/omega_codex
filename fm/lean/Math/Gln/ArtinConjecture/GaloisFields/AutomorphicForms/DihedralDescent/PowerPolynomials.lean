import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedHodgeTate
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentsExistUnique
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep IsRep)
open ArtinGalois.Fam
open ArtinGalois.Data (IndRep Cosets)

variable {B : Base} {D : Datum B} (A : F0 D)

theorem mem_gal_F_of_mem_gal_kF {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) : g ∈ Gal D.F :=
  IntermediateField.fixingSubgroup_antitone (le_sup_right : D.F ≤ D.kF) hg

theorem cc_one : A.cc 1 = 0 := ((A.hM 1).1 (one_mem _)).2

theorem cosets_kF_sup : Cosets D.kF (D.kF ⊔ A.M) A.t := by
  obtain ⟨h1, h2, h3⟩ := ArtinGaloisProofs.DescentMatchAlmostAll.cos' A
  refine ⟨fun a => ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K (h1 a), h2, fun g hg => ?_⟩
  obtain ⟨g0, hg0, hc, -⟩ := A.onto (A.cc g) 1 (Or.inl rfl)
  obtain ⟨a, ha⟩ := h3 g0 hg0
  have htK := ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K (h1 a)
  have hgF := mem_gal_F_of_mem_gal_kF hg
  have h0 : g0⁻¹ * g ∈ Gal A.M := by
    have hF := mem_gal_F_of_mem_gal_kF (ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hg0)
    refine (A.hM _).2 ⟨mul_mem (inv_mem hF) hgF, ?_⟩
    have e1 := A.cocyc g0⁻¹ (inv_mem hF) g0 hF
    rw [inv_mul_cancel, cc_one, hc] at e1
    rw [A.cocyc g0⁻¹ (inv_mem hF) g hgF]
    exact e1.symm
  have h0' : g0⁻¹ * g ∈ Gal (D.kF ⊔ A.M) :=
    (ArtinGaloisProofs.DescentMatchAlmostAll.gal_sup _ _).2 ⟨mul_mem (inv_mem (ArtinGaloisProofs.DescentMatchAlmostAll.mem_gal_kF_of_mem_gal_K hg0)) hg, h0⟩
  exact ⟨a, by simpa [mul_assoc] using mul_mem ha h0'⟩

theorem isRep_psiEta {η : A.Wax →* (Ql B.p)ˣ} (hc : Continuous fun g => (η g : Ql B.p)) :
    IsRep (D.kF ⊔ A.M) (A.psiEta η) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · simp only [F0.psiEta, A.rep.1 a ha b hb, ArtinGaloisProofs.DescentMatchAlmostAll.xi_mul A ha hb, map_mul, Units.val_mul, Units.coe_map]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Matrix.scalar_apply]
    ring
  · have hx : ContinuousOn A.xi (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) := continuous_ofAdd.comp_continuousOn A.isW.cont
    have hs : ContinuousOn (fun g => (Matrix.scalar (Fin 1)) (η (A.xi g) : Ql B.p)) (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
        split <;> first | exact hc.comp_continuousOn hx | exact continuousOn_const
    exact A.rep.2.mul hs

theorem indRep_pow {η : A.Wax →* (Ql B.p)ˣ} (hη : A.Ari η) {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (k : ℕ) :
    (IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) (g ^ k)).val = (IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val ^ k := by
  have hψ := isRep_psiEta A hη.1
  induction k with
  | zero => rw [pow_zero, pow_zero, ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ (cosets_kF_sup A) (one_mem _), ArtinGaloisProofs.InducedHodgeTateWeightStep.mat_one hψ (cosets_kF_sup A)]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ (cosets_kF_sup A) (mul_mem (pow_mem hg k) hg),
      ArtinGaloisProofs.InducedHodgeTateWeightStep.mat_mul hψ (cosets_kF_sup A) _ hg, ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ (cosets_kF_sup A) (pow_mem hg k),
      ArtinGaloisProofs.InducedHodgeTateWeightStep.val_indRep hψ (cosets_kF_sup A) hg]

theorem pol_pow {η : A.Wax →* (Ql B.p)ˣ} (hη : A.Ari η) {g : AbsGaloisRat} (hg : g ∈ Gal D.kF) (k : ℕ) :
    A.Pol η (g ^ k) = ((IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val ^ k).charpolyRev := by
  rw [F0.Pol, indRep_pow A hη hg]

theorem hp_inj {a b : Multiset ℂ} (h0 : (0 : ℂ) ∉ a) (h0' : (0 : ℂ) ∉ b) (h : hp B a = hp B b) : a = b := by
  have key : ∀ s : Multiset ℂ, (0 : ℂ) ∉ s → (hp B s).roots = (s.map B.iC.symm).map (·⁻¹) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp [hp]
    | cons z s ih =>
      intro hs
      rw [Multiset.mem_cons, not_or] at hs
      have hz : B.iC.symm z ≠ 0 := by simpa using Ne.symm hs.1
      have e : (1 - C (B.iC.symm z) * X : (Ql B.p)[X]) = C (-B.iC.symm z) * (X - C (B.iC.symm z)⁻¹) := by
        rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hz]
        simp [sub_eq_add_neg, add_comm]
      have hn : hp B s ≠ 0 := by
        refine Multiset.prod_ne_zero ?_
        simp only [Multiset.mem_map, not_exists, not_and]
        intro x _ h
        simpa using congrArg (Polynomial.eval 0) h
      have ec : hp B (z ::ₘ s) = C (-B.iC.symm z) * ((X - C (B.iC.symm z)⁻¹) * hp B s) := by
        simp only [hp, Multiset.map_cons, Multiset.prod_cons, e, mul_assoc]
      rw [ec, roots_C_mul _ (neg_ne_zero.2 hz), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hn), roots_X_sub_C, ih hs.2]
      simp
  have := congrArg Polynomial.roots h
  rw [key a h0, key b h0'] at this
  exact Multiset.map_injective B.iC.symm.injective (Multiset.map_injective inv_injective this)

theorem mem_span_of_cuspidal {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨h.2, h.1, Eventually.of_forall fun _ _ e => e⟩

theorem satAt_of_sat {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl K} {a : Multiset ℂ}
    (e : RamanujanSelberg.Sat w φ a) : SatAt w φ a :=
  ⟨φ, mem_span_of_cuspidal h, h.1.ne, e⟩

theorem sp_eq {K : Fld} [NumberField K] {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ')
    (e : ∀ᶠ w in cofinite, ∀ a a', RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a' → a = a') : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ' := by
  have half : ∀ {φ φ' : RamanujanSelberg.G K n → ℂ}, IsAlmostSphericalCuspForm φ → IsAlmostSphericalCuspForm φ' → (∀ᶠ w in cofinite, ∀ a a', RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a' → a = a') →
      ArtinGalois.Aut.SatakeSpan φ ≤ ArtinGalois.Aut.SatakeSpan φ' := by
    intro φ φ' h h' e
    refine Submodule.span_mono ?_
    rintro ψ ⟨-, hψ, hs⟩
    refine ⟨h'.2, hψ, ?_⟩
    filter_upwards [hs, e, h.2] with w h1 h2 ⟨a, ha⟩ a' ha'
    exact h1 a' (h2 a a' ha ha' ▸ ha)
  exact le_antisymm (half h h' e) (half h' h (e.mono fun w h a a' x y => (h a' a y x).symm))

end ArtinGaloisProofs.DescentsExistUnique
