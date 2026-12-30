import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.InducedHodgeTate
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.RankTwoSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.FixedTraces

set_option autoImplicit false
open scoped Classical Pointwise
open NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep IsRep qN)
open ArtinGalois.Data (IndRep Cosets)
open ArtinGaloisProofs.InducedHodgeTateWeightStep
noncomputable section
namespace ArtinGaloisProofs.DescentRationality

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun g hg =>
  (IntermediateField.mem_fixingSubgroup_iff k g).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff k' g).1 hg x (h hx)

theorem gal_sup {k k' : Fld} {g : AbsGaloisRat} (h : g ∈ Gal k) (h' : g ∈ Gal k') : g ∈ Gal (k ⊔ k') := by
  have : k ⊔ k' ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    sup_le ((IntermediateField.le_iff_le _ _).2 (Subgroup.zpowers_le.2 h))
      ((IntermediateField.le_iff_le _ _).2 (Subgroup.zpowers_le.2 h'))
  exact ((IntermediateField.le_iff_le _ _).1 this) (Subgroup.mem_zpowers g)

theorem frob_split {K L : Fld} [NumberField K] [NumberField L] (le : K ≤ L) {Q : Ideal Zb} [hQ : Q.IsMaximal]
    {y : AbsGaloisRat} (hy : y ∈ Gal L) {m : ℕ} (hm : ∀ x : Zb, y • x - x ^ (EllipticTateModule.normOfPlaceUnder K Q ^ m) ∈ Q) :
    ∃ F a, IsFrob L Q F ∧ (F ^ a)⁻¹ * y ∈ Ine Q ⊓ Gal L := by
  obtain ⟨F, hF⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := L) Q hQ
  have q1 : 1 < EllipticTateModule.normOfPlaceUnder K Q := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk K Q hQ)).2.2.1
  have e0 : EllipticTateModule.normOfPlaceUnder L Q = EllipticTateModule.normOfPlaceUnder K Q ^ AbelianSurfaceModularity.RankTwoSystemDeterminantField.fe K L Q := AbelianSurfaceModularity.RankTwoSystemDeterminantField.qP_eq_qP_pow_fe le hQ
  set d := AbelianSurfaceModularity.RankTwoSystemDeterminantField.fe K L Q
  have q2 : 1 < EllipticTateModule.normOfPlaceUnder L Q := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk L Q hQ)).2.2.1
  have d0 : 0 < d := Nat.pos_of_ne_zero fun h => by simp [e0, h] at q2
  refine ⟨F, m / d, hF, ?_⟩
  set z := (F ^ (m / d))⁻¹ * y with hz
  have zL : z ∈ Gal L := mul_mem (inv_mem (pow_mem hF.1 _)) hy
  have act : ∀ x : Zb, z • x - x ^ (EllipticTateModule.normOfPlaceUnder K Q ^ (m % d)) ∈ Q := fun x => by
    have hD : F ^ (m / d) ∈ DecompositionGroupAt Q := pow_mem (EtaleCohomologyTheory.Frob.frob_mem_dec hF) _
    have h1 : (F ^ (m / d)) • (z • x) = y • x := by rw [smul_smul, hz, mul_inv_cancel_left]
    have h2 := hm x
    have h3 := PolarisedDeformation.ke.frob_pow hF (m / d) (x ^ (EllipticTateModule.normOfPlaceUnder K Q ^ (m % d)))
    rw [← pow_mul] at h3
    change _ - x ^ (EllipticTateModule.normOfPlaceUnder K Q ^ (m % d) * EllipticTateModule.normOfPlaceUnder L Q ^ (m / d)) ∈ Q at h3
    rw [e0, ← pow_mul, ← pow_add, Nat.mod_add_div] at h3
    have h5 : (F ^ (m / d)) • (z • x - x ^ (EllipticTateModule.normOfPlaceUnder K Q ^ (m % d))) ∈ Q := by
      rw [smul_sub, h1]
      have := Q.sub_mem h2 h3
      rwa [sub_sub_sub_cancel_right] at this
    have h6 : (F ^ (m / d))⁻¹ • Q = Q := inv_mem hD
    have := Ideal.smul_mem_pointwise_smul (F ^ (m / d))⁻¹ _ _ h5
    rwa [inv_smul_smul, h6] at this
  rcases Nat.eq_zero_or_pos (m % d) with h0 | hr
  · refine Subgroup.mem_inf.2 ⟨fun x => ?_, zL⟩
    have := act x
    rw [h0, pow_zero, pow_one] at this
    exact this
  · exfalso
    have hle : EllipticTateModule.normOfPlaceUnder L Q ≤ EllipticTateModule.normOfPlaceUnder K Q ^ (m % d) := PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem zL act (Nat.one_lt_pow hr.ne' q1)
    rw [e0] at hle
    have := (Nat.pow_le_pow_iff_right q1).1 hle
    have := Nat.mod_lt m d0
    omega

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (η : A.Wax →* (Ql B.p)ˣ)

theorem M_le : A.M ≤ A.Mt := by
  have h : Gal A.Mt ≤ Gal A.M := fun g hg => (A.hM g).2 ⟨((A.hMt g).1 hg).1, ((A.hMt g).1 hg).2.1⟩
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.Mt, IntermediateField.mem_fixedField_iff]
  exact fun g hg => (IntermediateField.mem_fixingSubgroup_iff A.M g).1 (h hg) x hx

theorem kF_le : D.kF ≤ D.K := sup_le D.hEK D.hFK

theorem L_nf : NumberField ↥(D.kF ⊔ A.M) := by
  have := A.finiteDimensional_Mt
  have : FiniteDimensional ℚ D.K := D.nK.to_finiteDimensional
  have le : D.kF ⊔ A.M ≤ D.K ⊔ A.Mt := sup_le_sup (kF_le) (M_le A)
  exact { to_charZero := inferInstance,
          to_finiteDimensional := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
            (IntermediateField.inclusion le).injective }

theorem cos' : Cosets D.K (D.kF ⊔ A.M) A.t := by
  refine ⟨A.cos.1, fun a b h => A.cos.2.1 a b ?_, fun g hg => ?_⟩
  · exact gal_sup (mul_mem (inv_mem (A.cos.1 a)) (A.cos.1 b)) (gal_le le_sup_right h)
  · obtain ⟨a, ha⟩ := A.cos.2.2 g hg
    exact ⟨a, gal_le (sup_le_sup_right kF_le _) ha⟩

theorem psiEta_val (g : AbsGaloisRat) : (A.psiEta η g).val 0 0 = (A.ψ g).val 0 0 * η (A.xi g) := by
  simp [ArtinGalois.Fam.F0.psiEta, Matrix.mul_apply]

theorem psiEta_rep (hη : Continuous fun x => (η x : Ql B.p)) : IsRep (D.kF ⊔ A.M) (A.psiEta η) := by
  refine ⟨fun a ha b hb => Units.ext ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    show (A.psiEta η (a * b)).val 0 0 = (A.psiEta η a * A.psiEta η b).val 0 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, psiEta_val, psiEta_val, psiEta_val, psi_mul A.rep ha hb]
    have : A.xi (a * b) = A.xi a * A.xi b := by
      simp [ArtinGalois.Fam.F0.xi, A.isW.hom a ha b hb, ofAdd_add]
    rw [this, map_mul, Units.val_mul]
    ring
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    fin_cases i; fin_cases j
    show ContinuousOn (fun g => (A.psiEta η g).val 0 0) _
    simp only [psiEta_val]
    refine (continuousOn_pi.1 (continuousOn_pi.1 A.rep.2 0) 0).mul ?_
    exact hη.comp_continuousOn (continuous_ofAdd.comp_continuousOn A.isW.cont)

theorem psiEta_inertia {Q : Ideal Zb} (hQ : Q.IsMaximal) (hp : (B.p : Zb) ∉ Q) {g : AbsGaloisRat}
    (hg : g ∈ Ine Q ⊓ Gal (D.kF ⊔ A.M)) : (A.psiEta η g).val 0 0 = 1 := by
  have pv : (B.p : Zb) ∈ A.Pv := by
    have h : (B.p : 𝓞 D.kk) ∈ A.Pv.under (𝓞 D.kk) := A.hPv.2.symm ▸ D.hvv
    rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at h
  have ns : ∀ P' : Ideal Zb, (B.p : Zb) ∈ P' → ¬ ArtinGalois.Data.LieOverSamePlace A.Gv Q P' := fun P' hP' h => by
    refine hp ?_
    have : (B.p : 𝓞 A.Gv) ∈ P'.under (𝓞 A.Gv) := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hP'
    rw [← (show Q.under (𝓞 A.Gv) = P'.under (𝓞 A.Gv) from h), Ideal.under_def, Ideal.mem_comap, map_natCast] at this
    exact this
  have pc : (B.p : Zb) ∈ A.c0 • A.Pv := by
    have := Ideal.smul_mem_pointwise_smul A.c0 _ A.Pv pv
    rwa [show A.c0 • (B.p : Zb) = (B.p : Zb) from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb A.c0) B.p] at this
  have a0 : A.a g = 0 := A.isW.ram Q hQ (ns _ pv) (ns _ pc) g hg
  rw [psiEta_val, A.unrψ Q hQ hp g hg, ArtinGalois.Fam.F0.xi, a0]
  simp

theorem value_mem {E : Subfield (Ql B.p)} (hη : Continuous fun x => (η x : Ql B.p)) (hv : A.ContainsFrobeniusValues η E)
    {Q : Ideal Zb} [hQ : Q.IsMaximal] (hp : (B.p : Zb) ∉ Q) {f : AbsGaloisRat} (hf : IsFrob D.K Q f) {k : ℕ}
    (hk : f ^ k ∈ Gal (D.kF ⊔ A.M)) : (A.psiEta η (f ^ k)⁻¹).val 0 0 ∈ E := by
  have := L_nf A
  have hkF : FiniteDimensional ℚ D.kF :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (le_sup_left : D.kF ≤ D.kF ⊔ A.M)).toLinearMap
      (IntermediateField.inclusion (le_sup_left : D.kF ≤ D.kF ⊔ A.M)).injective
  have : NumberField D.kF := { to_charZero := inferInstance, to_finiteDimensional := hkF }
  have act : ∀ x : Zb, f ^ k • x - x ^ (EllipticTateModule.normOfPlaceUnder D.kF Q ^ (AbelianSurfaceModularity.RankTwoSystemDeterminantField.fe D.kF D.K Q * k)) ∈ Q := fun x => by
    have h := PolarisedDeformation.ke.frob_pow hf k x
    change _ - x ^ (EllipticTateModule.normOfPlaceUnder D.K Q ^ k) ∈ Q at h
    rwa [AbelianSurfaceModularity.RankTwoSystemDeterminantField.qP_eq_qP_pow_fe kF_le hQ, ← pow_mul] at h
  obtain ⟨F, a, hF, hz⟩ := frob_split le_sup_left hk act
  have hr := psiEta_rep A η hη
  have e : (f ^ k)⁻¹ = ((F ^ a)⁻¹ * f ^ k)⁻¹ * (F⁻¹) ^ a := by group
  have hi := inv_mem hz
  have hF' := inv_mem hF.1
  rw [e, psi_mul hr (Subgroup.mem_inf.1 hi).2 (pow_mem hF' a), psiEta_inertia A η hQ hp hi, one_mul]
  clear e hi hz
  induction a with
  | zero => rw [pow_zero, psi_one hr]; exact E.one_mem
  | succ a ih =>
    rw [pow_succ, psi_mul hr (pow_mem hF' a) hF']
    exact E.mul_mem ih (hv Q F hQ hp hF)

theorem trace_pow_mem {E : Subfield (Ql B.p)} (hη : Continuous fun x => (η x : Ql B.p)) (hv : A.ContainsFrobeniusValues η E)
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∉ P) {f : AbsGaloisRat} (hf : IsFrob D.K P f) (k : ℕ) :
    (((IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val) ^ k).trace ∈ E := by
  have hr := psiEta_rep A η hη
  have hc := cos' A
  have pow_eq : ∀ j : ℕ, mat A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹ ^ j =
      mat A.t (D.kF ⊔ A.M) (A.psiEta η) (f⁻¹ ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mat_one hr hc]
    | succ j ih => rw [pow_succ, pow_succ, ih, mat_mul hr hc _ (inv_mem hf.1)]
  rw [val_indRep hr hc (inv_mem hf.1), pow_eq]
  refine E.sum_mem fun a _ => ?_
  show mat A.t (D.kF ⊔ A.M) (A.psiEta η) (f⁻¹ ^ k) a a ∈ E
  simp only [mat]
  split_ifs with h
  swap
  · exact E.zero_mem
  set s := (A.t a)⁻¹ with hs
  have hfc := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj (inv_mem (A.cos.1 a)) hf
  rw [← hs] at hfc
  have e : s * f⁻¹ ^ k * A.t a = ((s * f * s⁻¹) ^ k)⁻¹ := by
    rw [conj_pow, hs, inv_pow]
    group
  have hm : (s • P).IsMaximal := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)
  rw [e] at h ⊢
  refine value_mem A η hη hv (fun hh => hp ?_) hfc (inv_mem_iff.1 h)
  have := Ideal.smul_mem_pointwise_smul s⁻¹ _ _ hh
  rwa [inv_smul_smul, show s⁻¹ • (B.p : Zb) = (B.p : Zb) from
    map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb s⁻¹) B.p] at this

end ArtinGaloisProofs.DescentRationality
