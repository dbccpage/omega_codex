import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClasses.Lift
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClasses.Torsion

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B PadicSections.G.ThetaVarieties

theorem TateMapOnPicardProof.bi : TateMapOnPicard := by
  intro p l _ k Ω _ _ _ hp hUm Fk _ _ M hM T Φ d η iJ hJ hOK ζ n _ ι Ψ hTl hlp
  haveI : IsAlgClosed k := hUm.2.1.isAlgClosed
  haveI : IsAlgClosed Ω := hUm.2.2.1
  have hM0 := hM
  obtain ⟨hF, hC, hLk⟩ := hM0
  obtain ⟨-, -, -, -, -, hdk1, -⟩ := ZarhinThetaJacobians.divisorBaseChange_base k Fk hF
  obtain ⟨-, -, -, -, -, hdΩ1, -⟩ := ZarhinThetaJacobians.divisorBaseChange_base Ω M.C.F hC.1.1
  have hDPk := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ k Fk hF
  have hDPΩ := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ Ω M.C.F hC.1.1
  obtain ⟨-, -, -, hL4, hL5, -, hL7⟩ := hLk
  have he : Function.Injective M.e := fun v w h => Subtype.ext
    (((hL4 v (M.e v)).1 rfl).symm.trans (by rw [h]; exact (hL4 w (M.e w)).1 rfl))
  have hdeg : ∀ D : HDiv k Fk, HDiv.deg (M.md D) = HDiv.deg D := ZarhinThetaJacobians.divisor_deg_mapDomain₂ hdk1 hdΩ1 M.e
  have hΛ := hJ.2.2.2.2.1
  let ρ : HDiv k Fk →+ M.C.Dv := Finsupp.mapDomain.addMonoidHom M.e
  let ρb : Pic k Fk →+ Pic Ω M.C.F :=
    QuotientAddGroup.map _ _ ρ (fun D hD => ZarhinThetaJacobians.mapDomain_mem_Prin M.j M.e hL7 D hD)
  have hρb : ∀ D, ρb (QuotientAddGroup.mk D) = QuotientAddGroup.mk (M.md D) := fun D => rfl
  have hρinj : Function.Injective ρb := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hρb, QuotientAddGroup.eq_zero_iff] at hx
    exact (QuotientAddGroup.eq_zero_iff _).2 (PrincipalDivisorModelDescent.principal_of_model_principal hUm M hM D hx)
  let κJ : ZarhinThetaJacobians.ThetaQuotientGroup T →+ Pic Ω M.C.F := QuotientAddGroup.lift T.Λ
    ((QuotientAddGroup.mk' (Prin Ω M.C.F)).comp ((B.DegreeZeroDivisors Ω M.C.F).subtype.comp iJ.toAddMonoidHom))
    (fun X hX => (QuotientAddGroup.eq_zero_iff _).2 ((hΛ X).1 hX))
  have hκJ : ∀ X, κJ (ZarhinThetaJacobians.cl T X) = QuotientAddGroup.mk (iJ X : M.C.Dv) := fun X => rfl
  have hκJinj : Function.Injective κJ := by
    rw [injective_iff_map_eq_zero]; intro y hy
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [show κJ (QuotientAddGroup.mk X) = _ from hκJ X, QuotientAddGroup.eq_zero_iff] at hy
    exact (QuotientAddGroup.eq_zero_iff _).2 ((hΛ X).2 hy)
  have hlift : ∀ v, ∃ (X : T.M) (D : HDiv k Fk), ZarhinThetaJacobians.cl T X = ι v ∧ (iJ X : M.C.Dv) = M.md D := by
    intro v
    obtain ⟨X₀, hX₀⟩ := QuotientAddGroup.mk_surjective (ι v)
    obtain ⟨j, hj⟩ := (hTl.2.1 (ι v)).1 ⟨v, rfl⟩
    have hnd : ¬ p ∣ l ^ j := fun hd =>
      hlp ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 (hp.dvd_of_dvd_pow hd)).symm
    have hXm : l ^ j • X₀ ∈ T.Λ := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, hX₀]; exact hj
    obtain ⟨D, hD⟩ := DivisorClassLift.lift JacobianConstruction.pc Products₂.dv hp hUm M.C hC M.e hL5 he T Φ d η iJ hJ
      M.C.g hOK X₀ (l ^ j) hnd hXm
    have hD0 : M.md D ∈ B.DegreeZeroDivisors Ω M.C.F := by
      have h1 := hDPΩ _ hD
      have h2 : HDiv.deg ((iJ X₀ : M.C.Dv) - Finsupp.mapDomain M.e D) =
          HDiv.deg (iJ X₀ : M.C.Dv) - HDiv.deg (Finsupp.mapDomain M.e D : M.C.Dv) :=
        (degHom Ω M.C.F).map_sub _ _
      have h3 : HDiv.deg (iJ X₀ : M.C.Dv) = 0 := AddMonoidHom.mem_ker.1 (iJ X₀).2
      apply AddMonoidHom.mem_ker.2
      change HDiv.deg (Finsupp.mapDomain M.e D : M.C.Dv) = 0
      linarith
    refine ⟨iJ.symm ⟨_, hD0⟩, D, ?_, by rw [AddEquiv.apply_symm_apply]⟩
    rw [← hX₀]
    apply hκJinj
    rw [hκJ, show κJ (QuotientAddGroup.mk X₀) = _ from hκJ X₀, AddEquiv.apply_symm_apply,
      QuotientAddGroup.eq, neg_add_eq_sub]
    exact hD
  have hsub : ∀ v, (κJ.comp ι) v ∈ ρb.range := by
    intro v; obtain ⟨X, D, h1, h2⟩ := hlift v
    exact ⟨QuotientAddGroup.mk D, by rw [hρb, AddMonoidHom.comp_apply, ← h1, hκJ, h2]⟩
  let κ : (n → ℚ_[l]) →+ Pic k Fk := (AddMonoidHom.ofInjective hρinj).symm.toAddMonoidHom.comp
    ((κJ.comp ι).codRestrict ρb.range hsub)
  have hκρ : ∀ v, ρb (κ v) = κJ (ι v) := by
    intro v
    have h := (AddMonoidHom.ofInjective hρinj).apply_symm_apply ((κJ.comp ι).codRestrict ρb.range hsub v)
    have h' := congrArg Subtype.val h
    simpa [κ] using h'
  have h4 : ∀ v (X : T.M) (D : HDiv k Fk), ZarhinThetaJacobians.cl T X = ι v → (iJ X : M.C.Dv) = M.md D →
      κ v = QuotientAddGroup.mk D := by
    intro v X D h1 h2; apply hρinj; rw [hκρ, hρb, ← h1, hκJ, h2]
  refine ⟨κ, ?_, ?_, ?_, h4⟩
  · ext x; constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨j, hj⟩ := (hTl.2.1 (ι v)).1 ⟨v, rfl⟩
      apply ZarhinThetaJacobians.mem_primaryComponent_of_pow_smul_eq_zero l _ j
      apply hρinj; rw [map_nsmul, hκρ, map_zero, ← map_nsmul, hj, map_zero]
    · intro hx
      obtain ⟨j, hj⟩ := ZarhinThetaJacobians.torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l x hx
      obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hj
      have hd : HDiv.deg D = 0 := by
        have h1 := hDPk _ hj
        have h2 : HDiv.deg (l ^ j • D) = (l ^ j : ℕ) • HDiv.deg D := map_nsmul (degHom k Fk) (l ^ j) D
        rw [h1, nsmul_eq_mul] at h2
        have hl0 : ((l ^ j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : l.Prime).ne_zero
        exact (mul_eq_zero.1 h2.symm).resolve_left hl0
      have hD0 : M.md D ∈ B.DegreeZeroDivisors Ω M.C.F :=
        AddMonoidHom.mem_ker.2 (by change HDiv.deg (M.md D) = 0; rw [hdeg, hd])
      have hXD : (iJ (iJ.symm ⟨_, hD0⟩) : M.C.Dv) = M.md D := by rw [AddEquiv.apply_symm_apply]
      have ht := (DivisorClassTorsion.tors hUm M hM T iJ hΛ _ D hXD (l ^ j)).2 hj
      obtain ⟨v, hv⟩ := (hTl.2.1 (ZarhinThetaJacobians.cl T (iJ.symm ⟨_, hD0⟩))).2 ⟨j, ht⟩
      exact ⟨v, h4 v _ D hv.symm hXD⟩
  · intro v; constructor
    · intro h; rw [← hTl.1]; apply hκJinj; rw [← hκρ, h, map_zero, map_zero]
    · intro h; apply hρinj; rw [hκρ, (hTl.1 v).2 h, map_zero, map_zero]
  · intro v; obtain ⟨X, D, h1, h2⟩ := hlift v; exact ⟨X, D, h1, h2, h4 v X D h1 h2⟩

end PadicSections.G.Mv
