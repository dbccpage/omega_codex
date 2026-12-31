import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.SmallElements
set_option autoImplicit false
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly IsLocalRing Filter

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)
variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)

theorem continuousOn_axisCharacterValue : ContinuousOn (axisCharacterValue A) (Gal (D.kF ⊔ A.M) : Set AbsGaloisRat) := by
  have h := A.rep.2
  have hc : Continuous fun M : Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql B.p) => M 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  exact hc.comp_continuousOn h

include f in
theorem eventually_monomialCocycle_eq_axisCharacterValue (j : ZMod B.p) (t : S.GK) :
    ∀ᶠ t' : S.GK in 𝓝 t, ((monomialCocycle₂ A k hk hv j (t' : 𝔾 B.p) : k.O) : DworkFamily.St.Ql B.p) =
      axisCharacterValue A ((tj A (S.act t j))⁻¹ * toAbsoluteGalois B.p t' * tj A j) := by
  have hopen : IsOpen {t' : S.GK | (t : 𝔾 B.p)⁻¹ * t' ∈ S.K1} :=
    S.K1.isOpen.preimage (continuous_const.mul continuous_subtype_val)
  have hmem : t ∈ {t' : S.GK | (t : 𝔾 B.p)⁻¹ * t' ∈ S.K1} := by
    simp only [Set.mem_ofPred_eq, inv_mul_cancel]; exact one_mem _
  filter_upwards [hopen.mem_nhds hmem] with t' ht'
  have hu : (t : 𝔾 B.p)⁻¹ * t' ∈ S.K1 := ht'
  have he : (t' : 𝔾 B.p) = t * ((t : 𝔾 B.p)⁻¹ * t') := by group
  have hact : S.act t' j = S.act t j := by
    rw [he, act_mul (S.K_le_F t.2) (S.K_le_F (K1_facts hu).1), act_K1 hu]
  rw [monomialCocycle_of_mem A k hk hv (toGQ_mem_gal_of_mem A f t'.2), coe_axisCharacterUnit, kq, ← act_eq A f t'.2, hact]

include f in
theorem isCont_monomialCocycle (j : ZMod B.p) : IsCont k.O fun g : S.GK => (monomialCocycle₂ A k hk hv j g : k.O) := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n t => ?_⟩
  obtain ⟨ε, hε, hsmall⟩ := exists_small k hk n
  set Fm : S.GK → AbsGaloisRat := fun t' => (tj A (S.act t j))⁻¹ * toAbsoluteGalois B.p t' * tj A j with hFm
  have hFc : Continuous Fm :=
    (continuous_const.mul ((toAbsoluteGalois B.p).continuous.comp continuous_subtype_val)).mul continuous_const
  have hH : ∀ᶠ t' in 𝓝 t, Fm t' ∈ Gal (D.kF ⊔ A.M) := by
    have hopen : IsOpen {t' : S.GK | (t : 𝔾 B.p)⁻¹ * t' ∈ S.K1} :=
      S.K1.isOpen.preimage (continuous_const.mul continuous_subtype_val)
    have hmem : t ∈ {t' : S.GK | (t : 𝔾 B.p)⁻¹ * t' ∈ S.K1} := by
      simp only [Set.mem_ofPred_eq, inv_mul_cancel]; exact one_mem _
    filter_upwards [hopen.mem_nhds hmem] with t' ht'
    have hu : (t : 𝔾 B.p)⁻¹ * t' ∈ S.K1 := ht'
    have he : (t' : 𝔾 B.p) = t * ((t : 𝔾 B.p)⁻¹ * t') := by group
    have hact : S.act t' j = S.act t j := by
      rw [he, act_mul (S.K_le_F t.2) (S.K_le_F (K1_facts hu).1), act_K1 hu]
    have := kq_mem_gal_sup A (toGQ_mem_gal_of_mem A f t'.2) j
    rw [kq, ← act_eq A f t'.2, hact] at this
    exact this
  have hT : Tendsto (fun t' => axisCharacterValue A (Fm t')) (𝓝 t) (𝓝 (axisCharacterValue A (Fm t))) :=
    ((continuousOn_axisCharacterValue A) (Fm t) hH.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hFc.tendsto t, hH⟩)
  have hd := Metric.tendsto_nhds.1 hT ε hε
  filter_upwards [hd, eventually_monomialCocycle_eq_axisCharacterValue A f k hk hv j t] with t' h1 h2
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, smul_eq_mul, Ideal.mul_top]
  apply hsmall
  rw [AddSubgroupClass.coe_sub, h2, (eventually_monomialCocycle_eq_axisCharacterValue A f k hk hv j t).self_of_nhds, ← dist_eq_norm]
  exact h1

end ArtinGaloisProofs.rk_ax
