import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.HeckeStability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamResolution.CochainInclusion
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamCochainLeftInverse
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem heckeRel_unique {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D))
    (t : FiniteAdelicGL₁₁ D) {i : ℕ} {ω ω₁ ω₂ : Alt D V i} (h1 : IsHeckeImageCochain D U t ω ω₁) (h2 : IsHeckeImageCochain D U t ω ω₂) : ω₁ = ω₂ := by
  ext X x
  rw [h1 X x, h2 X x]

theorem exists_e {W H A : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H] [AddCommGroup A]
    [Module ℂ A] (P : Submodule ℂ W) (G : Submodule ℂ H) (ι : W →ₗ[ℂ] A) (cl : W → H)
    (hlin : ∀ v ∈ P, ∀ v' ∈ P, ∀ t : ℂ, cl (t • v + v') = t • cl v + cl v')
    (hinj : Set.InjOn cl P) (himg : cl '' P = G) : ∃ e : H →ₗ[ℂ] A, ∀ v ∈ P, e (cl v) = ι v := by
  have h0 : cl 0 = 0 := by
    have := hlin 0 P.zero_mem 0 P.zero_mem 1
    simpa using this
  let L : P →ₗ[ℂ] H :=
    { toFun := fun v => cl v
      map_add' := fun a b => by
        have := hlin a a.2 b b.2 1
        simpa using this
      map_smul' := fun c a => by
        have := hlin a a.2 0 P.zero_mem c
        simpa [h0] using this }
  have hL : Function.Injective L := fun a b h => Subtype.ext (hinj a.2 b.2 h)
  have hr : LinearMap.range L = G := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      rw [← SetLike.mem_coe, ← himg]
      exact ⟨a, a.2, rfl⟩
    · intro hy
      rw [← SetLike.mem_coe, ← himg] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨⟨a, ha⟩, rfl⟩
  let e0 : G →ₗ[ℂ] A := ι ∘ₗ P.subtype ∘ₗ (LinearEquiv.ofInjective L hL).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofEq G (LinearMap.range L) hr.symm).toLinearMap
  obtain ⟨e, he⟩ := LinearMap.exists_extend e0
  refine ⟨e, fun v hv => ?_⟩
  have hmem : cl v ∈ G := by rw [← SetLike.mem_coe, ← himg]; exact ⟨v, hv, rfl⟩
  have h1 : e (cl v) = e0 ⟨cl v, hmem⟩ := by rw [← he]; rfl
  rw [h1]
  have h2 : (LinearEquiv.ofEq G (LinearMap.range L) hr.symm) ⟨cl v, hmem⟩ =
      LinearEquiv.ofInjective L hL ⟨v, hv⟩ := Subtype.ext rfl
  simp only [e0, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, h2,
    LinearEquiv.symm_apply_apply, Submodule.subtype_apply]

theorem main : NaturalClassMapExists → DeRhamResolution → ChainG → ChainH → HarmonicCochainsAreClosedForms → CochainsGaloisStable → CochLow → CochainsHeckeStable → DeRhamGaloisHeckeComparison := by
  intro hRes hDR hCG hCH hHP hCoG hCL hCoH h3 B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hsph hreg hinv
    hsat hne i hi
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by have := beta_pos D; omega⟩
  obtain ⟨d, aug, hce, haug, hinj, eq_zero_of_refineMap_eq_zero_of_cocycle, hsq, hex, hacyc⟩ := hDR D j wt σ ρi hwt hext U Uw S hlev
  let R : LocallySymmetricDeRham.RepComplex ℂ (GL (Fin D.N) D.K) := ⟨fun n => Rep.of (DifferentialFormsRep D j ρi U n), d, hsq⟩
  obtain ⟨CL, hCL1, hCL2⟩ := hRes
  obtain ⟨hsurj, hlin, -, hexk⟩ := hCL1 _ (Rep.of (DiagonalInvariantFunctionsRep D U σ)) R aug hinj eq_zero_of_refineMap_eq_zero_of_cocycle hex hacyc
  let dd : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1) := fun n v => (d n).hom v
  have hce' : IsChevalleyEilenbergOnForms D j ρi U dd := hce
  obtain ⟨hle, hclosed, hmain⟩ := hHP h3 D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hne dd hce' (m + 1) hi
  let cl : Om D j ρi U (m + 1) → HcV D U σ (m + 1) := fun v => CL _ (Rep.of (DiagonalInvariantFunctionsRep D U σ)) R aug (m + 1) v
  have hHk : ∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), IsDoubleCosetHeckeOperator₃ D U σ t φ' →
      ∃ F : ∀ k, Om D j ρi U k →ₗ[ℂ] Om D j ρi U k, (∀ k (ω : Om D j ρi U k), IsHeckeImageCochain D U t (ω : Alt D V k) (F k ω : Alt D V k)) ∧
        ∀ v : Om D j ρi U (m + 1), (∀ γ, DifferentialFormsRep D j ρi U (m + 1) γ v = v) → dd (m + 1) v = 0 →
          cl (F (m + 1) v) = CohomologyEndomorphism₂ D U σ φ' (m + 1) (cl v) := by
    intro t φ' hφ
    obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hCH D j wt σ ρi hwt hext U Uw S hlev t φ' hφ
    refine ⟨F, hF1, fun v hv hdv => ?_⟩
    exact hCL2 (GL (Fin D.N) D.K) (GL (Fin D.N) D.K) (MonoidHom.id _) (Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Rep.of (DiagonalInvariantFunctionsRep D U σ)) φ'
      R R aug aug F hinj eq_zero_of_refineMap_eq_zero_of_cocycle hex hacyc hinj eq_zero_of_refineMap_eq_zero_of_cocycle hex hacyc (fun k γ v => hF2 k γ v) (fun k v => hF3 dd hce' k v)
      (fun x => hF4 _ haug x (aug.hom x).2 (aug.hom (φ'.hom x)).2) (m + 1) v hv hdv
  obtain ⟨hInjOn, hImg⟩ := hmain cl (hsurj (m + 1)) (hlin (m + 1))
    (by
      intro v hv hdv
      rw [show cl v = CL _ (Rep.of (DiagonalInvariantFunctionsRep D U σ)) R aug (m + 1) v from rfl, hexk m v hv hdv]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨m, u, rfl, hu, rfl⟩
      · rintro ⟨k, u, hk, hu, rfl⟩
        obtain rfl : k = m := by omega
        exact ⟨u, hu, rfl⟩)
    (by
      intro t φ' hφ v v' hv hdv hvv'
      obtain ⟨F, hF1, hF2⟩ := hHk t φ' hφ
      have : v' = F (m + 1) v := Subtype.ext (heckeRel_unique D U t hvv' (hF1 (m + 1) v))
      rw [this]
      exact hF2 v hv hdv)
  let P : Submodule ℂ (Om D j ρi U (m + 1)) := (HorizontalCochains D j ρi U (hn ▸ f.φ) (m + 1)).comap (Om D j ρi U (m + 1)).subtype
  have hcl : ∀ v ∈ P, (∀ γ, DifferentialFormsRep D j ρi U (m + 1) γ v = v) ∧ dd (m + 1) v = 0 := by
    intro v hv
    have := hclosed v v.2 (Submodule.mem_inf.1 hv).1
    exact ⟨this.2, this.1⟩
  obtain ⟨e, he⟩ := exists_e P (GeneralisedHeckeEigenspace₂ D U σ S A (m + 1)) (Om D j ρi U (m + 1)).subtype cl
    (fun v hv v' hv' t => hlin (m + 1) v v' t (hcl v hv).1 (hcl v hv).2 (hcl v' hv').1 (hcl v' hv').2) hInjOn hImg
  have hGE : ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A (m + 1), ∃ v ∈ P, cl v = x := by
    intro x hx
    rw [← SetLike.mem_coe, ← hImg] at hx
    exact hx
  have hinGE : ∀ v ∈ P, cl v ∈ GeneralisedHeckeEigenspace₂ D U σ S A (m + 1) := by
    intro v hv
    rw [← SetLike.mem_coe, ← hImg]
    exact ⟨v, hv, rfl⟩
  have hsub : e '' (GeneralisedHeckeEigenspace₂ D U σ S A (m + 1) : Set (HcV D U σ (m + 1))) ⊆
      (Coch D j ρi U (hn ▸ f.φ) (m + 1) : Set (Alt D V (m + 1))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hGE x hx
    rw [he v hv]
    exact (Submodule.mem_inf.1 hv).1
  refine ⟨e, ?_, hsub, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨v, hv, rfl⟩ := hGE x hx
    obtain ⟨w, hw, rfl⟩ := hGE y hy
    rw [he v hv, he w hw] at hxy
    rw [Subtype.ext hxy]
  · intro hβ
    refine subset_antisymm hsub fun c hc => ?_
    have hcO : c ∈ Om D j ρi U (m + 1) := hle hc
    have h0 : Coch D j ρi U (hn ▸ f.φ) m = ⊥ :=
      hCL h3 D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hne m (by omega)
    have hc1 : c ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) (m + 1) := coch_succ_le_coch1_of_eq_bot D j ρi U _ m h0 hc
    exact ⟨cl ⟨c, hcO⟩, hinGE ⟨c, hcO⟩ hc1, he ⟨c, hcO⟩ hc1⟩
  · intro t φ' hS hφ x hx
    obtain ⟨v, hv, rfl⟩ := hGE x hx
    obtain ⟨F, hF1, hF2⟩ := hHk t φ' hφ
    have hFv : (F (m + 1) v : Alt D V (m + 1)) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) (m + 1) :=
      hCoH D j wt σ ρi hwt hext U Uw S f hn hlev hsph t hS (m + 1) v (F (m + 1) v) hv (F (m + 1) v).2 (hF1 (m + 1) v)
    rw [← hF2 v (hcl v hv).1 (hcl v hv).2]
    refine ⟨hinGE _ hFv, ?_⟩
    rw [he _ hFv, he v hv]
    exact hF1 (m + 1) v
  · intro g α Ah J ψ hgd gK a hga x hx
    obtain ⟨v, hv, rfl⟩ := hGE x hx
    obtain ⟨hOm, hchG, hLT, haugG⟩ := hCG D j wt σ ρi hwt hext U Uw S hlev g α Ah J ψ hgd gK a hga
    let FG : ∀ k, Om D j ρi U k →ₗ[ℂ] Om D j ρi U k := fun k => (GaloisActionOnCochains D k gK (AhA D g a) J).restrict (hOm k)
    have hnat : cl (FG (m + 1) v) = (groupCohomology.map α ψ (m + 1)).hom (cl v) :=
      hCL2 (GL (Fin D.N) D.K) (GL (Fin D.N) D.K) α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ψ
        R R aug aug FG hinj eq_zero_of_refineMap_eq_zero_of_cocycle hex hacyc hinj eq_zero_of_refineMap_eq_zero_of_cocycle hex hacyc
        (fun k γ w => Subtype.ext (hLT k γ w))
        (fun k w => Subtype.ext (hchG dd hce' k w (hOm k w w.2)))
        (fun y => Subtype.ext (haugG _ haug y).symm) (m + 1) v (hcl v hv).1 (hcl v hv).2
    have hFv : (FG (m + 1) v : Alt D V (m + 1)) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) (m + 1) :=
      (hCoG D j wt σ ρi hwt hext U Uw S f hn hlev hsph hinv g α Ah J ψ hgd gK a hga (m + 1)).2 v hv
    rw [← hnat]
    refine ⟨hinGE _ hFv, ?_⟩
    rw [he _ hFv, he v hv]
    rfl

end ArtinGaloisProofs.DeRhamCochainLeftInverse
