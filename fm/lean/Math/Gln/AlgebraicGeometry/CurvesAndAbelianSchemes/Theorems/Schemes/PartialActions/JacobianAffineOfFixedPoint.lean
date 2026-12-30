import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.GlobalSectionsFlatBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.PartialAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianFixedPointOfAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.PartialActions.JacobianFaithfulnessOnJets
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianAffineOfFaithfulRepresentation
section
namespace FermatProofs.S_IsLocalRing_moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective

set_option autoImplicit false

theorem solution
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R S))) (k : ℕ) :
    Module.Finite R (S ⧸ IsLocalRing.maximalIdeal S ^ k) := by
  classical
  set 𝔪 : Ideal S := IsLocalRing.maximalIdeal S with h𝔪

  have hlift : ∀ a : S, ∃ r : R, a - algebraMap R S r ∈ 𝔪 := fun a => by
    obtain ⟨ρ, hρ⟩ := hres (IsLocalRing.residue S a)
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective ρ
    rw [IsLocalRing.ResidueField.map_residue] at hρ
    exact ⟨r, Ideal.Quotient.eq.mp hρ.symm⟩
  induction k with
  | zero =>
    haveI : Subsingleton (S ⧸ 𝔪 ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    exact Module.Finite.of_surjective (Algebra.linearMap R (S ⧸ 𝔪 ^ 0)) fun q => ⟨0, Subsingleton.elim _ _⟩
  | succ k ih =>
    have hle : 𝔪 ^ (k + 1) ≤ 𝔪 ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    let π : (S ⧸ 𝔪 ^ (k + 1)) →ₐ[R] (S ⧸ 𝔪 ^ k) := Ideal.Quotient.factorₐ R hle
    have hπ : ∀ s : S, π (Ideal.Quotient.mk (𝔪 ^ (k + 1)) s) = Ideal.Quotient.mk (𝔪 ^ k) s := fun s => rfl
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker π.toLinearMap ?_ ?_
    · have hsurjπ : Function.Surjective π.toLinearMap := fun q => by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact ⟨Ideal.Quotient.mk _ s, hπ s⟩
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurjπ]
      exact Module.finite_def.mp ih
    · rw [top_inf_eq]
      obtain ⟨G, hG⟩ := IsNoetherian.noetherian (𝔪 ^ k)
      have hker : LinearMap.ker π.toLinearMap =
          Submodule.span R ((Ideal.Quotient.mk (𝔪 ^ (k + 1))) '' (G : Set S)) := by
        apply le_antisymm
        · intro q hq
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hs : s ∈ 𝔪 ^ k := by
            rw [LinearMap.mem_ker] at hq
            change π (Ideal.Quotient.mk (𝔪 ^ (k + 1)) s) = 0 at hq
            rw [hπ] at hq
            exact Ideal.Quotient.eq_zero_iff_mem.mp hq
          clear hq
          rw [← hG] at hs
          induction hs using Submodule.span_induction with
          | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
          | smul a x hx ihx =>
            obtain ⟨r, hr⟩ := hlift a
            have hx' : x ∈ 𝔪 ^ k := hG ▸ hx
            have hm : (a - algebraMap R S r) * x ∈ 𝔪 ^ (k + 1) := by
              rw [pow_succ']
              exact Ideal.mul_mem_mul hr hx'
            have hsplit : Ideal.Quotient.mk (𝔪 ^ (k + 1)) (a • x) = r • Ideal.Quotient.mk (𝔪 ^ (k + 1)) x := by
              rw [smul_eq_mul, show a * x = algebraMap R S r * x + (a - algebraMap R S r) * x by ring, map_add,
                Ideal.Quotient.eq_zero_iff_mem.mpr hm, add_zero, map_mul, Algebra.smul_def,
                ← Ideal.Quotient.mk_algebraMap]
            rw [hsplit]
            exact Submodule.smul_mem _ r ihx
        · rw [Submodule.span_le]
          rintro _ ⟨g, hg, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          change π (Ideal.Quotient.mk (𝔪 ^ (k + 1)) g) = 0
          rw [hπ]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hG ▸ Submodule.subset_span hg)
      rw [hker]
      exact Submodule.fg_span ((G.finite_toSet).image _)
end S_IsLocalRing_moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective
end FermatProofs
end
section

set_option autoImplicit false

theorem IsLocalRing.moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective
    {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap R S))) (k : ℕ) :
    Module.Finite R (S ⧸ IsLocalRing.maximalIdeal S ^ k) := by p2m_exact_reverting @_root_.FermatProofs.S_IsLocalRing_moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq.AlgebraicGeometry TensorProduct"
open Topology

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Hom.liftQuotient_comp IsOpenImmersion.lift Surjective Scheme.Hom Spec Scheme.Hom.id_appTop Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Spec.map_surjective IsOpenImmersion Spec.map_base Scheme.Hom.comp_appTop Spec.map_injective Spec.map_id IsOpenImmersion.lift_fac Scheme.Hom.comp_apply Scheme.ΓSpecIso AffineScheme isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat"
namespace InfinitesimallyConstant
p2m_open "AlgebraicGeometry"

section OnePoint

variable {k : Type u} [Field k]

theorem fst_injective_of_section {X S : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (s : S ⟶ Spec (CommRingCat.of k)) (σ : Spec (CommRingCat.of k) ⟶ S) (hσ : σ ≫ s = 𝟙 _)
    [Subsingleton ↥S] : Function.Injective (pullback.fst x s) := by
  haveI : Surjective σ := ⟨Function.surjective_to_subsingleton _⟩
  haveI : IsIso (σ ≫ s) := by rw [hσ]; infer_instance
  let π : pullback (pullback.snd x s) σ ⟶ pullback x s := pullback.fst (pullback.snd x s) σ
  have key : π ≫ pullback.fst x s =
      (pullbackLeftPullbackSndIso x s σ).hom ≫ pullback.fst x (σ ≫ s) :=
    (pullbackLeftPullbackSndIso_hom_fst x s σ).symm
  have hinj : Function.Injective (π ≫ pullback.fst x s) := by
    rw [key]
    exact (pullback.fst x (σ ≫ s)).injective.comp (pullbackLeftPullbackSndIso x s σ).hom.injective
  intro z₁ z₂ h
  obtain ⟨w₁, rfl⟩ := π.surjective z₁
  obtain ⟨w₂, rfl⟩ := π.surjective z₂
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at h
  rw [hinj h]

theorem subsingleton_primeSpectrum_quotient (O : Type u) [CommRing O] [IsLocalRing O] (n : ℕ) :
    Subsingleton (PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n)) := by
  have hcomap : ∀ Q : PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n),
      Q.asIdeal.comap (Ideal.Quotient.mk _) = IsLocalRing.maximalIdeal O := by
    intro Q
    haveI : (Q.asIdeal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))).IsPrime :=
      Ideal.IsPrime.comap _
    have hle : IsLocalRing.maximalIdeal O ≤ Q.asIdeal.comap (Ideal.Quotient.mk _) := by
      intro a ha
      have han : a ^ n ∈ Q.asIdeal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]
        exact Q.asIdeal.zero_mem
      exact Ideal.IsPrime.mem_of_pow_mem inferInstance n han
    exact ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) hle).symm
  refine ⟨fun Q₁ Q₂ => ?_⟩
  apply PrimeSpectrum.ext
  rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
      Ideal.Quotient.mk_surjective Q₁.asIdeal,
    ← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
      Ideal.Quotient.mk_surjective Q₂.asIdeal, hcomap, hcomap]

theorem map_map_pow_eq_bot {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {F G : Type*} [FunLike F A B] [RingHomClass F A B] [FunLike G B C] [RingHomClass G B C]
    (f : F) (g : G) (I : Ideal A) (n : ℕ) (hI : I ^ n = ⊥) :
    ((I.map f).map g) ^ n = ⊥ := by
  rw [← Ideal.map_pow, ← Ideal.map_pow, hI, Ideal.map_bot, Ideal.map_bot]

end OnePoint

section Main

variable {k : Type u} [Field k]

set_option maxHeartbeats 3200000 in

theorem main {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (P₀ : Spec (CommRingCat.of k) ⟶ P) (hP₀ : P₀ ≫ p = 𝟙 _) (n : ℕ)
    (y₀ : ↥P) (hy₀ : P₀.base (IsLocalRing.closedPoint k) = y₀)
    (jn : Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n)) ⟶ P)
    (hjn : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n))) ≫ P.fromSpecStalk y₀)
    (g : Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n)) ⟶ Spec (CommRingCat.of k))
    (hg : jn ≫ p = g)
    (σ : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸ IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n)))
    (hσ : σ ≫ jn = P₀)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y g) (hι₁ : ι ≫ pullback.fst y g = 𝟙 Y) (hι₂ : ι ≫ pullback.snd y g = y ≫ σ)
    (α : pullback y g ⟶ P) (hα : ι ≫ α = y ≫ P₀) :
    ∃ β : pullback y g ⟶
        Spec (CommRingCat.of (P.presheaf.stalk y₀ ⧸ IsLocalRing.maximalIdeal (P.presheaf.stalk y₀) ^ n)),
      β ≫ jn = α := by

  obtain ⟨φ₀, rfl⟩ := Spec.map_surjective g
  obtain ⟨qσ, rfl⟩ := Spec.map_surjective σ

  let O : CommRingCat.{u} := P.presheaf.stalk y₀
  let A : Type u := O ⧸ IsLocalRing.maximalIdeal O ^ n
  letI algA : Algebra k A := φ₀.hom.toAlgebra
  have hσg : Spec.map qσ ≫ Spec.map φ₀ = 𝟙 _ := by
    rw [← hg, ← Category.assoc, hσ, hP₀]
  have hφq : φ₀ ≫ qσ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hσg]
  have hφq' : ∀ c : k, qσ.hom (φ₀.hom c) = c := fun c => by
    change (φ₀ ≫ qσ).hom c = c
    rw [hφq]; rfl
  have hqsurj : Function.Surjective qσ.hom := fun c => ⟨φ₀.hom c, hφq' c⟩

  have hkerq : RingHom.ker qσ.hom ^ n = ⊥ := by
    have hprime : (RingHom.ker qσ.hom).IsPrime := RingHom.ker_isPrime _
    have hcomap : ((RingHom.ker qσ.hom).comap (Ideal.Quotient.mk _)) = IsLocalRing.maximalIdeal O := by
      haveI : ((RingHom.ker qσ.hom).comap
          (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))).IsPrime := Ideal.IsPrime.comap _
      have hle : IsLocalRing.maximalIdeal O ≤ (RingHom.ker qσ.hom).comap (Ideal.Quotient.mk _) := by
        intro a ha
        have han : a ^ n ∈ (RingHom.ker qσ.hom).comap
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) := by
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]
          exact Ideal.zero_mem _
        exact Ideal.IsPrime.mem_of_pow_mem inferInstance n han
      exact ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le
        (Ideal.IsPrime.ne_top inferInstance) hle).symm
    have hle : RingHom.ker qσ.hom ≤ (IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk _) := by
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
        Ideal.Quotient.mk_surjective (RingHom.ker qσ.hom), hcomap]
    apply le_bot_iff.mp
    calc RingHom.ker qσ.hom ^ n ≤ ((IsLocalRing.maximalIdeal O).map (Ideal.Quotient.mk _)) ^ n :=
          Ideal.pow_right_mono hle n
      _ = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]

  haveI : Subsingleton ↥(Spec (CommRingCat.of A)) := subsingleton_primeSpectrum_quotient O n
  have hfst : Function.Injective (pullback.fst y (Spec.map φ₀)) :=
    fst_injective_of_section y (Spec.map φ₀) (Spec.map qσ) hσg
  have hιsurj : ∀ z : ↥(pullback y (Spec.map φ₀)), ι (pullback.fst y (Spec.map φ₀) z) = z := by
    intro z
    apply hfst
    rw [← Scheme.Hom.comp_apply, hι₁]
    rfl
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y₀) isOpen_univ
  have hαU : Set.range α ⊆ (U : Set ↥P) := by
    rintro _ ⟨z, rfl⟩
    rw [← hιsurj z, ← Scheme.Hom.comp_apply, hα, Scheme.Hom.comp_apply]
    have : P₀ (y (pullback.fst y (Spec.map φ₀) z)) = y₀ := by
      rw [show y (pullback.fst y (Spec.map φ₀) z) = IsLocalRing.closedPoint k from
        Subsingleton.elim _ _]
      exact hy₀
    rw [this]; exact hyU
  set R : CommRingCat.{u} := Γ(P, U) with hR
  let αR : pullback y (Spec.map φ₀) ⟶ Spec R :=
    IsOpenImmersion.lift hU.fromSpec α (by rw [hU.range_fromSpec]; exact hαU)
  have hαR : αR ≫ hU.fromSpec = α := IsOpenImmersion.lift_fac _ _ _
  let P₀R : Spec (CommRingCat.of k) ⟶ Spec R :=
    IsOpenImmersion.lift hU.fromSpec P₀ (by
      rw [hU.range_fromSpec]
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
      change P₀.base (IsLocalRing.closedPoint k) ∈ (U : Set ↥P)
      rw [hy₀]; exact hyU)
  have hP₀R : P₀R ≫ hU.fromSpec = P₀ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective P₀R
  obtain ⟨ψk, hψk⟩ := Spec.map_surjective (hU.fromSpec ≫ p)
  have hψψk : ψk ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hψ, hψk, ← Category.assoc, hP₀R, hP₀]
  have hψsurj : Function.Surjective ψ.hom := fun c => ⟨ψk.hom c, by
    change (ψk ≫ ψ).hom c = c; rw [hψψk]; rfl⟩
  have hια : ι ≫ αR = y ≫ P₀R := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, hαR, hα, Category.assoc, hP₀R]

  set 𝔭 : Ideal R := (hU.primeIdealOf ⟨y₀, hyU⟩).asIdeal with h𝔭
  have h𝔭pt : hU.primeIdealOf ⟨y₀, hyU⟩ = P₀R (IsLocalRing.closedPoint k) := by
    apply hU.fromSpec.injective
    rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, hP₀R]
    exact hy₀.symm
  have h𝔭ker : 𝔭 = RingHom.ker ψ.hom := by
    rw [h𝔭, h𝔭pt, ← hψ]
    ext r
    change r ∈ ((Spec.map ψ).base (IsLocalRing.closedPoint k)).asIdeal ↔ _
    rw [Spec.map_base]
    change r ∈ (PrimeSpectrum.comap ψ.hom (IsLocalRing.closedPoint k)).asIdeal ↔ _
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
    change ψ.hom r ∈ IsLocalRing.maximalIdeal k ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  haveI h𝔭max : 𝔭.IsMaximal := by
    rw [h𝔭ker]; exact RingHom.ker_isMaximal_of_surjective ψ.hom hψsurj

  letI algRO : Algebra R O := (P.presheaf.germ U y₀ hyU).hom.toAlgebra
  haveI : IsLocalization.AtPrime O 𝔭 := hU.isLocalization_stalk ⟨y₀, hyU⟩

  set ΓY : Type u := Γ(Y, ⊤) with hΓY
  letI algY : Algebra k ΓY := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ y.appTop).hom.toAlgebra
  have H : IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom (algebraMap k ΓY))
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (pullback.snd y (Spec.map φ₀)).appTop)
      (pullback.fst y (Spec.map φ₀)).appTop :=
    AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat y A
  let ε : CommRingCat.of (A ⊗[k] ΓY) ≅ Γ(pullback y (Spec.map φ₀), ⊤) :=
    IsPushout.isoIsPushout _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
  let εr : A ⊗[k] ΓY →+* Γ(pullback y (Spec.map φ₀), ⊤) := ε.hom.hom
  have hεsurj : ∀ z, ∃ w, εr w = z := fun z => ⟨ε.inv.hom z, by
    change (ε.inv ≫ ε.hom).hom z = z
    rw [Iso.inv_hom_id]; rfl⟩
  have hεl : ∀ a : A, εr (a ⊗ₜ 1) =
      (pullback.snd y (Spec.map φ₀)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
    intro a
    have h := IsPushout.inl_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
    have h' := congr($(h).hom a)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at h'
    exact h'
  have hεr : ∀ s : ΓY, εr (1 ⊗ₜ s) = (pullback.fst y (Spec.map φ₀)).appTop.hom s := by
    intro s
    have h := IsPushout.inr_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
    have h' := congr($(h).hom s)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at h'
    exact h'

  let qσₐ : A →ₐ[k] k :=
    { qσ.hom with commutes' := fun c => hφq' c }
  let Λ : A ⊗[k] ΓY →ₐ[k] ΓY :=
    (Algebra.TensorProduct.lid k ΓY).toAlgHom.comp (Algebra.TensorProduct.map qσₐ (AlgHom.id k ΓY))
  have hΛ : ∀ (a : A) (s : ΓY), Λ (a ⊗ₜ s) = algebraMap k ΓY (qσ.hom a) * s := by
    intro a s
    simp only [Λ, AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    rfl
  have hkerΛ : RingHom.ker Λ.toRingHom =
      (RingHom.ker qσ.hom).map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] ΓY) := by
    have h1 : RingHom.ker Λ.toRingHom =
        RingHom.ker (Algebra.TensorProduct.map qσₐ (AlgHom.id k ΓY)) := by
      ext w
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Λ, AlgHom.coe_comp,
        Function.comp_apply]
      exact map_eq_zero_iff _ (Algebra.TensorProduct.lid k ΓY).injective
    rw [h1]
    have hs : Function.Surjective qσₐ := hqsurj
    exact Algebra.TensorProduct.rTensor_ker qσₐ hs

  have hιl : ∀ a : A, ι.appTop.hom ((pullback.snd y (Spec.map φ₀)).appTop.hom
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a)) =
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (qσ.hom a)) := by
    intro a
    have h1 : (pullback.snd y (Spec.map φ₀)).appTop ≫ ι.appTop = (Spec.map qσ).appTop ≫ y.appTop := by
      rw [← Scheme.Hom.comp_appTop, hι₂, Scheme.Hom.comp_appTop]
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Spec.map qσ).appTop =
        qσ ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv := (Scheme.ΓSpecIso_inv_naturality qσ).symm
    have h3 := congr($(h1).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
    have h4 := congr($(h2).hom a)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3 h4
    rw [h3, h4]
  have hιr : ∀ s : ΓY, ι.appTop.hom ((pullback.fst y (Spec.map φ₀)).appTop.hom s) = s := by
    intro s
    have h1 : (pullback.fst y (Spec.map φ₀)).appTop ≫ ι.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hι₁, Scheme.Hom.id_appTop]
    have h3 := congr($(h1).hom s)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    exact h3

  have halg : ∀ c : k, algebraMap k ΓY c =
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) := fun c => rfl
  have hιε : ∀ w : A ⊗[k] ΓY, ι.appTop.hom (εr w) = Λ w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a s =>
      have hsplit : a ⊗ₜ[k] s = (a ⊗ₜ[k] (1 : ΓY)) * ((1 : A) ⊗ₜ[k] s) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hsplit, map_mul, map_mul, hεl, hεr, hιl, hιr, ← hsplit, hΛ, halg]
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]

  have hK : RingHom.ker ι.appTop.hom ^ n = ⊥ := by
    let K' : Ideal Γ(pullback y (Spec.map φ₀), ⊤) :=
      ((RingHom.ker qσ.hom).map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] ΓY)).map εr
    have hle : RingHom.ker ι.appTop.hom ≤ K' := by
      intro z hz
      obtain ⟨w, rfl⟩ := hεsurj z
      have hw : w ∈ RingHom.ker Λ.toRingHom := by
        rw [RingHom.mem_ker] at hz ⊢
        change Λ w = 0
        rw [← hιε]
        exact hz
      rw [hkerΛ] at hw
      exact Ideal.mem_map_of_mem _ hw
    have hK' : K' ^ n = ⊥ :=
      map_map_pow_eq_bot (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] ΓY) εr _ n hkerq
    exact le_bot_iff.mp (hK' ▸ Ideal.pow_right_mono hle n)

  have hval : ∀ r : R, ι.appTop.hom (αR.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)) =
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (ψ.hom r)) := by
    intro r
    have h1 : αR.appTop ≫ ι.appTop = P₀R.appTop ≫ y.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hια]
    have h2 : (Scheme.ΓSpecIso R).inv ≫ P₀R.appTop = ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
      rw [← hψ, Scheme.ΓSpecIso_inv_naturality]
    have h3 : ∀ s, ι.appTop.hom (αR.appTop.hom s) = y.appTop.hom (P₀R.appTop.hom s) := by
      intro s
      change (αR.appTop ≫ ι.appTop).hom s = (P₀R.appTop ≫ y.appTop).hom s
      rw [h1]
    have h4 : P₀R.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (ψ.hom r) := by
      change ((Scheme.ΓSpecIso R).inv ≫ P₀R.appTop).hom r =
        (ψ ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom r
      rw [h2]
    rw [h3, h4]
  have hI : 𝔭 ^ n ≤ RingHom.ker ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom := by
    have h1 : 𝔭 ≤ (RingHom.ker ι.appTop.hom).comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom := by
      intro r hr
      rw [h𝔭ker, RingHom.mem_ker] at hr
      have h := hval r
      have h0 : y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom (ψ.hom r)) = 0 := by
        rw [hr, RingHom.map_zero, RingHom.map_zero]
      exact h.trans h0
    calc 𝔭 ^ n ≤ ((RingHom.ker ι.appTop.hom).comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom) ^ n :=
          Ideal.pow_right_mono h1 n
      _ ≤ (RingHom.ker ι.appTop.hom ^ n).comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom :=
          Ideal.le_comap_pow _ n
      _ = RingHom.ker ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom := by
          exact congrArg (Ideal.comap ((Scheme.ΓSpecIso R).inv ≫ αR.appTop).hom) hK

  let e' : (R ⧸ 𝔭 ^ n) ≃ₐ[R] A := IsLocalization.AtPrime.equivQuotMaximalIdealPow 𝔭 O n
  let β : pullback y (Spec.map φ₀) ⟶ Spec (CommRingCat.of A) :=
    αR.liftQuotient (𝔭 ^ n) hI ≫ Spec.map (CommRingCat.ofHom e'.symm.toRingHom)
  refine ⟨β, ?_⟩

  have hring : P.presheaf.germ U y₀ hyU ≫ CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal O ^ n)) ≫ CommRingCat.ofHom e'.symm.toRingHom =
      CommRingCat.ofHom (Ideal.Quotient.mk (𝔭 ^ n)) := by
    ext r
    change e'.symm (Ideal.Quotient.mk _ (algebraMap R O r)) = Ideal.Quotient.mk _ r
    rw [← IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk 𝔭 O n r]
    exact e'.symm_apply_apply _
  have hjn' : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal O ^ n))) ≫ Spec.map (P.presheaf.germ U y₀ hyU) ≫ hU.fromSpec := by
    rw [hjn, ← hU.fromSpecStalk_eq_fromSpecStalk hyU]
    rfl
  have hSpec : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔭 ^ n))) =
      Spec.map (CommRingCat.ofHom e'.symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          Spec.map (P.presheaf.germ U y₀ hyU) := by
    rw [← hring, Spec.map_comp, Spec.map_comp, Category.assoc]
    rfl
  calc β ≫ jn
      = αR.liftQuotient (𝔭 ^ n) hI ≫ (Spec.map (CommRingCat.ofHom e'.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          Spec.map (P.presheaf.germ U y₀ hyU)) ≫ hU.fromSpec := by
        rw [hjn']; simp only [β, Category.assoc]
    _ = αR.liftQuotient (𝔭 ^ n) hI ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (𝔭 ^ n))) ≫
          hU.fromSpec := by
        rw [← hSpec]
    _ = αR ≫ hU.fromSpec := by rw [← Category.assoc, Scheme.Hom.liftQuotient_comp]
    _ = α := hαR

end Main

end AlgebraicGeometry.InfinitesimallyConstant

theorem solution
    {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (P₀ : Spec (CommRingCat.of k) ⟶ P) (hP₀ : P₀ ≫ p = 𝟙 _) (n : ℕ)
    (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)) ⟶ P)
    (hjn : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _)
    (g : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)) ⟶
        Spec (CommRingCat.of k))
    (hg : jn ≫ p = g)
    (σ : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)))
    (hσ : σ ≫ jn = P₀)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y g) (hι₁ : ι ≫ pullback.fst y g = 𝟙 Y)
    (hι₂ : ι ≫ pullback.snd y g = y ≫ σ)
    (α : pullback y g ⟶ P) (hα : ι ≫ α = y ≫ P₀) :
    ∃ β : pullback y g ⟶
        Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)),
      β ≫ jn = α :=
  AlgebraicGeometry.InfinitesimallyConstant.main p P₀ hP₀ n _ rfl jn hjn g hg σ hσ y ι hι₁ hι₂ α hα
end S_AlgebraicGeometry_exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq
    {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (P₀ : Spec (CommRingCat.of k) ⟶ P) (hP₀ : P₀ ≫ p = 𝟙 _) (n : ℕ)
    (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)) ⟶ P)
    (hjn : jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _)
    (g : Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)) ⟶
        Spec (CommRingCat.of k))
    (hg : jn ≫ p = g)
    (σ : Spec (CommRingCat.of k) ⟶
      Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
        IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)))
    (hσ : σ ≫ jn = P₀)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k)) [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (ι : Y ⟶ pullback y g) (hι₁ : ι ≫ pullback.fst y g = 𝟙 Y)
    (hι₂ : ι ≫ pullback.snd y g = y ≫ σ)
    (α : pullback y g ⟶ P) (hα : ι ≫ α = y ≫ P₀) :
    ∃ β : pullback y g ⟶
        Spec (CommRingCat.of (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k)) ⧸
          IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.base (IsLocalRing.closedPoint k))) ^ n)),
      β ≫ jn = α := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_exists_generalLinearGroup_jet_of_forall_defined_act_eq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_exists_generalLinearGroup_jet_of_forall_defined_act_eq.GoodReductionJacobian"
open TensorProduct

universe u

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw PartialAction"
namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "pair Defined liftDom liftDom_ι act act_coe UnitActs Assoc hom_comp mk dom hom"
namespace JetLinearisationAtFixedPoint
p2m_open "GoodReductionJacobian.PartialAction GoodReductionJacobian"

section Blocks

variable {R S : Type u} [CommRing R] [CommRing S]

noncomputable def blockHom {m : ℕ} (d : Fin m → ℕ) :
    (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) R) →+* Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) R :=
  ((Matrix.reindexAlgEquiv R R (finSigmaFinEquiv (n := d))).toRingEquiv.toRingHom).comp
    (Matrix.blockDiagonal'RingHom (fun i => Fin (d i)) R)

theorem blockHom_apply {m : ℕ} (d : Fin m → ℕ) (M : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) R) :
    blockHom d M = Matrix.reindex (finSigmaFinEquiv (n := d)) (finSigmaFinEquiv (n := d))
      (Matrix.blockDiagonal' M) := rfl

theorem blockHom_injective {m : ℕ} (d : Fin m → ℕ) : Function.Injective (blockHom (R := R) d) := by
  intro M N h
  rw [blockHom_apply, blockHom_apply] at h
  exact Matrix.blockDiagonal'_injective ((Matrix.reindex _ _).injective h)

theorem blockHom_map {m : ℕ} (d : Fin m → ℕ) (φ : R →+* S)
    (M : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) R) :
    (blockHom d M).map φ = blockHom d (fun i => (M i).map φ) := by
  rw [blockHom_apply, blockHom_apply]
  have h : (Matrix.blockDiagonal' M).map φ = Matrix.blockDiagonal' fun i => (M i).map φ :=
    Matrix.blockDiagonal'_map M φ (map_zero φ)
  ext a b
  exact congrFun (congrFun h _) _

noncomputable def blockGL {m : ℕ} (d : Fin m → ℕ) (M : ∀ i : Fin m, GL (Fin (d i)) R) :
    GL (Fin (∑ i, d i)) R :=
  Units.map (blockHom d).toMonoidHom (MulEquiv.piUnits.symm M)

theorem blockGL_val {m : ℕ} (d : Fin m → ℕ) (M : ∀ i : Fin m, GL (Fin (d i)) R) :
    (blockGL d M : Matrix _ _ R) = blockHom d (fun i => (M i : Matrix _ _ R)) := rfl

theorem blockGL_mul {m : ℕ} (d : Fin m → ℕ) (M N : ∀ i : Fin m, GL (Fin (d i)) R) :
    blockGL d (M * N) = blockGL d M * blockGL d N := by
  simp only [blockGL, map_mul]

theorem blockGL_eq_one_iff {m : ℕ} (d : Fin m → ℕ) (M : ∀ i : Fin m, GL (Fin (d i)) R) :
    blockGL d M = 1 ↔ ∀ i, M i = 1 := by
  constructor
  · intro h i
    have hv : (blockGL d M).val = (1 : GL (Fin (∑ i, d i)) R).val := by
      rw [h]
    rw [blockGL_val, Units.val_one, ← map_one (blockHom (R := R) d)] at hv
    have h2 := congrFun (blockHom_injective d hv) i
    exact Units.ext h2
  · intro h
    have : M = 1 := funext h
    subst this
    simp only [blockGL, map_one]

theorem blockGL_map {m : ℕ} (d : Fin m → ℕ) (φ : R →+* S) (M : ∀ i : Fin m, GL (Fin (d i)) R) :
    Matrix.GeneralLinearGroup.map φ (blockGL d M) =
      blockGL d (fun i => Matrix.GeneralLinearGroup.map φ (M i)) := by
  apply Units.ext
  have h1 : (Matrix.GeneralLinearGroup.map φ (blockGL d M)).val = (blockGL d M).val.map φ := by
    ext a b
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply]
  have h2 : (fun i => (Matrix.GeneralLinearGroup.map φ (M i)).val) =
      fun i => (M i).val.map φ := by
    funext i
    ext a b
    rw [Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply]
  rw [h1, blockGL_val, blockGL_val, h2, blockHom_map]

end Blocks

section OnePoint

variable {k : Type u} [Field k]

theorem fst_injective_of_section {X S : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (s : S ⟶ Spec (CommRingCat.of k)) (σ : Spec (CommRingCat.of k) ⟶ S) (hσ : σ ≫ s = 𝟙 _)
    [Subsingleton ↥S] : Function.Injective (pullback.fst x s) := by
  haveI : Surjective σ := ⟨Function.surjective_to_subsingleton _⟩
  haveI : IsIso (σ ≫ s) := by rw [hσ]; infer_instance
  let π : pullback (pullback.snd x s) σ ⟶ pullback x s := pullback.fst (pullback.snd x s) σ
  have key : π ≫ pullback.fst x s =
      (pullbackLeftPullbackSndIso x s σ).hom ≫ pullback.fst x (σ ≫ s) :=
    (pullbackLeftPullbackSndIso_hom_fst x s σ).symm
  have hinj : Function.Injective (π ≫ pullback.fst x s) := by
    rw [key]
    exact (pullback.fst x (σ ≫ s)).injective.comp (pullbackLeftPullbackSndIso x s σ).hom.injective
  intro z₁ z₂ h
  obtain ⟨w₁, rfl⟩ := π.surjective z₁
  obtain ⟨w₂, rfl⟩ := π.surjective z₂
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at h
  rw [hinj h]

theorem subsingleton_primeSpectrum_quotient (O : Type u) [CommRing O] [IsLocalRing O] (n : ℕ) :
    Subsingleton (PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n)) := by
  have hcomap : ∀ Q : PrimeSpectrum (O ⧸ IsLocalRing.maximalIdeal O ^ n),
      Q.asIdeal.comap (Ideal.Quotient.mk _) = IsLocalRing.maximalIdeal O := by
    intro Q
    haveI : (Q.asIdeal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))).IsPrime :=
      Ideal.IsPrime.comap _
    have hle : IsLocalRing.maximalIdeal O ≤ Q.asIdeal.comap (Ideal.Quotient.mk _) := by
      intro a ha
      have han : a ^ n ∈ Q.asIdeal.comap (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)]
        exact Q.asIdeal.zero_mem
      exact Ideal.IsPrime.mem_of_pow_mem inferInstance n han
    exact ((IsLocalRing.maximalIdeal.isMaximal O).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) hle).symm
  refine ⟨fun Q₁ Q₂ => ?_⟩
  apply PrimeSpectrum.ext
  rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
      Ideal.Quotient.mk_surjective Q₁.asIdeal,
    ← Ideal.map_comap_of_surjective (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))
      Ideal.Quotient.mk_surjective Q₂.asIdeal, hcomap, hcomap]

end OnePoint

section Coords

variable {k : Type u} [Field k]

theorem coords_bijective {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [CompactSpace ↥Y] [QuasiSeparatedSpace ↥Y]
    (A : Type u) [CommRing A] [Algebra k A] {ι : Type} [Fintype ι] (b : Module.Basis ι k A) :
    Function.Bijective (fun c : ι → Γ(Y, ⊤) => ∑ i,
      (pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop.hom (c i) *
        (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (b i))) := by
  set ΓY : Type u := Γ(Y, ⊤) with hΓY
  letI algY : Algebra k ΓY := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ y.appTop).hom.toAlgebra
  have H : IsPushout (CommRingCat.ofHom (algebraMap k A)) (CommRingCat.ofHom (algebraMap k ΓY))
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop)
      (pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop :=
    AlgebraicGeometry.isPushout_appTop_pullback_fst_appTop_pullback_snd_of_flat y A
  let ε : CommRingCat.of (A ⊗[k] ΓY) ≅ Γ(pullback y (Spec.map (CommRingCat.ofHom (algebraMap k A))), ⊤) :=
    IsPushout.isoIsPushout _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
  let εr : A ⊗[k] ΓY →+* Γ(pullback y (Spec.map (CommRingCat.ofHom (algebraMap k A))), ⊤) :=
    ε.hom.hom
  have hεbij : Function.Bijective εr := by
    refine ⟨fun w₁ w₂ h => ?_, fun z => ⟨ε.inv.hom z, ?_⟩⟩
    · have h1 : ε.inv.hom (εr w₁) = ε.inv.hom (εr w₂) := by rw [h]
      have h2 : ∀ w, ε.inv.hom (εr w) = w := fun w => by
        change (ε.hom ≫ ε.inv).hom w = w
        rw [Iso.hom_inv_id]; rfl
      rwa [h2, h2] at h1
    · change (ε.inv ≫ ε.hom).hom z = z
      rw [Iso.inv_hom_id]; rfl
  have hεl : ∀ a : A, εr (a ⊗ₜ 1) =
      (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a) := by
    intro a
    have h := IsPushout.inl_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
    have h' := congr($(h).hom a)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at h'
    exact h'
  have hεr' : ∀ s : ΓY, εr (1 ⊗ₜ s) =
      (pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop.hom s := by
    intro s
    have h := IsPushout.inr_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct k A ΓY) H
    have h' := congr($(h).hom s)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at h'
    exact h'

  let bY : Module.Basis ι ΓY (ΓY ⊗[k] A) := Algebra.TensorProduct.basis ΓY b
  let sw : ΓY ⊗[k] A ≃ₐ[k] A ⊗[k] ΓY := Algebra.TensorProduct.comm k ΓY A
  have hfun : (fun c : ι → ΓY => ∑ i,
      (pullback.fst y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop.hom (c i) *
        (pullback.snd y (Spec.map (CommRingCat.ofHom (algebraMap k A)))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (b i))) =
      fun c => εr (sw (bY.equivFun.symm c)) := by
    funext c
    rw [Module.Basis.equivFun_symm_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : c i • bY i = c i ⊗ₜ[k] b i := by
      simp only [bY, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1]
    have h2 : sw (c i ⊗ₜ[k] b i) = b i ⊗ₜ[k] c i := rfl
    have hsplit : b i ⊗ₜ[k] c i = (b i ⊗ₜ[k] (1 : ΓY)) * ((1 : A) ⊗ₜ[k] c i) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h2, hsplit, map_mul, hεl, hεr', mul_comm]
  rw [hfun]
  exact hεbij.comp (sw.bijective.comp bY.equivFun.symm.bijective)

end Coords

section Precomp

variable {k : Type u} [Field k] {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
  {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}

theorem defined_of_pair_eq (a : PartialAction k f p)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (z : SchemeHomOver t p) (hd : a.Defined γ z)
    (γ' : SchemeHomOver t' f) (z' : SchemeHomOver t' p) (θ : T' ⟶ T)
    (h : pair γ' z' = θ ≫ pair γ z) : a.Defined γ' z' := by
  intro w hw
  rw [h, Scheme.Hom.comp_base] at hw
  obtain ⟨w', rfl⟩ := hw
  exact hd ⟨θ w', rfl⟩

theorem act_coe_of_pair_eq (a : PartialAction k f p)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (z : SchemeHomOver t p) (hd : a.Defined γ z)
    (γ' : SchemeHomOver t' f) (z' : SchemeHomOver t' p) (θ : T' ⟶ T)
    (h : pair γ' z' = θ ≫ pair γ z) (hd' : a.Defined γ' z') :
    (a.act γ' z' hd').1 = θ ≫ (a.act γ z hd).1 := by
  have hl : a.liftDom γ' z' hd' = θ ≫ a.liftDom γ z hd := by
    rw [← cancel_mono a.dom.ι, liftDom_ι, Category.assoc, liftDom_ι, h]
  rw [act_coe, act_coe, hl, Category.assoc]

theorem act_coe_congr (a : PartialAction k f p)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    (γ : SchemeHomOver t f) (z₁ z₂ : SchemeHomOver t p) (h : z₁ = z₂)
    (h₁ : a.Defined γ z₁) (h₂ : a.Defined γ z₂) :
    (a.act γ z₁ h₁).1 = (a.act γ z₂ h₂).1 := by
  subst h; rfl

theorem pair_comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} {t' : T' ⟶ Spec (CommRingCat.of k)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (γ : SchemeHomOver t f) (z : SchemeHomOver t p) :
    pair (GoodReductionJacobian.schemeHomOverComp ψ hψ γ) (GoodReductionJacobian.schemeHomOverComp ψ hψ z) =
      ψ ≫ pair γ z := by
  apply pullback.hom_ext
  · simp only [pair, pullback.lift_fst, Category.assoc, GoodReductionJacobian.schemeHomOverComp_coe]
  · simp only [pair, pullback.lift_snd, Category.assoc, GoodReductionJacobian.schemeHomOverComp_coe]

end Precomp

section Small

theorem comp_appTop_apply {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    (g₁ ≫ g₂).appTop.hom s = g₁.appTop.hom (g₂.appTop.hom s) := by
  rw [Scheme.Hom.comp_appTop]; rfl

theorem sum_swap {R : Type u} [CommRing R] {ι : Type} [Fintype ι] (x : ι → R) (y : ι → ι → R)
    (s : ι → R) : ∑ i, x i * ∑ l, y l i * s l = ∑ l, (∑ i, y l i * x i) * s l := by
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem sum_one_apply_mul {R : Type u} [CommRing R] {d : ℕ} (s : Fin d → R) (j : Fin d)
    {S : Type u} [CommRing S] (ψ : S →+* R) :
    ∑ i, ψ ((1 : Matrix (Fin d) (Fin d) S) i j) * s i = s j := by
  rw [Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq, map_one, one_mul]
  · intro i _ hij
    rw [Matrix.one_apply_ne hij, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

end Small

section MainPos

variable {k : Type u} [Field k]

theorem main_zero {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    (a : PartialAction k f p)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p) :
    ∃ (d : ℕ) (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin d) Γ(T, ⊤)),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ t (L.mul t x y) = ρ t x * ρ t y) ∧
      (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ 0))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
        ρ t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) := by
  refine ⟨0, fun _ _ => 1, fun _ _ _ => (mul_one _).symm, fun _ _ _ _ _ => (map_one _).symm, ?_⟩
  intro T t x jn hjn _
  haveI : Subsingleton (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
      IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ 0) :=
    Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
  haveI hE : IsEmpty (PrimeSpectrum (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
      IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ 0)) :=
    inferInstance
  haveI : IsEmpty ↥(pullback t (jn ≫ p)) := @Function.isEmpty _ _ hE (pullback.snd t (jn ≫ p))
  refine ⟨?_, (isInitialOfIsEmpty (X := pullback t (jn ≫ p))).hom_ext _ _⟩
  rintro _ ⟨w, rfl⟩
  exact isEmptyElim w

set_option maxHeartbeats 6400000 in

theorem main_pos {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ (d : ℕ) (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin d) Γ(T, ⊤)),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ t (L.mul t x y) = ρ t x * ρ t y) ∧
      (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
        ρ t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) := by

  haveI : CompactSpace ↥G := QuasiCompact.compactSpace_of_compactSpace f
  haveI : QuasiSeparatedSpace ↥G := quasiSeparatedSpace_of_quasiSeparated f
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p

  set y₀ : ↥P := P₀.1.base (IsLocalRing.closedPoint k) with hy₀
  set O : CommRingCat.{u} := P.presheaf.stalk y₀ with hO

  let e₀ : O ⟶ CommRingCat.of k := Scheme.stalkClosedPointTo P₀.1
  have he₀ : ∀ b : O, b ∈ IsLocalRing.maximalIdeal O ↔ e₀.hom b = 0 := by
    intro b
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e₀.hom b, isUnit_iff_ne_zero,
      not_not]
  let kO : CommRingCat.of k ⟶ O :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫ P.presheaf.germ ⊤ y₀ trivial
  have hSkO : Spec.map kO = P.fromSpecStalk y₀ ≫ p := by
    have h1 : Spec.map (P.presheaf.germ ⊤ y₀ trivial) = P.fromSpecStalk y₀ ≫ P.toSpecΓ :=
      (Scheme.fromSpecStalk_toSpecΓ P y₀).symm
    have h2 : P.toSpecΓ ≫ Spec.map p.appTop = p ≫ (Spec (CommRingCat.of k)).toSpecΓ :=
      (Scheme.toSpecΓ_naturality p).symm
    have h3 : (Spec (CommRingCat.of k)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv =
        𝟙 _ := by
      rw [← AlgebraicGeometry.SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    calc Spec.map kO
        = Spec.map (P.presheaf.germ ⊤ y₀ trivial) ≫ Spec.map p.appTop ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
          simp only [kO, Spec.map_comp, Category.assoc]
      _ = P.fromSpecStalk y₀ ≫ (P.toSpecΓ ≫ Spec.map p.appTop) ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv := by
          rw [h1]; simp only [Category.assoc]
      _ = P.fromSpecStalk y₀ ≫ p ≫ ((Spec (CommRingCat.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv) := by
          rw [h2]; simp only [Category.assoc]
      _ = P.fromSpecStalk y₀ ≫ p := by rw [h3, Category.comp_id]
  have hkO : kO ≫ e₀ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hSkO, ← Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact P₀.2
  have hkO' : ∀ c : k, e₀.hom (kO.hom c) = c := fun c => by
    change (kO ≫ e₀).hom c = c
    rw [hkO]; rfl

  letI algO : Algebra k O := kO.hom.toAlgebra
  let A : Type u := O ⧸ IsLocalRing.maximalIdeal O ^ n
  have halgA : ∀ c : k, algebraMap k A c = Ideal.Quotient.mk _ (kO.hom c) := fun c => rfl
  have hq : ∀ b ∈ IsLocalRing.maximalIdeal O ^ n, e₀.hom b = 0 := by
    intro b hb
    exact (he₀ b).mp (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp hn) hb)
  let q : A →+* k := Ideal.Quotient.lift _ e₀.hom hq
  have hqalg : ∀ c : k, q (algebraMap k A c) = c := fun c => by
    rw [halgA]; exact hkO' c

  obtain ⟨sA, hsA⟩ : ∃ s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k),
      s = Spec.map (CommRingCat.ofHom (algebraMap k A)) := ⟨_, rfl⟩
  let σ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom q)
  have hσs : σ ≫ sA = 𝟙 _ := by
    rw [hsA]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  obtain ⟨jA, hjA⟩ : ∃ j : Spec (CommRingCat.of A) ⟶ P,
      j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
        P.fromSpecStalk y₀ := ⟨_, rfl⟩
  have hσj : σ ≫ jA = P₀.1 := by
    have e1 : σ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) =
        Spec.map e₀ := by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      congr 1
    calc σ ≫ jA
        = σ ≫ (Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫ P.fromSpecStalk y₀) := _ ≫= hjA
      _ = (σ ≫ Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)))) ≫ P.fromSpecStalk y₀ :=
          (Category.assoc _ _ _).symm
      _ = Spec.map e₀ ≫ P.fromSpecStalk y₀ := e1 =≫ _
      _ = P₀.1 := Scheme.Spec_stalkClosedPointTo_fromSpecStalk P₀.1
  have hjs : jA ≫ p = sA := by
    have e1 : (CommRingCat.ofHom (algebraMap k A) : CommRingCat.of k ⟶ CommRingCat.of A) =
        kO ≫ CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)) := rfl
    calc jA ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          (P.fromSpecStalk y₀ ≫ p) := by rw [hjA, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) ≫
          Spec.map kO := by rw [hSkO]
      _ = Spec.map (kO ≫ CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n))) :=
          (Spec.map_comp _ _).symm
      _ = sA := by rw [← e1, hsA]
  haveI : Mono jA := by
    rw [hjA]
    haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ n)))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    infer_instance

  haveI : Subsingleton ↥(Spec (CommRingCat.of A)) := subsingleton_primeSpectrum_quotient O n
  haveI : IsLocalHom (algebraMap k O) := by
    refine ⟨fun c hc => ?_⟩
    by_contra h0
    rw [isUnit_iff_ne_zero, not_not] at h0
    rw [h0, map_zero] at hc
    exact not_isUnit_zero hc
  have hres : Function.Surjective (IsLocalRing.ResidueField.map (algebraMap k O)) := by
    intro r
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨IsLocalRing.residue k (e₀.hom o), ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    change IsLocalRing.residue O (kO.hom (e₀.hom o)) = IsLocalRing.residue O o
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, he₀, map_sub, hkO', sub_self]
  haveI : Module.Finite k A :=
    IsLocalRing.moduleFinite_quotient_maximalIdeal_pow_of_residueField_map_surjective hres n
  let dA : ℕ := Module.finrank k A
  let b : Module.Basis (Fin dA) k A := Module.finBasis k A
  let bt : Fin dA → Γ(Spec (CommRingCat.of A), ⊤) := fun i =>
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (b i)

  have hsc : ∀ r : k, (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (algebraMap k A r) =
      sA.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) := by
    intro r
    have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k A))
    rw [← hsA] at h
    exact congr($(h).hom r)
  have hbt : ∀ s : Γ(Spec (CommRingCat.of A), ⊤), s = ∑ i,
      sA.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (b.repr ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom s) i)) * bt i := by
    intro s
    have h1 : s = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom s) := by
      change s = ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom s
      rw [Iso.hom_inv_id]; rfl
    conv_lhs => rw [h1, ← b.sum_repr ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom s)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hsc]

  let uA : SchemeHomOver (pullback.fst f sA ≫ f) f := ⟨pullback.fst f sA, rfl⟩
  let zA : SchemeHomOver (pullback.fst f sA ≫ f) p :=
    ⟨pullback.snd f sA ≫ jA, by rw [Category.assoc, hjs]; exact pullback.condition.symm⟩
  have huA : uA.1 = pullback.fst f sA := rfl
  have hzA : zA.1 = pullback.snd f sA ≫ jA := rfl
  have hlw : 𝟙 G ≫ f = (f ≫ σ) ≫ sA := by
    rw [Category.assoc, hσs, Category.comp_id, Category.id_comp]
  let lam : G ⟶ pullback f sA := pullback.lift (𝟙 G) (f ≫ σ) hlw
  have hlam_fst : lam ≫ pullback.fst f sA = 𝟙 G := pullback.lift_fst _ _ _
  have hlam_snd : lam ≫ pullback.snd f sA = f ≫ σ := pullback.lift_snd _ _ _
  have hlamf : lam ≫ (pullback.fst f sA ≫ f) = f := by
    rw [← Category.assoc, hlam_fst, Category.id_comp]
  have hlamsurj : ∀ w : ↥(pullback f sA), ∃ w', lam w' = w := fun w =>
    ⟨pullback.fst f sA w, fst_injective_of_section f sA σ hσs (by
      rw [← Scheme.Hom.comp_apply, hlam_fst]; rfl)⟩
  let P₀G : SchemeHomOver f p := GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) P₀
  let γ₀ : SchemeHomOver f f := GoodReductionJacobian.schemeHomOverComp lam hlamf uA
  have hzA0 : GoodReductionJacobian.schemeHomOverComp lam hlamf zA = P₀G := by
    apply Subtype.ext
    rw [GoodReductionJacobian.schemeHomOverComp_coe, GoodReductionJacobian.schemeHomOverComp_coe, hzA,
      ← Category.assoc, hlam_snd, Category.assoc, hσj]
  have hpair0 : pair γ₀ P₀G = lam ≫ pair uA zA := by
    rw [← hzA0]; exact pair_comp lam hlamf uA zA
  obtain ⟨hd0, hact0⟩ := hall f γ₀
  have hdA : a.Defined uA zA := by
    rintro _ ⟨w₁, rfl⟩
    obtain ⟨w', rfl⟩ := hlamsurj w₁
    apply hd0
    exact ⟨w', by rw [hpair0]; rfl⟩
  obtain ⟨α, hα⟩ : ∃ α' : pullback f sA ⟶ P, α' = (a.act uA zA hdA).1 := ⟨_, rfl⟩
  have hαp : α ≫ p = pullback.fst f sA ≫ f := by rw [hα]; exact (a.act uA zA hdA).2
  have hια : lam ≫ α = f ≫ P₀.1 := by
    have h1 := act_coe_of_pair_eq a uA zA hdA γ₀ P₀G lam hpair0 hd0
    rw [hact0] at h1
    rw [hα, ← h1]
    rfl

  obtain ⟨β, hβ⟩ :=
    AlgebraicGeometry.exists_comp_specMap_quotient_maximalIdeal_pow_eq_of_section_comp_eq
      p P₀.1 P₀.2 n jA hjA sA hjs σ hσj f lam hlam_fst hlam_snd α hια
  have hβs : β ≫ sA = pullback.fst f sA ≫ f := by
    have h : β ≫ (jA ≫ p) = pullback.fst f sA ≫ f := by rw [← Category.assoc, hβ, hαp]
    rwa [hjs] at h

  have hΘG := coords_bijective f A b
  rw [← hsA] at hΘG
  let ΘG : (Fin dA → Γ(G, ⊤)) ≃ Γ(pullback f sA, ⊤) := Equiv.ofBijective _ hΘG
  let c : Matrix (Fin dA) (Fin dA) Γ(G, ⊤) := fun i j => ΘG.symm (β.appTop.hom (bt j)) i
  have hc : ∀ j, β.appTop.hom (bt j) = ∑ i, (pullback.fst f sA).appTop.hom (c i j) *
      (pullback.snd f sA).appTop.hom (bt i) := by
    intro j
    exact (ΘG.apply_symm_apply (β.appTop.hom (bt j))).symm

  have hθw : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
      (βT : T ⟶ Spec (CommRingCat.of A)), βT ≫ sA = t → γ.1 ≫ f = βT ≫ sA :=
    fun γ βT hβT => by rw [γ.2, hβT]
  have hzw : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
      (βT : T ⟶ Spec (CommRingCat.of A)), βT ≫ sA = t → (βT ≫ jA) ≫ p = t :=
    fun βT hβT => by rw [Category.assoc, hjs, hβT]
  have S1 : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
      (βT : T ⟶ Spec (CommRingCat.of A)) (hβT : βT ≫ sA = t),
      a.Defined γ ⟨βT ≫ jA, hzw βT hβT⟩ := by
    intro T t γ βT hβT
    refine defined_of_pair_eq a uA zA hdA γ _ (pullback.lift γ.1 βT (hθw γ βT hβT)) ?_
    apply pullback.hom_ext
    · simp only [pair, Category.assoc, pullback.lift_fst, huA]
    · simp only [pair, Category.assoc, pullback.lift_snd, hzA]
      rw [← Category.assoc, pullback.lift_snd]
  have S2 : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
      (βT : T ⟶ Spec (CommRingCat.of A)) (hβT : βT ≫ sA = t)
      (hd : a.Defined γ ⟨βT ≫ jA, hzw βT hβT⟩),
      (a.act γ ⟨βT ≫ jA, hzw βT hβT⟩ hd).1 = (pullback.lift γ.1 βT (hθw γ βT hβT) ≫ β) ≫ jA := by
    intro T t γ βT hβT hd
    have hpair : pair γ ⟨βT ≫ jA, hzw βT hβT⟩ = pullback.lift γ.1 βT (hθw γ βT hβT) ≫ pair uA zA := by
      apply pullback.hom_ext
      · simp only [pair, Category.assoc, pullback.lift_fst, huA]
      · simp only [pair, Category.assoc, pullback.lift_snd, hzA]
        rw [← Category.assoc, pullback.lift_snd]
    rw [act_coe_of_pair_eq a uA zA hdA γ _ (pullback.lift γ.1 βT (hθw γ βT hβT)) hpair hd, ← hα, ← hβ,
      Category.assoc]
    try rfl
  have S2s : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
      (βT : T ⟶ Spec (CommRingCat.of A)) (hβT : βT ≫ sA = t),
      (pullback.lift γ.1 βT (hθw γ βT hβT) ≫ β) ≫ sA = t := by
    intro T t γ βT hβT
    rw [Category.assoc, hβs, ← Category.assoc, pullback.lift_fst, γ.2]
  have S3 : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)} (γ : SchemeHomOver t f)
      (βT : T ⟶ Spec (CommRingCat.of A)) (hβT : βT ≫ sA = t) (j : Fin dA),
      (pullback.lift γ.1 βT (hθw γ βT hβT) ≫ β).appTop.hom (bt j) =
        ∑ i, γ.1.appTop.hom (c i j) * βT.appTop.hom (bt i) := by
    intro T t γ βT hβT j
    rw [comp_appTop_apply, hc j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← comp_appTop_apply, ← comp_appTop_apply, pullback.lift_fst, pullback.lift_snd]

  let f₂ : pullback f f ⟶ Spec (CommRingCat.of k) := pullback.fst f f ≫ f
  haveI : CompactSpace ↥(pullback f f) := QuasiCompact.compactSpace_of_compactSpace f₂
  haveI : QuasiSeparatedSpace ↥(pullback f f) := quasiSeparatedSpace_of_quasiSeparated f₂
  let p₁ : SchemeHomOver f₂ f := ⟨pullback.fst f f, rfl⟩
  let p₂ : SchemeHomOver f₂ f := ⟨pullback.snd f f, pullback.condition.symm⟩
  have hp₁ : p₁.1 = pullback.fst f f := rfl
  have hp₂ : p₂.1 = pullback.snd f f := rfl
  obtain ⟨μ, hμ⟩ : ∃ m : pullback f f ⟶ G, m = (L.mul f₂ p₁ p₂).1 := ⟨_, rfl⟩
  have hΘW := coords_bijective f₂ A b
  rw [← hsA] at hΘW
  have E3 : ∀ l j : Fin dA, μ.appTop.hom (c l j) =
      ∑ i, (pullback.snd f f).appTop.hom (c l i) * (pullback.fst f f).appTop.hom (c i j) := by

    let tW : pullback f₂ sA ⟶ Spec (CommRingCat.of k) := pullback.fst f₂ sA ≫ f₂
    let γ₁ : SchemeHomOver tW f := GoodReductionJacobian.schemeHomOverComp (pullback.fst f₂ sA) rfl p₁
    let γ₂ : SchemeHomOver tW f := GoodReductionJacobian.schemeHomOverComp (pullback.fst f₂ sA) rfl p₂
    have hγ₁ : γ₁.1 = pullback.fst f₂ sA ≫ pullback.fst f f := rfl
    have hγ₂ : γ₂.1 = pullback.fst f₂ sA ≫ pullback.snd f f := rfl
    have hγ12 : (L.mul tW γ₁ γ₂).1 = pullback.fst f₂ sA ≫ μ := by
      have h := L.mul_natural f₂ tW (pullback.fst f₂ sA) rfl p₁ p₂
      rw [hμ, ← congrArg Subtype.val h, GoodReductionJacobian.schemeHomOverComp_coe]
    have hβW : pullback.snd f₂ sA ≫ sA = tW := pullback.condition.symm

    have hd₁ := S1 γ₂ (pullback.snd f₂ sA) hβW
    have hβ' := S2s γ₂ (pullback.snd f₂ sA) hβW
    have hz' : a.act γ₂ ⟨pullback.snd f₂ sA ≫ jA, hzw _ hβW⟩ hd₁ =
        ⟨(pullback.lift γ₂.1 (pullback.snd f₂ sA) (hθw γ₂ _ hβW) ≫ β) ≫ jA, hzw _ hβ'⟩ :=
      Subtype.ext (S2 γ₂ (pullback.snd f₂ sA) hβW hd₁)
    have hd₂ : a.Defined γ₁ (a.act γ₂ ⟨pullback.snd f₂ sA ≫ jA, hzw _ hβW⟩ hd₁) := by
      rw [hz']; exact S1 γ₁ _ hβ'
    obtain ⟨hd₃, hassoc⟩ := ha tW γ₁ γ₂ ⟨pullback.snd f₂ sA ≫ jA, hzw _ hβW⟩ hd₁ hd₂
    have hL : (a.act γ₁ (a.act γ₂ ⟨pullback.snd f₂ sA ≫ jA, hzw _ hβW⟩ hd₁) hd₂).1 =
        (pullback.lift γ₁.1 _ (hθw γ₁ _ hβ') ≫ β) ≫ jA := by
      rw [act_coe_congr a γ₁ _ _ hz' hd₂ (S1 γ₁ _ hβ'), S2 γ₁ _ hβ']
    have hR : (a.act (L.mul tW γ₁ γ₂) ⟨pullback.snd f₂ sA ≫ jA, hzw _ hβW⟩ hd₃).1 =
        (pullback.lift (L.mul tW γ₁ γ₂).1 (pullback.snd f₂ sA) (hθw _ _ hβW) ≫ β) ≫ jA :=
      S2 _ (pullback.snd f₂ sA) hβW hd₃
    have E1 : pullback.lift γ₁.1 _ (hθw γ₁ _ hβ') ≫ β =
        pullback.lift (L.mul tW γ₁ γ₂).1 (pullback.snd f₂ sA) (hθw _ _ hβW) ≫ β := by
      rw [← cancel_mono jA, ← hL, ← hR, hassoc]

    intro l j
    have E2 := congrArg (fun φ : pullback f₂ sA ⟶ Spec (CommRingCat.of A) => φ.appTop.hom (bt j)) E1
    simp only at E2
    rw [S3 γ₁ _ hβ' j, S3 _ _ hβW j, hγ₁, hγ12] at E2
    simp_rw [S3 γ₂ _ hβW, hγ₂, comp_appTop_apply] at E2
    rw [sum_swap] at E2
    simp_rw [← map_mul, ← map_sum] at E2
    have hinj := hΘW.1 E2
    exact (congrFun hinj l).symm

  have hC : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      c.map (L.mul t x y).1.appTop.hom = c.map y.1.appTop.hom * c.map x.1.appTop.hom := by
    intro T t x y
    let xy : T ⟶ pullback f f := pullback.lift x.1 y.1 (by rw [x.2, y.2])
    have hxy : xy ≫ f₂ = t := by
      change xy ≫ pullback.fst f f ≫ f = t
      rw [← Category.assoc, pullback.lift_fst, x.2]
    have hx : GoodReductionJacobian.schemeHomOverComp xy hxy p₁ = x := Subtype.ext (pullback.lift_fst _ _ _)
    have hy : GoodReductionJacobian.schemeHomOverComp xy hxy p₂ = y := Subtype.ext (pullback.lift_snd _ _ _)
    have hm : (L.mul t x y).1 = xy ≫ μ := by
      have h := L.mul_natural f₂ t xy hxy p₁ p₂
      rw [hx, hy] at h
      rw [← h, GoodReductionJacobian.schemeHomOverComp_coe, hμ]
    ext i j
    rw [Matrix.map_apply, hm, comp_appTop_apply, E3, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← comp_appTop_apply, ← comp_appTop_apply, pullback.lift_snd, pullback.lift_fst,
      Matrix.map_apply, Matrix.map_apply]

  have hΘk := coords_bijective (𝟙 (Spec (CommRingCat.of k))) A b
  rw [← hsA] at hΘk
  have E5 : c.map (L.one (𝟙 (Spec (CommRingCat.of k)))).1.appTop.hom = 1 := by

    have hone1 : (L.one sA).1 = sA ≫ (L.one (𝟙 (Spec (CommRingCat.of k)))).1 :=
      (congrArg Subtype.val (L.one_natural (𝟙 _) sA sA (Category.comp_id sA))).symm
    have hβ1 : 𝟙 (Spec (CommRingCat.of A)) ≫ sA = sA := Category.id_comp _
    have hd1 := S1 (L.one sA) (𝟙 _) hβ1
    have hunit := hu sA ⟨𝟙 _ ≫ jA, hzw _ hβ1⟩ hd1
    have E4 : pullback.lift (L.one sA).1 (𝟙 _) (hθw _ _ hβ1) ≫ β = 𝟙 _ := by
      rw [← cancel_mono jA, ← S2 (L.one sA) (𝟙 _) hβ1 hd1, hunit]
    have E4' : ∀ j, ∑ i, sA.appTop.hom ((L.one (𝟙 (Spec (CommRingCat.of k)))).1.appTop.hom (c i j)) *
        bt i = bt j := by
      intro j
      have h := S3 (L.one sA) (𝟙 _) hβ1 j
      rw [E4, hone1] at h
      simp_rw [comp_appTop_apply] at h
      have h__af := h.symm
      simp only [Scheme.Hom.id_appTop] at h__af
      exact h__af

    ext i j
    have hcond : pullback.fst (𝟙 (Spec (CommRingCat.of k))) sA ≫ 𝟙 _ = pullback.snd (𝟙 _) sA ≫ sA :=
      pullback.condition
    have key : (fun i => (L.one (𝟙 (Spec (CommRingCat.of k)))).1.appTop.hom (c i j)) =
        fun i => (1 : Matrix (Fin dA) (Fin dA) Γ(Spec (CommRingCat.of k), ⊤)) i j := by
      apply hΘk.1
      simp only
      have h2 := congrArg (fun s => (pullback.snd (𝟙 (Spec (CommRingCat.of k))) sA).appTop.hom s) (E4' j)
      have hsf : ∀ v, (pullback.snd (𝟙 (Spec (CommRingCat.of k))) sA).appTop.hom (sA.appTop.hom v) =
          (pullback.fst (𝟙 (Spec (CommRingCat.of k))) sA).appTop.hom v := fun v => by
        rw [← comp_appTop_apply, ← hcond, comp_appTop_apply, Scheme.Hom.id_appTop]; rfl
      simp only [map_sum, map_mul, hsf] at h2
      rw [sum_one_apply_mul _ j]
      exact h2
    have := congrFun key i
    rw [Matrix.map_apply, this]
  have hone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      c.map (L.one t).1.appTop.hom = 1 := by
    intro T t
    have h1 : (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of k)))).1 :=
      (congrArg Subtype.val (L.one_natural (𝟙 _) t t (Category.comp_id t))).symm
    have h2 : c.map (L.one t).1.appTop.hom =
        (c.map (L.one (𝟙 (Spec (CommRingCat.of k)))).1.appTop.hom).map t.appTop.hom := by
      ext i j
      simp only [Matrix.map_apply]
      rw [h1, comp_appTop_apply]
    rw [h2, E5, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv1 : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      c.map x.1.appTop.hom * c.map (L.inv t x).1.appTop.hom = 1 := by
    intro T t x
    rw [← hC, L.inv_mul_cancel, hone]
  have hinv2 : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      c.map (L.inv t x).1.appTop.hom * c.map x.1.appTop.hom = 1 := by
    intro T t x
    rw [← hC, L.mul_inv_cancel, hone]

  let ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      SchemeHomOver t f → GL (Fin dA) Γ(T, ⊤) := fun t x =>
    ⟨(c.map x.1.appTop.hom).transpose, (c.map (L.inv t x).1.appTop.hom).transpose,
      by rw [← Matrix.transpose_mul, hinv2, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hinv1, Matrix.transpose_one]⟩
  have hρval : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      (ρ t x).val = (c.map x.1.appTop.hom).transpose := fun _ _ => rfl
  refine ⟨dA, ρ, ?_, ?_, ?_⟩
  ·
    intro T t x y
    apply Units.ext
    rw [Units.val_mul, hρval, hρval, hρval, hC, Matrix.transpose_mul]
  ·
    intro T T' t t' ψ hψ x
    apply Units.ext
    rw [hρval]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, hρval, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.transpose_apply, Matrix.map_apply, GoodReductionJacobian.schemeHomOverComp_coe,
      comp_appTop_apply]
  ·
    intro T t x jn hjn h1
    obtain rfl : jn = jA := hjn.trans hjA.symm
    have hCx : c.map x.1.appTop.hom = 1 := by
      have h2 := congrArg (fun U : GL (Fin dA) Γ(T, ⊤) => U.val.transpose) h1
      simp only [hρval, Matrix.transpose_transpose, Units.val_one, Matrix.transpose_one] at h2
      exact h2
    have hβT : pullback.snd t (jn ≫ p) ≫ sA = pullback.fst t (jn ≫ p) ≫ t :=
      ((pullback.condition (f := t) (g := jn ≫ p)).trans (pullback.snd t (jn ≫ p) ≫= hjs)).symm
    refine ⟨S1 (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x)
      (pullback.snd t (jn ≫ p)) hβT, ?_⟩
    rw [S2 _ _ hβT]
    congr 1

    apply ext_of_isAffine
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    have hgen : ∀ (θ : pullback t (jn ≫ p) ⟶ Spec (CommRingCat.of A)),
        θ ≫ sA = pullback.fst t (jn ≫ p) ≫ t →
        (∀ j, θ.appTop.hom (bt j) = (pullback.snd t (jn ≫ p)).appTop.hom (bt j)) →
        θ.appTop.hom s = (pullback.snd t (jn ≫ p)).appTop.hom s := by
      intro θ hθ hθb
      rw [hbt s, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hθb i, ← comp_appTop_apply, ← comp_appTop_apply, hθ, hβT]
    apply hgen _ (S2s _ _ hβT)
    intro j
    rw [S3 _ _ hβT j]
    simp_rw [GoodReductionJacobian.schemeHomOverComp_coe, comp_appTop_apply]
    have hx1 : ∀ i, x.1.appTop.hom (c i j) = (1 : Matrix (Fin dA) (Fin dA) Γ(T, ⊤)) i j := by
      intro i
      have := congrFun (congrFun hCx i) j
      rwa [Matrix.map_apply] at this
    simp_rw [hx1]
    exact sum_one_apply_mul _ j (pullback.fst t (jn ≫ p)).appTop.hom

theorem main_all {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀)
    (n : ℕ) :
    ∃ (d : ℕ) (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin d) Γ(T, ⊤)),
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ t (L.mul t x y) = ρ t x * ρ t y) ∧
      (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ t x)) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
        ρ t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) := by
  rcases n with _ | n
  · exact main_zero f L p a P₀
  · exact main_pos f L p a hu ha P₀ hall (n + 1) (Nat.succ_pos n)

end MainPos

end GoodReductionJacobian.PartialAction.JetLinearisationAtFixedPoint

open GoodReductionJacobian.PartialAction.JetLinearisationAtFixedPoint in

theorem solution
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :
    ∃ (d : ℕ → ℕ)
      (ρ : ∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin (d n)) Γ(T, ⊤)),
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ n t (L.mul t x y) = ρ n t x * ρ n t y) ∧
      (∀ (n : ℕ) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ n t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n t x)) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        ρ (n + 1) t x = 1 → ρ n t x = 1) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
        ρ n t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) := by
  choose d ρ hmul hnat hfaith using fun n => main_all f L p a hu ha P₀ hall n
  refine ⟨fun n => ∑ i : Fin (n + 1), d i,
    fun n {T} t x => blockGL (fun i : Fin (n + 1) => d i) (fun i => ρ i t x), ?_, ?_, ?_, ?_⟩
  · intro n T t x y
    show blockGL (fun i : Fin (n + 1) => d i) (fun i => ρ i t (L.mul t x y)) =
      blockGL (fun i : Fin (n + 1) => d i) (fun i => ρ i t x) *
        blockGL (fun i : Fin (n + 1) => d i) (fun i => ρ i t y)
    rw [← blockGL_mul]
    congr 1
    funext i
    exact hmul i t x y
  · intro n T T' t t' ψ hψ x
    show blockGL (fun i : Fin (n + 1) => d i)
        (fun i => ρ i t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x)) =
      Matrix.GeneralLinearGroup.map ψ.appTop.hom
        (blockGL (fun i : Fin (n + 1) => d i) (fun i => ρ i t x))
    rw [blockGL_map]
    congr 1
    funext i
    exact hnat i t t' ψ hψ x
  · intro n T t x h
    rw [blockGL_eq_one_iff] at h ⊢
    intro i
    exact h (Fin.castSucc i)
  · intro n T t x jn hjn h
    rw [blockGL_eq_one_iff] at h
    exact hfaith n t x jn hjn (h (Fin.last n))
end S_GoodReductionJacobian_PartialAction_exists_generalLinearGroup_jet_of_forall_defined_act_eq
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.exists_generalLinearGroup_jet_of_forall_defined_act_eq
    (k : Type u) [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :
    ∃ (d : ℕ → ℕ)
      (ρ : ∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
        SchemeHomOver t f → GL (Fin (d n)) Γ(T, ⊤)),
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
        ρ n t (L.mul t x y) = ρ n t x * ρ n t y) ∧
      (∀ (n : ℕ) {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
        (t' : T' ⟶ Spec (CommRingCat.of k)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
        (x : SchemeHomOver t f),
        ρ n t' (GoodReductionJacobian.schemeHomOverComp ψ hψ x) =
          Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n t x)) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        ρ (n + 1) t x = 1 → ρ n t x = 1) ∧
      (∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
        (jn : Spec (CommRingCat.of (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k)) ⧸
            IsLocalRing.maximalIdeal (P.presheaf.stalk (P₀.1.base (IsLocalRing.closedPoint k))) ^ n))
            ⟶ P),
        jn = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ P.fromSpecStalk _ →
        ρ n t x = 1 →
        ∃ hd : a.Defined
            (GoodReductionJacobian.schemeHomOverComp (pullback.fst t (jn ≫ p)) rfl x :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) f)
            (⟨pullback.snd t (jn ≫ p) ≫ jn, by rw [Category.assoc, pullback.condition]⟩ :
              SchemeHomOver (pullback.fst t (jn ≫ p) ≫ t) p),
          (a.act _ _ hd).1 = pullback.snd t (jn ≫ p) ≫ jn) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_exists_generalLinearGroup_jet_of_forall_defined_act_eq.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian

set_option autoImplicit false
set_option linter.unusedSectionVars false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian.AlgebraicGeometry TopologicalSpace Opposite"

universe u

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsLocallyNoetherian Scheme IsLocallyNoetherian.component_noetherian IsNoetherian"
namespace KernelTowerStabilization
p2m_open "AlgebraicGeometry"

section Vanishing

variable {G : Scheme.{u}}

abbrev res (U : G.Opens) (e : Γ(G, ⊤)) : Γ(G, U) :=
  G.presheaf.map (homOfLE le_top).op e

theorem app_res {T : Scheme.{u}} (x : T ⟶ G) (U : G.Opens) (e : Γ(G, ⊤)) :
    x.app U (res U e) = T.presheaf.map (homOfLE le_top).op (x.appTop e) := by
  have h := x.naturality (homOfLE (le_top : U ≤ ⊤)).op
  have h' := congrArg (fun φ => φ.hom e) h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h'
  exact h'

theorem eq_zero_of_forall_res_eq_zero {T : Scheme.{u}} (x : T ⟶ G) {ι : Type*} (U : ι → G.Opens)
    (hU : ∀ g : G, ∃ i, g ∈ U i) (s : Γ(T, ⊤))
    (hs : ∀ i, T.presheaf.map (homOfLE (le_top : x ⁻¹ᵁ U i ≤ ⊤)).op s = 0) : s = 0 := by
  apply TopCat.Presheaf.IsSheaf.section_ext T.IsSheaf
  intro t _
  obtain ⟨i, hi⟩ := hU (x.base t)
  refine ⟨x ⁻¹ᵁ U i, le_top, hi, ?_⟩
  rw [hs i, map_zero]

end Vanishing

section Stabilization

variable {G : Scheme.{u}}

def Kills {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (n : ℕ) {T : Scheme.{u}} (x : T ⟶ G) : Prop :=
  ∀ a, x.appTop (e n a) = 0

def J {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) (n : ℕ) : Ideal Γ(G, U) :=
  Ideal.span (⋃ m ∈ Set.Iic n, Set.range fun a : A m => res U (e m a))

theorem J_mono {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) : Monotone (J e U) := by
  intro n n' h
  apply Ideal.span_mono
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop] at hs ⊢
  obtain ⟨m, hm, a, ha⟩ := hs
  exact ⟨m, hm.trans h, a, ha⟩

theorem res_mem_J {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) {m n : ℕ} (h : m ≤ n)
    (a : A m) : res U (e m a) ∈ J e U n := by
  apply Ideal.subset_span
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop]
  exact ⟨m, h, a, rfl⟩

theorem exists_J_stable {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens)
    [IsNoetherianRing Γ(G, U)] : ∃ N, ∀ n, N ≤ n → J e U N = J e U n :=
  (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨J e U, J_mono e U⟩

theorem J_le_ker {A : ℕ → Type*} (e : ∀ n, A n → Γ(G, ⊤)) (U : G.Opens) (n : ℕ)
    {T : Scheme.{u}} (x : T ⟶ G) (hx : ∀ m ≤ n, Kills e m x) :
    J e U n ≤ RingHom.ker (x.app U).hom := by
  apply Ideal.span_le.mpr
  intro s hs
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_range, exists_prop] at hs
  obtain ⟨m, hm, a, rfl⟩ := hs
  rw [SetLike.mem_coe, RingHom.mem_ker, app_res, hx m hm a, map_zero]

theorem exists_forall_kills_of_isNoetherian [IsNoetherian G] {A : ℕ → Type*}
    (e : ∀ n, A n → Γ(G, ⊤)) :
    ∃ N : ℕ, ∀ {T : Scheme.{u}} (x : T ⟶ G), (∀ n ≤ N, Kills e n x) → ∀ n, Kills e n x := by

  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : G.affineOpens => (U.1 : Set G))
    (fun U => U.1.2) (fun g _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hgU, -⟩ :=
        G.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ g) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hgU⟩)

  have hst : ∀ U : G.affineOpens, ∃ N, ∀ n, N ≤ n → J e U.1 N = J e U.1 n := fun U => by
    haveI : IsNoetherianRing Γ(G, U) := IsLocallyNoetherian.component_noetherian U
    exact exists_J_stable e U.1
  choose Nf hNf using hst
  refine ⟨t.sup Nf, fun {T} x hx n a => ?_⟩
  by_cases hn : n ≤ t.sup Nf
  · exact hx n hn a
  push Not at hn
  apply eq_zero_of_forall_res_eq_zero x (fun U : t => (U.1.1 : G.Opens))
  · intro g
    obtain ⟨U, hU, hgU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
    exact ⟨⟨U, hU⟩, hgU⟩
  · rintro ⟨U, hU⟩
    have hle : Nf U ≤ t.sup Nf := Finset.le_sup hU
    have h1 : res U.1 (e n a) ∈ J e U.1 (t.sup Nf) := by
      have h2 : res U.1 (e n a) ∈ J e U.1 n := res_mem_J e U.1 le_rfl a
      rw [← hNf U n (hle.trans hn.le)] at h2
      exact J_mono e U.1 hle h2
    have h3 := J_le_ker e U.1 (t.sup Nf) x hx h1
    rw [RingHom.mem_ker, app_res] at h3
    exact h3

end Stabilization

section Matrix

variable {G : Scheme.{u}}

def eqns (d : ℕ → ℕ) (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤)) (n : ℕ)
    (ij : Fin (d n) × Fin (d n)) : Γ(G, ⊤) :=
  (ρ n (𝟙 G) : Matrix (Fin (d n)) (Fin (d n)) Γ(G, ⊤)) ij.1 ij.2 -
    (1 : Matrix (Fin (d n)) (Fin (d n)) Γ(G, ⊤)) ij.1 ij.2

theorem eq_one_iff_kills (d : ℕ → ℕ)
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤))
    (hρ : ∀ (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G),
      ρ n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n x))
    (n : ℕ) {T : Scheme.{u}} (x : T ⟶ G) :
    ρ n x = 1 ↔ Kills (eqns d ρ) n x := by
  have hx : ρ n x = Matrix.GeneralLinearGroup.map x.appTop.hom (ρ n (𝟙 G)) := by
    rw [← hρ n x (𝟙 G), Category.comp_id]
  constructor
  · intro h ij
    have h1 : (ρ n x : Matrix (Fin (d n)) (Fin (d n)) Γ(T, ⊤)) ij.1 ij.2 =
        (1 : GL (Fin (d n)) Γ(T, ⊤)) ij.1 ij.2 := by rw [h]
    rw [hx, Matrix.GeneralLinearGroup.map_apply] at h1
    simp only [eqns, map_sub, h1, Units.val_one]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro h
    apply Units.ext
    ext i j
    have h1 := h (i, j)
    simp only [eqns, map_sub, sub_eq_zero] at h1
    rw [hx, Matrix.GeneralLinearGroup.map_apply, h1, Units.val_one, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp

end Matrix

end AlgebraicGeometry.KernelTowerStabilization

end

open AlgebraicGeometry.KernelTowerStabilization in
theorem solution
    {G : Scheme.{u}} [IsNoetherian G] (d : ℕ → ℕ)
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤))
    (hρ : ∀ (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G),
      ρ n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n x)) :
    ∃ N : ℕ, ∀ {T : Scheme.{u}} (x : T ⟶ G), (∀ n ≤ N, ρ n x = 1) → ∀ n, ρ n x = 1 := by
  obtain ⟨N, hN⟩ := exists_forall_kills_of_isNoetherian (G := G) (eqns d ρ)
  refine ⟨N, fun {T} x hx n => ?_⟩
  rw [eq_one_iff_kills d ρ hρ]
  exact hN x (fun m hm => (eq_one_iff_kills d ρ hρ m x).mp (hx m hm)) n
end S_AlgebraicGeometry_exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian
    {G : Scheme.{u}} [IsNoetherian G] (d : ℕ → ℕ)
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}}, (T ⟶ G) → GL (Fin (d n)) Γ(T, ⊤))
    (hρ : ∀ (n : ℕ) {T T' : Scheme.{u}} (ψ : T' ⟶ T) (x : T ⟶ G),
      ρ n (ψ ≫ x) = Matrix.GeneralLinearGroup.map ψ.appTop.hom (ρ n x)) :
    ∃ N : ℕ, ∀ {T : Scheme.{u}} (x : T ⟶ G), (∀ n ≤ N, ρ n x = 1) → ∀ n, ρ n x = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton.AlgebraicGeometry Opposite"
open Topology TopologicalSpace

universe u

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.IdealSheafData.le_ofIdeals_iff Scheme.Hom pointOfClosedPoint_apply pointOfClosedPoint LocallyOfFiniteType Spec Scheme LocallyOfFiniteType.jacobsonSpace Scheme.Hom.ideal_ker_le Scheme.IdealSheafData.ker_subschemeι Scheme.Hom.comp_appTop pointOfClosedPoint_comp IsClosedImmersion IsClosedImmersion.lift IsClosedImmersion.lift_fac Scheme.Hom.ker IsAffineOpen Scheme.IdealSheafData.ofIdealTop Scheme.Hom.comp_apply Scheme.IdealSheafData.ofIdealTop_ideal Scheme.IdealSheafData"
namespace ArtinianPointsDetect
p2m_open "AlgebraicGeometry"

section Sections

variable {X Y : Scheme.{u}}

theorem app_res_top (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, ⊤)) :
    (f.app U).hom ((Y.presheaf.map (homOfLE (le_top (a := U))).op).hom s) =
      (X.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U))).op).hom (f.appTop.hom s) := by
  have h := f.naturality (homOfLE (le_top (a := U))).op
  have h' := congrArg (fun φ => φ.hom s) h
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h'
  rw [h']
  rfl

theorem appTop_eq_zero_of_forall_app (f : X ⟶ Y) (s : Γ(Y, ⊤))
    (h : ∀ U : Y.affineOpens,
      (f.app U.1).hom ((Y.presheaf.map (homOfLE (le_top (a := U.1))).op).hom s) = 0) :
    f.appTop.hom s = 0 := by

  let V : Y.affineOpens → X.Opens := fun U => f ⁻¹ᵁ U.1
  have hcover : (⊤ : X.Opens) ≤ iSup V := by
    intro x _
    obtain ⟨U, hU, hxU⟩ : ∃ U : Y.Opens, IsAffineOpen U ∧ f x ∈ U := by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
      exact ⟨U, hU, hxU⟩
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf V ⊤ (fun U => homOfLE le_top) hcover
  intro U
  have hU := h U
  rw [app_res_top] at hU
  have h0 : (X.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U.1))).op).hom 0 = 0 := map_zero _
  exact hU.trans h0.symm

theorem ofIdealTop_le_ker (f : X ⟶ Y) (S : Set Γ(Y, ⊤)) (hS : ∀ s ∈ S, f.appTop.hom s = 0) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span S) ≤ f.ker := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.span_le]
  intro s hs
  rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, app_res_top, hS s hs, map_zero]

theorem subschemeι_appTop_eq_zero (S : Set Γ(Y, ⊤)) (s : Γ(Y, ⊤)) (hs : s ∈ S) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span S)).subschemeι.appTop.hom s = 0 := by
  set I := Scheme.IdealSheafData.ofIdealTop (X := Y) (Ideal.span S) with hI
  apply appTop_eq_zero_of_forall_app
  intro U
  have h1 : (Y.presheaf.map (homOfLE (le_top (a := U.1))).op).hom s ∈ I.ideal U := by
    rw [hI, Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hs)
  have h2 : I.ideal U ≤ RingHom.ker (I.subschemeι.app U.1).hom := by
    have h := Scheme.Hom.ideal_ker_le I.subschemeι U
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h
  exact h2 h1

end Sections

section Main

theorem main
    (k : Type u) [Field k] [IsAlgClosed k] {Z : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] (S : Set Γ(Z, ⊤))
    (e : Spec (CommRingCat.of k) ⟶ Z)
    (hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ Z), x ≫ q = t → (∀ s ∈ S, x.appTop.hom s = 0) → x = t ≫ e)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ Z) (hx : x ≫ q = t)
    (hs : ∀ s ∈ S, x.appTop.hom s = 0) : x = t ≫ e := by

  set I := Scheme.IdealSheafData.ofIdealTop (X := Z) (Ideal.span S) with hI
  let Z' : Scheme.{u} := I.subscheme
  let ι' : Z' ⟶ Z := I.subschemeι
  let q' : Z' ⟶ Spec (CommRingCat.of k) := ι' ≫ q
  have hι'S : ∀ s ∈ S, ι'.appTop.hom s = 0 := fun s hs => subschemeι_appTop_eq_zero S s hs
  haveI : JacobsonSpace Z' := LocallyOfFiniteType.jacobsonSpace q'

  have hclosed : ∀ z : Z', IsClosed ({z} : Set Z') → ι' z = e (IsLocalRing.closedPoint k) := by
    intro z hz
    let kz := pointOfClosedPoint q' z hz
    have h1 : (kz ≫ ι') ≫ q = 𝟙 _ := by
      rw [Category.assoc]; exact pointOfClosedPoint_comp q' z hz
    have h2 : ∀ s ∈ S, (kz ≫ ι').appTop.hom s = 0 := by
      intro s hs
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hι'S s hs, map_zero]
    have h3 : kz ≫ ι' = 𝟙 _ ≫ e := hart (𝟙 _) (kz ≫ ι') h1 h2
    rw [Category.id_comp] at h3
    have h4 := congrArg (fun φ : Spec (CommRingCat.of k) ⟶ Z => φ (IsLocalRing.closedPoint k)) h3
    simp only [Scheme.Hom.comp_apply] at h4
    rwa [pointOfClosedPoint_apply] at h4

  haveI : Subsingleton ↥Z' := by
    constructor
    intro z₁ z₂
    have hinj : Function.Injective ι' := ι'.isClosedEmbedding.injective
    have hcp : ∀ c ∈ closedPoints Z', closedPoints Z' = {c} := by
      intro c hc
      ext z
      constructor
      · intro hz
        exact hinj ((hclosed z hz).trans (hclosed c hc).symm)
      · rintro rfl; exact hc
    have hz₁ : z₁ ∈ closure (closedPoints Z') := by rw [closure_closedPoints]; trivial
    have hz₂ : z₂ ∈ closure (closedPoints Z') := by rw [closure_closedPoints]; trivial
    have hne : (closedPoints Z').Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, closure_empty] at hz₁
      exact hz₁
    obtain ⟨c, hc⟩ := hne
    rw [hcp c hc, (mem_closedPoints_iff.mp hc).closure_eq] at hz₁ hz₂
    rw [Set.mem_singleton_iff] at hz₁ hz₂
    rw [hz₁, hz₂]

  have hι' : ι' = q' ≫ e := hart q' ι' rfl hι'S

  have hker : ι'.ker ≤ x.ker := by
    show I.subschemeι.ker ≤ x.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact ofIdealTop_le_ker x S hs
  let x' : T ⟶ Z' := IsClosedImmersion.lift ι' x hker
  have hx' : x' ≫ ι' = x := IsClosedImmersion.lift_fac _ _ _
  calc x = x' ≫ ι' := hx'.symm
    _ = x' ≫ q' ≫ e := by rw [← hι']
    _ = (x' ≫ ι') ≫ q ≫ e := by simp only [q', Category.assoc]
    _ = t ≫ e := by rw [hx', ← Category.assoc, hx]

end Main

end AlgebraicGeometry.ArtinianPointsDetect

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {Z : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] (S : Set Γ(Z, ⊤))
    (e : Spec (CommRingCat.of k) ⟶ Z)
    (hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ Z), x ≫ q = t → (∀ s ∈ S, x.appTop.hom s = 0) → x = t ≫ e)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ Z) (hx : x ≫ q = t)
    (hs : ∀ s ∈ S, x.appTop.hom s = 0) : x = t ≫ e :=
  AlgebraicGeometry.ArtinianPointsDetect.main k q S e hart t x hx hs
end S_AlgebraicGeometry_eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton
    (k : Type u) [Field k] [IsAlgClosed k] {Z : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] (S : Set Γ(Z, ⊤))
    (e : Spec (CommRingCat.of k) ⟶ Z)
    (hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ Z), x ≫ q = t → (∀ s ∈ S, x.appTop.hom s = 0) → x = t ≫ e)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : T ⟶ Z) (hx : x ≫ q = t)
    (hs : ∀ s ∈ S, x.appTop.hom s = 0) : x = t ≫ e := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_isAffine_of_forall_act_eq
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_PartialAction_isAffine_of_forall_act_eq.GoodReductionJacobian"
open Topology

universe u

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp RelativeGroupLaw PartialAction PartialAction.exists_defined_act_eq_of_forall_act_eq PartialAction.exists_generalLinearGroup_jet_of_forall_defined_act_eq PartialAction.eq_one_of_forall_act_jet_eq_of_subsingleton RelativeGroupLaw.isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one"
namespace PartialAction
p2m_export "GoodReductionJacobian.PartialAction" "Defined act UnitActs Assoc Compatible hom exists_defined_act_eq_of_forall_act_eq exists_generalLinearGroup_jet_of_forall_defined_act_eq eq_one_of_forall_act_jet_eq_of_subsingleton"
namespace FixedPointCriterion
p2m_open "GoodReductionJacobian.PartialAction GoodReductionJacobian"

section General

variable {k : Type u} [Field k]

theorem isNoetherian_of_locallyOfFiniteType {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [QuasiCompact f] [LocallyOfFiniteType f] : IsNoetherian G := by
  haveI : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem tower_down {d : ℕ → ℕ} {G : Scheme.{u}} {f : G ⟶ Spec (CommRingCat.of k)}
    (ρ : ∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      SchemeHomOver t f → GL (Fin (d n)) Γ(T, ⊤))
    (hmono : ∀ (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ (n + 1) t x = 1 → ρ n t x = 1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f)
    (N : ℕ) (hN : ρ N t x = 1) : ∀ n ≤ N, ρ n t x = 1 := by
  induction N with
  | zero => intro n hn; obtain rfl : n = 0 := Nat.le_zero.mp hn; exact hN
  | succ N ih =>
    intro n hn
    rcases Nat.lt_or_eq_of_le hn with h | rfl
    · exact ih (hmono N t x hN) n (Nat.lt_succ_iff.mp h)
    · exact hN

theorem map_eq_one_iff {R S : Type u} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (c : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map φ c = 1 ↔
      ∀ i j : Fin n, φ (((c : Matrix (Fin n) (Fin n) R) - 1) i j) = 0 := by
  constructor
  · intro h i j
    have hij := congrArg (fun m : GL (Fin n) S => (m : Matrix (Fin n) (Fin n) S) i j) h
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at hij
    rw [Matrix.sub_apply, map_sub, hij, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · intro h
    apply Units.ext
    ext i j
    have hij := h i j
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at hij
    rw [Units.val_one, Matrix.GeneralLinearGroup.map_apply, hij, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

end General

section Assembly

theorem isAffine
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (hfix : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hd : a.Defined γ P₀),
      a.act γ P₀ hd = P₀) :
    IsAffine G := by

  have hall : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀ :=
    fun t γ =>
      GoodReductionJacobian.PartialAction.exists_defined_act_eq_of_forall_act_eq
        k f L p a ha P₀ he hfix t γ

  obtain ⟨d, ρ, hmul, hnat, hmono, hfaith⟩ :=
    GoodReductionJacobian.PartialAction.exists_generalLinearGroup_jet_of_forall_defined_act_eq
      k f L p a hu ha P₀ hall

  haveI : IsNoetherian G := isNoetherian_of_locallyOfFiniteType f
  obtain ⟨N, hN⟩ :=
    AlgebraicGeometry.exists_forall_generalLinearGroup_eq_one_of_forall_le_of_isNoetherian
      (G := G) d (fun n {T} (x : T ⟶ G) => ρ n (x ≫ f) ⟨x, rfl⟩)
      (fun n {T} {T'} ψ x => by
        have h := hnat n (x ≫ f) ((ψ ≫ x) ≫ f) ψ (Category.assoc ψ x f).symm ⟨x, rfl⟩
        exact h)

  have hallone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ N t x = 1 → ∀ n, ρ n t x = 1 := by
    intro T t x h n
    obtain ⟨x, rfl⟩ := x
    exact hN x (fun m hm => tower_down ρ hmono (x ≫ f) ⟨x, rfl⟩ N h m hm) n

  obtain ⟨u, hu_def⟩ : ∃ u : SchemeHomOver f f, u = ⟨𝟙 G, Category.id_comp f⟩ := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : GL (Fin (d N)) Γ(G, ⊤), c = ρ N f u := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Set Γ(G, ⊤), S =
      Set.range (fun ij : Fin (d N) × Fin (d N) =>
        (((c : Matrix (Fin (d N)) (Fin (d N)) Γ(G, ⊤)) - 1) ij.1 ij.2)) := ⟨_, rfl⟩
  have hρc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ N t x = Matrix.GeneralLinearGroup.map x.1.appTop.hom c := by
    intro T t x
    have h := hnat N f t x.1 x.2 u
    have hx : GoodReductionJacobian.schemeHomOverComp x.1 x.2 u = x := by
      subst hu_def
      exact Subtype.ext (Category.comp_id x.1)
    rw [hx, ← hc_def] at h
    exact h
  have hker : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      ρ N t x = 1 ↔ ∀ s ∈ S, x.1.appTop.hom s = 0 := by
    intro T t x
    rw [hρc, map_eq_one_iff, hS_def]
    constructor
    · rintro h s ⟨⟨i, j⟩, rfl⟩
      exact h i j
    · intro h i j
      exact h _ ⟨⟨i, j⟩, rfl⟩

  obtain ⟨e, he_def⟩ : ∃ e : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, e = L.one (𝟙 _) :=
    ⟨_, rfl⟩
  have hone : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)),
      (L.one t).1 = t ≫ e.1 := by
    intro T t
    have h := L.one_natural (𝟙 (Spec (CommRingCat.of k))) t t (Category.comp_id t)
    rw [he_def]
    exact (congrArg Subtype.val h).symm

  have hart : ∀ {T : Scheme.{u}} [Subsingleton ↥T] (t : T ⟶ Spec (CommRingCat.of k))
      [LocallyOfFiniteType t] (x : T ⟶ G), x ≫ f = t → (∀ s ∈ S, x.appTop.hom s = 0) →
      x = t ≫ e.1 := by
    intro T _ t _ x hx hs
    have h1 : ρ N t ⟨x, hx⟩ = 1 := (hker t ⟨x, hx⟩).mpr hs
    have hn : ∀ n, ρ n t ⟨x, hx⟩ = 1 := hallone t ⟨x, hx⟩ h1
    have hxe :=
      GoodReductionJacobian.PartialAction.eq_one_of_forall_act_jet_eq_of_subsingleton
        k f L p V ι hι a hc P₀ t ⟨x, hx⟩ (fun n jn hjn => hfaith n t ⟨x, hx⟩ jn hjn (hn n))
    rw [← hone t]
    exact congrArg Subtype.val hxe

  refine
    GoodReductionJacobian.RelativeGroupLaw.isAffine_of_smooth_of_forall_generalLinearGroup_eq_one_imp_eq_one
      L (d N) (fun t x => ρ N t x) (fun t x y => hmul N t x y)
      (fun t t' ψ hψ x => hnat N t t' ψ hψ x) ?_
  intro T t x h1
  have hs : ∀ s ∈ S, x.1.appTop.hom s = 0 := (hker t x).mp h1
  have hx :=
    AlgebraicGeometry.eq_comp_of_forall_appTop_eq_zero_of_forall_subsingleton
      k f S e.1 (fun {T} _ t _ x hx hs => hart t x hx hs) t x.1 x.2 hs
  apply Subtype.ext
  rw [hx, hone t]

end Assembly

end GoodReductionJacobian.PartialAction.FixedPointCriterion

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (hfix : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hd : a.Defined γ P₀),
      a.act γ P₀ hd = P₀) :
    IsAffine G :=
  GoodReductionJacobian.PartialAction.FixedPointCriterion.isAffine k f L p V ι hι a hu ha hc P₀ he hfix
end S_GoodReductionJacobian_PartialAction_isAffine_of_forall_act_eq
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.isAffine_of_forall_act_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hu : a.UnitActs L) (ha : a.Assoc L) (hc : a.Compatible L V ι hι)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (he : a.Defined (L.one (𝟙 (Spec (CommRingCat.of k)))) P₀)
    (hfix : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hd : a.Defined γ P₀),
      a.act γ P₀ hd = P₀) :
    IsAffine G := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_isAffine_of_forall_act_eq.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_PartialAction_isAffine_of_forall_exists_defined_act_eq
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hfix : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :
    IsAffine G := by

  have hP : GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k)))
      (Category.comp_id (𝟙 (Spec (CommRingCat.of k)))) P₀ = P₀ :=
    Subtype.ext (Category.id_comp _)

  have key : ∀ (γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
      (X : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p), X = P₀ →
      (∃ hd : a.Defined γ X, a.act γ X hd = X) →
      a.Defined γ P₀ ∧ ∀ hd : a.Defined γ P₀, a.act γ P₀ hd = P₀ := by
    rintro γ X rfl ⟨hd', h'⟩
    exact ⟨hd', fun _ => h'⟩
  have hk : ∀ γ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      a.Defined γ P₀ ∧ ∀ hd : a.Defined γ P₀, a.act γ P₀ hd = P₀ :=
    fun γ => key γ _ hP (hfix (𝟙 _) γ)
  exact GoodReductionJacobian.PartialAction.isAffine_of_forall_act_eq k f L p V ι hι a hu ha hc P₀
    (hk (L.one _)).1 (fun γ hd => (hk γ).2 hd)
end S_GoodReductionJacobian_PartialAction_isAffine_of_forall_exists_defined_act_eq
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.nsmul_zero GoodReductionJacobian.RelativeGroupLaw.mem_torsionSubset GoodReductionJacobian.RelativeGroupLaw.nsmul_succ NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe GoodReductionJacobian.RelativePic0Candidate.mk.sizeOf_spec GoodReductionJacobian.Pic0PointsComparison.mk.injEq JacobianVarietyScheme.JacobianSchemeData.mk.injEq GoodReductionJacobian.Pic0PointsComparison.mk.sizeOf_spec JacobianVarietyScheme.JacobianSchemeData.mk.sizeOf_spec GoodReductionJacobian.RelativePic0Candidate.mk.injEq

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.PartialAction.isAffine_of_forall_exists_defined_act_eq
    (k : Type u) [Field k] [IsAlgClosed k] {G : Scheme.{u}} (f : G ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [QuasiCompact f] [ConnectedSpace G] [Smooth f]
    (L : RelativeGroupLaw k f)
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [IsIntegral P]
    (V : G.Opens) [Nonempty (V : Scheme.{u})] (ι : (V : Scheme.{u}) ⟶ P) [IsOpenImmersion ι]
    (hι : ι ≫ p = V.ι ≫ f)
    (a : PartialAction k f p) (hc : a.Compatible L V ι hι) (hu : a.UnitActs L) (ha : a.Assoc L)
    (P₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) p)
    (hfix : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (γ : SchemeHomOver t f),
      ∃ hd : a.Defined γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀),
        a.act γ (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) hd =
          GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) P₀) :
    IsAffine G := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_PartialAction_isAffine_of_forall_exists_defined_act_eq.solution
end
