import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.LocalFactors
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.AdicCompletionFacts
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly

section hat
variable {T : Type} [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime]

theorem exists_lift_hat {B : Type} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (f : T →+* B) (hf : ∀ a, IsUnit (f a) ↔ a ∉ 𝔭) :
    ∃ G : Hat 𝔭 →+* B, IsLocalHom G ∧ ∀ a, G (toHat 𝔭 a) = f a := by
  obtain ⟨G, hG⟩ := exists_lift (maximalIdeal (Localization.AtPrime 𝔭)) (maximalIdeal B)
      (IsLocalization.lift (M := 𝔭.primeCompl) (g := f) fun s => (hf s).2 s.2) (by
        rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
        intro a ha
        simpa [hf] using ha)
  have hG' : ∀ a, G (toHat 𝔭 a) = f a := fun a => (hG (algebraMap T _ a)).trans (by simp)
  refine ⟨G, ((local_hom_TFAE G).out 1 3).2 ?_, hG'⟩
  rw [maxHat_eq, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_comap, hG', mem_maximalIdeal, mem_nonunits_iff, hf, not_not]
  exact ha

theorem hom_ext_hat {C : Type} [CommRing C] [IsLocalRing C] [IsHausdorff (maximalIdeal C) C]
    (φ ψ : Hat 𝔭 →+* C) [IsLocalHom φ] [IsLocalHom ψ] (h : ∀ a, φ (toHat 𝔭 a) = ψ (toHat 𝔭 a)) : φ = ψ := by
  have hloc : φ.comp (algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭)) =
      ψ.comp (algebraMap (Localization.AtPrime 𝔭) (Hat 𝔭)) :=
    IsLocalization.ringHom_ext 𝔭.primeCompl (RingHom.ext fun a => h a)
  have hm : ∀ (χ : Hat 𝔭 →+* C), IsLocalHom χ → ∀ (n : ℕ) (w : Hat 𝔭), w ∈ maximalIdeal (Hat 𝔭) ^ n →
      χ w ∈ maximalIdeal C ^ n := by
    intro χ hχ n w hw
    have := Ideal.mem_map_of_mem χ hw
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono (((local_hom_TFAE χ).out 1 3).1 hχ) n this
  ext z
  refine sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal C) fun n => ?_)
  obtain ⟨a, ha⟩ := completion_approx (maximalIdeal (Localization.AtPrime 𝔭)).fg_of_isNoetherianRing n z
  rw [← AdicCompletion.maximalIdeal_eq_map] at ha
  have e : φ z - ψ z = φ (z - algebraMap _ (Hat 𝔭) a) - ψ (z - algebraMap _ (Hat 𝔭) a) := by
    have := congrArg (fun g => g a) hloc
    simp only [RingHom.comp_apply] at this
    rw [map_sub, map_sub, this]; ring
  rw [e]
  exact sub_mem (hm φ inferInstance n _ ha) (hm ψ inferInstance n _ ha)

end hat

section field
variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] (𝔮 : Ideal S) [𝔮.IsPrime]

theorem part_field (L : Type) [Field L] (y : T →+* L) (σ : Hat 𝔮 →+* L)
    (hyσ : y.comp (algebraMap S T) = σ.comp (toHat 𝔮)) :
    ∃ (𝔭 : Ideal T) (_ : 𝔭.IsPrime) (F : Hat 𝔮 →+* Hat 𝔭) (Y : Hat 𝔭 →+* L),
      IsHatMap (algebraMap S T) 𝔮 𝔭 F ∧ Y.comp (toHat 𝔭) = y ∧ Y.comp F = σ := by
  letI : Algebra S L := (σ.comp (toHat 𝔮)).toAlgebra
  let σ' : Hat 𝔮 →ₐ[S] L := { σ with commutes' := fun s => rfl }
  let y' : T →ₐ[S] L := { y with commutes' := fun s => RingHom.congr_fun hyσ s }
  let φ : TensorProduct S (Hat 𝔮) T →ₐ[S] L := Algebra.TensorProduct.lift σ' y' (fun _ _ => Commute.all _ _)
  have hφL : ∀ r, φ (algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r) = σ r := by
    intro r; rw [Algebra.TensorProduct.algebraMap_apply]; simp [φ, σ', y']
  have hφR : ∀ t, φ (Algebra.TensorProduct.includeRight t) = y t := by
    intro t; simp [φ, σ', y']
  obtain ⟨M, hM, hKM⟩ := Ideal.exists_le_maximal (RingHom.ker φ.toRingHom) (RingHom.ker_ne_top _)
  obtain ⟨e, he, heM, jumpPattern_of_ne⟩ := exists_idem (R := Hat 𝔮) M
  haveI : IsLocalRing (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) := isLocalRing_quot M he heM jumpPattern_of_ne
  haveI : Module.Finite (Hat 𝔮) (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (Hat 𝔮) _).toLinearMap Ideal.Quotient.mk_surjective
  haveI := complete_of_finite (R := Hat 𝔮) (A := TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})
  have hφe : φ (1 - e) = 0 := by
    have h1 : φ e ≠ 0 := fun h0 => heM (hKM h0)
    have h2 : φ e * φ (1 - e) = 0 := by rw [← map_mul, mul_sub, mul_one, he.eq, sub_self, map_zero]
    exact (mul_eq_zero.1 h2).resolve_left h1
  let φ' : (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) →+* L :=
    Ideal.Quotient.lift _ φ.toRingHom (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      change φ (c * (1 - e)) = 0
      rw [map_mul, hφe, mul_zero])
  let gT : T →+* (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) :=
    (Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight : T →ₐ[S] _).toRingHom
  let gR : Hat 𝔮 →+* (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) := algebraMap _ _
  have hST : ∀ s : S, gT (algebraMap S T s) = gR (toHat 𝔮 s) := by
    intro s
    simp only [gT, gR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply S (Hat 𝔮) (TensorProduct S (Hat 𝔮) T)]
    rfl
  haveI hgR : IsLocalHom gR := ⟨fun a ha => by
    by_contra h
    exact (le_of_max (R := Hat 𝔮) (A := TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) (maximalIdeal (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}))
      (Ideal.mem_map_of_mem (algebraMap (Hat 𝔮) _) (show a ∈ maximalIdeal (Hat 𝔮) from h))) ha⟩
  set 𝔭 := (maximalIdeal (TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e})).comap gT with h𝔭
  have hcomap : 𝔭.comap (algebraMap S T) = 𝔮 := by
    ext a
    rw [Ideal.mem_comap, h𝔭, Ideal.mem_comap, hST, mem_maximalIdeal, map_mem_nonunits_iff, ← mem_maximalIdeal,
      toHat_mem_iff]
  obtain ⟨G, hGl, hG⟩ := exists_lift_hat (B := TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) 𝔭 gT (fun a => by
    rw [h𝔭, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not])
  obtain ⟨F, hFl, hF⟩ := exists_lift_hat 𝔮 ((toHat 𝔭).comp (algebraMap S T)) (fun a => by
    rw [RingHom.comp_apply, isUnit_toHat_iff, ← Ideal.mem_comap, hcomap])
  haveI := hGl
  haveI := hFl
  have hGF : G.comp F = gR := hom_ext_hat (C := TensorProduct S (Hat 𝔮) T ⧸ Ideal.span {1 - e}) 𝔮 (G.comp F) gR (fun a => by
    rw [RingHom.comp_apply, hF, RingHom.comp_apply, hG, hST])
  refine ⟨𝔭, inferInstance, F, φ'.comp G, ⟨hFl, fun a => hF a⟩, ?_, ?_⟩
  · ext t
    rw [RingHom.comp_apply, RingHom.comp_apply, hG]
    exact hφR t
  · ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply G F, hGF]
    exact hφL r

end field
end ArtinGaloisProofs.AdicCompletionFacts
