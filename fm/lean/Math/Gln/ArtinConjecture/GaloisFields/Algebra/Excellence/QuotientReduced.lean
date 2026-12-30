import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.UniversalProperty
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.ConductorAdjoinRoot
open IsLocalRing ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.AdicCompletionFacts

theorem flat_hat {T : Type} [CommRing T] [IsNoetherianRing T] (𝔭 : Ideal T) [𝔭.IsPrime] :
    Module.Flat T (Hat 𝔭) := by
  haveI : Module.Flat T (Localization.AtPrime 𝔭) := IsLocalization.flat _ 𝔭.primeCompl
  exact Module.Flat.trans T (Localization.AtPrime 𝔭) (Hat 𝔭)

theorem quot_inj {T : Type} [CommRing T] [IsNoetherianRing T] (𝔓 𝔮 : Ideal T) [𝔓.IsPrime] [𝔮.IsPrime]
    (hle : 𝔮 ≤ 𝔓) [(𝔓.map (Ideal.Quotient.mk 𝔮)).IsPrime] :
    ∃ G : Hat 𝔓 ⧸ 𝔮.map (toHat 𝔓) →+* Hat (𝔓.map (Ideal.Quotient.mk 𝔮)), Function.Injective G := by
  have hI : 𝔮.map (toHat 𝔓) ≤ maximalIdeal (Hat 𝔓) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    exact (toHat_mem_iff 𝔓 q).2 (hle hq)
  haveI : Nontrivial (Hat 𝔓 ⧸ 𝔮.map (toHat 𝔓)) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hI)
  haveI : IsLocalRing (Hat 𝔓 ⧸ 𝔮.map (toHat 𝔓)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI : IsAdicComplete (maximalIdeal (Hat 𝔓 ⧸ 𝔮.map (toHat 𝔓))) (Hat 𝔓 ⧸ 𝔮.map (toHat 𝔓)) :=
    complete_of_finite (R := Hat 𝔓)
  haveI hmk : IsLocalHom (Ideal.Quotient.mk (𝔮.map (toHat 𝔓))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hmem : ∀ a : T, Ideal.Quotient.mk 𝔮 a ∈ 𝔓.map (Ideal.Quotient.mk 𝔮) ↔ a ∈ 𝔓 :=
    fun a => Ideal.mem_quotient_iff_mem hle
  obtain ⟨G, hGl, hG⟩ := exists_lift_hat 𝔓 ((toHat (𝔓.map (Ideal.Quotient.mk 𝔮))).comp (Ideal.Quotient.mk 𝔮))
    (fun a => by rw [RingHom.comp_apply, isUnit_toHat_iff, hmem])
  have hker : 𝔮.map (toHat 𝔓) ≤ RingHom.ker G := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    rw [Ideal.mem_comap, RingHom.mem_ker, hG, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let f' : T ⧸ 𝔮 →+* Hat 𝔓 ⧸ 𝔮.map (toHat 𝔓) := Ideal.Quotient.lift 𝔮
    ((Ideal.Quotient.mk (𝔮.map (toHat 𝔓))).comp (toHat 𝔓)) (fun q hq => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ hq)
  obtain ⟨H, hHl, hH⟩ := exists_lift_hat (𝔓.map (Ideal.Quotient.mk 𝔮)) f' (fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hmem]
    show IsUnit (Ideal.Quotient.mk (𝔮.map (toHat 𝔓)) (toHat 𝔓 a)) ↔ _
    rw [isUnit_map_iff, isUnit_toHat_iff])
  haveI := hGl
  haveI := hHl
  have hcomp : H.comp G = Ideal.Quotient.mk (𝔮.map (toHat 𝔓)) :=
    hom_ext_hat 𝔓 _ _ fun a => by
      rw [RingHom.comp_apply, hG, RingHom.comp_apply, hH]
      rfl
  refine ⟨Ideal.Quotient.lift _ G (fun x hx => RingHom.mem_ker.1 (hker hx)), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hy : G y = 0 := by rwa [Ideal.Quotient.lift_mk] at hz
  calc Ideal.Quotient.mk _ y = (H.comp G) y := by rw [hcomp]
    _ = 0 := by rw [RingHom.comp_apply, hy, map_zero]

theorem quot_reduced {T : Type} [CommRing T] [IsNoetherianRing T] (𝔓 𝔮 : Ideal T) [𝔓.IsPrime] [𝔮.IsPrime]
    (hred : 𝔮 ≤ 𝔓 → ∀ _ : (𝔓.map (Ideal.Quotient.mk 𝔮)).IsPrime, IsReduced (Hat (𝔓.map (Ideal.Quotient.mk 𝔮)))) :
    IsReduced (Hat 𝔓 ⧸ 𝔮.map (algebraMap T (Hat 𝔓))) := by
  by_cases hle : 𝔮 ≤ 𝔓
  · haveI : (𝔓.map (Ideal.Quotient.mk 𝔮)).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)
    haveI := hred hle this
    obtain ⟨G, hG⟩ := quot_inj 𝔓 𝔮 hle
    exact isReduced_of_injective G hG
  · obtain ⟨q, hq, hqP⟩ := Set.not_subset.1 hle
    have htop : 𝔮.map (algebraMap T (Hat 𝔓)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hq) ((isUnit_toHat_iff 𝔓 q).2 hqP)
    haveI : Subsingleton (Hat 𝔓 ⧸ 𝔮.map (algebraMap T (Hat 𝔓))) := by
      rw [htop]; exact Ideal.Quotient.subsingleton_iff.2 rfl
    exact ⟨fun x _ => Subsingleton.elim x 0⟩
end ArtinGaloisProofs.ConductorAdjoinRoot
