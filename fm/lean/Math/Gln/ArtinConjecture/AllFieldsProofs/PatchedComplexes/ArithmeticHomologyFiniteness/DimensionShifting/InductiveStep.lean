import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.PointwiseChainMap
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.KernelSplitting
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.SumMapLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_of_exact {R A B C : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g)
    (hA : Module.Finite R A) (hC : Module.Finite R C) : Module.Finite R B := by
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_⟩
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq, h.linearMap_ker_eq, LinearMap.range_eq_map]
    exact hA.fg_top.map f

theorem fin_pos {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {S : Set (Pl K)} {A : Set (Pos K)}
    (π : Submodule R (GA K N → W)) (i : ℤ) (hi : i > 0) : Module.Finite R ((functionChainComplex X S π A).homology i) := by
  have hs : Subsingleton ((functionChainComplex X S π A).sc i).X₂ := ArtinAllFields.EF.Sh.ExactFreeChains.nonpos X (S := S) (A := A) π i hi
  have hz : IsZero ((functionChainComplex X S π A).homology i) :=
    ShortComplex.isZero_homology_of_isZero_X₂ ((functionChainComplex X S π A).sc i) (ModuleCat.isZero_of_subsingleton _)
  have := ModuleCat.subsingleton_of_isZero hz
  exact Module.Finite.of_finite

theorem step_fin {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ)
    {J J' : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) (h' : IsCompactOpenSubgroupAt S J') (le : J' ≤ J) (nor : (J'.subgroupOf J).Normal)
    (fi : (J'.subgroupOf J).FiniteIndex)
    (fin' : ∀ (W' : Rep.{0} R J') [Module.Finite R W'] (i : ℤ), Module.Finite R ((functionChainComplex X S (typedJ S J' W') A).homology i))
    (i : ℤ) (ih : ∀ (V : Rep.{0} R J) [Module.Finite R V], Module.Finite R ((functionChainComplex X S (typedJ S J V) A).homology (i + 1)))
    (W : Rep.{0} R J) [Module.Finite R W] : Module.Finite R ((functionChainComplex X S (typedJ S J W) A).homology i) := by
  classical
  have := fi
  have : Fintype (J ⧸ J'.subgroupOf J) := Fintype.ofFinite _
  have h₁ : ∀ f ∈ typedJ S J (inducedKernelModule (J'.subgroupOf J) W),
      (fun a => (LinearMap.ker (sig (J'.subgroupOf J) W)).subtype (f a)) ∈ typedJ S J (inducedModule₃ (J'.subgroupOf J) W) := by
    rintro f ⟨hf, C, hC, z⟩
    exact ⟨fun a j => by simp only [hf a j]; rfl, C, hC, fun a h => by simp only [z a h, map_zero]⟩
  have h₂ : ∀ f ∈ typedJ S J (inducedModule₃ (J'.subgroupOf J) W), (fun a => sig (J'.subgroupOf J) W (f a)) ∈ typedJ S J W := by
    rintro f ⟨hf, C, hC, z⟩
    exact ⟨fun a j => by simp only [hf a j]; exact sig_eqv _ _ _ _, C, hC, fun a h => by simp only [z a h, map_zero]⟩
  have z0 : ∀ w, sig (J'.subgroupOf J) W ((LinearMap.ker (sig (J'.subgroupOf J) W)).subtype w) = 0 := fun w => w.2
  let SC := ShortComplex.mk (pmap X S A (LinearMap.ker (sig (J'.subgroupOf J) W)).subtype
      (typedJ S J (inducedKernelModule (J'.subgroupOf J) W)) (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)))
    (pmap X S A (sig (J'.subgroupOf J) W) (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)) (typedJ S J W))
    (pmap_comp_zero _ _ h₁ h₂ z0)
  have hSE : SC.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        (pmap_exact _ _ h₁ h₂ z0 (fun s F m nn => split_sig W X s m nn) n))
      ((ModuleCat.mono_iff_injective _).2 (pmap_inj _ h₁ (fun s F m nn a ha => Subtype.ext (nn a ha)) n))
      ((ModuleCat.epi_iff_surjective _).2 (pmap_surj _ h₂ (fun F m => lift_sig h h' le nor m) n))
  have hM : Module.Finite R ((functionChainComplex X S (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)) A).homology i) := by
    have hev := ev_typed (S := S) le W
    let E := pmap X S A (ev1 J' W) (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)) (typedJ S J' (restrictToSubgroupModule le W))
    have bij : ∀ n, Function.Bijective (E.f n).hom := fun n =>
      ⟨pmap_inj _ hev (fun s F m nn => mem_vanish_of_ev1_mem_vanish_via_shapiro W X hA h s m nn) n,
        pmap_surj _ hev (fun F m => ⟨_, shapiroMap_mem_coef le W h h' m, ev1_shapiroMap le W h' m⟩) n⟩
    have : ∀ n, IsIso (E.f n) := fun n => (ConcreteCategory.isIso_iff_bijective _).2 (bij n)
    have : IsIso E := HomologicalComplex.Hom.isIso_of_components E
    have : Module.Finite R (restrictToSubgroupModule le W) := inferInstanceAs (Module.Finite R W)
    have := fin' (restrictToSubgroupModule le W) i
    exact Module.Finite.equiv (HomologicalComplex.homologyMapIso (asIso E) i).symm.toLinearEquiv
  have : Module.Finite R (inducedKernelModule (J'.subgroupOf J) W) :=
    inferInstanceAs (Module.Finite R (LinearMap.ker (sig (J'.subgroupOf J) W)))
  have hK := ih (inducedKernelModule (J'.subgroupOf J) W)
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (hSE.homology_exact₃ i (i + 1) rfl)
  exact finite_of_exact _ _ ex hM hK

end ArtinAllFieldsProofs.NeatLevelResolution
