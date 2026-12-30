import Mathlib
import Gln.AlgebraicGeometry.Resolution.Charts.CoordChart
import Gln.AlgebraicGeometry.Resolution.Charts.HypersurfaceChart
import Gln.AlgebraicGeometry.Resolution.Coordinates.ConstantCodim
import Gln.AlgebraicGeometry.Resolution.Coordinates.CoordSubscheme
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverEmbedding
import Gln.AlgebraicGeometry.Resolution.Principalization.ClosedEmbedding.CoverGeom
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem comap_subschemeι_self {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem card_transportFinset (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (transportFinset m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => complEmb m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [mem_transportFinset] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (complEmb_notMem m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ hEq
    exact (complEmb m ({a} : Finset (Fin m))).injective hEq
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := exists_complEmb m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, mem_transportFinset_of_complEmb_eq m S a hb2 ht, ht⟩

namespace CoverDatum

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem comap_glueIdeal_subschemeι (C : CoverDatum p τ I c) :
    C.toCoverData.glueIdeal.comap C.toCoverData.glueIdeal.subschemeι = ⊥ :=
  comap_subschemeι_self C.toCoverData.glueIdeal

theorem ker_starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.starFactor =
      (Scheme.Hom.ker C.starEmb).comap C.toCoverData.glueIdeal.subschemeι := by
  have h := Scheme.Hom.ker_comp C.starFactor C.toCoverData.glueIdeal.subschemeι
  rw [C.starFactor_comp] at h
  rw [h, comap_pushforward_of_isClosedImmersion]

theorem hasConstantCodim_starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] :
    HasConstantCodim (C.toCoverData.glueIdeal.subschemeι ≫ C.proj ≫ p) C.starFactor
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    MaxContactBody.CoverData.exists_summandι_base_eq C.toCoverData (C.starEmb.base x)
  have hmemU : C.starEmb.base x ∈ C.toCoverData.summandOpen i := by
    rw [← hy]
    exact Set.mem_range_self y
  have hprojmem : C.toCoverData.totalMap.base (C.starEmb.base x) ∈ C.toCoverData.opens i := by
    rw [← hy]
    exact MaxContactBody.CoverData.totalMap_summandι_mem C.toCoverData i y
  have h1 : τ.base (C.starToBase.base x)
      = C.toCoverData.totalMap.base (C.starEmb.base x) := by
    have h0 : C.starToBase ≫ τ = C.starEmb ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.starFiber ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, hfar⟩ | ⟨n, ch, S, j, hcard, hjS, hker, hloc⟩
  · exfalso
    refine hfar (C.starToBase.base x) ?_
    rw [h1]
    exact hprojmem
  · have hUaff : IsAffineOpen (C.toCoverData.summandOpen i) :=
      MaxContactBody.CoverData.isAffineOpen_summandOpen C.toCoverData i (C.isAffine i)
    have hkse : Scheme.Hom.ker C.starEmb
        = (Scheme.Hom.ker τ).comap C.toCoverData.totalMap := C.ker_starEmb
    have hH : restrictIdeal C.toCoverData.glueIdeal (C.toCoverData.summandOpen i) =
        (C.toCoverData.summandChart i ch).coordIdeal {j} := by
      rw [MaxContactBody.CoverData.restrictIdeal_glueIdeal_summandOpen C.toCoverData i,
        MaxContactBody.CoverData.summandChart_coordIdeal C.toCoverData i ch {j}, hloc]
    have h2 := MaxContactBody.CoverData.restrictIdeal_comap_totalMap_summandOpen
      C.toCoverData i (Scheme.Hom.ker τ)
    have h3 := MaxContactBody.CoverData.summandChart_coordIdeal C.toCoverData i ch S
    have hZ : restrictIdeal (Scheme.Hom.ker C.starEmb) (C.toCoverData.summandOpen i) =
        (C.toCoverData.summandChart i ch).coordIdeal S := by
      rw [hkse, h3]
      exact h2.trans (by rw [hker])
    have hb : C.toCoverData.glueIdeal.subschemeι.base (C.starFactor.base x)
        = C.starEmb.base x := by
      have h4 := congrArg (fun f : C.starFiber ⟶ C.toCoverData.total => f.base x)
        C.starFactor_comp
      simpa using h4
    refine ⟨C.toCoverData.glueIdeal.subschemeι ⁻¹ᵁ C.toCoverData.summandOpen i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.toCoverData.summandChart i ch).restrictToSubscheme hUaff C.toCoverData.glueIdeal {j} hH,
      transportFinset n S j, ?_, ?_⟩
    · show C.toCoverData.glueIdeal.subschemeι.base (C.starFactor.base x) ∈
        C.toCoverData.summandOpen i
      rw [hb]
      exact hmemU
    · rw [card_transportFinset n S j hjS, hcard]
    · rw [C.ker_starFactor]
      exact restrictIdeal_comap_subschemeι_eq_coordIdeal (C.toCoverData.summandChart i ch)
        hUaff (Scheme.Hom.ker C.starEmb) C.toCoverData.glueIdeal S j hZ hH

theorem isIso_starFactor (C : CoverDatum p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.starFactor := by
  have hkse : Scheme.Hom.ker C.starEmb
      = (Scheme.Hom.ker τ).comap C.toCoverData.totalMap := C.ker_starEmb
  have hkey : Scheme.Hom.ker C.starEmb = C.toCoverData.glueIdeal := by
    rw [hkse]
    refine MaxContactBody.CoverData.ext_of_comap_summandι C.toCoverData (fun i => ?_)
    have e1 : C.toCoverData.glueIdeal.comap (C.toCoverData.summandι i)
        = C.toCoverData.localIdeal i :=
      MaxContactBody.CoverData.comap_glueIdeal_summandι C.toCoverData i
    have e2 : ((Scheme.Hom.ker τ).comap C.toCoverData.totalMap).comap
          (C.toCoverData.summandι i)
        = restrictIdeal (Scheme.Hom.ker τ) (C.toCoverData.opens i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        MaxContactBody.CoverData.summandι_comp_totalMap C.toCoverData i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, hfar⟩ | ⟨n, ch, S, j, hcard, hjS, hker, hloc⟩
    · rw [hloc]
      exact restrictIdeal_ker_eq_top_of_not_mem τ (C.toCoverData.opens i) hfar
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at hjS
        rw [hjS]
      rw [hker, hloc, hS]
  have hker0 : Scheme.Hom.ker C.starFactor = ⊥ := by
    rw [C.ker_starFactor, hkey, C.comap_glueIdeal_subschemeι]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker0

end CoverDatum

end Hironaka

end
