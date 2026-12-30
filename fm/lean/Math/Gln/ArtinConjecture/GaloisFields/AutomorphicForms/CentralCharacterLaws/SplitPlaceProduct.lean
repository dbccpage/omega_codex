import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacterLaws.IdeleCharacterProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.GlobalCentralLaw
open ArtinGaloisProofs.F8B_cen ArtinGaloisProofs.a12_conj ArtinGalois.PW

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem c_snd_congr (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) {x x' : RamanujanSelberg.Ad k} {w : RamanujanSelberg.Pl k}
    (h : x.2 (conjOf w) = x'.2 (conjOf w)) : (c x).2 w = (c x').2 w := by
  have e := c_norm c hc (x - x') w
  rw [map_sub] at e
  have e1 : (c x - c x').2 w = (c x).2 w - (c x').2 w := rfl
  have e2 : (x - x').2 (conjOf w) = x.2 (conjOf w) - x'.2 (conjOf w) := rfl
  rw [e1, e2, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at e
  exact e

theorem c_fst_one (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) {y : RamanujanSelberg.Ad k} (hy : y.1 = 1) : (c y).1 = 1 := by
  have hs : y = eI + inF y.2 := by
    refine Prod.ext ?_ ?_
    · show y.1 = (1 : InfiniteAdeleRing k) + 0
      rw [hy, add_zero]
    · show y.2 = 0 + y.2
      rw [zero_add]
  have hI : (c eI).1 = 1 := by
    have := congrArg Prod.fst (congrArg c (finiteIdempotent_add_infiniteIdempotent (k := k)))
    rw [map_add, map_one] at this
    change (c eF).1 + (c eI).1 = 1 at this
    rwa [map_finiteIdempotent_fst c hc, zero_add] at this
  rw [hs, map_add, map_inF c hc]
  show (c eI).1 + 0 = 1
  rw [add_zero, hI]

theorem inv_fst_one {u : (RamanujanSelberg.Ad k)ˣ} (hu : (u : RamanujanSelberg.Ad k).1 = 1) : ((u⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).1 = 1 := by
  have := congrArg Prod.fst (Units.inv_mul u)
  change ((u⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).1 * (u : RamanujanSelberg.Ad k).1 = 1 at this
  rwa [hu, mul_one] at this

end ArtinGaloisProofs.GlobalCentralLaw

namespace ArtinGaloisProofs.GlobalCentralLaw
open ArtinGaloisProofs.F8B_cen ArtinGaloisProofs.a12_conj ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Cen2
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem law (M : (RamanujanSelberg.Ad k)ˣ →* ℂ) (hM : Continuous M) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)
    (S : Finset (RamanujanSelberg.Pl k)) (hSs : ∀ w ∈ S, conjOf w ≠ w)
    (hunr : ∀ w, w ∉ S → ∀ x : (w.adicCompletion k)ˣ, Valued.v (x : w.adicCompletion k) = 1 → M (loc w x) = 1)
    (hin : ∀ w, w ∉ S → conjOf w = w → ∀ x : (w.adicCompletion k)ˣ, M (loc w x) = 1)
    (hnorm : ∀ y, M (y * Units.map c.toMonoidHom y) = 1) (z : (RamanujanSelberg.Ad k)ˣ) :
    M (zFin z) = ∏ᶠ v : (places k).V, if (places k).split v then
      (M (finitePlaceIdele v.1 (zc v.1 (z⁻¹ * Units.map c.toRingHom.toMonoidHom z))))⁻¹ else 1 := by
  set N : Set (RamanujanSelberg.Pl k) := {w | ¬ Chosen w} with hN
  set y : (RamanujanSelberg.Ad k)ˣ := cut N false (zFin z) with hy
  set r : (RamanujanSelberg.Ad k)ˣ := zFin z * (y * Units.map c.toMonoidHom y)⁻¹ with hr
  have hzf1 : ((zFin z : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).1 = 1 := rfl
  have hy1 : (y : RamanujanSelberg.Ad k).1 = 1 := rfl
  have hcy1 : ((Units.map c.toMonoidHom y : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).1 = 1 := c_fst_one c hc hy1
  have hr1 : (r : RamanujanSelberg.Ad k).1 = 1 := by
    show (zFin z : RamanujanSelberg.Ad k).1 * (((y * Units.map c.toMonoidHom y)⁻¹ : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).1 = 1
    rw [inv_fst_one (u := y * Units.map c.toMonoidHom y) (by
      show (y : RamanujanSelberg.Ad k).1 * ((Units.map c.toMonoidHom y : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k).1 = 1
      rw [hy1, hcy1, one_mul]), hzf1, one_mul]
  have hMr : M (zFin z) = M r := by
    rw [hr, map_mul, map_inv, hnorm, inv_one, mul_one]
  rw [hMr, ideleCharacter_eq_finprod_local M hM S hunr r hr1]
  have hzfw : ∀ w, evF w ((zFin z : (RamanujanSelberg.Ad k)ˣ) : RamanujanSelberg.Ad k) = evF w (z : RamanujanSelberg.Ad k) := fun w => rfl
  have hyin : ∀ w, w ∈ N → evF w (y : RamanujanSelberg.Ad k) = evF w (z : RamanujanSelberg.Ad k) := fun w h =>
    (evalFinite_truncateAdele N false _ w).trans (if_pos h)
  have hyout : ∀ w, w ∉ N → evF w (y : RamanujanSelberg.Ad k) = 1 := fun w h =>
    (evalFinite_truncateAdele N false _ w).trans (if_neg h)
  have hrw : ∀ w, evF w (r : RamanujanSelberg.Ad k) = evF w (z : RamanujanSelberg.Ad k) *
      (evF w (y : RamanujanSelberg.Ad k) * (c (y : RamanujanSelberg.Ad k)).2 w)⁻¹ := fun w => by
    rw [hr, Units.val_mul, map_mul, evalFinite_inv, Units.val_mul, map_mul, hzfw]
    rfl
  set G : (places k).V → ℂ := fun v => if (places k).split v then
      (M (finitePlaceIdele v.1 (zc v.1 (z⁻¹ * Units.map c.toRingHom.toMonoidHom z))))⁻¹ else 1 with hG
  set f : RamanujanSelberg.Pl k → ℂ := fun w => if h : Chosen w then G ⟨w, h⟩ else 1 with hf
  have hGf : ∏ᶠ v : (places k).V, G v = ∏ᶠ w, f w := by
    rw [show (∏ᶠ v : (places k).V, G v) = ∏ᶠ v : {w : RamanujanSelberg.Pl k // Chosen w}, f v.1 from
      finprod_congr fun v => by simp only [hf]; rw [dif_pos v.2]; rfl]
    rw [finprod_subtype_eq_finprod_cond]
    refine finprod_congr fun w => ?_
    rw [finprod_eq_if]
    by_cases h : Chosen w
    · rw [if_pos h]
    · rw [if_neg h]; simp only [hf]; rw [dif_neg h]
  show _ = ∏ᶠ v : (places k).V, G v
  rw [hGf]
  refine finprod_congr fun w => ?_
  by_cases hw : Chosen w
  · have hfw : f w = G ⟨w, hw⟩ := by simp only [hf]; rw [dif_pos hw]
    rw [hfw]
    have hwN : w ∉ N := fun h => h hw
    by_cases hs : conjOf w = w
    · have hGv : G ⟨w, hw⟩ = 1 := by
        simp only [hG]
        rw [if_neg (show ¬ (places k).split ⟨w, hw⟩ from fun h => h hs)]
      rw [hGv]
      exact hin w (fun h => hSs w h hs) hs _
    · have hcN : conjOf w ∈ N := by
        show ¬ Chosen (conjOf w)
        intro h'
        exact hs (ArtinGaloisProofs.g1true.conjOf_of_chosen hw h')
      have hGv : G ⟨w, hw⟩ = (M (finitePlaceIdele w (zc w (z⁻¹ * Units.map c.toRingHom.toMonoidHom z))))⁻¹ := by
        simp only [hG]
        rw [if_pos (show (places k).split ⟨w, hw⟩ from hs)]
      have hcy : (c (y : RamanujanSelberg.Ad k)).2 w = (c (z : RamanujanSelberg.Ad k)).2 w := c_snd_congr c hc (hyin _ hcN)
      have hu : zc w r = (zc w (z⁻¹ * Units.map c.toRingHom.toMonoidHom z))⁻¹ := by
        apply Units.ext
        rw [ideleComponent_val_eq_evF, hrw, hyout w hwN, one_mul, Units.val_inv_eq_inv_val, ideleComponent_val_eq_evF, hcy, Units.val_mul, map_mul,
          evalFinite_inv, mul_inv, inv_inv]
        rfl
      rw [hGv, finiteUnitIdele_eq_loc, hu, map_inv, map_inv]
  · have hfw : f w = 1 := by simp only [hf]; rw [dif_neg hw]
    rw [hfw]
    have hwN : w ∈ N := hw
    have hcC : Chosen (conjOf w) := (ArtinGaloisProofs.g1true.chosen_or w).resolve_left hw
    have hcN : conjOf w ∉ N := fun h => h hcC
    have hcy : (c (y : RamanujanSelberg.Ad k)).2 w = (c (1 : RamanujanSelberg.Ad k)).2 w := c_snd_congr c hc (hyout _ hcN)
    have hu : zc w r = 1 := by
      apply Units.ext
      rw [ideleComponent_val_eq_evF, hrw, hyin w hwN, hcy, map_one]
      show evF w (z : RamanujanSelberg.Ad k) * (evF w (z : RamanujanSelberg.Ad k) * 1)⁻¹ = 1
      rw [mul_one, mul_inv_cancel₀ (evalFinite_ne_zero z w)]
    rw [hu, map_one, map_one]

end ArtinGaloisProofs.GlobalCentralLaw
