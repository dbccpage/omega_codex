import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Tilt.CompatibleSystems
noncomputable section
open Classical
namespace PadicSections.G.TiltConstruction
variable {C : Type} [NormedField C] [IsUltrametricDist C] {l : ℕ} [Fact l.Prime]
  [Fact ¬ IsUnit (l : ball C)] [IsAdicComplete (Ideal.span {(l : ball C)}) (ball C)]

def gb (γ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) : ball C →+* ball C :=
  (γ.comp (ball C).subtype).codRestrict (ball C) (fun x => by
    rw [ball_mem, RingHom.comp_apply, hγ]; exact ball_norm x)

theorem coe_gb_apply (γ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) (x : ball C) :
    ((gb γ hγ x : ball C) : C) = γ x := rfl

def gq (γ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) : ModP (ball C) l →+* ModP (ball C) l :=
  Ideal.quotientMap _ (gb γ hγ) (Ideal.span_le.2 (Set.singleton_subset_iff.2 (by
    rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)))

def gp (γ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) : PreTilt (ball C) l →+* PreTilt (ball C) l :=
  Perfection.map l (gq γ hγ)

theorem gp_eq_ofSeq (γ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) (x : PreTilt (ball C) l) :
    gp γ hγ x = ofSeq (fun n => gb γ hγ (seq x n)) (fun n => by rw [← map_pow, preTilt_seq_succ_pow]) := by
  apply Perfection.ext
  intro n
  change gq γ hγ (PreTilt.coeff n x) = PreTilt.coeff n _
  rw [coeff_ofSeq, coeff_eq_mk_seq, gq, Ideal.quotientMap_mk]

theorem untilt_gp (γ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) (x : PreTilt (ball C) l) :
    ut' (gp γ hγ x) = γ (ut' x) := by
  rw [gp_eq_ofSeq, ut', untilt_ofSeq, coe_gb_apply]
  rfl

theorem gp_gp_of_leftInverse (γ δ : C →+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) (hδ : ∀ z, ‖δ z‖ = ‖z‖)
    (h : ∀ z, δ (γ z) = z) (x : PreTilt (ball C) l) : gp δ hδ (gp γ hγ x) = x := by
  apply Perfection.ext
  intro n
  change gq δ hδ (gq γ hγ (PreTilt.coeff n x)) = PreTilt.coeff n x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  rw [← hy, gq, gq, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_gb_apply, coe_gb_apply, h]

theorem act_holds (γ : C ≃+* C) (hγ : ∀ z, ‖γ z‖ = ‖z‖) :
    ∃ g : TiltField₂ C l ≃+* TiltField₂ C l, ∀ a, sh (g a) = γ (sh a) := by
  have hγ' : ∀ z, ‖(γ.symm : C →+* C) z‖ = ‖z‖ := fun z => by
    rw [← hγ ((γ.symm : C →+* C) z)]; simp
  have hγr : ∀ z, ‖(γ : C →+* C) z‖ = ‖z‖ := fun z => hγ z
  let Φ : PreTilt (ball C) l ≃+* PreTilt (ball C) l :=
    RingEquiv.ofRingHom (gp (γ : C →+* C) hγr) (gp (γ.symm : C →+* C) hγ')
      (RingHom.ext fun x => gp_gp_of_leftInverse _ _ _ _ (fun z => by simp) x)
      (RingHom.ext fun x => gp_gp_of_leftInverse _ _ _ _ (fun z => by simp) x)
  refine ⟨IsFractionRing.ringEquivOfRingEquiv (K := TiltField₂ C l) (L := TiltField₂ C l) Φ, fun a => ?_⟩
  obtain ⟨f, g, hg, rfl⟩ := ex_div a
  have hΦg : Φ g ≠ 0 := fun h0 => hg (Φ.injective (h0.trans (map_zero Φ).symm))
  rw [map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, sh_div hΦg, sh_div hg, map_div₀]
  change ut' (gp (γ : C →+* C) hγr f) / ut' (gp (γ : C →+* C) hγr g) = _
  rw [untilt_gp, untilt_gp]
  rfl

end PadicSections.G.TiltConstruction
