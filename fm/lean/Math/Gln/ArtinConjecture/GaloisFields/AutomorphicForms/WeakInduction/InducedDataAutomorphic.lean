import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.UnramifiedPartIndependence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (trAt)

section part
variable {F : Type} [Field F] [NumberField F]
def part (S : RamanujanSelberg.RealIsobaricSum F) (I : Finset (Fin S.r)) : RamanujanSelberg.RealIsobaricSum F :=
  ⟨I.card, fun j => S.f (I.equivFin.symm j).1, fun _ => 0⟩

theorem part_sum {A : Type} [AddCommMonoid A] (S : RamanujanSelberg.RealIsobaricSum F) (I : Finset (Fin S.r)) (g : RamanujanSelberg.Form F → A) :
    ∑ j, g ((part S I).f j) = ∑ i ∈ I, g (S.f i) := by
  rw [← Finset.sum_coe_sort I]
  exact I.equivFin.symm.sum_comp fun i => g (S.f i.1)

theorem part_isSum {S : RamanujanSelberg.RealIsobaricSum F} (h : IsSum S) (I : Finset (Fin S.r)) : IsSum (part S I) :=
  ⟨fun _ => rfl, fun _ => h.2 _⟩
end part

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
variable {Φ₀ : Dat ℚ} {φ₀ : Fam ℚ} {Z0 : Set (RamanujanSelberg.Pl ℚ)}
include H

theorem tr_one {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.tr 1 = n := by
  simp [WD.tr, map_one]

theorem match_U (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hZ : Z0.Finite)
    (mk : ∀ T : Set (RamanujanSelberg.Pl ℚ), T.Finite → ∃ G : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0, ∀ l ∈ T, G.sp l) :
    ∃ G : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0, ∀ p ∉ Z0, ∀ w,
      ∑ i, (if UnramifiedOutside₂ r Z0 (G.A.f i) then trAt r (G.A.f i) p w else 0) = (φ₀.fin p).tr w := by
  obtain ⟨G0, -⟩ := mk ∅ Set.finite_empty
  refine ⟨G0, fun p hp w => ?_⟩
  obtain ⟨Gp, hGp⟩ := mk {p} (Set.finite_singleton p)
  obtain ⟨G2, hG2⟩ := mk (Z0 ∪ G0.bad ∪ Gp.bad) ((hZ.union G0.bad_finite₂).union Gp.bad_finite₂)
  have h02 := core2 H G0 G2 (fun l hl => hG2 l (by rcases hl with h | h <;> simp [h])) p w
  have h12 := core1 H hR Gp G2 (fun l hl => hG2 l (by rcases hl with h | h <;> simp [h])) p w
  have hex := Gp.exact p hp w
  have hsp := hGp p rfl
  have h1 : ∀ j, trAt r (Gp.α j) p w = 1 := fun j => (Gp.trivAt p hsp j).2 w
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h12 hex
  rw [hex] at h12
  have hd : (Gp.d : ℂ) ≠ 0 := by
    have : 0 < Gp.d := Fin.pos Gp.j₀
    exact_mod_cast this.ne'
  have h3 : ∑ m, (if UnramifiedOutside₂ r Z0 (G2.A.f m) then trAt r (G2.A.f m) p w else 0) = (φ₀.fin p).tr w := by
    have : (φ₀.fin p).tr w * Gp.d = (∑ m, (if UnramifiedOutside₂ r Z0 (G2.A.f m) then trAt r (G2.A.f m) p w else 0)) * Gp.d := by
      rw [h12, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp [mul_comm]
    exact (mul_right_cancel₀ hd this).symm
  rw [h02, h3]

theorem exists_isobaric_sum_ae_eq_data (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hZ : Z0.Finite) (hφ₀ : HasDat φ₀ Φ₀)
    (mk : ∀ T : Set (RamanujanSelberg.Pl ℚ), T.Finite → ∃ G : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0, ∀ l ∈ T, G.sp l) :
    ∃ U : RamanujanSelberg.RealIsobaricSum ℚ, IsSum U ∧ EqAtAlmostAllPlaces (isobaricSumDatum U) Φ₀ := by
  obtain ⟨G, hG⟩ := match_U H hR hZ mk
  let I := Finset.univ.filter fun i => UnramifiedOutside₂ r Z0 (G.A.f i)
  let U := part G.A I
  have hU : IsSum U := part_isSum G.hA I
  obtain ⟨X, hX⟩ := (H.main.comp a ε r H.isl ℚ U hU.2).1
  have htr : ∀ p ∉ Z0, (X.fin p).tr = (φ₀.fin p).tr := fun p hp => funext fun w => by
    rw [sum_trAt H hR hU hX, part_sum G.A I (fun f => trAt r f p w), Finset.sum_filter]
    exact hG p hp w
  have hnear : ArtinGalois.Par.Near X φ₀ := Filter.mem_of_superset hZ.compl_mem_cofinite fun p hp => htr p hp
  have hdat := ((H.main.comp a ε r H.isl ℚ U hU.2).2 X hX).2.1
  have := (H.ops.2.1 a ε r H.isl ℚ ℚ).2.2.2.2.2 X φ₀ (isobaricSumDatum U) Φ₀ hdat hφ₀
  exact ⟨U, hU, (this.1 hnear).2⟩

end ArtinGaloisProofs.WeakInductionTransitivity
