import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.PositiveSymmetry.BlockSide
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps

theorem main (hL : LeviSphericalHeckeCommutative) (hN : LevelSubgroupOpenCompactAllBases) : PosSym := by
  intro B D n cc w hcc hw j n' hOv e he k k' hk hk' t t' ht ht' Rs Rs' hR hR' g
  have hU : (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) = LevelSubgroupConditions D n cc := (hN B D n cc hcc).1
  have h1U : (1 : FiniteAdelicGL₁₁ D) ∈ LevelSubgroupConditions D n cc := by rw [← hU]; exact (LevelSubgroup D n cc).one_mem
  have one_at : ∀ (v : RamanujanSelberg.Pl D.K) (z : FiniteAdelicGL₁₁ D), atW D v z = 1 →
      (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v z ∈ Ucg (D := D) v) ∧
      (D.LiesAbovePlaceSet₂ D.P v → atW D v z ∈ BlockCongruenceSubgroup D v (D.N - 1) cc) ∧ (D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) v → atW D v z ∈ BlockCongruenceSubgroup D v (B.b + 1) 1) ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) v → atW D v z ∈ IntegralGeneralLinear₃ D v) := by
    intro v z hz
    have := h1U v
    rw [map_one] at this
    rw [hz]; exact this
  obtain ⟨i0, hi0⟩ : ∃ i, PlaceLiesAbove w (D.q i n) := by
    obtain ⟨v, hv, hov⟩ := hw
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split_ifs at hv
    · exact hv.elim
    · obtain ⟨i, rfl⟩ := hv; exact ⟨i, hov⟩
  have notS : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w := by
    rintro ⟨v, hv, hov⟩
    rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hi0] at hv
    exact D.qS _ _ hv.1
  have notP : ¬ D.LiesAbovePlaceSet₂ D.P w := by
    rintro ⟨v, hv, hov⟩
    rw [ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hov hi0] at hv
    exact D.qS _ _ (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv)
  have inBad : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ n) w := by
    obtain ⟨v, hv, hov⟩ := hw; exact ⟨v, Or.inr hv, hov⟩
  let J : Subgroup (LocalGeneralLinear D w) := (LevelSubgroup D n cc).comap (loc w D.N)
  have memJ : ∀ a, a ∈ J ↔ a ∈ ParahoricSideSet (pw D w) := by
    intro a
    rw [← mem_parahoric_iff_mem_parahoricSideSet]
    show loc w D.N a ∈ LevelSubgroup D n cc ↔ _
    rw [← SetLike.mem_coe, hU]
    constructor
    · intro h
      have := (h w).2.2.1 hw
      rwa [localComponent_loc_self] at this
    · intro ha v
      by_cases hv : v = w
      · subst hv
        rw [localComponent_loc_self]
        exact ⟨fun h => absurd h notS, fun h => absurd h notP, fun _ => ha, fun h => absurd inBad h⟩
      · exact one_at v _ (localComponent_loc_of_ne hv a)
  have hg : GlobHyp (atW D w) (loc w D.N) (LevelSubgroup D n cc) J := by
    refine ⟨fun a => localComponent_loc_self w a, fun a z hz => (comm_loc hz (fun u h => localComponent_loc_of_ne h a)).symm,
      fun a => Iff.rfl, fun u hu => ?_⟩
    show loc w D.N (atW D w u) ∈ LevelSubgroup D n cc
    have hu' : u ∈ LevelSubgroupConditions D n cc := by rw [← hU]; exact hu
    rw [← SetLike.mem_coe, hU]
    intro v
    by_cases hv : v = w
    · subst hv; rw [localComponent_loc_self]; exact hu' v
    · exact one_at v _ (localComponent_loc_of_ne hv _)
  have hu0 : D.unif j n' ≠ 0 := by
    intro h0
    have := D.hunif j n'
    rw [h0, Valuation.map_zero] at this
    exact WithZero.zero_ne_coe this
  have hx0 : e (D.unif j n') ≠ 0 := (map_ne_zero e).2 hu0
  have hx : Valued.v (e (D.unif j n')) < 1 := ((ArtinGalois.Fam.eUnif_holds B D j n' w hOv).2 e e he he).1
  have hl := positive_localComponent_of_isLocAt_diagonal w J memJ k _ hx0 hx t ht
  have hl' := positive_localComponent_of_isLocAt_diagonal w J memJ k' _ hx0 hx t' ht'
  have htl : ∀ s : FiniteAdelicGL₁₁ D, ∀ a, IsLocAt D w a s → s = loc w D.N (atW D w s) := fun s a hs =>
    adelicGroup_ext_localComponent fun u => by
      by_cases hu : u = w
      · subst hu; rw [localComponent_loc_self]
      · rw [localComponent_loc_of_ne hu, hs.2 u hu]
  have hR2 : IsDoubleCosetLeftReps (LevelSubgroup D n cc) (loc w D.N (atW D w t)) Rs := by rw [← htl t _ ht]; exact hR
  have hR2' : IsDoubleCosetLeftReps (LevelSubgroup D n cc) (loc w D.N (atW D w t')) Rs' := by rw [← htl t' _ ht']; exact hR'
  have eL := mem_L0 w J memJ
  refine glob_sym hg hR2 hR2' (fun Rl Rl' h1 h2 h => loc_sym (mkS (pw D w) J memJ) hl hl' ?_ h1 h2 h) g
  intro Ll Ll' h0 hh0 c1 c2
  have conv : ∀ {a : LocalGeneralLinear D w} {R : Finset (LocalGeneralLinear D w)}, IsDoubleCosetLeftReps (mkS (pw D w) J memJ).L0 a R → ArtinGalois.Fam.IsLeviDoubleCosetRepresentatives D w (B.b + 1) a R := by
    intro a R hc
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨u, hu, u', hu', ex⟩ := hc.1 x hx
      exact ⟨u, (eL u).1 hu, u', (eL u').1 hu', ex⟩
    · obtain ⟨x, ⟨hx, hx'⟩, hxu⟩ := hc.2 y (by
        obtain ⟨u, hu, u', hu', ey⟩ := hy
        exact ⟨u, (eL u).2 hu, u', (eL u').2 hu', ey⟩)
      exact ⟨x, ⟨hx, (eL _).1 hx'⟩, fun z hz => hxu z ⟨hz.1, (eL _).2 hz.2⟩⟩
  have hblock : ∀ M ∈ [(atW D w t).val, (atW D w t').val, h0.val], ∀ i j : Fin D.N,
      (i.val < B.b + 1 ↔ ¬ j.val < B.b + 1) → M i j = 0 := by
    intro M hM i j hij
    have hne : i ≠ j := by rintro rfl; exact iff_not_self hij
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl
    · rw [ht.1]; unfold dgK; exact Matrix.diagonal_apply_ne _ hne
    · rw [ht'.1]; unfold dgK; exact Matrix.diagonal_apply_ne _ hne
    · exact entry_eq_zero_of_mem_LKs (pw D w) hh0 ((pw_iff_not_pw_iff w i j).2 hij)
  have hs := hL B D w (B.b + 1) (atW D w t) (atW D w t') h0 Ll Ll' hblock (conv c1) (conv c2)
  calc ((Ll ×ˢ Ll').filter fun q => (q.1 * q.2)⁻¹ * h0 ∈ (mkS (pw D w) J memJ).L0).card
      = ((Ll ×ˢ Ll').filter fun q => q.2⁻¹ * q.1⁻¹ * h0 ∈ IntegralBlockLevi D w (B.b + 1)).card := by
        congr 1; exact Finset.filter_congr fun q _ => by rw [mul_inv_rev, eL]
    _ = ((Ll' ×ˢ Ll).filter fun q => q.2⁻¹ * q.1⁻¹ * h0 ∈ IntegralBlockLevi D w (B.b + 1)).card := hs
    _ = _ := by
        congr 1; exact Finset.filter_congr fun q _ => by rw [mul_inv_rev, eL]

end ArtinGaloisProofs.PositiveMonoidSymmetry

theorem ArtinGalois.Fam.posSymJ_holds : ArtinGalois.Fam.PosSymJ := by
  unfold ArtinGalois.Fam.PosSymJ
  exact ArtinGaloisProofs.PositiveMonoidSymmetry.main
