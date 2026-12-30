import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeLine
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GenericComponents
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.SelectedPart
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.Main
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFrobeniusRoots
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (WD lf)
open ArtinGaloisProofs.F8_blocks (weilCharacterValue chv_eq_of_artin_eq ext_data v_deg0 res_unit f_uniq)
open ArtinGaloisProofs.SelectedPartAuxiliaryPlace (residualNebentypusCharacter residualNebentypusCharacter_isChi residualNebentypusCharacter_unit_eq_log frame_ex C3)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
  {i : Fin D.r} {w : RamanujanSelberg.Pl D.K}

theorem uni_val (hv : PlaceLiesAbove w (D.q i n)) (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (he : e.Over) :
    Valued.v (e.f (D.unif i n) : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨e0, he0, -, -, hnorm⟩ := ext_data ArtinGaloisProofs.l3b.llc hv
  rw [f_uniq e e0 he he0]
  have hnu := SymplecticTransfer.norm_of_val _ (D.hunif i n)
  have hqq : SymplecticTransfer.qv (D.q i n) = SymplecticTransfer.qv w :=
    congrArg (fun q : ℕ => (q : ℝ)) (ArtinGaloisProofs.a5_l5s.q_eq e0 (ArtinGaloisProofs.F8_blocks.deg_one hv e0 he0))
  have h0 : e0.f (D.unif i n) ≠ 0 := fun h => by
    have h' : Valued.v (D.unif i n) = 0 := by rw [e0.f.injective (h.trans (map_zero e0.f).symm)]; exact map_zero _
    exact WithZero.exp_ne_zero ((D.hunif i n).symm.trans h')
  obtain ⟨k, hk, hkn⟩ := ArtinGaloisProofs.F8_blocks.v_exp h0
  rw [hnorm] at hkn
  have hk1 : k = -1 := by
    refine (zpow_right_inj₀ (by linarith [SymplecticTransfer.one_lt_residueCard₇ w]) (SymplecticTransfer.one_lt_residueCard₇ w).ne').1 ?_
    rw [← hkn, ← hqq]; exact hnu
  rw [← hk1]; exact hk

theorem cast_dim {M : ℕ} (h : D.N = M) {ar : LocalCorrespondence.ArtinMapFamily} {r : LocalCorrespondence.Rec} (Φ : (lf w).W) (χq : (lf w).K →*₀ ℂ)
    (σ0 σ' : LocalCorrespondence.Irr (lf w) D.N) (R : Multiset ℂ) (h1 : PlaceLiesAbove w (D.qt i n) → σ' = σ0)
    (h2 : ¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ0 σ') (hg : σ'.Generic)
    (hU : ∃ U' : Fin D.N → WD (lf w) 1, WD.IsSum U' 0 (r (lf w) _ σ') ∧
      ∀ k : Fin D.N, (k.val < B.b + 1 → (U' k).Unr ∧ ‖B.iC.symm ((U' k).ρ Φ 0 0) - 1‖ < 1) ∧
        (B.b + 1 ≤ k.val → (∀ g, LocalCorrespondence.LF.deg g = 0 → (U' k).ρ g 0 0 = χq (ar (lf w) g : (lf w).K)) ∧ (U' k).N = 0 ∧
          ‖B.iC.symm ((U' k).ρ Φ 0 0) + 1‖ < 1))
    (hR : ((r (lf w) _ σ').ρ Φ).charpoly.roots = R) :
    ∃ σ : LocalCorrespondence.Irr (lf w) M,
      ((PlaceLiesAbove w (D.qt i n) → h ▸ σ0 = σ) ∧ (¬ PlaceLiesAbove w (D.qt i n) → IsThTw (h ▸ σ0) σ)) ∧ σ.Generic ∧
      (∃ U' : Fin M → WD (lf w) 1, WD.IsSum U' 0 (r (lf w) _ σ) ∧
        ∀ k : Fin M, (k.val < B.b + 1 → (U' k).Unr ∧ ‖B.iC.symm ((U' k).ρ Φ 0 0) - 1‖ < 1) ∧
          (B.b + 1 ≤ k.val → (∀ g, LocalCorrespondence.LF.deg g = 0 → (U' k).ρ g 0 0 = χq (ar (lf w) g : (lf w).K)) ∧ (U' k).N = 0 ∧
            ‖B.iC.symm ((U' k).ρ Φ 0 0) + 1‖ < 1)) ∧
      ((r (lf w) _ σ).ρ Φ).charpoly.roots = R := by
  subst h
  exact ⟨σ', ⟨fun ho => (h1 ho).symm, h2⟩, hg, hU, hR⟩

theorem c3_of (hv : PlaceLiesAbove w (D.q i n)) (hE : EvF n χ φ f) (hB : Blk χ i n w φ)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    {σ σ' : LocalCorrespondence.Irr (lf w) D.N} (hσ : ArtinGalois.Aut.Loc w φ σ) (h1 : PlaceLiesAbove w (D.qt i n) → σ' = σ)
    (h2 : ¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ σ') {π : (w.adicCompletion D.K)ˣ}
    (hπ : Valued.v (π : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ))
    (e : LocalCorrespondence.Ext (lf (D.q i n)) (lf w)) (he : e.Over) (hu : e.f (D.unif i n) = (π : w.adicCompletion D.K))
    (Φ : (lf w).W) (hart : ((ar (lf w) Φ : (lf w).Kˣ) : (lf w).K) = (π : w.adicCompletion D.K)) :
    C3 (x := lf w) B.iC ar r B.b σ' (residualNebentypusCharacter f hv hπ) Φ := by
  obtain ⟨U, hU, hb⟩ := hB ar ε r hL (r (lf w) D.N σ) (r (lf w) D.N σ')
    ⟨σ, hσ, ⟨1, by simp, fun w => by simp⟩⟩ (fun ho => by rw [h1 ho])
    (fun ho => hL.2.2.dual _ _ _ _ (ArtinGalois.Fam.gKDual_holds _ _ _ _ (h2 ho)))
  refine ⟨U, hU, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨ha, hb'⟩ := (hb e he k).1 hk
    exact ⟨ha, hb' (ar (lf w) Φ) _ (hart.trans hu.symm) fun g hg => chv_eq_of_artin_eq hL _ hg⟩
  · obtain ⟨ha, hb'⟩ := (hb e he k).2 hk
    refine ⟨fun τ hτ => ?_, ArtinGaloisProofs.F8B_tor.nil_one _,
      hb' (ar (lf w) Φ) _ (hart.trans hu.symm) fun g hg => chv_eq_of_artin_eq hL _ hg⟩
    have hvz := v_deg0 hL.1 τ hτ
    obtain ⟨t, y, ht, hy⟩ := res_unit ArtinGaloisProofs.l3b.llc hv hvz
    rw [residualNebentypusCharacter_unit_eq_log hv hπ ArtinGaloisProofs.l3b.llc hE hvz ht e he (hy e he)]
    exact ha (ar (lf w) τ) y t hvz ht (hy e he) τ rfl

theorem roots_of {r : LocalCorrespondence.Rec} {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {σ σ' : LocalCorrespondence.Irr (lf w) D.N}
    (h1 : PlaceLiesAbove w (D.qt i n) → σ' = σ) (h2 : ¬ PlaceLiesAbove w (D.qt i n) → IsThTw σ σ')
    {U : Fin D.N → WD (lf w) 1} {V : WD (lf w) D.N} (hiso : WD.Iso (r (lf w) D.N σ) V)
    (hU : WD.IsSum U 0 V) (Φ : (lf w).W) :
    ((r (lf w) _ σ').ρ Φ).charpoly.roots = (Finset.univ : Finset (Fin D.N)).val.map
      (fun j => if PlaceLiesAbove w (D.qt i n) then (U j).ρ Φ 0 0 else ((U j).ρ Φ 0 0)⁻¹) := by
  have hs : WD.IsSum U 0 (r (lf w) D.N σ) := ArtinGaloisProofs.l3b.isSum_of_iso₂ hU (ArtinGaloisProofs.l3b.iso_symm hiso)
  by_cases ho : PlaceLiesAbove w (D.qt i n)
  · rw [h1 ho, roots_charpoly_of_isSum hs Φ]
    simp only [if_pos ho]
    rfl
  · have hd := hL.2.2.dual (lf w) D.N σ σ' (ArtinGalois.Fam.gKDual_holds _ _ _ _ (h2 ho))
    obtain ⟨W, hW, hWc⟩ := ArtinGaloisProofs.F8_blocks.dual_sum hs hd
    rw [roots_charpoly_of_isSum hW Φ]
    simp only [if_neg ho, hWc]
    rfl

end ArtinGaloisProofs.LocalFrobeniusRoots

open ArtinGaloisProofs.LocalFrobeniusRoots in
open ArtinGalois.Fam in
theorem ArtinGalois.Fam.localParameterTwoBlocks_holds : ArtinGalois.Fam.LocalParameterTwoBlocks := by
  unfold ArtinGalois.Fam.LocalParameterTwoBlocks
  intro B D c W0 _ _ n χ f φ hn _ hF hE i w hv _ ar ε r hL e Φ U he hΦ hBl
  obtain ⟨⟨V, ⟨σ0, hσ0, hiso⟩, hsum⟩, -⟩ := hBl
  have hπ := uni_val hv e he
  rw [← hΦ] at hπ
  obtain ⟨σ', -, -, h1, h2⟩ := ArtinGaloisProofs.SelectedPartAuxiliaryPlace.frame_ex hv σ0
  have hblk : Blk χ i n w φ := hF.2.2.2.2.2.2 i w hn hv
  have hg0 : σ0.Generic := genIn _ _ φ w σ0 hF.1 hσ0
  have hg : σ'.Generic := by
    by_cases ho : PlaceLiesAbove w (D.qt i n)
    · rw [h1 ho]; exact hg0
    · exact ArtinGalois.Fam.genTw_holds _ _ _ _ (h2 ho) hg0
  have hN : D.N = 2 * B.b + 1 := B.hp
  obtain ⟨σ, hloc, hsg, hsU, hsR⟩ := cast_dim hN Φ
    (ArtinGaloisProofs.SelectedPartAuxiliaryPlace.residualNebentypusCharacter f hv hπ) σ0 σ' _ h1 h2 hg
    (c3_of hv hE hblk hL hσ0 h1 h2 hπ e he hΦ.symm Φ rfl) (roots_of hL h1 h2 hiso hsum Φ)
  exact ⟨σ, ArtinGaloisProofs.SelectedPartAuxiliaryPlace.residualNebentypusCharacter f hv hπ, ⟨hN, σ0, hσ0, hloc⟩, hsg, ArtinGaloisProofs.SelectedPartAuxiliaryPlace.residualNebentypusCharacter_isChi hv hπ,
    ArtinGaloisProofs.SelectedPartAuxiliaryPlace.q_near ArtinGaloisProofs.l3b.llc hn hv, hsU, hsR⟩
