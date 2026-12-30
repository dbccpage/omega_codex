import Gln.ArtinConjecture.GaloisFields.Families.BaseChangePeriods.FixedCoefficients
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped Classical NumberField
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGaloisProofs.rk_l6
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP Lies PlaceLiesAbove Off)

set_option maxHeartbeats 800000 in
theorem n_K_l6_holds : ArtinGalois.ReciprocityTheoremAssembly.N_K_l6 := by
  unfold N_K_l6 K_l6 AllR
  intro _ fin _sin _ext _coord hB B Δ _rec D₀ 𝓦 hW _enl
  unfold FamilySystemLaws.basicFamilyLaws
  intro i k₀ u hu
  have hseed := hW.seed i (hW.c k₀) (hW.big k₀)
  obtain ⟨P, L, hPm, hL, H⟩ := fin.familyComparison₂ B (hW.D i) (hW.c k₀) (hW.A i) _ _ (hW.𝓕 i k₀) (hW.a i k₀) hseed
    (exists_under (hW.fits i) u hu).choose
  have hsu := (exists_under (hW.fits i) u hu).choose_spec
  choose v hv using fun w : RamanujanSelberg.Pl (hW.D i).K => ArtinGaloisProofs.F8T_form.ex_lies w
  let q : RamanujanSelberg.Pl (hW.D i).K → QPlace := fun w => ⟨v w, (hv w).1⟩
  have hq : ∀ w, Lies (q w).ideal w := hv
  let N : ℕ := B.p + 1 + (L.map fun a => a.2.2).sum
  have hN : B.p < N := by omega
  have hNne : ∀ a ∈ L, a.2.2 ≠ N := by
    intro a ha
    have : a.2.2 ≤ (L.map fun a => a.2.2).sum := List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩)
    omega
  have hp : ∀ a ∈ L, (B.p : 𝓞 (hW.D i).K) ∉ a.2.1.asIdeal := fun a ha => (hL a ha).1
  let e₀ := hW.e i k₀
  refine ⟨P.map e₀.symm.toRingHom, comb L (fun w => Place.ofQ B.p (q w)) N, hPm.map _, fun x hx => ?_, ?_⟩
  · obtain ⟨a, ha, hxa⟩ := comb_sub L _ N hx
    rw [hxa]
    exact ⟨tame_ofQ (p_not_mem (hq _) (hp a ha)), hsu _ _ (hq _) (hL a ha).2⟩
  have hY : ∀ k, ∀ a ∈ L, Place.ofQ B.p (q a.2.1) ∉ (𝓦.Y i k).lev := fun k a ha h =>
    not_sr (hW.gr i) (hW.fits i) (p_not_mem (hq _) (hp a ha)) (((hW.l₀ i k).lev _).1 h).2
  have hP0 : (P.map e₀.symm.toRingHom).map e₀.toRingHom = P := by
    rw [Polynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, Polynomial.map_id]
  have hcoord : ∀ k (hk : (𝓦.cf k₀).O ≤ (𝓦.cf k).O) (hc : (hW.c k₀).Ep ≤ (hW.c k).Ep),
      (((P.map e₀.symm.toRingHom).map (MvPowerSeries.map (Subring.inclusion hk))).map (hW.e i k).toRingHom) =
        P.map (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc)) := by
    intro k hk hc
    conv_rhs => rw [← hP0]
    simp only [Polynomial.map_map]
    refine congrArg (fun f => P.map f) (RingHom.ext fun x => ?_)
    exact ArtinGaloisProofs.CoordinateCoefficientChange.coord (hW.c k₀) (hW.c k) _ _ hc hk _ _ (hW.bas i).b _ _ (hW.hk k₀) (hW.hk k)
      (hW.he i k₀) (hW.he i k) (e₀.symm x)
  obtain ⟨⟨hr0, hd0⟩, -⟩ := H (hW.c k₀) le_rfl _ _ (hW.𝓕 i k₀) hseed
  have hid : MvPowerSeries.map (σ := Fin (𝓦.m i)) (Subring.inclusion (le_refl (𝓦.cf k₀).O)) = RingHom.id _ :=
    RingHom.ext fun f => MvPowerSeries.ext fun n => rfl
  have hPk := hcoord k₀ le_rfl le_rfl
  rw [hid, Polynomial.map_id, hP0] at hPk
  rw [← hPk, ← op_eq (hW.l₀ i k₀) L q hq N hN hp (hY k₀)] at hr0 hd0
  refine ⟨?_, ?_, ?_⟩
  · apply (hW.l₀ i k₀).eT.injective
    rw [eT_eval₂, map_zero, hP0]
    exact hr0
  · intro h0
    apply hd0
    rw [← hP0, derivative_map, ← eT_eval₂, h0, map_zero]
  intro k hk F _ ι₀ j ι hram hlev hι₀ hι hcomp
  have hc : (hW.c k₀).Ep ≤ (hW.c k).Ep := coefficientField_le_of_integerRing_le _ _ (by rw [← hW.hk k₀, ← hW.hk k]; exact hk)
  have hsk := hW.seed i (hW.c k) (hW.big k)
  have H1 : Sep (hW.𝓕 i k) (P.map (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc))) L := (H (hW.c k) hc _ _ (hW.𝓕 i k) hsk).2
  rw [← hcoord k hk hc] at H1
  rcases hlk : hW.lk i k j with ⟨Λ, l1⟩
  have hlev' : ∀ a ∈ L, Place.ofQ B.p (q a.2.1) ∉ (𝓦.X i k j).lev := fun a ha =>
    hlev _ (comb_mem L (fun w => Place.ofQ B.p (q w)) N hNne ha)
  obtain ⟨hroot, hsame⟩ := per (hW.l₀ i k) Λ l1 ι₀ ι hι₀ hι hcomp hram L q hq N hN hp (hY k) hlev' _ _ H1
  refine ⟨hroot, fun heq i' h β hβ => ?_⟩
  obtain ⟨f, hf, halg, hfH⟩ := hsame heq
  have hb := (hW.isBC h k j β).1 hβ
  rw [hlk] at hb
  exact period_baseChange (hW.l₀ i k) Λ l1 ι₀ ι hB fin (hW.gr i) hsk (hW.L h) (hW.gr i') (hW.seed i' (hW.c k) (hW.big k))
    (hW.l₀ i' k) β.b _ (hW.bc h k) hb.1.1 f hf halg hfH

end ArtinGalois.ReciprocityTheoremAssembly
