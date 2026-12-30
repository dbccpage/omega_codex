import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerCount.LocalOrthogonality
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinSoluble.PoitouTate₃.GreenbergWiles₃ ArtinGaloisProofs.TamePoitouTateOrthogonality
namespace ArtinGaloisProofs.SelmerCountProof

theorem selmerCount_of_greenbergWiles (hI : ArtinGalois.Newton.InvEx) (hGW : ArtinGalois.Sel.GreenbergWilesTotallyReal) : ArtinGalois.Sel.GreenbergWilesSelmerCount := by
  intro p _ m F X _ a V L r hM hTR hRep hcc hL
  classical
  obtain ⟨hfin, hp2, hF, hX, ha1, hmul, hac⟩ := hM
  have := hF
  obtain ⟨inv, hsys, hglob⟩ := hI p hp2
  have b := base_of hsys hglob
  have hv := isLevel_of_representatives hF hRep
  have d := isDual (m := m) hF hX ha1 hmul hac
  have t := triv_out ha1 hac hv
  have hr : ∀ g : GQ, g * ArtinSoluble.Qb.conj * g⁻¹ ∈ Gal F ∧
      Nat.card {x : X // ext1 (Gal F) a (g * ArtinSoluble.Qb.conj * g⁻¹) x = x} = r := fun g => by
    have hc := isComplexConjugation_conj₅ g
    have hmem : g * ArtinSoluble.Qb.conj * g⁻¹ ∈ Gal F :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hTR _ hc x hx
    refine ⟨hmem, ?_⟩
    rw [ext1_of_mem hmem]
    exact hcc _ hc
  let v := vV hRep.1
  let resH : ∀ i : V, (GQ → X) →+ (↥((v i).D ⊓ Gal F) → X) := fun i =>
    AddMonoidHom.mk' (fun z g => z g) fun _ _ => rfl
  let Lk : ∀ i : V, AddSubgroup (↥((v i).D ⊓ Gal F) → X) := fun i => (L i.1).map (resH i)
  have hcob : ∀ i x, cob _ (ext1 (Gal F) a) x ∈ Lk i := fun i x =>
    ⟨_, (hL i.1 i.2).2 x, funext fun g => by
      show ArtinGalois.Sel.cut (AutomorphyLiftingStatement.loc F i.1) (fun g => a g x - x) g.1 = ext1 (Gal F) a g.1 x - x
      rw [cut_of_mem (loc_V i g.2), ext1_of_mem g.2.2]⟩
  have hloc : ∀ i, Lk i ≤ Loc ((v i).D ⊓ Gal F) (ext1 (Gal F) a) := by
    rintro i _ ⟨z, hz, rfl⟩
    obtain ⟨Z, hZ, hZe⟩ := exists_ext_z1 hF (v i) z ⟨((hL i.1 i.2).1 z hz).1, ((hL i.1 i.2).1 z hz).2.1⟩
    have e : resH i z = res _ Z := funext fun g => (hZe g g.2).symm
    rw [e]
    exact res_mem d.left.act.one hZ nofun
  obtain ⟨L', hL', fZ, fZ', fL, ineq⟩ := selmer_count_orthogonality_and_finiteness b hp2 hGW hv d t r hr Lk hcob hloc
  have hvp : ∀ i : V, (p : CharactersWithLocalConditions.Zb) ∈ (v i).ideal := fun i => (hRep.1.1 i.1 i.2).2
  have fT : Finite {h // h ∈ LevelCocycles (ext1 (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ Lk i} := fin_sub _
  have memZ : ∀ z : ArtinGalois.Sel.TorsionSelmerCocycles p F a V L,
      res (Gal F) z.1 ∈ LevelCocycles (ext1 (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) (res (Gal F) z.1) ∈ Lk i := by
    rintro ⟨z, hz⟩
    obtain ⟨h1, h2, h3, h4⟩ := mem_selmerCocycles hz
    refine ⟨res_mem d.left.act.one ⟨of_c1s hF h2 h3, cyc_of_z1 h1⟩ (zero_on_out hv h2 (z1_one ha1 h1)),
      fun i => ⟨ArtinGalois.Sel.cut (AutomorphyLiftingStatement.loc F i.1) z, h4 i.1 i.2, funext fun g => ?_⟩⟩
    show ArtinGalois.Sel.cut (AutomorphyLiftingStatement.loc F i.1) z g.1 = z g.1
    rw [cut_of_mem (loc_V i g.2)]
  let fSZ : ArtinGalois.Sel.TorsionSelmerCocycles p F a V L → {h // h ∈ LevelCocycles (ext1 (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ Lk i} :=
    fun z => ⟨res (Gal F) z.1, memZ z⟩
  have fSZi : Function.Injective fSZ := by
    rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
    apply Subtype.ext
    refine cut_ext (mem_selmerCocycles hz).2.2.1 (mem_selmerCocycles hz').2.2.1 fun g hg => ?_
    exact congrFun (congrArg Subtype.val e) ⟨g, hg⟩
  have finZ : Finite (ArtinGalois.Sel.TorsionSelmerCocycles p F a V L) := Finite.of_injective fSZ fSZi
  have memD : ∀ y : ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L, res (Gal F) y.1 ∈ LevelCocycles (twistedDualAction p m (Gal F) a) (Gal F) v := by
    rintro ⟨y, hy⟩
    obtain ⟨h1, h2, h3, -⟩ := selmerDifferential_mem hy
    exact res_mem d.right.act.one ⟨of_c1s hF h2 h3, cocycle_twistedDualAction_of_dualCocycle h1⟩ (zero_on_out hv h2 (dualCocycle_apply_one ha1 h1))
  let fSD : ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L → ↥(LevelCocycles (twistedDualAction p m (Gal F) a) (Gal F) v) := fun y => ⟨res (Gal F) y.1, memD y⟩
  have fSDi : Function.Injective fSD := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ e
    apply Subtype.ext
    refine cut_ext (selmerDifferential_mem hy).2.2.1 (selmerDifferential_mem hy').2.2.1 fun g hg => ?_
    exact congrFun (congrArg Subtype.val e) ⟨g, hg⟩
  have finD : Finite (ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L) := Finite.of_injective fSD fSDi
  choose F' hF'1 hF'2 hF'3 using
    fun h : {h // h ∈ LevelCocycles (twistedDualAction p m (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ L' i} => exists_z1 h.2.1
  have hgD : ∀ h, ArtinGalois.Sel.cut (Gal F) (F' h) ∈ ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L := by
    intro h
    refine selmerDifferential_mk ⟨dualCocycle_cut_of_cocycle_twistedDualAction (hF'1 h).cyc, continuousUnramifiedOutside_congr (fun g hg => (cut_of_mem hg).symm)
      (unramifiedCochain_of_cocycle hF (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) (fun g _ P => mem_smul_p p g P) (twistedDualAction p m (Gal F) a) (F' h) (hF'1 h).sm
        (hF'1 h).cyc fun P hP hS x hx => hF'2 h x (mem_out hvp P hP hS hx) hx.2), cut_cut _ _, ?_⟩
    intro P hP z hz
    obtain ⟨Z, hZ, hZe⟩ := exists_ext_z1 hF (v ⟨P, hP⟩) z ⟨((hL P hP).1 z hz).1, ((hL P hP).1 z hz).2.1⟩
    have h0 := hL' ⟨P, hP⟩ _ (h.2.2 ⟨P, hP⟩) Z (F' h) hZ ((hF'1 h).mono inf_le_right)
      ⟨z, hz, funext fun g => (hZe g g.2).symm⟩ (by rw [← hF'3 h]; funext g; rfl)
    exact orth_of hsys hF d (v ⟨P, hP⟩) hZ hZe (hF'1 h) h0
  let gD : {h // h ∈ LevelCocycles (twistedDualAction p m (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ L' i} → ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L :=
    fun h => ⟨_, hgD h⟩
  have gDi : Function.Injective gD := by
    intro h h' e
    have e' : ArtinGalois.Sel.cut (Gal F) (F' h) = ArtinGalois.Sel.cut (Gal F) (F' h') := congrArg Subtype.val e
    apply Subtype.ext
    rw [← hF'3 h, ← hF'3 h']
    funext g
    have := congrFun e' g.1
    rw [cut_of_mem g.2, cut_of_mem g.2] at this
    exact this
  have hIsLocallyFiniteVector : ∀ P (hP : P ∈ V), Finite (L P) ∧ Nat.card (Lk ⟨P, hP⟩) ≤ Nat.card (L P) := fun P hP => by
    let f : L P → Lk ⟨P, hP⟩ := fun z => ⟨resH ⟨P, hP⟩ z.1, z.1, z.2, rfl⟩
    have fi : Function.Injective f := by
      rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
      apply Subtype.ext
      refine cut_ext ((hL P hP).1 z hz).2.2 ((hL P hP).1 z' hz').2.2 fun g hg => ?_
      exact congrFun (congrArg Subtype.val e) ⟨g, mem_loc_iff.1 hg⟩
    have := fL ⟨P, hP⟩
    have : Finite (L P) := Finite.of_injective f fi
    refine ⟨this, Nat.card_le_card_of_surjective f ?_⟩
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  refine ⟨Set.toFinite _, Set.toFinite _, fun P hP => (hIsLocallyFiniteVector P hP).1, ?_⟩
  rw [index_gal F, Fintype.card_coe] at ineq
  have h1 : (ArtinGalois.Sel.TorsionSelmerCocycles p F a V L).ncard ≤
      Nat.card {h // h ∈ LevelCocycles (ext1 (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ Lk i} := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective fSZ fSZi
  have h2 : Nat.card {h // h ∈ LevelCocycles (twistedDualAction p m (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ L' i} ≤
      (ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L).ncard := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_le_card_of_injective gD gDi
  have h3 : ∏ i : V, Nat.card (Lk i) ≤ ∏ P ∈ V, Nat.card (L P) := by
    rw [← Finset.prod_coe_sort V]
    exact Finset.prod_le_prod' fun i _ => (hIsLocallyFiniteVector i.1 i.2).2
  calc _ ≤ Nat.card {h // h ∈ LevelCocycles (ext1 (Gal F) a) (Gal F) v ∧ ∀ i, lz (v i) h ∈ Lk i} *
        r ^ Module.finrank ℚ F * Nat.card X ^ V.card := by gcongr
    _ ≤ _ := ineq
    _ ≤ _ := Nat.mul_le_mul h2 h3

end ArtinGaloisProofs.SelmerCountProof
