import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerCount.CocycleComparison
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinSoluble ArtinSoluble.PoitouTate₃ ArtinSoluble.PoitouTate₃.GreenbergWiles₃ ArtinGaloisProofs.TamePoitouTateOrthogonality
namespace ArtinGaloisProofs.SelmerCountProof
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {F : Fld} {X : Type} [AddCommGroup X] {a : GQ → X →+ X}
  {V : Finset (Ideal CharactersWithLocalConditions.Zb)} {L : Ideal CharactersWithLocalConditions.Zb → AddSubgroup (GQ → X)}

theorem mem_selmerCocycles {z : GQ → X} (h : z ∈ ArtinGalois.Sel.TorsionSelmerCocycles p F a V L) :
    ArtinGalois.Newton.Z1 (Gal F) (fun g => a g) z ∧ ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) z ∧
      ArtinGalois.Sel.cut (Gal F) z = z ∧ ∀ P ∈ V, ArtinGalois.Sel.cut (AutomorphyLiftingStatement.loc F P) z ∈ L P := h

theorem selmerDifferential_mem {y : GQ → X →+ ZMod (p ^ m)} (h : y ∈ ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L) :
    ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y ∧ ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) y ∧
      ArtinGalois.Sel.cut (Gal F) y = y ∧ ∀ P ∈ V, ∀ z ∈ L P, ArtinGalois.Sel.Orth p m a (AutomorphyLiftingStatement.loc F P) z y := h

theorem selmerDifferential_mk {y : GQ → X →+ ZMod (p ^ m)} (h : ArtinGalois.Newton.Z1d p m (Gal F) (fun g => a g) y ∧
    ArtinGalois.Newton.C1S F (fun P => (p : CharactersWithLocalConditions.Zb) ∈ P) y ∧ ArtinGalois.Sel.cut (Gal F) y = y ∧
    ∀ P ∈ V, ∀ z ∈ L P, ArtinGalois.Sel.Orth p m a (AutomorphyLiftingStatement.loc F P) z y) : y ∈ ArtinGalois.Sel.TorsionDualSelmerCocycles p m F a V L := h

def vV (hV : ArtinGalois.Newton.PlP p F V) (P : V) : QPlace where
  ideal := P.1
  isMaximal := (hV.1 P.1 P.2).1

theorem vV_ideal_eq (hV : ArtinGalois.Newton.PlP p F V) (i : V) : (vV hV i).ideal = i.1 := rfl

theorem loc_V {hV : ArtinGalois.Newton.PlP p F V} (i : V) {g : GQ} (hg : g ∈ (vV hV i).D ⊓ Gal F) : g ∈ AutomorphyLiftingStatement.loc F i.1 := by
  have := (mem_loc_iff (P := vV hV i)).2 hg
  rwa [vV_ideal_eq] at this

theorem isLevel_of_representatives (hF : FiniteDimensional ℚ F) (hR : ArtinGalois.Sel.Reps p F V) : ArtinGalois.Newton.NumberFieldLevel p (Gal F) (vV hR.1) where
  isOpen := isOpen_gal hF
  inj := fun i j g hg e => Subtype.ext (hR.1.2 i.1 i.2 j.1 j.2 ⟨g, hg, by
    have := congrArg QPlace.ideal e
    simp only [QPlace.smul_ideal] at this
    exact this.symm⟩)
  over_p := fun w hw => by
    obtain ⟨P', hP', g, hg, e⟩ := hR.2 w.ideal w.isMaximal (by simpa [hw] using w.char_mem)
    refine ⟨⟨P', hP'⟩, g⁻¹, inv_mem hg, QPlace.ext ?_⟩
    show g⁻¹ • P' = w.ideal
    rw [e, inv_smul_smul]

theorem orth_of {inv : Subgroup GQ → QPlace → InvMap GQ} (hsys : IsInvSystem p inv) (hF : FiniteDimensional ℚ F)
    (d : IsDual (ratCyclotomicCharacter p) (Gal F) (ext1 (Gal F) a) (twistedDualAction p m (Gal F) a) (pair p m X))
    (w : QPlace) {z Z : GQ → X} (hZ : ArtinSoluble.PoitouTate₃.Z1 (ext1 (Gal F) a) (w.D ⊓ Gal F) Z)
    (hZe : ∀ g ∈ w.D ⊓ Gal F, Z g = z g) {Y : GQ → X →+ ZMod (p ^ m)} (hY : ArtinSoluble.PoitouTate₃.Z1 (twistedDualAction p m (Gal F) a) (Gal F) Y)
    (h0 : inv (Gal F) w (ZMod (p ^ m)) (cupOneOne (pair p m X) Z Y) = 0) :
    ArtinGalois.Sel.Orth p m a (AutomorphyLiftingStatement.loc F w.ideal) z (ArtinGalois.Sel.cut (Gal F) Y) := by
  have l := hsys.loc (Gal F) (isOpen_gal hF) w
  obtain ⟨u, hu, hdu⟩ := (l.eq_zero d.tors (hZ.cup (hY.mono inf_le_right) (d.mono inf_le_right).equiv)).1 h0
  obtain ⟨N, hN, hNu⟩ := exists_finite_field_of_smooth_cochain hu
  refine ⟨u, ⟨N, hN, fun g _ k hk => hNu g k hk.2⟩, fun g hg k hk => ?_⟩
  have hg' := mem_loc_iff.1 hg
  have hk' := mem_loc_iff.1 hk
  have e1 := hdu g hg' k hk'
  have e2 : ArtinGalois.Sel.cup p m a z (ArtinGalois.Sel.cut (Gal F) Y) g k = cupOneOne (pair p m X) Z Y g k := by
    simp only [ArtinGalois.Sel.cup, cupOneOne, pair, AddMonoidHom.eval_apply_apply, cut_of_mem hk'.2, hY.cyc g hg'.2 k hk'.2,
      add_sub_cancel_left, twistedDualAction, AddMonoidHom.mk'_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mulLeft, ext1_of_mem (inv_mem hg'.2), hZe g hg']
  rw [e2, e1]
  simp only [ArtinSoluble.PoitouTate₃.d1, ArtinGalois.Newton.d1, tw, pmul_zmod, cyclotomicModPow_eq_toZModPow]
