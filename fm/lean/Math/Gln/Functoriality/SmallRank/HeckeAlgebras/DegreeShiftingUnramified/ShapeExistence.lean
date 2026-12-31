import Gln.Functoriality.SmallRank.LinearAlgebra.CommutingMatrices.CommonEigenvectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Defs
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.SubquotientExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.ShapeExistence
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.LevelShapeExistence
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.LevelShapeExistence
export _root_.ArithmeticGroupCohomology.LevelShapeExistence (cc upperLeftDetKernelSubgroup upperLeftDetKernelSubgroup_le_maximalCompact isXLev_upperLeftDetKernelSubgroup isOpen_upperLeftDetKernelSubgroup)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}

theorem w0_spl (h : U.Ok) : cP (E := F) U.w₀ ≠ U.w₀ := (h.spl _ h.w0.1).2
theorem w0_B (h : U.Ok) : U.w₀ ∈ U.B := h.sub.2.2.1 h.w0.1
theorem y_w0 (h : U.Ok) : U.w₀ ∉ U.Y := fun e => (h.cj U.Y (by simp) _ e).2.2 h.w0.1
theorem r_w0 (h : U.Ok) : U.w₀ ∉ U.Rs := fun e => (h.cj U.Rs (by simp) _ e).2.2 h.w0.1
theorem x_w0 (h : U.Ok) : U.w₀ ∉ U.Xs := fun e => Finset.disjoint_left.1 h.sub.2.2.2.1 e (w0_B h)
theorem y_c0 (h : U.Ok) : cP (E := F) U.w₀ ∉ U.Y := fun e => y_w0 h (cc U.w₀ ▸ (h.cj U.Y (by simp) _ e).1)
theorem r_c0 (h : U.Ok) : cP (E := F) U.w₀ ∉ U.Rs := fun e => r_w0 h (cc U.w₀ ▸ (h.cj U.Rs (by simp) _ e).1)
theorem x_c0 (h : U.Ok) : cP (E := F) U.w₀ ∉ U.Xs := fun e => x_w0 h (cc U.w₀ ▸ (h.cj U.Xs (by simp) _ e).1)
theorem y_ne (h : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ :=
  ⟨fun e => y_w0 h (e ▸ hw), fun e => y_c0 h (e ▸ hw)⟩
theorem r_ne (h : U.Ok) {w : Pl F} (hw : w ∈ U.Rs) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ :=
  ⟨fun e => r_w0 h (e ▸ hw), fun e => r_c0 h (e ▸ hw)⟩
theorem x_ne (h : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ :=
  ⟨fun e => x_w0 h (e ▸ hw), fun e => x_c0 h (e ▸ hw)⟩
theorem mem_Zs_iff {w : Pl F} : w ∈ U.ShapePlacesUnramified ↔ (w ∈ U.Rs ∧ w ∉ U.Y) ∨ w ∈ U.Xs ∨ w = U.w₀ ∨ w = cP (E := F) U.w₀ := by
  simp [PGLTwoLevelData.ShapePlacesUnramified]; tauto
theorem notMem_Zs_of_mem_Y (h : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ∉ U.ShapePlacesUnramified := by
  rw [mem_Zs_iff]
  rintro (e | e | e | e)
  · exact e.2 hw
  · exact Finset.disjoint_left.1 h.sub.2.2.2.1 e (h.sub.2.1 hw)
  · exact (y_ne h hw).1 e
  · exact (y_ne h hw).2 e

def J1 (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 4) :=
  if w ∈ U.Y then TameTaylorWilesSystems.IwahoriSubgroup₃ w 4 else if w ∈ U.Rs then sgP w else if w ∈ U.Xs then upperLeftDetKernelSubgroup w else TameTaylorWilesSystems.Kx w 4
def UpdatedLocalLevel (U : PGLTwoLevelData F E q N m Λ) (J₀ : Subgroup (TameTaylorWilesSystems.Gv U.w₀ 4)) (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 4) :=
  Function.update (Function.update (J1 U) (cP (E := F) U.w₀) (TameTaylorWilesSystems.Kx _ 4)) U.w₀ J₀ w
theorem updatedLocalLevel_of_ne (J₀) {w : Pl F} (h1 : w ≠ U.w₀) (h2 : w ≠ cP (E := F) U.w₀) : UpdatedLocalLevel U J₀ w = J1 U w := by
  simp [UpdatedLocalLevel, Function.update_of_ne h1, Function.update_of_ne h2]
theorem updatedLocalLevel_base (J₀) : UpdatedLocalLevel U J₀ U.w₀ = J₀ := by simp [UpdatedLocalLevel]
theorem updatedLocalLevel_conj (h : U.Ok) (J₀) : UpdatedLocalLevel U J₀ (cP (E := F) U.w₀) = TameTaylorWilesSystems.Kx _ 4 := by
  simp [UpdatedLocalLevel, Function.update_of_ne (w0_spl h)]
theorem j1_op (w : Pl F) : IsOpen (J1 U w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J1 U w ≤ TameTaylorWilesSystems.Kx w 4 := by
  unfold J1
  split_ifs
  · exact ⟨TameTaylorWilesSystems.A2.par_open _, TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _⟩
  · exact ⟨TameTaylorWilesSystems.A2.par_open _, TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _⟩
  · exact ⟨isOpen_upperLeftDetKernelSubgroup w, upperLeftDetKernelSubgroup_le_maximalCompact w⟩
  · exact ⟨TameTaylorWilesSystems.A2.par_open _, le_rfl⟩

theorem lev_of (h : U.Ok) (J₀ lam) (hF : FintzenShinPairUnramified U.w₀ l m J₀ lam) : ∃ J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4), J U.w₀ = J₀ ∧
    (∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, J w = TameTaylorWilesSystems.Kx w 4) ∧ (∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J w ≤ TameTaylorWilesSystems.Kx w 4) ∧
    ((∃ lam, FintzenShinPairUnramified U.w₀ l m (J U.w₀) lam) → U.Lev J) := by
  have ho : ∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ ∧ w ∉ U.Y ∧ (w ∈ U.Rs → False) ∧ w ∉ U.Xs := fun w hw => by
    simp only [Finset.mem_union, not_or, mem_Zs_iff, not_and, not_not] at hw
    exact ⟨hw.2.2.2.1, hw.2.2.2.2, hw.1, fun e => hw.1 (hw.2.1 e), hw.2.2.1⟩
  refine ⟨UpdatedLocalLevel U J₀, updatedLocalLevel_base J₀, fun w hw => ?_, fun w => ?_, fun hl => ⟨hl, updatedLocalLevel_conj h J₀, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ho w hw
    rw [updatedLocalLevel_of_ne J₀ h1 h2, J1, if_neg h3, if_neg h4, if_neg h5]
  · by_cases h1 : w = U.w₀
    · subst h1; rw [updatedLocalLevel_base]; exact ⟨hF.fs.op.1, hF.fs.op.2.1⟩
    by_cases h2 : w = cP (E := F) U.w₀
    · subst h2; rw [updatedLocalLevel_conj h]; exact ⟨TameTaylorWilesSystems.A2.par_open _, le_rfl⟩
    rw [updatedLocalLevel_of_ne J₀ h1 h2]; exact j1_op w
  · rw [updatedLocalLevel_of_ne J₀ (y_ne h hw).1 (y_ne h hw).2, J1, if_pos hw]
  · have hw' := Finset.mem_sdiff.1 hw
    rw [updatedLocalLevel_of_ne J₀ (r_ne h hw'.1).1 (r_ne h hw'.1).2, J1, if_neg hw'.2, if_pos hw'.1]
  · have hr : w ∉ U.Rs := fun e => Finset.disjoint_left.1 h.sub.2.2.2.2 hw e
    have hy : w ∉ U.Y := fun e => Finset.disjoint_left.1 h.sub.2.2.2.1 hw (h.sub.2.1 e)
    rw [updatedLocalLevel_of_ne J₀ (x_ne h hw).1 (x_ne h hw).2, J1, if_neg hy, if_neg hr, if_pos hw]
    exact isXLev_upperLeftDetKernelSubgroup w
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ho w hw
    rw [updatedLocalLevel_of_ne J₀ h1 h2, J1, if_neg h3, if_neg h4, if_neg h5]

def κ₀ (J₀ : Subgroup (TameTaylorWilesSystems.Gv U.w₀ 4)) (lam : J₀ →* Multiplicative (ZMod (l ^ m))) (g : TameTaylorWilesSystems.Gv U.w₀ 4) : Aco E q N m :=
  if h : g ∈ J₀ then AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨g, h⟩)).val else 1
def κ₁ (U : PGLTwoLevelData F E q N m Λ) (w : Pl F) (g : TameTaylorWilesSystems.Gv w 4) : Aco E q N m :=
  if w ∈ U.Y then U.ch w 0 (g.val 0 0) * U.ch w 1 (g.val 1 1) else if w ∈ U.Rs then
    AdjoinRoot.of _ (algebraMap _ _ (U.θ.loc w (ulB g.val).det : OE E)) else 1
def κf (U : PGLTwoLevelData F E q N m Λ) (J₀ : Subgroup (TameTaylorWilesSystems.Gv U.w₀ 4)) (lam : J₀ →* Multiplicative (ZMod (l ^ m))) (w : Pl F) : TameTaylorWilesSystems.Gv w 4 → Aco E q N m :=
  Function.update (Function.update (κ₁ U) (cP (E := F) U.w₀) 1) U.w₀ (κ₀ J₀ lam) w
theorem kf_o (J₀ lam) {w : Pl F} (h1 : w ≠ U.w₀) (h2 : w ≠ cP (E := F) U.w₀) : κf U J₀ lam w = κ₁ U w := by
  simp [κf, Function.update_of_ne h1, Function.update_of_ne h2]

theorem kap_of (h : U.Ok) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J U.w₀ →* Multiplicative (ZMod (l ^ m))) :
    ∃ κ, U.Kap J lam κ := by
  refine ⟨κf U (J U.w₀) lam, fun u => ?_, ?_, fun w hw g => ?_, fun w hw g => ?_, fun w hw => ?_⟩
  · simp [κf, κ₀]
  · simp [κf, Function.update_of_ne (w0_spl h)]
  · rw [kf_o _ _ (y_ne h hw).1 (y_ne h hw).2, κ₁, if_pos hw]
  · have hw' := Finset.mem_sdiff.1 hw
    rw [kf_o _ _ (r_ne h hw'.1).1 (r_ne h hw'.1).2, κ₁, if_neg hw'.2, if_pos hw'.1]
  · have hr : w ∉ U.Rs := fun e => Finset.disjoint_left.1 h.sub.2.2.2.2 hw e
    have hy : w ∉ U.Y := fun e => Finset.disjoint_left.1 h.sub.2.2.2.1 hw (h.sub.2.1 e)
    rw [kf_o _ _ (x_ne h hw).1 (x_ne h hw).2]
    funext g
    rw [κ₁, if_neg hy, if_neg hr]; rfl
end VH.LevelShapeExistence

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.LevelShapeExistence
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.LevelShapeExistence
export _root_.ArithmeticGroupCohomology.LevelShapeExistence (valued_det_upperLeft_sub_one_lt_one c1_lt root_pow tameChar_det_upperLeft_mul tame_inv tame_map tame_mul tame_rc upperLeftBlock_one₄)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}
variable {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} {lam : J U.w₀ →* Multiplicative (ZMod (l ^ m))}
  {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m}


theorem isTameChar_theta_loc (h : U.Ok) (w : Pl F) : TameTaylorWilesSystems.IsTameChar w fun y => (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (U.θ.loc w y : OE E)) :=
  tame_map (algebraMap _ _) (tame_rc U.θ (h.the.1 w))
theorem isTameChar_ch_of_mem (h : U.Ok) {w : Pl F} (hw : w ∈ U.Y) (i : Fin 2) : TameTaylorWilesSystems.IsTameChar w (U.ch w i) := by
  have hc := h.tm.1 w hw
  have hθ := isTameChar_theta_loc h w
  fin_cases i
  · exact tame_map (AdjoinRoot.of _) (tame_mul hθ hc)
  · exact tame_map (AdjoinRoot.of _) (tame_mul hθ (tame_inv hc))
theorem r_tame (h : U.Ok) (w : Pl F) : TameTaylorWilesSystems.IsTameChar w fun y =>
    (AdjoinRoot.of _ (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (U.θ.loc w y : OE E)) : Aco E q N m) :=
  tame_map (AdjoinRoot.of _) (isTameChar_theta_loc h w)

theorem z_mul (h : U.Ok) (hL : U.Lev J) (hK : U.Kap J lam κ) (w : Pl F) (hw : w ∈ U.ShapePlacesUnramified) :
    κ w 1 = 1 ∧ ∀ x ∈ J w, ∀ y ∈ J w, κ w (x * y) = κ w x * κ w y := by
  rcases mem_Zs_iff.1 hw with ⟨h1, h2⟩ | h1 | rfl | rfl
  · have hm := Finset.mem_sdiff.2 ⟨h1, h2⟩
    have ht := r_tame h w
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rw [hK.r w hm, Units.val_one, upperLeftBlock_one₄, det_one]; exact ht.1
    · rw [hL.r w hm] at hx hy
      rw [hK.r w hm, hK.r w hm, hK.r w hm]
      exact tameChar_det_upperLeft_mul ht hx hy
  · rw [hK.x w h1]; simp
  · have e1 := hK.w0 1
    refine ⟨by simpa using e1, fun x hx y hy => ?_⟩
    have e2 := hK.w0 (⟨x, hx⟩ * ⟨y, hy⟩)
    have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have e3 : (AdjoinRoot.root _ : Aco E q N m) ^ (Multiplicative.toAdd (lam (⟨x, hx⟩ * ⟨y, hy⟩))).val =
        AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨x, hx⟩)).val * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨y, hy⟩)).val := by
      rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ root_pow, pow_add]
    rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : J U.w₀) : TameTaylorWilesSystems.Gv U.w₀ 4) from rfl, e2, e3, ← hK.w0, ← hK.w0]
  · rw [hK.c0]; simp

theorem j'_of (h : U.Ok) (hL : U.Lev J) (hK : U.Kap J lam κ) (hop : ∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J w ≤ TameTaylorWilesSystems.Kx w 4)
    (ho : ∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, J w = TameTaylorWilesSystems.Kx w 4) (hF : FSPair U.w₀ (l ^ m) (J U.w₀) lam) :
    ∃ J', IsLev J' ∧ (∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
      ∀ w ∈ U.Y ∪ U.ShapePlacesUnramified, ∀ g ∈ J w, g ∈ J' w → κ w g = 1 := by
  let J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4) := fun w => if w ∈ U.Y ∪ U.Rs then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1 else J w
  let J' : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4) := Function.update J₁ U.w₀ (lam.ker.map (J U.w₀).subtype)
  have h0 : J' U.w₀ = lam.ker.map (J U.w₀).subtype := Function.update_self ..
  have h1 : ∀ w, w ≠ U.w₀ → J' w = J₁ w := fun w hw => Function.update_of_ne hw ..
  have hR : ∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, w ≠ U.w₀ ∧ w ∉ U.Y ∪ U.Rs := fun w hw => by
    simp only [Finset.mem_union, not_or, mem_Zs_iff, not_and, not_not] at hw ⊢
    exact ⟨hw.2.2.2.1, hw.1, fun e => hw.1 (hw.2.1 e)⟩
  have hout : ∀ w ∉ U.Y ∪ U.ShapePlacesUnramified, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w hw => by
    rw [h1 w (hR w hw).1]
    simp only [J₁, if_neg (hR w hw).2]
    rw [ho w hw]; exact TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃
  refine ⟨J', ⟨fun w => ?_, ?_⟩, hout, fun w hw g hg hg' => ?_⟩
  · by_cases e : w = U.w₀
    · subst e
      rw [h0]
      exact ⟨hF.op.2.2, (Subgroup.map_subtype_le _).trans (hF.op.2.1.trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃.le)⟩
    rw [h1 w e]
    by_cases e' : w ∈ U.Y ∪ U.Rs
    · simp only [J₁, if_pos e']
      exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open 1, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1⟩
    · simp only [J₁, if_neg e']
      exact ⟨(hop w).1, (hop w).2.trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃.le⟩
  · refine (U.Y ∪ U.ShapePlacesUnramified).finite_toSet.subset fun w hw => ?_
    by_contra e
    exact hw (hout w (by simpa using e))
  · by_cases e : w = U.w₀
    · subst e
      rw [h0] at hg'
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hg'
      have := hK.w0 u
      rw [MonoidHom.mem_ker] at hu
      rw [hu] at this
      simpa using this
    rw [h1 w e] at hg'
    rcases Finset.mem_union.1 hw with hy | hz
    · have hc : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1 := by
        simpa only [J₁, if_pos (Finset.mem_union_left _ hy)] using hg'
      have hd : ∀ i, Valued.v (g.val i i - 1) < 1 := fun i => by
        have := c1_lt hc i i
        rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
      rw [hK.y w hy, (isTameChar_ch_of_mem h hy 0).2.2 _ (hd 0), (isTameChar_ch_of_mem h hy 1).2.2 _ (hd 1), one_mul]
    rcases mem_Zs_iff.1 hz with ⟨h2, h3⟩ | h2 | h2 | h2
    · have hc : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1 := by
        simpa only [J₁, if_pos (Finset.mem_union_right _ h2)] using hg'
      rw [hK.r w (Finset.mem_sdiff.2 ⟨h2, h3⟩)]
      have := (r_tame h w).2.2 _ (valued_det_upperLeft_sub_one_lt_one hc)
      exact this
    · rw [hK.x w h2]; rfl
    · exact absurd h2 e
    · subst h2; rw [hK.c0]; rfl
end VH.LevelShapeExistence

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace VH.LevelShapeExistence
open _root_.ArithmeticGroupCohomology
open _root_.ArithmeticGroupCohomology.LevelShapeExistence
export _root_.ArithmeticGroupCohomology.LevelShapeExistence (cc)
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLTwoLevelData F E q N m Λ}

theorem conj_place_of_mem_Zs (h : U.Ok) (w : Pl F) (hw : w ∈ U.ShapePlacesUnramified) : cP (E := F) w ∈ U.ShapePlacesUnramified ∧ cP (E := F) w ≠ w := by
  rcases mem_Zs_iff.1 hw with ⟨h1, h2⟩ | h1 | rfl | rfl
  · have hc := h.cj U.Rs (by simp) w h1
    exact ⟨mem_Zs_iff.2 (.inl ⟨hc.1, fun e => h2 (cc w ▸ (h.cj U.Y (by simp) _ e).1)⟩), hc.2.1⟩
  · have hc := h.cj U.Xs (by simp) w h1
    exact ⟨mem_Zs_iff.2 (.inr (.inl hc.1)), hc.2.1⟩
  · exact ⟨mem_Zs_iff.2 (.inr (.inr (.inr rfl))), w0_spl h⟩
  · rw [cc]
    exact ⟨mem_Zs_iff.2 (.inr (.inr (.inl rfl))), (w0_spl h).symm⟩

theorem idx (h : U.Ok) (x : Pl F × ℕ) (hx : x ∈ U.I4) :
    x.1 ∉ U.ShapePlacesUnramified ∧ cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4 := by
  rcases hx with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine ⟨fun e => ?_, h2, h3, h4⟩
    simp only [PGLTwoLevelData.B4, Finset.mem_union, not_or] at h1
    rcases mem_Zs_iff.1 e with e | e | e | e
    · exact h1.2 e.1
    · exact h1.1.2 e
    · exact h1.1.1 (e ▸ w0_B h)
    · exact h1.1.1 (e ▸ h.cjB _ (w0_B h))
  · have hy := h.sub.1 h1
    refine ⟨notMem_Zs_of_mem_Y h hy, (h.cj U.Y (by simp) _ hy).2.1, ?_⟩
    rcases h2 with e | e
    · omega
    · exact e.2.2.2

end VH.LevelShapeExistence
namespace VH
open _root_.ArithmeticGroupCohomology
export _root_.ArithmeticGroupCohomology (Aco IsUnitaryLocalEmbedding Level LocStr UnitaryLocalEmbeddingExists Shape UnitarySystemExists UUa unitaryComponent unitaryProductLevel₃)
theorem shapeEx_of (hFS : FintzenShinPairExists) (hLU : UnitaryLocalEmbeddingExists) (hSy : UnitarySystemExists) (hLS : LocStr) : ShapeEx := by
  intro l _ F _ _ E q N m Λ _ _ U h
  obtain ⟨⟨J₀, lam, hF⟩, -⟩ := hFS F U.w₀ l m Fact.out h.pos.1 (h.spl _ h.w0.1).1
  obtain ⟨J, rfl, ho, hop, hlv⟩ := LevelShapeExistence.lev_of h J₀ lam hF
  have hLev := hlv ⟨lam, hF⟩
  obtain ⟨κ, hK⟩ := LevelShapeExistence.kap_of h J lam
  let j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F := fun w =>
    if hw : cP (E := F) w ≠ w then Classical.choose (hLU F w hw).exists else 1
  have hj : ∀ w, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (j w) := fun w hw => by
    simp only [j, dif_pos hw]
    exact Classical.choose_spec (hLU F w hw).exists
  let D : Shape F := ⟨U.Y, U.ShapePlacesUnramified, J, U.ϖ, U.I4, j⟩
  have hD : D.Ok := ⟨⟨fun w hw => ⟨(h.cj U.Y (by simp) w hw).1, (h.cj U.Y (by simp) w hw).2.1, LevelShapeExistence.notMem_Zs_of_mem_Y h hw⟩,
    LevelShapeExistence.conj_place_of_mem_Zs h⟩, hLev.y, ho, hop, h.tm.2, LevelShapeExistence.idx h, hj⟩
  obtain ⟨⟨Y⟩, hY⟩ := hSy F D (Aco E q N m) κ U.ch hD
    (fun w hw => ⟨LevelShapeExistence.isTameChar_ch_of_mem h hw, hK.y w hw⟩) (LevelShapeExistence.z_mul h hLev hK)
  obtain ⟨J', hl', ho', hk'⟩ := LevelShapeExistence.j'_of h hLev hK hop ho hF.fs
  refine ⟨D, κ, Y, lam, hD, rfl, rfl, rfl, rfl, hLev, hK, hF, hF.fs, ?_, ⟨J', hl', ho', fun k hk => ?_⟩, ?_,
    fun w a b => hY Y w a b⟩
  · intro k hk i j'
    have := LevelShapeExistence.valued_entry_lt_one_of_inP h.pos.1 ((hF.mem k).1 hk) i j'
    rwa [Matrix.sub_apply] at this
  · have hmJ : ∀ w, unitaryComponent w k.1 ∈ J w := fun w => by
      have hk2 : k.1 ∈ unitaryProductLevel₃ D.J := Y.hK.le k.2
      exact Subgroup.mem_iInf.1 hk2 w
    apply Units.ext
    rw [Units.val_one, Y.hχ k]
    exact Finset.prod_eq_one fun w hw => hk' w hw _ (hmJ w) (Subgroup.mem_iInf.1 hk w)
  · intro w hw g hg
    obtain ⟨hK', hl, -⟩ := hY Y w (LevelShapeExistence.notMem_Zs_of_mem_Y h hw) (h.cj U.Y (by simp) w hw).2.1
    have hgJ : g ∈ (Y.L.res (D.j w)).K := by
      rw [hK']
      show g ∈ J w
      rw [hLev.y w hw]
      exact hg
    rcases hl with ⟨e, -⟩ | ⟨-, -, e⟩
    · exact absurd ((hLev.y w hw).symm.trans (hK'.symm.trans e)) (LevelShapeExistence.iwahori_ne_maximalCompact w)
    · have hm : D.j w g ∈ Y.L.K := hgJ
      rw [Level.chi, dif_pos hm]
      exact e ⟨g, hgJ⟩
end VH

end
end
end MiddleDegreeVanishing
end
end
