import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.RayClassProductFormula
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SmallLevelSystem
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem cmp_ext {a b : GLa F 2} (h : ∀ u, localComponentGL u a = localComponentGL u b) : a = b :=
  Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun u => congrArg (fun g : GL (Fin 2) (Fv u) => g.val i j) (h u))
theorem comm_of {w : Pl F} {y : GLa F 2} (hy : localComponentGL w y = 1) (h : TameTaylorWilesSystems.Gv w 2) : Commute y (localToAdelicGL w h) := by
  refine cmp_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]
theorem loc_comm {w u : Pl F} (h : u ≠ w) (a : TameTaylorWilesSystems.Gv w 2) (b : TameTaylorWilesSystems.Gv u 2) : Commute (localToAdelicGL w a) (localToAdelicGL u b) :=
  comm_of (cmp_loc_ne h a) b
abbrev LevelAtPlace₂ (hU : U.Ok) (w : Pl F) : Level (Aco E q N m) (TameTaylorWilesSystems.Gv w 2) := (GL2ProductLevel hU).res (localToAdelicGL w)
theorem Rw_K (hU : U.Ok) (w : Pl F) : (LevelAtPlace₂ (m := m) hU w).K = U.J w := by
  ext x
  constructor
  · intro h
    have := mem_J (show localToAdelicGL w x ∈ prodGL U.J from h) w
    rwa [cmp_loc] at this
  · exact fun h => loc_mem U.J w h
theorem fac (hU : U.Ok) (w : Pl F) : ∀ x ∈ (GL2ProductLevel (m := m) hU).K, ∃ k, localToAdelicGL w k ∈ (GL2ProductLevel (m := m) hU).K ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem U.J w (mem_J hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
def HasLocalOperator₂ (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : Prop := w ∈ U.Y ∨ (w ∉ U.B4 ∧ cP (E := F) w ≠ w)
theorem not_mem_exceptional_of_not_mem_B4 (hU : U.Ok) {w : Pl F} (h : w ∉ U.B4) : w ∉ U.B ∧ w ∉ U.Xs ∧ w ∉ U.Rs ∧ cP (E := F) w ∉ U.B4 := by
  simp only [PGLCohomologyData.B4, Finset.mem_union, not_or] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, h3, ⟨fun e => h1 ?_, fun e => h2 ?_⟩, fun e => h3 ?_⟩
  · have := hU.cjB _ e; rwa [cc] at this
  · have := (conjPlace_of_mem_Xs hU e).1; rwa [cc] at this
  · have := (conjPlace_of_mem_Rs hU e).1; rwa [cc] at this
theorem hasLocalOperator_conjPlace (hU : U.Ok) {w : Pl F} (h : HasLocalOperator₂ U w) : HasLocalOperator₂ U (cP (E := F) w) := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (conjPlace_of_mem_Y hU h).1
  · exact Or.inr ⟨(not_mem_exceptional_of_not_mem_B4 hU h).2.2.2, by rw [cc]; exact h'.symm⟩
theorem conjPlace_ne_of_hasLocalOperator (hU : U.Ok) {w : Pl F} (h : HasLocalOperator₂ U w) : cP (E := F) w ≠ w ∧ w ∉ U.Xs ∧ w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ ∧ w ∉ U.Js ∧
    w ∉ UnitaryTraceFormula.ovP F l := by
  rcases h with h | ⟨h, h'⟩
  · exact ⟨(conjPlace_of_mem_Y hU h).2.1, fun e => not_mem_B_of_mem_Xs hU e (y_b hU h), (y_ne0 hU h).1, (y_ne0 hU h).2, fun e => (not_mem_and_ne_of_mem_Js hU e).1 h, (conjPlace_of_mem_Y hU h).2.2⟩
  · obtain ⟨h1, h2, h3, -⟩ := not_mem_exceptional_of_not_mem_B4 hU h
    refine ⟨h', h2, fun e => h1 (e ▸ mem_B_of_mem_placesOver hU hU.w0.1), fun e => h1 (e ▸ hU.cjB _ (mem_B_of_mem_placesOver hU hU.w0.1)), fun e => h1 (mem_B_of_mem_placesOver hU (hU.js w e).1),
      fun e => h1 (mem_B_of_mem_placesOver hU e)⟩
theorem level_eq_ite_of_hasLocalOperator₂ (hU : U.Ok) {w : Pl F} (h : HasLocalOperator₂ U w) : U.J w = if w ∈ U.Y then TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 else TameTaylorWilesSystems.Kx w 2 := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := conjPlace_ne_of_hasLocalOperator hU h
  exact hU.lev.2.2 w h1 h2 h3
theorem ldet_locGL_self (w : Pl F) (k : TameTaylorWilesSystems.Gv w 2) : localComponentDet w (localToAdelicGL w k) = k.val.det := by rw [localComponentDet, cmp_loc]
theorem ldet_locGL_of_ne {u w : Pl F} (h : u ≠ w) (k : TameTaylorWilesSystems.Gv w 2) : localComponentDet u (localToAdelicGL w k) = 1 := by
  rw [localComponentDet, cmp_loc_ne h]; simp
theorem psi_one_of_mem_Y (hU : U.Ok) {u : Pl F} (h : u ∈ U.Y) : DerivedPatching.psi u (U.c u) 1 = 1 := (DerivedPatching.IwahoriCharacterSystem.psi_props (hU.tm.1 u h)).1
theorem localPsiProduct_loc_of_mem (hU : U.Ok) {w : Pl F} (h : w ∈ U.Y) (k : TameTaylorWilesSystems.Gv w 2) : localPsiProduct U (localToAdelicGL w k) = DerivedPatching.psi w (U.c w) k := by
  unfold localPsiProduct
  rw [Finset.prod_eq_single w (fun u hu e => by rw [cmp_loc_ne e]; exact psi_one_of_mem_Y hU hu) (fun e => absurd h e), cmp_loc]
theorem localPsiProduct_loc_of_not_mem (hU : U.Ok) {w : Pl F} (h : w ∉ U.Y) (k : TameTaylorWilesSystems.Gv w 2) : localPsiProduct U (localToAdelicGL w k) = 1 := by
  unfold localPsiProduct
  refine Finset.prod_eq_one fun u hu => ?_
  rw [cmp_loc_ne (fun e : u = w => h (e ▸ hu))]
  exact psi_one_of_mem_Y hU hu
theorem detCharacterProduct_y {w : Pl F} (h : w ∈ U.Y ∪ U.Rs) (k : TameTaylorWilesSystems.Gv w 2) : detCharacterProduct U (localToAdelicGL w k) = U.θ.loc w k.val.det := by
  unfold detCharacterProduct
  rw [Finset.prod_eq_single w (fun u hu e => by rw [ldet_locGL_of_ne e, loc_one]) (fun e => absurd h e), ldet_locGL_self]
theorem detCharacterProduct_n {w : Pl F} (h : w ∉ U.Y ∪ U.Rs) (k : TameTaylorWilesSystems.Gv w 2) : detCharacterProduct U (localToAdelicGL w k) = 1 := by
  unfold detCharacterProduct
  exact Finset.prod_eq_one fun u hu => by rw [ldet_locGL_of_ne (fun e : u = w => h (e ▸ hu)), loc_one]
theorem jsG_loc_of_not_mem (hU : U.Ok) {w : Pl F} (h : w ∉ U.Js) (k : TameTaylorWilesSystems.Gv w 2) : jsG U (localToAdelicGL w k) = 1 := by
  unfold jsG
  refine Finset.prod_eq_one fun u hu => ?_
  rw [ldet_locGL_of_ne (fun e : u = w => h (e ▸ hu)), degOneToPadicInt_one (degOne_of_mem_Js₂ hU hu), map_one, one_pow]
theorem LM_y (hU : U.Ok) {w : Pl F} (h : w ∈ U.Y) {k : TameTaylorWilesSystems.Gv w 2} (hk : k ∈ U.J w) :
    (GL2ProductLevel hU).chi (localToAdelicGL w k) = ofA (DerivedPatching.psi w (U.c w) k) * ofA (algebraMap (OE E) _ ((U.θ.loc w k.val.det : (OE E)ˣ) : OE E)) := by
  rw [LM_chi hU (loc_mem U.J w hk), localPsiProduct_loc_of_mem hU h, detCharacterProduct_y (Finset.mem_union_left _ h), jsG_loc_of_not_mem hU (conjPlace_ne_of_hasLocalOperator hU (Or.inl h)).2.2.2.2.1,
    map_one, mul_one, map_mul]
theorem LM_s (hU : U.Ok) {w : Pl F} (h : w ∉ U.B4) (h' : cP (E := F) w ≠ w) {k : TameTaylorWilesSystems.Gv w 2} (hk : k ∈ U.J w) :
    (GL2ProductLevel hU).chi (localToAdelicGL w k) = 1 := by
  obtain ⟨h1, h2, h3, -⟩ := not_mem_exceptional_of_not_mem_B4 hU h
  have hY : w ∉ U.Y := fun e => h1 (y_b hU e)
  rw [LM_chi hU (loc_mem U.J w hk), localPsiProduct_loc_of_not_mem hU hY, detCharacterProduct_n (by simp [hY, h3]), jsG_loc_of_not_mem hU (conjPlace_ne_of_hasLocalOperator hU (Or.inr ⟨h, h'⟩)).2.2.2.2.1]
  simp only [Units.val_one, map_one, mul_one]
theorem tame_of (hU : U.Ok) {w : Pl F} {c : Fv w → PolarisedDeformation.DiamondGroupRing E q N} (ct : TameTaylorWilesSystems.IsTameChar w c) :
    TameTaylorWilesSystems.IsTameChar w (fun y => ofA (E := E) (q := q) (N := N) (m := m) (algebraMap (OE E) _ ((U.θ.loc w y : (OE E)ˣ) : OE E) * c y)) := by
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · show ofA _ = 1
    rw [loc_one, ct.1]
    simp only [Units.val_one, map_one, mul_one]
  · have n0 : x ≠ 0 := fun e => by rw [e, map_zero] at hx; exact zero_ne_one hx
    have n1 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    simp only [loc_mul _ _ n0 n1, ct.2.1 x y hx hy, Units.val_mul, map_mul]
    ring
  · show ofA _ = 1
    rw [hU.the.1 w x hx, ct.2.2 x hx]
    simp only [Units.val_one, map_one, mul_one]
theorem isTameChar_ch_of_mem_Y (hU : U.Ok) {w : Pl F} (h : w ∈ U.Y) (i : Fin 2) : TameTaylorWilesSystems.IsTameChar w (U.ch w i) := by
  fin_cases i
  · exact tame_of hU (hU.tm.1 w h)
  · exact tame_of hU (DerivedPatching.IwahoriCharacterSystem.tame_inv (hU.tm.1 w h))
theorem lev_loc (hU : U.Ok) {w : Pl F} (h : HasLocalOperator₂ U w) : IsLocLev (LevelAtPlace₂ (m := m) hU w) (U.ch w) := by
  by_cases hY : w ∈ U.Y
  · refine Or.inr ⟨by rw [Rw_K, J_y hU hY], isTameChar_ch_of_mem_Y hU hY, fun k => ?_⟩
    have hk : k.1 ∈ U.J w := (Rw_K hU w) ▸ k.2
    have hI : k.1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := (J_y hU hY) ▸ hk
    have e := PolynomialOperatorMap₂.chi_res (GL2ProductLevel (m := m) hU) (localToAdelicGL w) k
    rw [ArithmeticGroupCohomology.SiegelCocycleIndex.chi_mem] at e
    rw [← e, LM_y hU hY hk, Fin.prod_univ_two, ← place_y hU hY hI]
  · rcases h with h | ⟨h, h'⟩
    · exact absurd h hY
    refine Or.inl ⟨by rw [Rw_K, level_eq_ite_of_hasLocalOperator₂ hU (Or.inr ⟨h, h'⟩), if_neg hY], ?_⟩
    ext k
    have hk : k.1 ∈ U.J w := (Rw_K hU w) ▸ k.2
    have e := PolynomialOperatorMap₂.chi_res (GL2ProductLevel (m := m) hU) (localToAdelicGL w) k
    rw [ArithmeticGroupCohomology.SiegelCocycleIndex.chi_mem] at e
    rw [← e, LM_s hU h h' hk]
    rfl
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
open DerivedPatching.IwahoriCharacterSystem
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
theorem mapDomain_mul_mapDomain_comm₃ {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] (j : H →* 𝒢) (j' : H' →* 𝒢)
    (hc : ∀ h h', Commute (j h) (j' h')) (t : MonoidAlgebra S H) (t' : MonoidAlgebra S H') :
    MonoidAlgebra.mapDomain j t * MonoidAlgebra.mapDomain j' t' = MonoidAlgebra.mapDomain j' t' * MonoidAlgebra.mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
  | single h c =>
    induction t' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, add_mul, mul_add, ha, hb]
    | single h' c' =>
      simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, (hc h h').eq, mul_comm c]
theorem cm_adj {S 𝒢 : Type} [CommRing S] [Group 𝒢] {L : Level S 𝒢} {G : Set (MonoidAlgebra S 𝒢)} (h1 : ∀ t ∈ G, t ∈ L.hecke)
    (h2 : ∀ t ∈ G, ∀ t' ∈ G, CommuteModIdeal L t t') : Algebra.adjoin S G ≤ L.hecke ∧
      ∀ a ∈ Algebra.adjoin S G, ∀ b ∈ Algebra.adjoin S G, CommuteModIdeal L a b := by
  have hH : Algebra.adjoin S G ≤ L.hecke := Algebra.adjoin_le h1
  have hz : ∀ (r : S) (c : MonoidAlgebra S 𝒢), CommuteModIdeal L (algebraMap S _ r) c := fun r c => by
    unfold CommuteModIdeal
    rw [Algebra.commutes, sub_self]
    exact zero_mem _
  have s1 : ∀ t ∈ G, ∀ a ∈ Algebra.adjoin S G, CommuteModIdeal L a t := fun t ht a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact h2 x hx t ht
    | algebraMap r => exact hz r t
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y mx my hx hy => exact CommuteModIdeal.mul (hH mx) (hH my) hx hy
  refine ⟨hH, fun a ha b hb => ?_⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact (s1 x hx b hb).symm
  | algebraMap r => exact hz r b
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y mx my hx hy => exact CommuteModIdeal.mul (hH mx) (hH my) hx hy
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
abbrev DoubleCosetOperatorAt (hU : U.Ok) (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2) : MonoidAlgebra (Aco E q N m) (GLa F 2) :=
  (GL2ProductLevel (m := m) hU).hk (localToAdelicGL w) (U.J w) δ
theorem Tw_eq (hU : U.Ok) (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2) : DoubleCosetOperatorAt (m := m) hU w δ =
    MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) ((LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ) := by
  have e := PolynomialOperatorMap₂.hecke_eq_mapDomain_hecke_res (GL2ProductLevel (m := m) hU) (localToAdelicGL w) δ
  rw [Rw_K] at e
  exact e
variable (hC : LocComm) (hG : LocGlob) (hU : U.Ok)
include hC in
theorem locC {w : Pl F} (h : HasLocalOperator₂ U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (LevelAtPlace₂ (m := m) hU w) δ) (hd' : IsDom (LevelAtPlace₂ (m := m) hU w) δ') :
    Finite (U.J w ⧸ TameTaylorWilesSystems.cap (U.J w) (U.J w) δ) ∧
    (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ ∈ (LevelAtPlace₂ (m := m) hU w).hecke ∧
    (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ * (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ' -
      (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ' * (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ ∈ (LevelAtPlace₂ (m := m) hU w).ideal ∧
    (δ' ∈ U.J w → (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) (δ * δ') -
      (LevelAtPlace₂ (m := m) hU w).chi δ' • (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ ∈ (LevelAtPlace₂ (m := m) hU w).ideal) ∧
    (δ' ∈ Subgroup.center _ → (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ' - MonoidAlgebra.single δ' 1 ∈ (LevelAtPlace₂ (m := m) hU w).ideal ∧
      (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) (δ * δ') -
        (LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ * MonoidAlgebra.single δ' 1 ∈ (LevelAtPlace₂ (m := m) hU w).ideal) := by
  have H := hC F w 2 _ (LevelAtPlace₂ (m := m) hU w) (U.ch w) (lev_loc hU h) δ δ' hd hd'
  obtain ⟨H1, H2, H3, H4, H5, -⟩ := H
  rw [Rw_K] at H1 H2 H3 H4 H5
  exact ⟨H1, H2, H3, H4, H5⟩
include hG in
theorem glob_i (w : Pl F) {t} (ht : t ∈ (LevelAtPlace₂ (m := m) hU w).ideal) :
    MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) t ∈ (GL2ProductLevel (m := m) hU).ideal :=
  (hG _ _ _ (GL2ProductLevel (m := m) hU) (localToAdelicGL w) (fac hU w)).1 t ht
include hC hG
theorem T_mem {w : Pl F} (h : HasLocalOperator₂ U w) {δ : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (LevelAtPlace₂ (m := m) hU w) δ) : DoubleCosetOperatorAt (m := m) hU w δ ∈ (GL2ProductLevel (m := m) hU).hecke := by
  rw [Tw_eq]
  exact (hG _ _ _ (GL2ProductLevel (m := m) hU) (localToAdelicGL w) (fac hU w)).2.1 _ (locC hC hU h hd hd).2.1
theorem T_cm {w : Pl F} (h : HasLocalOperator₂ U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (LevelAtPlace₂ (m := m) hU w) δ) (hd' : IsDom (LevelAtPlace₂ (m := m) hU w) δ') :
    CommuteModIdeal (GL2ProductLevel (m := m) hU) (DoubleCosetOperatorAt (m := m) hU w δ) (DoubleCosetOperatorAt (m := m) hU w δ') := by
  unfold CommuteModIdeal
  rw [Tw_eq, Tw_eq, ← map_mul, ← map_mul, ← map_sub]
  exact glob_i hG hU w (locC hC hU h hd hd').2.2.1
omit hC hG in
theorem T_ne {w u : Pl F} (hne : u ≠ w) (δ : TameTaylorWilesSystems.Gv w 2) (δ' : TameTaylorWilesSystems.Gv u 2) :
    CommuteModIdeal (GL2ProductLevel (m := m) hU) (DoubleCosetOperatorAt (m := m) hU w δ) (DoubleCosetOperatorAt (m := m) hU u δ') := by
  unfold CommuteModIdeal
  rw [Tw_eq, Tw_eq]
  have := mapDomain_mul_mapDomain_comm₃ (S := Aco E q N m) (localToAdelicGL w) (localToAdelicGL u) (fun a b => loc_comm hne a b)
    ((LevelAtPlace₂ (m := m) hU w).hk (MonoidHom.id _) (U.J w) δ) ((LevelAtPlace₂ (m := m) hU u).hk (MonoidHom.id _) (U.J u) δ')
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomainRingHom_apply, this, sub_self]
  exact zero_mem _
theorem T_k {w : Pl F} (h : HasLocalOperator₂ U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (LevelAtPlace₂ (m := m) hU w) δ) (hd' : IsDom (LevelAtPlace₂ (m := m) hU w) δ')
    (hk : δ' ∈ U.J w) : DoubleCosetOperatorAt (m := m) hU w (δ * δ') - (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w δ') • DoubleCosetOperatorAt (m := m) hU w δ ∈ (GL2ProductLevel (m := m) hU).ideal := by
  have e : (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w δ') = (LevelAtPlace₂ (m := m) hU w).chi δ' :=
    PolynomialOperatorMap₂.chi_res (GL2ProductLevel (m := m) hU) (localToAdelicGL w) ⟨δ', (Rw_K hU w).symm ▸ hk⟩
  rw [e, Tw_eq, Tw_eq]
  have := glob_i hG hU w ((locC hC hU h hd hd').2.2.2.1 hk)
  have e2 : ∀ (c : Aco E q N m) (t : MonoidAlgebra (Aco E q N m) (TameTaylorWilesSystems.Gv w 2)), MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) (c • t) =
      c • MonoidAlgebra.mapDomainRingHom _ (localToAdelicGL w) t := fun c t => MonoidAlgebra.mapDomain_smul _ _ _
  rwa [map_sub, e2] at this
theorem T_z {w : Pl F} (h : HasLocalOperator₂ U w) {δ δ' : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (LevelAtPlace₂ (m := m) hU w) δ) (hd' : IsDom (LevelAtPlace₂ (m := m) hU w) δ')
    (hz : δ' ∈ Subgroup.center _) : DoubleCosetOperatorAt (m := m) hU w δ' - MonoidAlgebra.single (localToAdelicGL w δ') 1 ∈ (GL2ProductLevel (m := m) hU).ideal ∧
      DoubleCosetOperatorAt (m := m) hU w (δ * δ') - DoubleCosetOperatorAt (m := m) hU w δ * MonoidAlgebra.single (localToAdelicGL w δ') 1 ∈ (GL2ProductLevel (m := m) hU).ideal := by
  obtain ⟨a, b⟩ := (locC hC hU h hd hd').2.2.2.2 hz
  have a' := glob_i hG hU w a
  have b' := glob_i hG hU w b
  rw [map_sub] at a' b'
  rw [map_mul] at b'
  rw [Tw_eq, Tw_eq]
  simpa [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, Tw_eq] using And.intro a' b'
theorem hecke_transport_hypotheses {w : Pl F} (h : HasLocalOperator₂ U w) {δ : TameTaylorWilesSystems.Gv w 2} (hd : IsDom (LevelAtPlace₂ (m := m) hU w) δ) :
    IsDoubleCosetAdmissible (GL2ProductLevel (m := m) hU) (localToAdelicGL w) (U.J w) (fun x => (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w x)) δ := by
  have hres : ∀ x ∈ U.J w, (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w x) = (LevelAtPlace₂ (m := m) hU w).chi x := fun x hx =>
    PolynomialOperatorMap₂.chi_res (GL2ProductLevel (m := m) hU) (localToAdelicGL w) ⟨x, (Rw_K hU w).symm ▸ hx⟩
  refine ⟨(locC hC hU h hd hd).1, ?_, fun x hx y hy => ?_, fun u hu hv => ?_, fun y hy => loc_mem U.J w hy, fun y hy => ?_⟩
  · show (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w 1) = 1
    rw [map_one]
    exact LevelIdealQuotient.chi_one _
  · show (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w (x * y)) = _
    rw [map_mul]
    exact LevelIdealQuotient.chi_mul _ (loc_mem U.J w hx) (loc_mem U.J w hy)
  · show (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w _) = (GL2ProductLevel (m := m) hU).chi (localToAdelicGL w _)
    rw [hres _ hv, hres _ hu]
    exact LevelIdealQuotient.chT_of_isLocLev (LevelAtPlace₂ (m := m) hU w) (lev_loc hU h) hd.1 u ((Rw_K hU w).symm ▸ hu) ((Rw_K hU w).symm ▸ hv)
  · exact (ArithmeticGroupCohomology.SiegelCocycleIndex.chi_mem (GL2ProductLevel (m := m) hU) ⟨_, loc_mem U.J w hy⟩).symm
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem tau_ex (hLS : LocStr) (w : Pl F) : ∃ τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2, IsDual w τ ∧ Function.Bijective τ ∧
    (∀ g, τ g ∈ TameTaylorWilesSystems.Kx _ 2 ↔ g ∈ TameTaylorWilesSystems.Kx w 2) ∧ ∀ g, τ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ 2 ↔ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := (hLS F w).1 2
def localDualHom (hLS : LocStr) (w : Pl F) : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2 := (tau_ex hLS w).choose
theorem localDualHom_spec (hLS : LocStr) (w : Pl F) : IsDual w (localDualHom hLS w) ∧ Function.Bijective (localDualHom hLS w) ∧
    (∀ g, localDualHom hLS w g ∈ TameTaylorWilesSystems.Kx _ 2 ↔ g ∈ TameTaylorWilesSystems.Kx w 2) ∧ ∀ g, localDualHom hLS w g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ 2 ↔ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := (tau_ex hLS w).choose_spec
theorem localDualHom_mem_level (hLS : LocStr) (hU : U.Ok) {w : Pl F} (h : HasLocalOperator₂ U w) (g : TameTaylorWilesSystems.Gv w 2) : localDualHom hLS w g ∈ U.J (cP (E := F) w) ↔ g ∈ U.J w := by
  rw [level_eq_ite_of_hasLocalOperator₂ hU (hasLocalOperator_conjPlace hU h), level_eq_ite_of_hasLocalOperator₂ hU h]
  by_cases hY : w ∈ U.Y
  · rw [if_pos (conjPlace_of_mem_Y hU hY).1, if_pos hY]
    exact (localDualHom_spec hLS w).2.2.2 g
  · have : cP (E := F) w ∉ U.Y := fun e => hY (by have := (conjPlace_of_mem_Y hU e).1; rwa [cc] at this)
    rw [if_neg this, if_neg hY]
    exact (localDualHom_spec hLS w).2.2.1 g
def Phi {w : Pl F} (hne : cP (E := F) w ≠ w) (τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2) : TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2 →* GLa F 2 :=
  MonoidHom.noncommCoprod (localToAdelicGL w) ((localToAdelicGL (cP (E := F) w)).comp τ) fun a b => loc_comm hne a (τ b)
theorem Phi_val {w : Pl F} (hne : cP (E := F) w ≠ w) (τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2) (x : TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2) :
    Phi hne τ x = localToAdelicGL w x.1 * localToAdelicGL (cP (E := F) w) (τ x.2) := rfl
theorem Phi_inl {w : Pl F} (hne : cP (E := F) w ≠ w) (τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2) :
    (Phi hne τ).comp (MonoidHom.inl _ _) = localToAdelicGL w := MonoidHom.ext fun a => by
  show Phi hne τ (a, 1) = _
  rw [Phi_val]
  simp
theorem Phi_inr {w : Pl F} (hne : cP (E := F) w ≠ w) (τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2) :
    (Phi hne τ).comp (MonoidHom.inr _ _) = (localToAdelicGL (cP (E := F) w)).comp τ := MonoidHom.ext fun a => by
  show Phi hne τ (1, a) = _
  rw [Phi_val]
  simp
theorem Phi_K (hU : U.Ok) {w : Pl F} (hne : cP (E := F) w ≠ w) {τ : TameTaylorWilesSystems.Gv w 2 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 2}
    (hτ : ∀ g, τ g ∈ U.J (cP (E := F) w) ↔ g ∈ U.J w) : ((GL2ProductLevel (m := m) hU).res (Phi hne τ)).K = (U.J w).prod (U.J w) := by
  ext ⟨a, d⟩
  rw [Subgroup.mem_prod]
  constructor
  · intro h
    have h' : localToAdelicGL w a * localToAdelicGL (cP (E := F) w) (τ d) ∈ prodGL U.J := h
    have h1 := mem_J h' w
    have h2 := mem_J h' (cP (E := F) w)
    rw [map_mul, cmp_loc, cmp_loc_ne hne.symm, mul_one] at h1
    rw [map_mul, cmp_loc_ne hne, cmp_loc, one_mul] at h2
    exact ⟨h1, (hτ d).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact mul_mem (loc_mem U.J w h1) (loc_mem U.J _ ((hτ d).2 h2))
theorem diagonalPowerOnSet_apply_ne₂ {w : Pl F} (ϖ : (Fv w)ˣ) (s : Finset (Fin 2)) (i j : Fin 2) (h : i ≠ j) : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s).val i j = 0 :=
  Matrix.diagonal_apply_ne _ h
theorem diagonalPowerOnSet_apply_self {w : Pl F} (ϖ : (Fv w)ˣ) (s : Finset (Fin 2)) (i : Fin 2) :
    (TameTaylorWilesSystems.diagonalPowerOnSet ϖ s).val i i = if i ∈ s then (ϖ : Fv w) else 1 := by
  show Matrix.diagonal _ i i = _
  rw [Matrix.diagonal_apply_eq]
  by_cases h : i ∈ s <;> simp [h]
theorem diagonalPowerOnSet_inv_apply_self {w : Pl F} (ϖ : (Fv w)ˣ) (s : Finset (Fin 2)) (i : Fin 2) :
    ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ s)⁻¹).val i i = if i ∈ s then ((ϖ⁻¹ : (Fv w)ˣ) : Fv w) else 1 := by
  show Matrix.diagonal _ i i = _
  rw [Matrix.diagonal_apply_eq]
  by_cases h : i ∈ s <;> simp [h]
theorem diagonalPowerOnSet_inv_apply_ne {w : Pl F} (ϖ : (Fv w)ˣ) (s : Finset (Fin 2)) (i j : Fin 2) (h : i ≠ j) : ((TameTaylorWilesSystems.diagonalPowerOnSet ϖ s)⁻¹).val i j = 0 :=
  Matrix.diagonal_apply_ne _ h
theorem unif_le {w : Pl F} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) : Valued.v (ϖ : Fv w) ≤ 1 := by
  rw [h, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.2 (by omega)
theorem first_mono (a : ℕ) (h : (1 : Fin 2) ∈ TameTaylorWilesSystems.firstS 2 a) : (0 : Fin 2) ∈ TameTaylorWilesSystems.firstS 2 a := by
  simp [TameTaylorWilesSystems.firstS] at h ⊢
  omega
theorem dom_a (hU : U.Ok) {w : Pl F} (a : ℕ) : IsDom (LevelAtPlace₂ (m := m) hU w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)) := by
  refine ⟨diagonalPowerOnSet_apply_ne₂ _ _, Or.inr fun i j hij => ?_⟩
  have hu := unif_le (hU.tm.2 w)
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · show Valued.v ((TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)).val 0 0) ≤ Valued.v ((TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)).val 1 1)
    rw [diagonalPowerOnSet_apply_self, diagonalPowerOnSet_apply_self]
    by_cases h1 : (1 : Fin 2) ∈ TameTaylorWilesSystems.firstS 2 a
    · rw [if_pos h1, if_pos (first_mono a h1)]
    · rw [if_neg h1, map_one]
      split_ifs
      · exact hu
      · simp
  · exact absurd hij (by decide)
  · exact le_rfl
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem dom_b (hLS : LocStr) (hU : U.Ok) {w : Pl F} (b : ℕ) :
    IsDom (LevelAtPlace₂ (m := m) hU (cP (E := F) w)) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))) := by
  have hd := (localDualHom_spec hLS w).1
  have hv := (hLS F w).2.1
  have hu := unif_le (hU.tm.2 w)
  refine ⟨fun i j h => ?_, Or.inr fun i j hij => ?_⟩
  · rw [hd, diagonalPowerOnSet_inv_apply_ne _ _ _ _ (fun e => h (Fin.rev_injective e).symm), map_zero]
  · fin_cases i <;> fin_cases j
    · exact le_rfl
    · show Valued.v ((localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))).val 0 0) ≤
        Valued.v ((localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))).val 1 1)
      have e0 := hd (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)) 0 0
      have e1 := hd (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)) 1 1
      have r0 : (0 : Fin 2).rev = 1 := rfl
      have r1 : (1 : Fin 2).rev = 0 := rfl
      have hne : Valued.v (U.ϖ w : Fv w) ≠ 0 := (Valuation.ne_zero_iff _).2 (U.ϖ w).ne_zero
      have hi : 1 ≤ Valued.v (((U.ϖ w)⁻¹ : (Fv w)ˣ) : Fv w) := by
        rw [Units.val_inv_eq_inv_val, map_inv₀]
        exact (one_le_inv₀ (zero_lt_iff.2 hne)).2 hu
      rw [r0] at e0
      rw [r1] at e1
      rw [e0, e1, hv, hv, diagonalPowerOnSet_inv_apply_self, diagonalPowerOnSet_inv_apply_self]
      by_cases h1 : (1 : Fin 2) ∈ TameTaylorWilesSystems.firstS 2 b
      · rw [if_pos h1, if_pos (first_mono b h1)]
      · rw [if_neg h1, map_one]
        split_ifs
        · exact hi
        · simp
    · exact absurd hij (by decide)
    · exact le_rfl
variable (hLS : LocStr) (hC : LocComm) (hG : LocGlob) (hU : U.Ok)
def ConjugatePairOperator₂ (w : Pl F) (i : ℕ) : MonoidAlgebra (Aco E q N m) (GLa F 2) :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, (if a + b = i ∧ (w ∉ U.Y ∨ a = min i 2) then
    ((Ideal.absNorm w.asIdeal : Aco E q N m)) ^ (a * (2 - b)) else 0) •
      (DoubleCosetOperatorAt (m := m) hU w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a)) *
        DoubleCosetOperatorAt (m := m) hU (cP (E := F) w) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))))
omit hC hG in
theorem mapDomain_localOperator_inl {w : Pl F} (h : HasLocalOperator₂ U w) (δ : TameTaylorWilesSystems.Gv w 2) :
    MonoidAlgebra.mapDomainRingHom _ (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))
      (((GL2ProductLevel (m := m) hU).res (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).hk (MonoidHom.inl _ _) (U.J w) δ) = DoubleCosetOperatorAt (m := m) hU w δ := by
  have e := mapDomain_res_hk (GL2ProductLevel (m := m) hU) (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)) (MonoidHom.inl _ _) (U.J w) δ (fun x hx => by
    rw [Phi_K hU _ (localDualHom_mem_level hLS hU h)]
    exact Subgroup.mem_prod.2 ⟨hx, one_mem _⟩)
  rw [Phi_inl] at e
  exact e
include hC hG in
theorem mapDomain_localOperator_inr {w : Pl F} (h : HasLocalOperator₂ U w) (b : ℕ) :
    MonoidAlgebra.mapDomainRingHom _ (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))
      (((GL2ProductLevel (m := m) hU).res (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).hk (MonoidHom.inr _ _) (U.J w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))) -
      DoubleCosetOperatorAt (m := m) hU (cP (E := F) w) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b))) ∈ (GL2ProductLevel (m := m) hU).ideal := by
  have e := mapDomain_res_hk (GL2ProductLevel (m := m) hU) (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)) (MonoidHom.inr _ _) (U.J w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)) (fun x hx => by
    rw [Phi_K hU _ (localDualHom_mem_level hLS hU h)]
    exact Subgroup.mem_prod.2 ⟨one_mem _, hx⟩)
  rw [Phi_inr] at e
  have e' : MonoidAlgebra.mapDomainRingHom (Aco E q N m) (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)) _ = _ := e
  rw [e']
  exact doubleCosetOperator_comp_sub_mem_ideal (L := GL2ProductLevel (m := m) hU) (j := localToAdelicGL (cP (E := F) w)) (localDualHom hLS w) (localDualHom_spec hLS w).2.1 (localDualHom_mem_level hLS hU h)
    (ψ := fun x => (GL2ProductLevel (m := m) hU).chi (localToAdelicGL (cP (E := F) w) x)) (hecke_transport_hypotheses hC hG hU (hasLocalOperator_conjPlace hU h) (dom_b hLS hU b))
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
omit hC hG in
include Sa in
theorem chi_lev (hD : D.Ok) (hY : D.Y = U.Y) (hZ : D.Z = U.Zs) (hL : U.Lev D.J) (hK : U.Kap D.J lam κ)
    (hf : FintzenShinPair U.w₀ l m (D.J U.w₀) lam) {w : Pl F} (h : HasLocalOperator₂ U w) (Bk : BlockParabolicLeviData (Fv w)) (k : Bk.P) (hk : D.j w k.1 ∈ Y.L.K) :
    ((GL2ProductLevel (m := m) hU).res (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).chi (Bk.pr k) = Y.L.chi (D.j w k.1) := by
  obtain ⟨hne, hX, h0, h1, hJs, hov⟩ := conjPlace_ne_of_hasLocalOperator hU h
  obtain ⟨hs, he⟩ := (hLS F w).2.2.2.2.2.2 (D.j w) (hD.loc w hne) hne Bk Sa (localDualHom hLS w) (localDualHom_spec hLS w).1 k
  let k' : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⟨D.j w k.1, hs⟩
  have hp : Sa.pr k' ∈ prodGL U.J := lk Y Sa hLS hU hD hY hL hf k' hk
  have hw0 : unitaryComponent U.w₀ k'.1 = 1 := (hD.loc w hne).other _ _ (Ne.symm h0) (fun e => h1 (by rw [← cc w, ← e]))
  have hm0 : unitaryComponent U.w₀ k'.1 ∈ D.J U.w₀ := by rw [hw0]; exact one_mem _
  have hc := chi_core Y Sa hU hY hZ hL hK k' hk hm0 hp
  have hl1 : (⟨_, hm0⟩ : D.J U.w₀) = 1 := Subtype.ext hw0
  rw [hl1, map_one] at hc
  have hPhi : Phi hne (localDualHom hLS w) (Bk.pr k) = Sa.pr k' := he.symm
  have hMK : Bk.pr k ∈ ((GL2ProductLevel (m := m) hU).res (Phi hne (localDualHom hLS w))).K := by
    show Phi hne (localDualHom hLS w) (Bk.pr k) ∈ prodGL U.J
    rw [hPhi]; exact hp
  rw [← PolynomialOperatorMap₂.chi_res (GL2ProductLevel (m := m) hU) (Phi hne (localDualHom hLS w)) ⟨_, hMK⟩]
  show (GL2ProductLevel (m := m) hU).chi (Phi hne (localDualHom hLS w) (Bk.pr k)) = Y.L.chi k'.1
  rw [hc, hPhi, LM_chi hU hp]
  have hjs : jsG U (Sa.pr k') = 1 := by
    unfold jsG
    refine Finset.prod_eq_one fun u hu => ?_
    have e1 : u ≠ w := fun e => hJs (e ▸ hu)
    have e2 : u ≠ cP (E := F) w := fun e => (conjPlace_ne_of_hasLocalOperator hU (hasLocalOperator_conjPlace hU h)).2.2.2.2.1 (e ▸ hu)
    have e3 : localComponentDet u (Sa.pr k') = 1 := by
      rw [← hPhi, Phi_val, localComponentDet_mul, ldet_locGL_of_ne e1, ldet_locGL_of_ne e2, one_mul]
    rw [e3, degOneToPadicInt_one (degOne_of_mem_Js₂ hU hu), map_one, one_pow]
  rw [hjs, map_one, mul_one]
  have e0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod (l ^ m)))).val = 0 := ZMod.val_zero
  rw [e0, pow_zero, mul_one]
  rfl
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
variable (hLS : LocStr) (hC : LocComm) (hG : LocGlob) (hS : LocSat) (hU : U.Ok)
variable {D : Shape F} {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m} (Y : UnitaryHeckeSystem D (Aco E q N m) κ) (Sa : SiegelLeviProjection₃ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
  {lam : D.J U.w₀ →* Multiplicative (ZMod (l ^ m))}
include hC hG hS in
theorem loc_op (hD : D.Ok) (hY : D.Y = U.Y) (hZ : D.Z = U.Zs) (hL : U.Lev D.J) (hK : U.Kap D.J lam κ)
    (hf : FintzenShinPair U.w₀ l m (D.J U.w₀) lam)
    (hloc : ∀ w, w ∉ D.Z → cP (E := F) w ≠ w → (Y.L.res (D.j w)).K = D.J w ∧ IsLocLev (Y.L.res (D.j w)) (iwahoriFourCharacter U.ch w) ∧
      ∀ x ∈ Y.L.K, ∃ k, D.j w k ∈ Y.L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h))
    {w : Pl F} (h : HasLocalOperator₂ U w) (hz : w ∉ D.Z) (i : ℕ) (hi : i ≤ 4) : ∃ o : MonoidAlgebra (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      Y.L.hk (D.j w) (D.J w) (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype o ∈ Y.L.ideal ∧
      (∀ g ∈ o.coeff.support, ∀ u, u ≠ w → u ≠ cP (E := F) w → unitaryComponent u g.1 = 1) ∧
      MonoidAlgebra.mapDomain Sa.pr o - ConjugatePairOperator₂ hLS hU w i ∈ (GL2ProductLevel (m := m) hU).ideal := by
  have hne := (conjPlace_ne_of_hasLocalOperator hU h).1
  obtain ⟨K1, lev, fc⟩ := hloc w hz hne
  obtain ⟨Bk⟩ := (hLS F w).2.2.2.2.1
  have c7 := fun g => (hLS F w).2.2.2.2.2.2 (D.j w) (hD.loc w hne) hne Bk Sa (localDualHom hLS w) (localDualHom_spec hLS w).1 g
  have hKx : (Y.L.res (D.j w)).K = TameTaylorWilesSystems.Kx w 4 ↔ w ∉ U.Y := by
    rw [K1]
    constructor
    · intro e hw
      exact LevelIdealQuotient.iwahori_ne_Kx (by norm_num) ((hD.iw w (hY ▸ hw)).symm.trans e)
    · intro hw
      refine hD.mx w fun e => ?_
      rcases Finset.mem_union.1 e with e | e
      · exact hw (hY ▸ e)
      · exact hz e
  have hJ : U.J w = if (Y.L.res (D.j w)).K = TameTaylorWilesSystems.Kx w 4 then TameTaylorWilesSystems.Kx w 2 else TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := by
    rw [level_eq_ite_of_hasLocalOperator₂ hU h]
    by_cases hw : w ∈ U.Y
    · rw [if_pos hw, if_neg (fun e => hKx.1 e hw)]
    · rw [if_neg hw, if_pos (hKx.2 hw)]
  have hchi : ∀ k : Bk.P, k.1 ∈ (Y.L.res (D.j w)).K →
      ((GL2ProductLevel (m := m) hU).res (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))).chi (Bk.pr k) = (Y.L.res (D.j w)).chi k.1 := fun k hk =>
    (chi_lev hLS hU Y Sa hD hY hZ hL hK hf h Bk k hk).trans (PolynomialOperatorMap₂.chi_res Y.L (D.j w) ⟨k.1, hk⟩)
  obtain ⟨o, R1, R2⟩ := hS F w _ Bk (Y.L.res (D.j w)) ((GL2ProductLevel (m := m) hU).res (Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w))) (iwahoriFourCharacter U.ch w) (U.ϖ w)
    (U.J w) i lev (hU.tm.2 w) hi hJ (Phi_K hU _ (localDualHom_mem_level hLS hU h)) hchi
  simp only [hKx] at R2
  let jP : Bk.P →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ((D.j w).comp Bk.P.subtype).codRestrict _ fun g => (c7 g).choose
  refine ⟨MonoidAlgebra.mapDomain jP o, ?_, fun g hg u h1 h2 => ?_, ?_⟩
  · have G := hG _ _ _ Y.L (D.j w) fc
    have e1 : Y.L.hk (D.j w) (Y.L.res (D.j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) = MonoidAlgebra.mapDomainRingHom _ (D.j w)
        ((Y.L.res (D.j w)).hk (MonoidHom.id _) (Y.L.res (D.j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i))) := G.2.2 _
    have e2 : MonoidAlgebra.mapDomainRingHom (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomainRingHom _ jP o) =
        MonoidAlgebra.mapDomainRingHom _ (D.j w) (MonoidAlgebra.mapDomainRingHom _ Bk.P.subtype o) := by
      have hc : (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype.comp jP = (D.j w).comp Bk.P.subtype := rfl
      have := congrArg (fun f => MonoidAlgebra.mapDomainRingHom (Aco E q N m) f o) hc
      simpa only [MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply] using this
    have e3 := G.1 _ R1
    have e4 : MonoidAlgebra.mapDomain (D.j w) ((Y.L.res (D.j w)).hk (MonoidHom.id _) (Y.L.res (D.j w)).K (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 4 i)) -
        MonoidAlgebra.mapDomain Bk.P.subtype o) = _ := map_sub (MonoidAlgebra.mapDomainRingHom _ (D.j w)) _ _
    rw [e4, ← e1, K1] at e3
    have e2' : MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomain jP o) = _ := e2
    rw [e2']
    exact e3
  · have h3 := Finsupp.mapDomain_support (show g ∈ (Finsupp.mapDomain jP o.coeff).support from hg)
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h3
    exact (hD.loc w hne).other _ _ h1 h2
  · let Φ := Phi (conjPlace_ne_of_hasLocalOperator hU h).1 (localDualHom hLS w)
    have hcomp : Sa.pr.comp jP = Φ.comp Bk.pr := MonoidHom.ext fun g => (c7 g).choose_spec
    have e3 : MonoidAlgebra.mapDomainRingHom (Aco E q N m) Sa.pr (MonoidAlgebra.mapDomainRingHom _ jP o) =
        MonoidAlgebra.mapDomainRingHom _ Φ (MonoidAlgebra.mapDomainRingHom _ Bk.pr o) := by
      have := congrArg (fun f => MonoidAlgebra.mapDomainRingHom (Aco E q N m) f o) hcomp
      simpa only [MonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply] using this
    have R3 := PolynomialOperatorMap₂.ideal_map (GL2ProductLevel (m := m) hU) Φ R2
    have e6 : ∀ x y : MonoidAlgebra (Aco E q N m) (TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2), MonoidAlgebra.mapDomain Φ (x - y) =
        MonoidAlgebra.mapDomainRingHom (Aco E q N m) Φ x - MonoidAlgebra.mapDomainRingHom (Aco E q N m) Φ y :=
      fun x y => map_sub (MonoidAlgebra.mapDomainRingHom (Aco E q N m) Φ) x y
    rw [e6] at R3
    have key : ∀ a b c : MonoidAlgebra (Aco E q N m) (GLa F 2), a - b ∈ (GL2ProductLevel (m := m) hU).ideal → b - c ∈ (GL2ProductLevel (m := m) hU).ideal →
        a - c ∈ (GL2ProductLevel (m := m) hU).ideal := fun a b c h1 h2 => (sub_add_sub_cancel a b c) ▸ add_mem h1 h2
    have e3' : MonoidAlgebra.mapDomain Sa.pr (MonoidAlgebra.mapDomain jP o) = _ := e3
    rw [e3']
    refine key _ _ _ R3 ?_
    rw [map_sum, ConjugatePairOperator₂, ← Finset.sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun b _ => ?_
    have e5 : ∀ (c : Aco E q N m) (t : MonoidAlgebra (Aco E q N m) (TameTaylorWilesSystems.Gv w 2 × TameTaylorWilesSystems.Gv w 2)), MonoidAlgebra.mapDomainRingHom _ Φ (c • t) =
        c • MonoidAlgebra.mapDomainRingHom _ Φ t := fun c t => MonoidAlgebra.mapDomain_smul _ _ _
    rw [e5, map_mul, mapDomain_localOperator_inl hLS hU h, ← smul_sub, ← mul_sub, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (mapDomain_localOperator_inr hLS hC hG hU h b))
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
abbrev PGL2OperatorPolynomialRing (U : PGLCohomologyData F E q N m Λ) : Type := MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ
def zt (U : PGLCohomologyData F E q N m Λ) (w : Pl F) (z : (Fv w)ˣ) : Λˣ := ideleCharacterProduct U (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2
theorem localCharacterValue_mul (w : Pl F) (a b : (Fv w)ˣ) : zt U w (a * b) = zt U w a * zt U w b := by
  rw [zt, localIdele_mul_snd, map_mul]; rfl
theorem zt_eq_eta₂ (w : Pl F) (z : (Fv w)ˣ) : zt U w z = U.eta w z := by
  have e : ∀ {A : Type} [CommRing A] (η : LocalGlobalTorsion.RC F A), η.loc w (z : Fv w) = η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 := fun η => by
    unfold LocalGlobalTorsion.RC.loc
    rw [dif_neg z.ne_zero, Units.mk0_val]
  rw [PGLCohomologyData.eta, e U.ψ, e U.θ]
  rfl
theorem hEta (U : PGLCohomologyData F E q N m Λ) : ∀ x : (F : Type)ˣ, ideleCharacterProduct U (AutomorphicRepresentationsGL.principalIdele₂ F x).2 = 1 := fun x => by
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, U.ψ.triv, U.θ.triv, map_one, one_mul]
variable (hB : Beta) (hU : U.Ok)
include hB in
theorem twS : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (ideleCharacterProduct U) f ∈ (GL2ProductLevel (m := m) hU).sub Λ ∧ ∀ (w : Pl F) δ, Finite (U.J w ⧸ TameTaylorWilesSystems.cap (U.J w) (U.J w) δ) →
    transl Λ ((GL2ProductLevel (m := m) hU).hk (localToAdelicGL w) (U.J w) δ) (detTwistFunction (ideleCharacterProduct U) f) =
      (ideleCharacterProduct U (GeneralLinearGroup.det (localToAdelicGL w δ)) : Λ) • detTwistFunction (ideleCharacterProduct U) (transl Λ (U.Z.L.hk (localToAdelicPGL w) (U.J w) δ) f) := by
  have hl : l.Prime := Fact.out
  have hu : IsUnit (2 : Λ) := by
    have := PrimaryPartSmallLevel.unit_of (R := Λ) hl (lm_zero hU) (n := 2) (fun h => by
      have := Nat.le_of_dvd (by norm_num) h
      have := hU.pos.2
      omega)
    exact_mod_cast this
  exact (hB F (Aco E q N m) Λ (Aco E q N m) (PGL2OperatorPolynomialRing U) U.J U.Z.L U.Z.a (GL2ProductLevel hU) (GL2ProductLevel hU).scalarHeckeAction (ideleCharacterProduct U) 0 hU.lev.1 U.Z.hK rfl hu (hEta U)
    (fun g hg => scal_mem hU hg) (fun g hg => twistAux₂ hU hg)).2
theorem Rel.relation_C_mul {t : MonoidAlgebra (Aco E q N m) (GLa F 2)} {p : PGL2OperatorPolynomialRing U} (c : Λ)
    (h : ∀ f ∈ U.Z.L.sub Λ, transl Λ t (detTwistFunction (ideleCharacterProduct U) f) = c • detTwistFunction (ideleCharacterProduct U) (transl Λ (U.Z.a.op p) f)) :
    Rel U.Z.a (ideleCharacterProduct U) t (C c * p) := by
  intro f hf
  have e : (C c : PGL2OperatorPolynomialRing U) = algebraMap Λ (PGL2OperatorPolynomialRing U) c := rfl
  rw [Level.Act.congr Λ (U.Z.a.mul _ p) hf, map_mul, Module.End.mul_apply, e,
    TwistedHeckeOperators.op_alg _ (U.Z.L.transl_mem (U.Z.a.mem p) hf), TwistedHeckeOperators.twf_map_smul]
  exact h f hf
theorem det_diagonalPowerOnSet_first {w : Pl F} (ϖ : (Fv w)ˣ) : GeneralLinearGroup.det (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) = ϖ := by
  refine Units.ext ?_
  show (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)).val.det = _
  rw [Matrix.det_fin_two, diagonalPowerOnSet_apply, diagonalPowerOnSet_apply, diagonalPowerOnSet_apply, diagonalPowerOnSet_apply]
  simp [TameTaylorWilesSystems.firstS]
theorem di0 {w : Pl F} (ϖ : (Fv w)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 0) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [diagonalPowerOnSet_apply]
  simp [TameTaylorWilesSystems.firstS, Matrix.one_apply]
theorem di2 {w : Pl F} (ϖ : (Fv w)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 2) = GeneralLinearGroup.scalar (Fin 2) ϖ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [diagonalPowerOnSet_apply, scal_val]
  by_cases h : i = j
  · subst h
    have hm : i ∈ TameTaylorWilesSystems.firstS 2 2 := by
      have := i.isLt
      simp [TameTaylorWilesSystems.firstS]
      omega
    simp [hm]
  · simp [h]
include hB in
theorem rel_var {w : Pl F} (h : HasLocalOperator₂ U w) (hw : w ∈ LocalGlobalTorsion.opI U.Yu U.B) (hC : LocComm) :
    Rel U.Z.a (ideleCharacterProduct U) (DoubleCosetOperatorAt (m := m) hU w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 1))) (C (zt U w (U.ϖ w) : Λ) * U.var w) := by
  refine Rel.relation_C_mul _ fun f hf => ?_
  have hfin := (locC hC hU h (dom_a hU 1) (dom_a hU 1)).1
  rw [(twS hB hU f hf).2 w _ hfin, det_loc, det_diagonalPowerOnSet_first]
  have e : U.var w = X ⟨w, hw⟩ := dif_pos hw
  rw [e, Level.Act.congr Λ (U.Z.hop ⟨w, hw⟩) hf]
  rfl
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
def zc (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : (Fv (cP (E := F) w))ˣ := Units.map (UnitaryLift.cL (E := F) (w := w) rfl).toMonoidHom (U.ϖ w)
def uc (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : (Fv (cP (E := F) w))ˣ := (U.ϖ (cP (E := F) w))⁻¹ * zc U w
theorem conjUnit_val (w : Pl F) : (zc U w : Fv (cP (E := F) w)) = UnitaryLift.cL rfl (U.ϖ w : Fv w) := rfl
theorem zc_eq_uniformizer (w : Pl F) : zc U w = U.ϖ (cP (E := F) w) * uc U w := by simp [uc]
theorem valued_uc (hLS : LocStr) (hU : U.Ok) (w : Pl F) : Valued.v (uc U w : Fv (cP (E := F) w)) = 1 := by
  have h1 : Valued.v (zc U w : Fv (cP (E := F) w)) = WithZero.exp (-1 : ℤ) := by
    rw [conjUnit_val, (hLS F w).2.1]; exact hU.tm.2 w
  have h2 : Valued.v (U.ϖ (cP (E := F) w) : Fv (cP (E := F) w)) = WithZero.exp (-1 : ℤ) := hU.tm.2 _
  rw [uc, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h1, h2]
  exact inv_mul_cancel₀ (WithZero.exp_ne_zero)
theorem dg1_mem_parahoric {w : Pl F} {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) (b : Fin 2 → ℕ) : dg1 u ∈ TameTaylorWilesSystems.Par w b := by
  have hi : Valued.v ((u⁻¹ : (Fv w)ˣ) : Fv w) = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  refine (par_iff _ _).2 ⟨fun i j => ?_, fun i j hij => ?_⟩
  · by_cases h : i = j
    · subst h
      fin_cases i
      · exact ⟨by simp [dg1, hu], by show Valued.v ((Matrix.diagonal _ : Matrix _ _ _) 0 0) ≤ 1; simp [hu]⟩
      · exact ⟨by simp [dg1], by show Valued.v ((Matrix.diagonal _ : Matrix _ _ _) 1 1) ≤ 1; simp⟩
    · refine ⟨?_, ?_⟩
      · show Valued.v ((Matrix.diagonal _ : Matrix _ _ _) i j) ≤ 1
        rw [Matrix.diagonal_apply_ne _ h]; simp
      · show Valued.v ((Matrix.diagonal _ : Matrix _ _ _) i j) ≤ 1
        rw [Matrix.diagonal_apply_ne _ h]; simp
  · by_cases h : i = j
    · subst h; exact absurd hij (lt_irrefl _)
    · show Valued.v ((Matrix.diagonal _ : Matrix _ _ _) i j) < 1
      rw [Matrix.diagonal_apply_ne _ h]; simp
theorem isDom_dg1 (hU : U.Ok) {w : Pl F} {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) : IsDom (LevelAtPlace₂ (m := m) hU w) (dg1 u) := by
  refine ⟨fun i j h => Matrix.diagonal_apply_ne _ h, Or.inr fun i j hij => ?_⟩
  have h0 : Valued.v ((dg1 u).val 0 0) = 1 := by simp [dg1, hu]
  have h1 : Valued.v ((dg1 u).val 1 1) = 1 := by simp [dg1]
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd hij (by decide) | exact h0.trans_le h1.ge
theorem sc_dom (hU : U.Ok) {w : Pl F} (z : (Fv w)ˣ) : IsDom (LevelAtPlace₂ (m := m) hU w) (GeneralLinearGroup.scalar (Fin 2) z) := by
  refine ⟨fun i j h => ?_, Or.inr fun i j hij => ?_⟩
  · rw [scal_val]; exact Matrix.diagonal_apply_ne _ h
  · rw [scal_val, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
theorem mul_dom (hU : U.Ok) {w : Pl F} (ϖ : (Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) :
    IsDom (LevelAtPlace₂ (m := m) hU w) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * dg1 u) := by
  have e : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * dg1 u).val = Matrix.diagonal ![(ϖ : Fv w) * u, 1] := by
    have e1 : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)).val = Matrix.diagonal ![(ϖ : Fv w), 1] := by
      refine Matrix.ext fun i j => ?_
      rw [diagonalPowerOnSet_apply]
      fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.firstS]
    rw [Units.val_mul, e1]
    show _ * Matrix.diagonal _ = _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp
  refine ⟨fun i j h => by rw [e]; exact Matrix.diagonal_apply_ne _ h, Or.inr fun i j hij => ?_⟩
  rw [e, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  have h0 : Valued.v ((ϖ : Fv w) * u) ≤ 1 := by rw [map_mul, hu, mul_one]; exact unif_le hϖ
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact absurd hij (by decide) | simpa using h0
theorem det_sc {w : Pl F} (z : (Fv w)ˣ) : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) z) = z * z := by
  refine Units.ext ?_
  show (GeneralLinearGroup.scalar (Fin 2) z).val.det = _
  rw [scal_val, Matrix.det_diagonal]
  simp [sq]
variable (hLS : LocStr) (hC : LocComm) (hG : LocGlob) (hB : Beta) (hU : U.Ok)
def chU (w : Pl F) : Aco E q N m := (GL2ProductLevel (m := m) hU).chi (localToAdelicGL (cP (E := F) w) (dg1 (uc U w)))
def firstOperatorValues₂ (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : Fin 3 → PGL2OperatorPolynomialRing U :=
  ![1, C (zt U w (U.ϖ w) : Λ) * U.var w, C ((zt U w (U.ϖ w) : Λ) ^ 2)]
def bV (w : Pl F) : Fin 3 → PGL2OperatorPolynomialRing U :=
  ![1, C (algebraMap (Aco E q N m) Λ (chU hU w) * (zt U (cP (E := F) w) (U.ϖ (cP (E := F) w)) : Λ) *
      (zt U (cP (E := F) w) (zc U w)⁻¹ : Λ) ^ 2) * U.var (cP (E := F) w),
    C ((zt U (cP (E := F) w) (zc U w)⁻¹ : Λ) ^ 2)]
include hB in
theorem rel_single_scalar_C_sq (w : Pl F) (z : (Fv w)ˣ) : Rel U.Z.a (ideleCharacterProduct U) (MonoidAlgebra.single (localToAdelicGL w (GeneralLinearGroup.scalar (Fin 2) z)) (1 : Aco E q N m))
    (C ((zt U w z : Λ) ^ 2)) := by
  have r := Rel.single (S := Aco E q N m) (a' := U.Z.a) (η := ideleCharacterProduct U) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 _ (loc_scalar w z)
  have e : (ideleCharacterProduct U (GeneralLinearGroup.det (localToAdelicGL w (GeneralLinearGroup.scalar (Fin 2) z))) : Λ) = (zt U w z : Λ) ^ 2 := by
    rw [det_loc, det_sc, ← zt, localCharacterValue_mul, Units.val_mul, sq]
  rw [e] at r
  exact r
include hC hG hB in
theorem rel_sc {w : Pl F} (h : HasLocalOperator₂ U w) (z : (Fv w)ˣ) :
    Rel U.Z.a (ideleCharacterProduct U) (DoubleCosetOperatorAt (m := m) hU w (GeneralLinearGroup.scalar (Fin 2) z)) (C ((zt U w z : Λ) ^ 2)) :=
  Rel.congr (fun f hf => (twS hB hU f hf).1)
    (T_z hC hG hU h (sc_dom hU z) (sc_dom hU z) (scalar_center w z)).1 (rel_single_scalar_C_sq hB w z)
include hC hG hB in
theorem rel_one {w : Pl F} (h : HasLocalOperator₂ U w) : Rel U.Z.a (ideleCharacterProduct U) (DoubleCosetOperatorAt (m := m) hU w 1) (1 : PGL2OperatorPolynomialRing U) := by
  have d : IsDom (LevelAtPlace₂ (m := m) hU w) (1 : TameTaylorWilesSystems.Gv w 2) := by
    have := dom_a (m := m) hU (w := w) 0
    rwa [di0] at this
  have e := (T_z hC hG hU h d d (Subgroup.one_mem _)).1
  rw [map_one] at e
  exact Rel.congr (fun f hf => (twS hB hU f hf).1) e Rel.one
include hC hG hB in
theorem rel_a {w : Pl F} (h : HasLocalOperator₂ U w) (a : ℕ) (ha : a < 3) (hw : a = 1 → w ∈ LocalGlobalTorsion.opI U.Yu U.B) :
    Rel U.Z.a (ideleCharacterProduct U) (DoubleCosetOperatorAt (m := m) hU w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 a))) (firstOperatorValues₂ U w (Fin.ofNat 3 a)) := by
  interval_cases a
  · rw [di0]; exact rel_one hC hG hB hU h
  · exact rel_var hB hU h (hw rfl) hC
  · rw [di2]; exact rel_sc hC hG hB hU h _
include hC hG hB in
theorem rel_b {w : Pl F} (h : HasLocalOperator₂ U w) (b : ℕ) (hb : b < 3) (hw : b = 1 → cP (E := F) w ∈ LocalGlobalTorsion.opI U.Yu U.B) :
    Rel U.Z.a (ideleCharacterProduct U) (DoubleCosetOperatorAt (m := m) hU (cP (E := F) w) (localDualHom hLS w (TameTaylorWilesSystems.diagonalPowerOnSet (U.ϖ w) (TameTaylorWilesSystems.firstS 2 b)))) (bV hU w (Fin.ofNat 3 b)) := by
  have hc := hasLocalOperator_conjPlace hU h
  have hτ := (localDualHom_spec hLS w).1
  have tw : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (ideleCharacterProduct U) f ∈ (GL2ProductLevel (m := m) hU).sub Λ := fun f hf => (twS hB hU f hf).1
  interval_cases b
  · rw [dual_0]; exact rel_one hC hG hB hU hc
  · rw [dual_1 hτ (U.ϖ w) (U.ϖ (cP (E := F) w)) (uc U w) (zc U w) (conjUnit_val w) (zc_eq_uniformizer w)]
    have hu := valued_uc hLS hU w
    have hϖ := hU.tm.2 (cP (E := F) w)
    have hm : dg1 (uc U w) ∈ U.J (cP (E := F) w) := by
      rw [level_eq_ite_of_hasLocalOperator₂ hU hc]
      split_ifs
      · exact dg1_mem_parahoric hu _
      · exact dg1_mem_parahoric hu _
    have r0 := rel_var hB hU hc (hw rfl) hC
    have r1 := Rel.smul (chU hU w) r0
    have r2 := Rel.congr tw (T_k hC hG hU hc (dom_a hU 1) (isDom_dg1 hU hu) hm) r1
    have r3 := rel_single_scalar_C_sq (U := U) hB (cP (E := F) w) (zc U w)⁻¹
    have r4 := Rel.mul tw r2 r3
    have r5 := Rel.congr tw (T_z hC hG hU hc (mul_dom hU _ hϖ hu) (sc_dom hU _) (scalar_center _ _)).2 r4
    convert r5 using 1
    show C _ * U.var _ = _
    rw [map_mul, map_mul]
    show _ = C _ * (C _ * U.var _) * C _
    ring
  · rw [dual_2 hτ (U.ϖ w) (zc U w) (conjUnit_val w)]; exact rel_sc hC hG hB hU hc _
def satakeImagePolynomial (w : Pl F) (i : ℕ) : PGL2OperatorPolynomialRing U :=
  ∑ a ∈ Finset.range 3, ∑ b ∈ Finset.range 3, if a + b = i ∧ (w ∉ U.Y ∨ a = min i 2) then
    C ((LocalGlobalTorsion.qw w : Λ) ^ (a * (2 - b))) * firstOperatorValues₂ U w (Fin.ofNat 3 a) * bV hU w (Fin.ofNat 3 b) else 0
theorem rel_sum {ι : Type} (s : Finset ι) {f : ι → MonoidAlgebra (Aco E q N m) (GLa F 2)} {g : ι → PGL2OperatorPolynomialRing U}
    (h : ∀ i ∈ s, Rel U.Z.a (ideleCharacterProduct U) (f i) (g i)) : Rel U.Z.a (ideleCharacterProduct U) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Rel.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Rel.add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
include hC hG hB in
theorem rel_P {w : Pl F} (h : HasLocalOperator₂ U w) (i : ℕ)
    (hc : ∀ a b, a + b = i → (w ∉ U.Y ∨ a = min i 2) → (a = 1 → w ∈ LocalGlobalTorsion.opI U.Yu U.B) ∧ (b = 1 → cP (E := F) w ∈ LocalGlobalTorsion.opI U.Yu U.B)) :
    Rel U.Z.a (ideleCharacterProduct U) (ConjugatePairOperator₂ (m := m) hLS hU w i) (satakeImagePolynomial hU w i) := by
  have tw : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (ideleCharacterProduct U) f ∈ (GL2ProductLevel (m := m) hU).sub Λ := fun f hf => (twS hB hU f hf).1
  refine rel_sum _ fun a ha => rel_sum _ fun b hb => ?_
  by_cases hh : a + b = i ∧ (w ∉ U.Y ∨ a = min i 2)
  · rw [if_pos hh, if_pos hh]
    have r := Rel.smul ((Ideal.absNorm w.asIdeal : Aco E q N m) ^ (a * (2 - b))) (Rel.mul tw
      (rel_a hC hG hB hU h a (Finset.mem_range.1 ha) (hc a b hh.1 hh.2).1)
      (rel_b hLS hC hG hB hU h b (Finset.mem_range.1 hb) (hc a b hh.1 hh.2).2))
    have e : algebraMap (Aco E q N m) Λ ((Ideal.absNorm w.asIdeal : Aco E q N m) ^ (a * (2 - b))) = (LocalGlobalTorsion.qw w : Λ) ^ (a * (2 - b)) := by
      rw [map_pow, map_natCast]
    rw [e, MvPolynomial.algebraMap_eq, ← mul_assoc] at r
    exact r
  · rw [if_neg hh, if_neg hh, zero_smul]
    exact Rel.zero
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open ArithmeticGroupCohomology.SiegelCocycleIndex (cmp_loc cmp_loc_ne loc_mem)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace LocalComponentCharacters
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
theorem localCharacterValue_one (w : Pl F) : zt U w 1 = 1 := by
  have := localCharacterValue_mul (U := U) w 1 1
  rw [mul_one] at this
  exact left_eq_mul.1 this
theorem localTwistChar_inv (w : Pl F) (a : (Fv w)ˣ) : zt U w a⁻¹ = (zt U w a)⁻¹ := by
  have := localCharacterValue_mul (U := U) w a a⁻¹
  rw [mul_inv_cancel, localCharacterValue_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem zt_eq_one_of_unit {w : Pl F} (h1 : U.ψ.Unr w) (h2 : U.θ.Unr w) {u : (Fv w)ˣ} (hu : Valued.v (u : Fv w) = 1) : zt U w u = 1 := by
  rw [zt_eq_eta₂, PGLCohomologyData.eta, h1 _ hu, h2 _ hu, map_one, one_mul]
variable (hLS : LocStr) (hU : U.Ok)
include hLS hU in
theorem character_conjUnit_inv {w : Pl F} (h1 : U.ψ.Unr (cP (E := F) w)) (h2 : U.θ.Unr (cP (E := F) w)) :
    zt U (cP (E := F) w) (zc U w)⁻¹ = (zt U (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ := by
  rw [localTwistChar_inv, zc_eq_uniformizer, localCharacterValue_mul, zt_eq_one_of_unit h1 h2 (valued_uc hLS hU w), mul_one]
theorem coef_id (a : Λˣ) : (a : Λ) * ((a⁻¹ : Λˣ) : Λ) ^ 2 = ((a⁻¹ : Λˣ) : Λ) := by
  rw [sq, ← mul_assoc, Units.mul_inv, one_mul]
include hLS in
theorem bV_of_spherical {w : Pl F} (h : w ∉ U.B4) (hs : cP (E := F) w ≠ w) : bV hU w =
    ![1, C (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) * U.var (cP (E := F) w),
      C ((((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) ^ 2)] := by
  have hg : HasLocalOperator₂ U w := Or.inr ⟨h, hs⟩
  have hc := hasLocalOperator_conjPlace hU hg
  obtain ⟨-, hX, -, -, hJ, -⟩ := conjPlace_ne_of_hasLocalOperator hU hc
  have hB : cP (E := F) w ∉ U.B4 := (not_mem_exceptional_of_not_mem_B4 hU h).2.2.2
  obtain ⟨-, -, hR, -⟩ := not_mem_exceptional_of_not_mem_B4 hU hB
  have h1 : U.ψ.Unr (cP (E := F) w) := hU.psi.1 _ hX hJ
  have h2 : U.θ.Unr (cP (E := F) w) := hU.the.2 _ hR
  have hm : dg1 (uc U w) ∈ U.J (cP (E := F) w) := by
    rw [level_eq_ite_of_hasLocalOperator₂ hU hc]
    split_ifs
    · exact dg1_mem_parahoric (valued_uc hLS hU w) _
    · exact dg1_mem_parahoric (valued_uc hLS hU w) _
  have e1 : chU (m := m) hU w = 1 := LM_s hU hB (by rw [cc]; exact hs.symm) hm
  have e2 := character_conjUnit_inv hLS hU h1 h2
  funext i
  fin_cases i
  · rfl
  · show C _ * _ = C _ * _
    rw [e1, e2, map_one, one_mul, coef_id, zt_eq_eta₂]
  · show C _ = C _
    rw [e2, ← zt_eq_eta₂]
theorem firstOperatorValues_eq (w : Pl F) : firstOperatorValues₂ U w = ![1, C (U.eta w (U.ϖ w) : Λ) * U.var w, C ((U.eta w (U.ϖ w) : Λ) ^ 2)] := by
  rw [firstOperatorValues₂, zt_eq_eta₂]
include hLS in
theorem sat_sph {w : Pl F} (h : w ∉ U.B4) (hs : cP (E := F) w ≠ w) (i : ℕ) : satakeImagePolynomial hU w i = U.sphericalSatakeImage w i := by
  have hY : w ∉ U.Y := fun e => (not_mem_exceptional_of_not_mem_B4 hU h).1 (y_b hU e)
  unfold satakeImagePolynomial PGLCohomologyData.sphericalSatakeImage
  rw [bV_of_spherical hLS hU h hs, firstOperatorValues_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hY, not_false_eq_true, true_or, and_true]
theorem satakeImagePolynomial_eq_single_term {w : Pl F} (hw : w ∈ U.Y) {i a₀ b₀ : ℕ} (ha : a₀ < 3) (hb : b₀ < 3)
    (h : ∀ a < 3, ∀ b < 3, (a + b = i ∧ a = min i 2) ↔ (a = a₀ ∧ b = b₀)) :
    satakeImagePolynomial hU w i = C ((LocalGlobalTorsion.qw w : Λ) ^ (a₀ * (2 - b₀))) * firstOperatorValues₂ U w (Fin.ofNat 3 a₀) * bV hU w (Fin.ofNat 3 b₀) := by
  have h' : ∀ a < 3, ∀ b < 3, (a + b = i ∧ (w ∉ U.Y ∨ a = min i 2)) ↔ (a = a₀ ∧ b = b₀) := fun a ha' b hb' => by
    simpa [hw] using h a ha' b hb'
  unfold satakeImagePolynomial
  rw [Finset.sum_eq_single a₀ (fun a ha' hne => Finset.sum_eq_zero fun b hb' => if_neg fun e =>
      hne ((h' a (Finset.mem_range.1 ha') b (Finset.mem_range.1 hb')).1 e).1) (fun e => absurd (Finset.mem_range.2 ha) e),
    Finset.sum_eq_single b₀ (fun b hb' hne => if_neg fun e => hne ((h' a₀ ha b (Finset.mem_range.1 hb')).1 e).2)
      (fun e => absurd (Finset.mem_range.2 hb) e), if_pos ((h' a₀ ha b₀ hb).2 ⟨rfl, rfl⟩)]
theorem sat_1 {w : Pl F} (hw : w ∈ U.Y) : satakeImagePolynomial hU w 1 = C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * U.eta w (U.ϖ w)) * U.var w := by
  rw [satakeImagePolynomial_eq_single_term hU hw (a₀ := 1) (b₀ := 0) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq, map_mul]
  show C _ * (C _ * _) * 1 = _
  rw [mul_one, mul_assoc]
theorem restrict_character_at_place {w : Pl F} (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) (hv : Valued.v (uc U w : Fv (cP (E := F) w)) = 1) :
    U.res (C (algebraMap (Aco E q N m) Λ (chU hU w))) = 1 := by
  have hm : dg1 (uc U w) ∈ U.J (cP (E := F) w) := by
    rw [J_y hU hc]; exact dg1_mem_parahoric hv _
  have hd : (dg1 (uc U w)).val.det = uc U w := by
    show (Matrix.diagonal _).det = _
    rw [Matrix.det_diagonal]
    simp
  have ct := hU.tm.1 _ hc
  have e1 : U.θ.loc (cP (E := F) w) (dg1 (uc U w)).val.det = 1 := by rw [hd]; exact h2 _ hv
  have e2 : DerivedPatching.psi (cP (E := F) w) (U.c (cP (E := F) w)) (dg1 (uc U w)) = U.c (cP (E := F) w) (uc U w) := by
    rw [DerivedPatching.IwahoriCharacterSystem.psi_eq]
    have a0 : (dg1 (uc U w)).val 0 0 = uc U w := by simp [dg1]
    have a1 : (dg1 (uc U w)).val 1 1 = 1 := by simp [dg1]
    rw [a0, a1, inv_one, ct.1, mul_one]
  rw [chU, LM_y hU hc hm, e1, e2, Units.val_one, map_one, map_one, mul_one]
  exact hU.one _ hc _ hv
theorem sat_2 {w : Pl F} (hw : w ∈ U.Y) : satakeImagePolynomial hU w 2 = C ((LocalGlobalTorsion.qw w : Λ) ^ 4 * (U.eta w (U.ϖ w) : Λ) ^ 2) := by
  rw [satakeImagePolynomial_eq_single_term hU hw (a₀ := 2) (b₀ := 0) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq, map_mul]
  show C _ * C _ * 1 = _
  rw [mul_one]
include hLS hU in
theorem unr_c {w : Pl F} (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) :
    zt U (cP (E := F) w) (zc U w)⁻¹ = (U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ := by
  obtain ⟨-, hX, -, -, hJ, -⟩ := conjPlace_ne_of_hasLocalOperator hU (Or.inl hc)
  rw [character_conjUnit_inv hLS hU (hU.psi.1 _ hX hJ) h2, zt_eq_eta₂]
include hLS in
theorem sat_3 {w : Pl F} (hw : w ∈ U.Y) (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) :
    U.res (satakeImagePolynomial hU w 3) = U.res (C ((LocalGlobalTorsion.qw w : Λ) ^ 2 * (U.eta w (U.ϖ w) : Λ) ^ 2 *
      ((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ)) * U.var (cP (E := F) w)) := by
  rw [satakeImagePolynomial_eq_single_term hU hw (a₀ := 2) (b₀ := 1) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq]
  show U.res (C _ * C _ * (C (_ * _ * _) * _)) = _
  rw [unr_c hLS hU hc h2, zt_eq_eta₂, mul_assoc (algebraMap _ _ _), coef_id, map_mul (C (R := Λ)) (algebraMap _ _ _)]
  have e := restrict_character_at_place hU hc h2 (valued_uc hLS hU w)
  simp only [map_mul, e, one_mul]
  norm_num
  ring
include hLS in
theorem sat_4 {w : Pl F} (hw : w ∈ U.Y) (hc : cP (E := F) w ∈ U.Y) (h2 : U.θ.Unr (cP (E := F) w)) :
    satakeImagePolynomial hU w 4 = C ((U.eta w (U.ϖ w) : Λ) ^ 2 * (((U.eta (cP (E := F) w) (U.ϖ (cP (E := F) w)))⁻¹ : Λˣ) : Λ) ^ 2) := by
  rw [satakeImagePolynomial_eq_single_term hU hw (a₀ := 2) (b₀ := 2) (by norm_num) (by norm_num) (by decide), firstOperatorValues_eq]
  show C _ * C _ * C _ = _
  rw [unr_c hLS hU hc h2]
  simp [map_mul]
end LocalComponentCharacters
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
open LocalComponentCharacters in
theorem opsEx'_of (hC : LocComm) (hS : LocSat) (hLS : LocStr) (hSE : SiegEx) (hA : ActMk) (hG : LocGlob) (hB : Beta) : OpsEx' := by
  intro l _ F _ _ E q N m Λ _ _ U D κ Y lam hU hD hY hZ hϖ hI hL hK hf hloc
  obtain ⟨Sa⟩ := hSE (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  have hI4 : ∀ x : D.I, x.1 ∈ U.I4 := fun x => hI ▸ x.2
  have hG' : ∀ x : D.I, HasLocalOperator₂ U x.1.1 := fun x => by
    rcases hI4 x with ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl (hU.sub.1 h1)
  have hx := fun x : D.I => hD.idx x.1 x.2
  have ex := fun x : D.I => loc_op hLS hC hG hS hU Y Sa hD hY hZ hL hK hf hloc (hG' x) (hx x).1 x.1.2 (hx x).2.2.2
  choose o h1 h2 h3 using ex
  let G : Set (MonoidAlgebra (Aco E q N m) (GLa F 2)) :=
    {t | ∃ (w : Pl F) (δ : TameTaylorWilesSystems.Gv w 2), HasLocalOperator₂ U w ∧ IsDom (LevelAtPlace₂ (m := m) hU w) δ ∧ t = DoubleCosetOperatorAt (m := m) hU w δ}
  have hGh : ∀ t ∈ G, t ∈ (GL2ProductLevel (m := m) hU).hecke := by
    rintro t ⟨w, δ, h, d, rfl⟩
    exact T_mem hC hG hU h d
  have hGc : ∀ t ∈ G, ∀ t' ∈ G, CommuteModIdeal (GL2ProductLevel (m := m) hU) t t' := by
    rintro t ⟨w, δ, h, d, rfl⟩ t' ⟨w', δ', h', d', rfl⟩
    by_cases e : w' = w
    · subst e; exact T_cm hC hG hU h d d'
    · exact T_ne hU e δ δ'
  obtain ⟨hH, hcm⟩ := cm_adj hGh hGc
  have hP : ∀ x : D.I, ConjugatePairOperator₂ hLS hU x.1.1 x.1.2 ∈ Algebra.adjoin _ G := fun x => by
    refine Subalgebra.sum_mem _ fun a _ => Subalgebra.sum_mem _ fun b _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ ?_) _
    · exact Algebra.subset_adjoin ⟨_, _, hG' x, dom_a hU a, rfl⟩
    · exact Algebra.subset_adjoin ⟨_, _, hasLocalOperator_conjPlace hU (hG' x), dom_b hLS hU b, rfl⟩
  let oM : D.I → MonoidAlgebra (Aco E q N m) (GLa F 2) := fun x => MonoidAlgebra.mapDomain Sa.pr (o x)
  have hM : ∀ x, oM x ∈ (GL2ProductLevel (m := m) hU).hecke := fun x => by
    have := add_mem (PrimaryPartSmallLevel.ideal_hecke (h3 x)) (hH (hP x))
    rwa [sub_add_cancel] at this
  have hCm : ∀ x y, oM x * oM y - oM y * oM x ∈ (GL2ProductLevel (m := m) hU).ideal := fun x y =>
    CommuteModIdeal.congr (hM y) (h3 x) (CommuteModIdeal.symm (CommuteModIdeal.congr (hH (hP x)) (h3 y) (hcm _ (hP y) _ (hP x))))
  obtain ⟨aM, -, hX⟩ := (hA _ _ D.I (GL2ProductLevel (m := m) hU)).1 oM hM hCm
  have tw : ∀ f ∈ U.Z.L.sub Λ, detTwistFunction (ideleCharacterProduct U) f ∈ (GL2ProductLevel (m := m) hU).sub Λ := fun f hf => (twS hB hU f hf).1
  refine ⟨Sa, siegelRationalToAdelic₂, GL2ProductLevel hU, levelUnitCharacter hU, aM, o, fun x => satakeImagePolynomial hU x.1.1 x.1.2, ?_⟩
  refine ⟨siegelRationalToAdelic_val, rfl, fun g n h => chr hU g n h, fun k hk => lk Y Sa hLS hU hD hY hL hf k hk,
    fun g hg => ls Y Sa hLS hU hL hf g hg, ?_, fun g hg => twistAux₂ hU hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h h' lam' hf' hk
    rw [chi_core Y Sa hU hY hZ hL hK k hk h h', lam_eq hU hf hf' ⟨_, h⟩]
    rfl
  · intro x
    have a := Y.hop x
    have b := h1 x
    rw [hϖ] at a
    have := add_mem a b
    rwa [sub_add_sub_cancel] at this
  · intro x g hg w hw
    have hov : w ∈ UnitaryTraceFormula.ovP F l := hw
    have hn := conjPlace_ne_of_hasLocalOperator hU (hG' x)
    have hn' := conjPlace_ne_of_hasLocalOperator hU (hasLocalOperator_conjPlace hU (hG' x))
    exact h2 x g hg w (fun e => hn.2.2.2.2.2 (e ▸ hov)) (fun e => hn'.2.2.2.2.2 (e ▸ hov))
  · intro x
    rw [hX x, sub_self]
    exact zero_mem _
  · intro x f hf
    have hc : ∀ a b, a + b = x.1.2 → (x.1.1 ∉ U.Y ∨ a = min x.1.2 2) →
        (a = 1 → x.1.1 ∈ LocalGlobalTorsion.opI U.Yu U.B) ∧ (b = 1 → cP (E := F) x.1.1 ∈ LocalGlobalTorsion.opI U.Yu U.B) := fun a b hab hm => by
      rcases hI4 x with ⟨e1, e2, -⟩ | ⟨e1, e2⟩
      · exact ⟨fun _ => Or.inl ⟨(not_mem_exceptional_of_not_mem_B4 hU e1).1, e2⟩,
          fun _ => Or.inl ⟨(not_mem_exceptional_of_not_mem_B4 hU (not_mem_exceptional_of_not_mem_B4 hU e1).2.2.2).1, by rw [cc]; exact e2.symm⟩⟩
      · refine ⟨fun _ => Or.inr e1, fun hb => ?_⟩
        have hm' : a = min x.1.2 2 := hm.resolve_left (fun e => e (hU.sub.1 e1))
        rcases e2 with e | ⟨e, -⟩
        · rw [e] at hab hm'
          omega
        · exact Or.inr e
    have r := Rel.congr tw (h3 x) (rel_P hLS hC hG hB hU (hG' x) x.1.2 hc)
    rw [hX x]
    exact r f hf
  · intro x hx'
    exact sat_sph hLS hU hx' (hx x).2.1 _
  · intro x hw e
    show satakeImagePolynomial hU x.1.1 x.1.2 = _
    rw [e]
    exact sat_1 hU (hU.sub.1 hw)
  · intro x hw hc e1 e2
    have hy := hU.sub.1 hw
    have hcy := hU.sub.1 hc
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · show U.res (satakeImagePolynomial hU x.1.1 x.1.2) = _
      rw [e, sat_2 hU hy]
    · show U.res (satakeImagePolynomial hU x.1.1 x.1.2) = _
      rw [e]
      exact sat_3 hLS hU hy hcy e2
    · show U.res (satakeImagePolynomial hU x.1.1 x.1.2) = _
      rw [e, sat_4 hLS hU hy hcy e2]
end ArithmeticGroupCohomology
end
end
