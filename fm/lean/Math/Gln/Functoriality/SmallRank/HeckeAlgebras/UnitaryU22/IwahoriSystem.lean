import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
section
open scoped Classical
open DerivedPatching.IwahoriCharacterSystem (IsDoubleCosetAdmissible doubleCosetOperator doubleCosetTerm doubleCosetTerm_sub_mem_ideal doubleCosetOperator_eq_sum₃ tame_inv)
open ArithmeticGroupCohomology (Level)
noncomputable section
namespace DerivedPatching.UnitaryDoubleCosetTransport
section abs
variable {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H']
theorem mem_cap {J : Subgroup H} {δ : H} {u : J} : u ∈ TameTaylorWilesSystems.cap J J δ ↔ δ⁻¹ * u * δ ∈ J := by
  simp only [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨x, hx, e⟩
    rw [← e]; simpa [mul_assoc] using hx
  · exact fun h => ⟨_, h, by group⟩
theorem chi_of {L : Level S 𝒢} {g : 𝒢} (h : g ∈ L.K) : L.chi g = L.χ ⟨g, h⟩ := dif_pos h
theorem isDoubleCosetAdmissible_of_chi_conj {L : Level S 𝒢} {j : H →* 𝒢} {J : Subgroup H} {δ : H} (mem : ∀ y ∈ J, j y ∈ L.K)
    (fin : Finite (J ⧸ TameTaylorWilesSystems.cap J J δ))
    (con : ∀ u ∈ J, δ⁻¹ * u * δ ∈ J → L.chi (j (δ⁻¹ * u * δ)) = L.chi (j u)) :
    IsDoubleCosetAdmissible L j J (fun y => L.chi (j y)) δ := by
  refine ⟨fin, ?_, fun x hx y hy => ?_, con, mem, fun y hy => (chi_of _).symm⟩
  · show L.chi (j 1) = 1
    rw [chi_of (by simpa using L.K.one_mem)]
    simp only [map_one]
    exact congrArg Units.val (map_one L.χ)
  · show L.chi (j (x * y)) = L.chi (j x) * L.chi (j y)
    rw [chi_of (mem _ (mul_mem hx hy)), chi_of (mem _ hx), chi_of (mem _ hy), ← Units.val_mul, ← map_mul]
    congr 2
    exact Subtype.ext (map_mul _ _ _)
theorem doubleCosetOperator_transport_sub_mem_ideal {j : H →* 𝒢} {j' : H' →* 𝒢} {J : Subgroup H} {J' : Subgroup H'} {ψ : H → S} {ψ' : H' → S}
    {δ : H} {L : Level S 𝒢} (τ : H ≃* H') (hJ : ∀ g, g ∈ J ↔ τ g ∈ J') (hj : ∀ g, j' (τ g) = j g)
    (hψ : ∀ g, ψ' (τ g) = ψ g) (h : IsDoubleCosetAdmissible L j J ψ δ) (h' : IsDoubleCosetAdmissible L j' J' ψ' (τ δ)) :
    doubleCosetOperator j' J' ψ' (τ δ) - doubleCosetOperator j J ψ δ ∈ L.ideal := by
  have := h.fin
  have := h'.fin
  let := Fintype.ofFinite (J ⧸ TameTaylorWilesSystems.cap J J δ)
  let := Fintype.ofFinite (J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ))
  let e : J ≃ J' := τ.toEquiv.subtypeEquiv hJ
  have ev : ∀ x : J, ((e x : J') : H') = τ x := fun _ => rfl
  let E : (J ⧸ TameTaylorWilesSystems.cap J J δ) ≃ (J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ)) :=
    Quotient.congr (ra := QuotientGroup.leftRel _) (rb := QuotientGroup.leftRel _) e (fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, mem_cap, mem_cap, hJ]
      simp [ev])
  rw [doubleCosetOperator_eq_sum₃, doubleCosetOperator_eq_sum₃, ← Equiv.sum_comp E, ← Finset.sum_sub_distrib]
  refine sum_mem fun q _ => ?_
  have t : doubleCosetTerm j J ψ δ q.out = doubleCosetTerm j' J' ψ' (τ δ) (e q.out) := by
    simp only [doubleCosetTerm, Subgroup.coe_inv, ev, ← map_mul, hj, ← map_inv, hψ]
  rw [t]
  refine doubleCosetTerm_sub_mem_ideal h' ?_
  have : ((e q.out : J') : J' ⧸ TameTaylorWilesSystems.cap J' J' (τ δ)) = E (q.out : J ⧸ TameTaylorWilesSystems.cap J J δ) := rfl
  rw [this, QuotientGroup.out_eq', QuotientGroup.out_eq']
end abs
section loc
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S] {w : AdelicSymplecticBasics.Pl F}
theorem conj_dia_diag_entry (p : (TameTaylorWilesSystems.Fv w)ˣ) (n : Fin 4 → ℤ) (u : TameTaylorWilesSystems.Gv w 4) (i : Fin 4) :
    ((TameTaylorWilesSystems.uniformiserDiagonal₂ p n)⁻¹ * u * TameTaylorWilesSystems.uniformiserDiagonal₂ p n).val i i = u.val i i := by
  show (Matrix.diagonal (fun i => ((p ^ (-n i) : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w)) * u.val *
    Matrix.diagonal (fun i => ((p ^ n i : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w))) i i = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have : ((p ^ (-n i) : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) * ((p ^ n i : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) = 1 := by
    rw [← Units.val_mul]; simp
  linear_combination (u.val i i) * this
theorem iwahori_diag_mul_inv_diag_sub_one_lt {n : ℕ} {k : TameTaylorWilesSystems.Gv w n} (hk : k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w n) (i : Fin n) :
    Valued.v (k.val i i * (k⁻¹).val i i - 1) < 1 := by
  have H := (TameTaylorWilesSystems.finIdx F w n (fun i => i.val) (fun i => i.val) 1).2.1
  obtain ⟨a, b⟩ := (H k).1 hk
  obtain ⟨a', b'⟩ := (H k⁻¹).1 (inv_mem hk)
  have e : ∑ m, k.val i m * (k⁻¹).val m i = 1 := by
    have h1 : k.val * (k⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have := congrFun (congrFun h1 i) i
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have e' : k.val i i * (k⁻¹).val i i - 1 = -∑ m ∈ Finset.univ.erase i, k.val i m * (k⁻¹).val m i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
    linear_combination e
  rw [e', Valuation.map_neg]
  refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
  have hne : m ≠ i := Finset.ne_of_mem_erase hm
  rw [map_mul]
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : m.val ≠ i.val) with h | h
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' (a' m i).1) (b i m h)
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' (a i m).1) (b' m i h)
theorem diag_val {n : ℕ} {k : TameTaylorWilesSystems.Gv w n} (hk : k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w n) (i : Fin n) :
    Valued.v (k.val i i) = 1 ∧ Valued.v ((k⁻¹).val i i) = 1 := by
  have H := (TameTaylorWilesSystems.finIdx F w n (fun i => i.val) (fun i => i.val) 1).2.1
  have a := ((H k).1 hk).1 i i
  have a' := ((H k⁻¹).1 (inv_mem hk)).1 i i
  have h := iwahori_diag_mul_inv_diag_sub_one_lt hk i
  have h1 : Valued.v (k.val i i * (k⁻¹).val i i) = 1 := by
    have := Valuation.map_one_add_of_lt _ h
    simpa using this
  rw [map_mul] at h1
  constructor
  · refine le_antisymm a.1 ?_
    rw [← h1]; exact mul_le_of_le_one_right' a'.1
  · refine le_antisymm a'.1 ?_
    rw [← h1]; exact mul_le_of_le_one_left' a.1
theorem tame_inv_eq {c : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w c) {k : TameTaylorWilesSystems.Gv w 4} (hk : k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (i : Fin 4) :
    c ((k⁻¹).val i i) = c (k.val i i)⁻¹ := by
  obtain ⟨h1, h2⟩ := diag_val hk i
  have h0 : k.val i i ≠ 0 := by intro e; simp [e] at h1
  have e : (k⁻¹).val i i = (k.val i i)⁻¹ * (k.val i i * (k⁻¹).val i i) := by field_simp
  have hm : Valued.v (k.val i i * (k⁻¹).val i i) = 1 := by rw [map_mul, h1, h2, one_mul]
  rw [e, h.2.1 _ _ (by rw [map_inv₀, h1, inv_one]) hm, h.2.2 _ (iwahori_diag_mul_inv_diag_sub_one_lt hk i), mul_one]
theorem blockDet_singleton_eq_diag (j : Fin 4) (g : TameTaylorWilesSystems.Gv w 4) : TameTaylorWilesSystems.blockDet w (fun i : Fin 4 => i.val) j.val g = g.val j j := by
  have : Subsingleton {i : Fin 4 // i.val = j.val} := ⟨fun x y => Subtype.ext (Fin.ext (x.2.trans y.2.symm))⟩
  rw [TameTaylorWilesSystems.blockDet, Matrix.det_eq_elem_of_subsingleton _ (⟨j, rfl⟩ : {i : Fin 4 // i.val = j.val})]; rfl
theorem tameChar_diag_mul_of_mem_iwahori {e0 e1 : TameTaylorWilesSystems.Fv w → S} (h0 : TameTaylorWilesSystems.IsTameChar w e0) (h1 : TameTaylorWilesSystems.IsTameChar w e1) {x y : TameTaylorWilesSystems.Gv w 4}
    (hx : x ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (hy : y ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) : e0 ((x * y).val 0 0) * e1 ((x * y).val 1 1) =
      e0 (x.val 0 0) * e1 (x.val 1 1) * (e0 (y.val 0 0) * e1 (y.val 1 1)) := by
  have E : ∀ g : TameTaylorWilesSystems.Gv w 4, TameTaylorWilesSystems.chB w (fun i : Fin 4 => i.val) ![e0, e1] g = e0 (g.val 0 0) * e1 (g.val 1 1) := by
    intro g
    have a : TameTaylorWilesSystems.blockDet w (fun i : Fin 4 => i.val) ((0 : Fin 2) : ℕ) g = g.val 0 0 := blockDet_singleton_eq_diag 0 g
    have b : TameTaylorWilesSystems.blockDet w (fun i : Fin 4 => i.val) ((1 : Fin 2) : ℕ) g = g.val 1 1 := blockDet_singleton_eq_diag 1 g
    rw [TameTaylorWilesSystems.chB, Fin.prod_univ_two, a, b]; rfl
  have := (TameTaylorWilesSystems.finIdx F w 4 (fun i => i.val) (fun i => i.val) 1).2.2 S 2 ![e0, e1] (by
    intro j; fin_cases j
    · exact h0
    · exact h1)
  have := this.2.1 x hx y hy
  simpa only [E] using this
theorem tame_comp {w' : AdelicSymplecticBasics.Pl F} {c : TameTaylorWilesSystems.Fv w' → S} (h : TameTaylorWilesSystems.IsTameChar w' c) (f : TameTaylorWilesSystems.Fv w →+* TameTaylorWilesSystems.Fv w')
    (hv : ∀ z, Valued.v (f z) = Valued.v z) : TameTaylorWilesSystems.IsTameChar w (fun z => c (f z)) := by
  refine ⟨by simpa using h.1, fun x y hx hy => ?_, fun x hx => h.2.2 _ ?_⟩
  · simpa using h.2.1 _ _ ((hv x).trans hx) ((hv y).trans hy)
  · rw [← map_one f, ← map_sub, hv]; exact hx
end loc
end DerivedPatching.UnitaryDoubleCosetTransport
end
end
section
open scoped Classical
open NumberField
open ArithmeticGroupCohomology (Level Shape UnitaryHeckeSystem UUa unitaryComponent unitaryProductLevel₃ IsTameDiagonalCharacter IsLocLev iwahoriFourCharacter IsDual LocStr)
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace DerivedPatching.UnitaryDoubleCosetTransport
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {D : Shape F} {S : Type} [CommRing S]
  {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S} {e : ∀ w : Pl F, Fin 2 → TameTaylorWilesSystems.Fv w → S}
structure Hy (D : Shape F) (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S) (e : ∀ w : Pl F, Fin 2 → TameTaylorWilesSystems.Fv w → S) : Prop where
  ok : D.Ok
  tm : IsTameDiagonalCharacter D κ e
  z : ∀ w ∈ D.Z, κ w 1 = 1 ∧ ∀ x ∈ D.J w, ∀ y ∈ D.J w, κ w (x * y) = κ w x * κ w y
  ls : LocStr
structure IwahoriSystemLevel (L : Level S (UUa F)) (D : Shape F) (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S) : Prop where
  hK : L.K = unitaryProductLevel₃ D.J
  hχ : ∀ k : L.K, (L.χ k : S) = ∏ w ∈ D.Y ∪ D.Z, κ w (unitaryComponent w k.1)
structure ConjugatePlaceDuality (w : Pl F) (τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4) : Prop where
  dual : IsDual w τ
  bij : Function.Bijective τ
  kx : ∀ g, τ g ∈ TameTaylorWilesSystems.Kx _ 4 ↔ g ∈ TameTaylorWilesSystems.Kx w 4
  iw : ∀ g, τ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ _ 4 ↔ g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4
  cmp : ∀ g : UUa F, unitaryComponent (cP (E := F) w) g = τ (unitaryComponent w g)
theorem exists_conjugatePlaceDuality (h : LocStr) (w : Pl F) : ∃ τ, ConjugatePlaceDuality w τ := by
  obtain ⟨τ, a, b, c, d⟩ := (h F w).1 4
  exact ⟨τ, a, b, c, d, (h F w).2.2.2.1 τ a⟩
theorem comm_of (h : LocStr) (w : Pl F) {g g' : UUa F} (H : ∀ u, Commute (unitaryComponent u g) (unitaryComponent u g')) : Commute g g' :=
  (h F w).2.2.2.2.2.1 _ _ fun u => by simp only [map_mul, (H u).eq]
theorem mem_prod {g : UUa F} : g ∈ unitaryProductLevel₃ D.J ↔ ∀ w, unitaryComponent w g ∈ D.J w := by
  simp [unitaryProductLevel₃, Subgroup.mem_iInf]
theorem cP_comp_cc (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem conjPlace_injective₄ {u w : Pl F} (h : cP (E := F) u = cP (E := F) w) : u = w := by
  rw [← cP_comp_cc u, h, cP_comp_cc]
section place
variable {w : Pl F} {τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4}
theorem j_self (H : Hy D κ e) (hw : cP (E := F) w ≠ w) (g) : unitaryComponent w (D.j w g) = g := (H.ok.loc w hw).self g
theorem j_at_other_place (H : Hy D κ e) (hw : cP (E := F) w ≠ w) (g) {u : Pl F} (a : u ≠ w) (b : u ≠ cP (E := F) w) :
    unitaryComponent u (D.j w g) = 1 := (H.ok.loc w hw).other g u a b
theorem j_conj (H : Hy D κ e) (hw : cP (E := F) w ≠ w) (h : ConjugatePlaceDuality w τ) (g) : unitaryComponent (cP (E := F) w) (D.j w g) = τ g := by
  rw [h.cmp, j_self H hw]
theorem not_yz (H : Hy D κ e) (h : w ∉ D.Y ∪ D.Z) : cP (E := F) w ∉ D.Y ∪ D.Z := by
  intro h'
  refine h ?_
  rcases Finset.mem_union.1 h' with a | a
  · exact Finset.mem_union_left _ (cP_comp_cc w ▸ (H.ok.cj.1 _ a).1)
  · exact Finset.mem_union_right _ (cP_comp_cc w ▸ (H.ok.cj.2 _ a).1)
theorem j_iff (H : Hy D κ e) (hZ : w ∉ D.Z) (h : ConjugatePlaceDuality w τ) (g) : g ∈ D.J w ↔ τ g ∈ D.J (cP (E := F) w) := by
  by_cases hY : w ∈ D.Y
  · rw [H.ok.iw w hY, H.ok.iw _ (H.ok.cj.1 w hY).1, h.iw]
  · have h1 : w ∉ D.Y ∪ D.Z := by simp [hY, hZ]
    rw [H.ok.mx w h1, H.ok.mx _ (not_yz H h1), h.kx]
theorem j_mem (H : Hy D κ e) (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Z) (h : ConjugatePlaceDuality w τ) (g) :
    D.j w g ∈ unitaryProductLevel₃ D.J ↔ g ∈ D.J w := by
  refine ⟨fun a => j_self H hw g ▸ mem_prod.1 a w, fun a => mem_prod.2 fun u => ?_⟩
  rcases eq_or_ne u w with rfl | h1
  · rwa [j_self H hw]
  rcases eq_or_ne u (cP (E := F) w) with rfl | h2
  · rw [j_conj H hw h]; exact (j_iff H hZ h g).1 a
  · rw [j_at_other_place H hw g h1 h2]; exact one_mem _
variable {L : Level S (UUa F)}
theorem res_K (H : Hy D κ e) (hL : IwahoriSystemLevel L D κ) (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Z) :
    (L.res (D.j w)).K = D.J w := by
  obtain ⟨τ, h⟩ := exists_conjugatePlaceDuality H.ls w
  ext g
  show D.j w g ∈ L.K ↔ _
  rw [hL.hK, j_mem H hw hZ h]
theorem dec (H : Hy D κ e) (hL : IwahoriSystemLevel L D κ) (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Z) :
    ∀ x ∈ L.K, ∃ k, D.j w k ∈ L.K ∧ ∀ h, Commute (x * (D.j w k)⁻¹) (D.j w h) := by
  obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality H.ls w
  intro x hx
  rw [hL.hK] at hx
  refine ⟨unitaryComponent w x, by rw [hL.hK, j_mem H hw hZ ht]; exact mem_prod.1 hx w, fun h => comm_of H.ls w fun u => ?_⟩
  rcases eq_or_ne u w with rfl | h1
  · rw [map_mul, map_inv, j_self H hw, mul_inv_cancel]; exact Commute.one_left _
  rcases eq_or_ne u (cP (E := F) w) with rfl | h2
  · rw [map_mul, map_inv, j_conj H hw ht, ht.cmp x, mul_inv_cancel]; exact Commute.one_left _
  · rw [j_at_other_place H hw h h1 h2]; exact Commute.one_right _
theorem kap_one (H : Hy D κ e) {u : Pl F} (hu : u ∈ D.Y ∪ D.Z) : κ u 1 = 1 := by
  rcases Finset.mem_union.1 hu with a | a
  · rw [(H.tm u a).2, Units.val_one, Matrix.one_apply_eq, Matrix.one_apply_eq, ((H.tm u a).1 0).1, ((H.tm u a).1 1).1,
      one_mul]
  · exact (H.z u a).1
theorem kap_mul (H : Hy D κ e) {u : Pl F} (hu : u ∈ D.Y ∪ D.Z) {x y} (hx : x ∈ D.J u) (hy : y ∈ D.J u) :
    κ u (x * y) = κ u x * κ u y := by
  rcases Finset.mem_union.1 hu with a | a
  · rw [H.ok.iw u a] at hx hy
    simp only [(H.tm u a).2]
    exact tameChar_diag_mul_of_mem_iwahori ((H.tm u a).1 0) ((H.tm u a).1 1) hx hy
  · exact (H.z u a).2 x hx y hy
theorem res_chi (hL : IwahoriSystemLevel L D κ) (k : (L.res (D.j w)).K) :
    ((L.res (D.j w)).χ k : S) = ∏ u ∈ D.Y ∪ D.Z, κ u (unitaryComponent u (D.j w k.1)) := hL.hχ ⟨D.j w k.1, k.2⟩
theorem four_tame (H : Hy D κ e) (hY : w ∈ D.Y) (i : Fin 4) : TameTaylorWilesSystems.IsTameChar w (iwahoriFourCharacter e w i) := by
  have hc := (H.ok.cj.1 w hY).1
  have hv := (H.ls F w).2.1
  fin_cases i
  · exact (H.tm w hY).1 0
  · exact (H.tm w hY).1 1
  · exact tame_comp (DerivedPatching.IwahoriCharacterSystem.tame_inv ((H.tm _ hc).1 1)) _ hv
  · exact tame_comp (DerivedPatching.IwahoriCharacterSystem.tame_inv ((H.tm _ hc).1 0)) _ hv
theorem loc_lev (H : Hy D κ e) (hL : IwahoriSystemLevel L D κ) (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Z) :
    IsLocLev (L.res (D.j w)) (iwahoriFourCharacter e w) := by
  obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality H.ls w
  have hK := res_K H hL hw hZ
  by_cases hY : w ∈ D.Y
  · refine Or.inr ⟨hK.trans (H.ok.iw w hY), four_tame H hY, fun k => ?_⟩
    have hk : k.1 ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 4 := by
      have := (Subgroup.ext_iff.1 hK k.1).1 k.2; rwa [H.ok.iw w hY] at this
    have hc := (H.ok.cj.1 w hY).1
    have hv := (H.ls F w).2.1
    rw [res_chi hL, Finset.prod_eq_mul w (cP (E := F) w) hw.symm (fun c _ h => by
        rw [j_at_other_place H hw _ h.1 h.2]; exact kap_one H ‹_›) (fun h => absurd (Finset.mem_union_left _ hY) h)
        (fun h => absurd (Finset.mem_union_left _ hc) h),
      j_self H hw, j_conj H hw ht, (H.tm w hY).2, (H.tm _ hc).2, Fin.prod_univ_four]
    have d : ∀ (a : Fin 4), (τ k.1).val a a = UnitaryLift.cL (E := F) rfl ((k.1⁻¹).val a.rev a.rev) := fun a => ht.dual _ a a
    have t := fun i => tame_inv_eq (tame_comp ((H.tm _ hc).1 i) (UnitaryLift.cL (E := F) (w := w) rfl) hv) hk
    have t0 := t 0 3
    have t1 := t 1 2
    simp only [map_inv₀] at t0 t1
    rw [d 0, d 1, show (0 : Fin 4).rev = 3 from rfl, show (1 : Fin 4).rev = 2 from rfl, t0, t1]
    show _ = e w 0 _ * e w 1 _ * e (cP (E := F) w) 1 _ * e (cP (E := F) w) 0 _
    ring
  · have h1 : w ∉ D.Y ∪ D.Z := by simp [hY, hZ]
    refine Or.inl ⟨hK.trans (H.ok.mx w h1), MonoidHom.ext fun k => Units.ext ?_⟩
    rw [res_chi hL]
    refine Finset.prod_eq_one fun u hu => ?_
    rw [j_at_other_place H hw _ (fun h => h1 (h ▸ hu)) (fun h => not_yz H h1 (h ▸ hu))]
    exact kap_one H hu
def phi (H : Hy D κ e) : unitaryProductLevel₃ D.J →* S where
  toFun g := ∏ w ∈ D.Y ∪ D.Z, κ w (unitaryComponent w g.1)
  map_one' := Finset.prod_eq_one fun w hw => by simpa using kap_one H hw
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    simpa using kap_mul H hw (mem_prod.1 x.2 w) (mem_prod.1 y.2 w)
def lvl (H : Hy D κ e) : Level S (UUa F) := ⟨unitaryProductLevel₃ D.J, (phi H).toHomUnits⟩
theorem lv_lvl₂ (H : Hy D κ e) : IwahoriSystemLevel (lvl H) D κ := ⟨rfl, fun _ => rfl⟩
end place
end DerivedPatching.UnitaryDoubleCosetTransport
end
end
section
open scoped Classical
open NumberField
open DerivedPatching.IwahoriCharacterSystem (IsDoubleCosetAdmissible doubleCosetOperator doubleCosetOperator_mul_comm)
open ArithmeticGroupCohomology (Level Shape UUa unitaryComponent IsLocLev IsDom ActMk LocGlob LocComm LocStr)
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace DerivedPatching.UnitaryDoubleCosetTransport
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {D : Shape F} {S : Type} [CommRing S]
  {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S} {e : ∀ w : Pl F, Fin 2 → TameTaylorWilesSystems.Fv w → S} {w : Pl F} {L : Level S (UUa F)}
theorem sub_mem_of_eq {R : Type} [Ring R] (J : Ideal R) {x y : R} (h : x = y) : x - y ∈ J := by simp [h]
theorem hecke_eq_doubleCosetOperator {H : Type} [Group H] (L : Level S (UUa F)) (j : H →* UUa F) (J : Subgroup H) (δ : H) :
    L.hk j J δ = doubleCosetOperator j J (fun y => L.chi (j y)) δ := rfl
def IsDominantDiagonal₄ (δ : TameTaylorWilesSystems.Gv w 4) : Prop := ∃ (p : (TameTaylorWilesSystems.Fv w)ˣ) (n : Fin 4 → ℤ), Valued.v (p : TameTaylorWilesSystems.Fv w) < 1 ∧ Antitone n ∧ δ = TameTaylorWilesSystems.uniformiserDiagonal₂ p n
theorem isDom_of_dominant {L' : Level S (TameTaylorWilesSystems.Gv w 4)} {δ : TameTaylorWilesSystems.Gv w 4} (h : IsDominantDiagonal₄ δ) : IsDom L' δ := by
  obtain ⟨p, n, hp, hn, rfl⟩ := h
  refine ⟨fun i j hij => Matrix.diagonal_apply_ne _ hij, Or.inr fun i j hij => ?_⟩
  show Valued.v (Matrix.diagonal (fun i => ((p ^ n i : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w)) i i) ≤
    Valued.v (Matrix.diagonal (fun i => ((p ^ n i : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w)) j j)
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    map_zpow₀, map_zpow₀]
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 p.ne_zero)) hp).2 (hn hij)
theorem dominant_diagonalPowerOnSet {p : (TameTaylorWilesSystems.Fv w)ˣ} (hp : TameTaylorWilesSystems.Unif p) (m : ℕ) : IsDominantDiagonal₄ (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 4 m)) := by
  refine ⟨p, _, ?_, fun i j hij => ?_, rfl⟩
  · rw [hp, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
  · have : i.val ≤ j.val := hij
    simp only [TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
section ops
variable (hG : LocGlob) (hC : LocComm) (H : Hy D κ e) (hL : IwahoriSystemLevel L D κ) (hw : cP (E := F) w ≠ w) (hZ : w ∉ D.Z)
include hG H hL hw hZ
theorem hk_eq (δ) : L.hk (D.j w) (D.J w) δ =
    MonoidAlgebra.mapDomain (D.j w) ((L.res (D.j w)).hk (MonoidHom.id _) (L.res (D.j w)).K δ) := by
  have := (hG _ _ _ L (D.j w) (dec H hL hw hZ)).2.2 δ
  rwa [res_K H hL hw hZ] at this ⊢
include hC
theorem op_hecke {δ : TameTaylorWilesSystems.Gv w 4} (hd : IsDominantDiagonal₄ δ) : L.hk (D.j w) (D.J w) δ ∈ L.hecke := by
  rw [hk_eq hG H hL hw hZ]
  exact (hG _ _ _ L (D.j w) (dec H hL hw hZ)).2.1 _
    (hC F w 4 S _ _ (loc_lev H hL hw hZ) δ δ (isDom_of_dominant hd) (isDom_of_dominant hd)).2.1
theorem op_comm {δ δ' : TameTaylorWilesSystems.Gv w 4} (hd : IsDominantDiagonal₄ δ) (hd' : IsDominantDiagonal₄ δ') :
    L.hk (D.j w) (D.J w) δ * L.hk (D.j w) (D.J w) δ' - L.hk (D.j w) (D.J w) δ' * L.hk (D.j w) (D.J w) δ ∈ L.ideal := by
  rw [hk_eq hG H hL hw hZ, hk_eq hG H hL hw hZ]
  have := (hG _ _ _ L (D.j w) (dec H hL hw hZ)).1 _
    (hC F w 4 S _ _ (loc_lev H hL hw hZ) δ δ' (isDom_of_dominant hd) (isDom_of_dominant hd')).2.2.1
  have e := map_sub (MonoidAlgebra.mapDomainAlgHom S S (D.j w))
    ((L.res (D.j w)).hk (MonoidHom.id _) (L.res (D.j w)).K δ * (L.res (D.j w)).hk (MonoidHom.id _) (L.res (D.j w)).K δ')
    ((L.res (D.j w)).hk (MonoidHom.id _) (L.res (D.j w)).K δ' * (L.res (D.j w)).hk (MonoidHom.id _) (L.res (D.j w)).K δ)
  rw [map_mul, map_mul] at e
  exact e ▸ this
theorem isDoubleCosetAdmissible_of_dominant {δ : TameTaylorWilesSystems.Gv w 4} (hd : IsDominantDiagonal₄ δ) :
    IsDoubleCosetAdmissible L (D.j w) (D.J w) (fun y => L.chi (D.j w y)) δ := by
  obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality H.ls w
  have hK := res_K H hL hw hZ
  have mem : ∀ y ∈ D.J w, D.j w y ∈ L.K := fun y hy => by rw [hL.hK]; exact (j_mem H hw hZ ht y).2 hy
  have hm : ∀ y (hy : y ∈ D.J w), L.chi (D.j w y) =
      ((L.res (D.j w)).χ ⟨y, (Subgroup.ext_iff.1 hK y).2 hy⟩ : S) := fun y hy => chi_of (mem y hy)
  refine isDoubleCosetAdmissible_of_chi_conj mem ?_ fun u hu hu' => ?_
  · have := (hC F w 4 S _ _ (loc_lev H hL hw hZ) δ δ (isDom_of_dominant hd) (isDom_of_dominant hd)).1
    rwa [hK] at this
  · rw [hm _ hu, hm _ hu']
    obtain ⟨p, n, -, -, rfl⟩ := hd
    rcases loc_lev H hL hw hZ with ⟨-, h⟩ | ⟨-, -, h⟩
    · rw [h]; rfl
    · rw [h, h]
      exact Finset.prod_congr rfl fun i _ => congrArg _ (conj_dia_diag_entry p n u i)
omit hG hC hL hZ in
theorem j_dual {τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4} (ht : ConjugatePlaceDuality w τ) (g) : D.j (cP (E := F) w) (τ g) = D.j w g := by
  have hc : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by rw [cP_comp_cc]; exact hw.symm
  refine (H.ls F w).2.2.2.2.2.1 _ _ fun u => ?_
  rcases eq_or_ne u w with rfl | h1
  · refine ht.bij.1 ?_
    rw [← ht.cmp, j_self H hc, j_self H hw]
  rcases eq_or_ne u (cP (E := F) w) with rfl | h2
  · rw [j_self H hc, j_conj H hw ht]
  · rw [j_at_other_place H hc _ h2 (by rwa [cP_comp_cc]), j_at_other_place H hw _ h1 h2]
theorem op_conj (hZ' : cP (E := F) w ∉ D.Z) {p' : (TameTaylorWilesSystems.Fv (cP (E := F) w))ˣ} (hp : TameTaylorWilesSystems.Unif p') (m : ℕ) :
    ∃ δ : TameTaylorWilesSystems.Gv w 4, IsDominantDiagonal₄ δ ∧ L.hk (D.j (cP (E := F) w)) (D.J (cP (E := F) w)) (TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m)) -
      L.hk (D.j w) (D.J w) δ ∈ L.ideal := by
  obtain ⟨τ, ht⟩ := exists_conjugatePlaceDuality H.ls w
  have hc : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by rw [cP_comp_cc]; exact hw.symm
  obtain ⟨p0, hp0⟩ := (H.ls F w).2.2.1.2 (p' : TameTaylorWilesSystems.Fv (cP (E := F) w))
  have h0 : p0 ≠ 0 := by
    rintro rfl
    exact p'.ne_zero (by rw [← hp0, map_zero])
  let p : (TameTaylorWilesSystems.Fv w)ˣ := Units.mk0 p0 h0
  let n : Fin 4 → ℤ := fun i => -(if i.rev ∈ TameTaylorWilesSystems.firstS 4 m then 1 else 0)
  have hτ : τ (TameTaylorWilesSystems.uniformiserDiagonal₂ p n) = TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m) := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    rw [ht.dual]
    show UnitaryLift.cL (E := F) rfl (Matrix.diagonal (fun i => ((p ^ (-n i) : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w)) b.rev a.rev) =
      Matrix.diagonal (fun i => ((p' ^ (if i ∈ TameTaylorWilesSystems.firstS 4 m then (1 : ℤ) else 0) : (TameTaylorWilesSystems.Fv _)ˣ) : TameTaylorWilesSystems.Fv _)) a b
    rcases eq_or_ne a b with rfl | hab
    · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      by_cases h : a ∈ TameTaylorWilesSystems.firstS 4 m
      · simp [n, h, p, hp0]
      · simp [n, h]
    · rw [Matrix.diagonal_apply_ne _ (fun h => hab (Fin.rev_injective h).symm), Matrix.diagonal_apply_ne _ hab, map_zero]
  have hd : IsDominantDiagonal₄ (TameTaylorWilesSystems.uniformiserDiagonal₂ p n) := by
    refine ⟨p, n, ?_, fun i j hij => ?_, rfl⟩
    · have := (H.ls F w).2.1 p0
      show Valued.v p0 < 1
      rw [← this, hp0, hp, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
    · have a : i.val ≤ j.val := hij
      have b : ∀ x : Fin 4, x.rev.val = 3 - x.val := fun x => by simp [Fin.rev]
      simp only [n, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and, b]
      split_ifs <;> omega
  refine ⟨_, hd, ?_⟩
  let τ' := MulEquiv.ofBijective τ ht.bij
  have hj : ∀ g, D.j (cP (E := F) w) (τ' g) = D.j w g := j_dual H hw ht
  have h' : IsDoubleCosetAdmissible L (D.j (cP (E := F) w)) (D.J (cP (E := F) w)) (fun y => L.chi (D.j (cP (E := F) w) y)) (τ' (TameTaylorWilesSystems.uniformiserDiagonal₂ p n)) := by
    have : τ' (TameTaylorWilesSystems.uniformiserDiagonal₂ p n) = TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m) := hτ
    rw [this]
    exact isDoubleCosetAdmissible_of_dominant hG hC H hL hc hZ' (dominant_diagonalPowerOnSet hp m)
  have := doubleCosetOperator_transport_sub_mem_ideal τ' (j_iff H hZ ht) hj (fun g => by simp only [hj]) (isDoubleCosetAdmissible_of_dominant hG hC H hL hw hZ hd) h'
  rw [show τ' (TameTaylorWilesSystems.uniformiserDiagonal₂ p n) = TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m) from hτ] at this
  exact this
end ops
theorem op_all (hG : LocGlob) (hC : LocComm) (H : Hy D κ e) (hL : IwahoriSystemLevel L D κ) {w' : Pl F} (hw : cP (E := F) w ≠ w)
    (hZ : w ∉ D.Z) (hw' : cP (E := F) w' ≠ w') (hZ' : w' ∉ D.Z) {p : (TameTaylorWilesSystems.Fv w)ˣ} {p' : (TameTaylorWilesSystems.Fv w')ˣ} (hp : TameTaylorWilesSystems.Unif p)
    (hp' : TameTaylorWilesSystems.Unif p') (m m' : ℕ) :
    L.hk (D.j w) (D.J w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 4 m)) * L.hk (D.j w') (D.J w') (TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m')) -
      L.hk (D.j w') (D.J w') (TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m')) * L.hk (D.j w) (D.J w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 4 m)) ∈ L.ideal := by
  rcases eq_or_ne w' w with rfl | h1
  · exact op_comm hG hC H hL hw hZ (dominant_diagonalPowerOnSet hp m) (dominant_diagonalPowerOnSet hp' m')
  rcases eq_or_ne w' (cP (E := F) w) with rfl | h2
  · obtain ⟨δ, hd, hB⟩ := op_conj hG hC H hL hw hZ hZ' hp' m'
    have hA := op_hecke hG hC H hL hw hZ (dominant_diagonalPowerOnSet hp m)
    have hc := op_comm hG hC H hL hw hZ (dominant_diagonalPowerOnSet hp m) hd
    have h3 := L.ideal.mul_mem_left (L.hk (D.j w) (D.J w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 4 m))) hB
    have h4 := hA _ hB
    generalize L.hk (D.j w) (D.J w) (TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 4 m)) = A at *
    generalize L.hk (D.j w) (D.J w) δ = B' at *
    generalize L.hk (D.j (cP (E := F) w)) (D.J (cP (E := F) w)) (TameTaylorWilesSystems.diagonalPowerOnSet p' (TameTaylorWilesSystems.firstS 4 m')) = B at *
    have e : A * B - B * A = (A * B' - B' * A) + A * (B - B') - (B - B') * A := by noncomm_ring
    rw [e]
    exact sub_mem (add_mem hc h3) h4
  · have h3 : w ≠ cP (E := F) w' := fun h => h2 (by rw [h, cP_comp_cc])
    have h4 : cP (E := F) w ≠ cP (E := F) w' := fun h => h1 (conjPlace_injective₄ h).symm
    have hc : ∀ y y', Commute (D.j w y) (D.j w' y') := fun y y' => comm_of H.ls w fun u => by
      rcases eq_or_ne u w with rfl | a
      · rw [j_at_other_place H hw' y' h1.symm h3]; exact Commute.one_right _
      rcases eq_or_ne u (cP (E := F) w) with rfl | b
      · rw [j_at_other_place H hw' y' h2.symm h4]; exact Commute.one_right _
      · rw [j_at_other_place H hw y a b]; exact Commute.one_left _
    have k := doubleCosetOperator_mul_comm (isDoubleCosetAdmissible_of_dominant hG hC H hL hw hZ (dominant_diagonalPowerOnSet hp m)) (isDoubleCosetAdmissible_of_dominant hG hC H hL hw' hZ' (dominant_diagonalPowerOnSet hp' m')) hc
    rw [hecke_eq_doubleCosetOperator, hecke_eq_doubleCosetOperator]
    exact sub_mem_of_eq _ k
end DerivedPatching.UnitaryDoubleCosetTransport
open DerivedPatching.UnitaryDoubleCosetTransport in
theorem ArithmeticGroupCohomology.unitarySystemExists_of_local (hA : ArithmeticGroupCohomology.ActMk) (hG : ArithmeticGroupCohomology.LocGlob) (hC : ArithmeticGroupCohomology.LocComm) (hS : ArithmeticGroupCohomology.LocStr) : ArithmeticGroupCohomology.UnitarySystemExists := by
  intro F _ _ _ D S _ κ e hD hT hZ
  have H : Hy D κ e := ⟨hD, hT, hZ, hS⟩
  refine ⟨?_, fun Y w hZw hw => ⟨res_K H ⟨Y.hK, Y.hχ⟩ hw hZw, loc_lev H ⟨Y.hK, Y.hχ⟩ hw hZw, dec H ⟨Y.hK, Y.hχ⟩ hw hZw⟩⟩
  have hL := lv_lvl₂ H
  obtain ⟨a, -, ha⟩ := (hA S (ArithmeticGroupCohomology.UUa F) D.I (lvl H)).1
    (fun x => (lvl H).hk (D.j x.1.1) (D.J x.1.1) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ x.1.1) (TameTaylorWilesSystems.firstS 4 x.1.2)))
    (fun x => op_hecke hG hC H hL (hD.idx _ x.2).2.1 (hD.idx _ x.2).1 (dominant_diagonalPowerOnSet (hD.unif _) _))
    (fun x y => op_all hG hC H hL (hD.idx _ x.2).2.1 (hD.idx _ x.2).1 (hD.idx _ y.2).2.1 (hD.idx _ y.2).1
      (hD.unif _) (hD.unif _) _ _)
  exact ⟨⟨lvl H, rfl, fun _ => rfl, a, fun x => by rw [ha]; exact sub_mem_of_eq _ rfl⟩⟩
end
end
