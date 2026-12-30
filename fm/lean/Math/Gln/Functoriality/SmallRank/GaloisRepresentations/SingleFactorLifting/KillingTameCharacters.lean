import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.InertialTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open WeilDeligneTheory (weilReciprocityMap localArtinMap₂ toAb)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.b1b

theorem pow_e {e : ℕ} [Fact e.Prime] (m : Multiplicative (ZMod e)) : m ^ e = 1 := by
  have := pow_card_eq_one' (x := m)
  rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at this

theorem ex_chi (x : WeilDeligneTheory.Pt) {e : ℕ} [Fact e.Prime] (he : e ∣ Ideal.absNorm x.v.asIdeal - 1) :
    ∃ χ : x.Kˣ →* Multiplicative (ZMod e), (∀ a ∈ WeilDeligneTheory.F.PrincipalUnits₅ x.v (-1), χ a = 1) ∧
      ∀ m, ∃ u : x.Kˣ, WeilDeligneTheory.F.od u = 0 ∧ χ u = m := by
  have e0 : 0 < e := (Fact.out : e.Prime).pos
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog x.k x.v e e0 he
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi x.v
  let s : x.Kˣ → x.Kˣ := fun a => a * π ^ (-WeilDeligneTheory.F.od a)
  have os : ∀ a, WeilDeligneTheory.F.od (s a) = 0 := fun a => by
    simp only [s, WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hπ]; ring
  have vs : ∀ a, Valued.v ((s a : x.Kˣ) : x.K) = 1 := fun a => by
    rw [WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂, os]; simp
  have s0 : ∀ a, WeilDeligneTheory.F.od a = 0 → s a = a := fun a h => by simp [s, h]
  have sm : ∀ a b, s (a * b) = s a * s b := fun a b => by
    simp only [s, WeilDeligneTheory.F.completion_ord_mul, neg_add, zpow_add]
    rw [mul_mul_mul_comm]
  refine ⟨MonoidHom.mk' (fun a => Multiplicative.ofAdd (lg (s a))) fun a b => ?_, fun a ha => ?_, fun m => ?_⟩
  · simp only [sm, Units.val_mul, hadd _ _ (vs a) (vs b), ofAdd_add]
  · have o : WeilDeligneTheory.F.od a = 0 := WeilDeligneTheory.F.completion_ord_eq_iff.2 (by simpa using ha.1)
    simp only [MonoidHom.mk'_apply, s0 a o]
    rw [hone _ (lt_of_le_of_lt ha.2 ?_)]
    · rfl
    · rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
  · obtain ⟨y, hy, hy1⟩ := hsurj (Multiplicative.toAdd m)
    have y0 : y ≠ 0 := fun e0 => by rw [e0, map_zero] at hy; exact zero_ne_one hy
    have o : WeilDeligneTheory.F.od (Units.mk0 y y0) = 0 := WeilDeligneTheory.F.completion_ord_eq_iff.2 (by simpa using hy)
    refine ⟨Units.mk0 y y0, o, ?_⟩
    simp only [MonoidHom.mk'_apply, s0 _ o, Units.val_mk0, hy1, ofAdd_toAdd]

theorem kill_field (x : WeilDeligneTheory.Pt) {e : ℕ} [Fact e.Prime] (he : e ∣ Ideal.absNorm x.v.asIdeal - 1) (hel : (e : Zb) ∉ x.P)
    {ϑ : G → ℂˣ} (ht : PolarisedDeformation.Tm x.k x.P e ϑ) : ∃ y : WeilDeligneTheory.Pt, x.Ab y ∧ (∀ g ∈ Ine x.P ⊓ Gal y.k, ϑ g = 1) ∧
      ∀ S : Subgroup G, y.D ≤ S → S ≤ x.D → S = y.D ∨ S = x.D := by
  obtain ⟨χ, c1, c2⟩ := ex_chi x he
  have ep : e.Prime := Fact.out
  have hVo : IsOpen (χ.ker : Set x.Kˣ) := Subgroup.isOpen_mono (H₁ := WeilDeligneTheory.F.PrincipalUnits₅ x.v (-1))
    (fun a ha => c1 a ha) (WeilDeligneTheory.F.isOpen_principalUnits₃ _ _)
  obtain ⟨y, hy, eV⟩ := (ClassFieldsTheory.classFieldTheory_of_reciprocity.le x χ.ker).2 ⟨hVo, inferInstance⟩
  have hp := WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x
  have key : ∀ a (g : x.D), localArtinMap₂ x a = toAb g → ((g : G) ∈ y.D ↔ χ a = 1) := fun a g h => by
    rw [((hp.2 y hy).1 a g h), ← eV]; exact Iff.rfl
  refine ⟨y, hy, ?_, fun S h1 h2 => ?_⟩
  · have hA : TameTaylorWilesSystems.Away e x.k x.P := ⟨x.fd, x.max, hel⟩
    obtain ⟨τ, hτ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator hA
    let f : G → Multiplicative (ZMod e) := fun g => if h : g ∈ x.W then χ (weilReciprocityMap x ⟨g, h⟩) else 1
    have IW : Ine x.P ⊓ Gal x.k ≤ x.W := WeilDeligneTheory.localInertiaGroup_le_weilGroup
    have fe : ∀ g (h : g ∈ x.W), f g = χ (weilReciprocityMap x ⟨g, h⟩) := fun g h => dif_pos h
    have fk : ∀ g (h : g ∈ x.W), (g ∈ y.D ↔ f g = 1) := fun g h => by
      rw [fe g h]
      have := key (weilReciprocityMap x ⟨g, h⟩) (WeilDeligneTheory.F.weilGroupInclusion x ⟨g, h⟩)⁻¹ (WeilDeligneTheory.F.localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x ⟨g, h⟩)
      rw [← this]
      exact (inv_mem_iff (x := g)).symm
    have fh : IsHom (Ine x.P ⊓ Gal x.k) f := fun a ha b hb => by
      rw [fe _ (IW ha), fe _ (IW hb), fe _ (mul_mem (IW ha) (IW hb)), ← map_mul, ← map_mul]; rfl
    have iy : ∀ g ∈ Ine x.P ⊓ Gal y.k, g ∈ Ine x.P ⊓ Gal x.k ∧ g ∈ y.D := fun g hg =>
      ⟨⟨hg.1, Gal_anti hy.1.1 hg.2⟩, ⟨hy.1.2 ▸ CharactersWithLocalConditions.Ine_le_Dec _ hg.1, hg.2⟩⟩
    obtain ⟨N', fN', hN'⟩ := ht.2.1
    have pr := hτ.2 (Multiplicative (ZMod e) × ℂˣ) (fun g => (f g, ϑ g))
      (fun a ha b hb => Prod.ext (fh a ha b hb) (ht.1 a ha b hb))
      ⟨y.k ⊔ N', fd_sup y.fd fN', fun g hg hN => Prod.ext
        ((fk g (IW hg)).1 ⟨hy.1.2 ▸ CharactersWithLocalConditions.Ine_le_Dec _ hg.1, Gal_sup_le_left hN⟩) (hN' g hg (Gal_sup_le_right hN))⟩
      (fun g hg => ⟨1, Prod.ext (by simpa using pow_e _) (by simpa using ht.2.2.1 g hg)⟩)
    obtain ⟨u, o, cu⟩ := c2 (Multiplicative.ofAdd 1)
    obtain ⟨w, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x u
    have d0 : WeilDeligneTheory.deg x.k x.P w = 0 := by have := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w; omega
    have wI : (w : G) ∈ Ine x.P ⊓ Gal x.k := WeilDeligneTheory.isDeg_zero.1 (d0 ▸ WeilDeligneTheory.isDeg_deg w.2)
    have ne1 : f τ ≠ 1 := fun c => by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (pr w wI)
      have := congrArg (MonoidHom.fst _ _) hi
      rw [map_zpow] at this
      simp only [MonoidHom.coe_fst, c, one_zpow] at this
      rw [fe _ w.2] at this
      have h1 : χ (weilReciprocityMap x w) = 1 := this.symm
      rw [cu] at h1
      have : (1 : ZMod e) = 0 := h1
      have : Fact (1 < e) := ⟨ep.one_lt⟩
      exact one_ne_zero ‹(1 : ZMod e) = 0›
    have oτ : orderOf (f τ) = e := orderOf_eq_prime (pow_e _) ne1
    intro g hg
    obtain ⟨a, b⟩ := iy g hg
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (pr g a)
    have h1 := congrArg (MonoidHom.fst _ _) hi
    have h2 := congrArg (MonoidHom.snd _ _) hi
    rw [map_zpow] at h1 h2
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at h1 h2
    rw [(fk g (IW a)).1 b] at h1
    obtain ⟨c, rfl⟩ := (oτ ▸ orderOf_dvd_iff_zpow_eq_one.2 h1 : (e : ℤ) ∣ i)
    rw [← h2, zpow_mul, zpow_natCast, ht.2.2.1 τ hτ.1, one_zpow]
  · have hSy : ∀ (a : x.Kˣ) (g g' : x.D), localArtinMap₂ x a = toAb g → localArtinMap₂ x a = toAb g' → (g : G) ∈ S → (g' : G) ∈ S := by
      intro a g g' e1 e2 m
      have : ((g⁻¹ * g' : x.D) : G) ∈ y.D := (key 1 _ (by
        rw [map_one, WeilDeligneTheory.F.toAb_mul, WeilDeligneTheory.F.toAb_inv, ← e1, ← e2, inv_mul_cancel])).2 (map_one _)
      have := mul_mem m (h1 this)
      simpa using this
    let A : Subgroup x.Kˣ :=
      { carrier := {a | ∃ g : x.D, (g : G) ∈ S ∧ localArtinMap₂ x a = toAb g}
        one_mem' := ⟨1, one_mem _, by rw [map_one]; rfl⟩
        mul_mem' := fun {a b} ⟨g, m, e⟩ ⟨g', m', e'⟩ => ⟨g * g', mul_mem m m', by rw [map_mul, e, e']; rfl⟩
        inv_mem' := fun {a} ⟨g, m, e⟩ => ⟨g⁻¹, inv_mem m, by rw [map_inv, e]; rfl⟩ }
    have pc : Nat.card (Multiplicative (ZMod e)) = e := by simp
    have : Fact (Nat.card (Multiplicative (ZMod e))).Prime := ⟨pc.symm ▸ ep⟩
    have ex := fun d : x.D => (hp.2 y hy).2 d
    rcases (A.map χ).eq_bot_or_eq_top_of_prime_card with hb | ht'
    · left
      refine le_antisymm (fun s hs => ?_) h1
      obtain ⟨a, g', e1, e2⟩ := ex ⟨s, h2 hs⟩
      have mg : (g' : G) ∈ S := by
        have := mul_mem hs (inv_mem (h1 e2))
        simpa using this
      have : χ a = 1 := by
        have : χ a ∈ A.map χ := ⟨a, ⟨g', mg, e1⟩, rfl⟩
        rwa [hb, Subgroup.mem_bot] at this
      have := mul_mem ((key a g' e1).2 this) e2
      simpa using this
    · right
      refine le_antisymm h2 fun d hd => ?_
      obtain ⟨a, g', e1, e2⟩ := ex ⟨d, hd⟩
      have : χ a ∈ A.map χ := by rw [ht']; trivial
      obtain ⟨b, ⟨g, m, e3⟩, e4⟩ := this
      have k1 : χ (a * b⁻¹) = 1 := by rw [map_mul, map_inv, e4, mul_inv_cancel]
      have m1 : ((g' * g⁻¹ : x.D) : G) ∈ S := h1 ((key _ _ (by
        rw [map_mul, map_inv, e1, e3]; rfl)).2 k1)
      have m2 : (g' : G) ∈ S := by
        have := mul_mem m1 m
        simpa using this
      have := mul_mem m2 (h1 e2)
      simpa using this

end PolarisedDeformation.b1b
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation
namespace b1b
variable {l n : ℕ} [Fact l.Prime]

theorem ps_step (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) {a a' : Fld} [NumberField a] [NumberField a'] {d s σ η}
    (C : CycExt a a' d s σ η) (st : Step d a a') {π : Cusp a (Fin n)} {π' : Cusp a' (Fin n)}
    {P : Ideal Zb} (hP : P.IsMaximal) (uπ : π.Unitary) (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    (sph : Sph π' P) : ∃ X, IsUnlinkedPrincipalSeries π P X := by
  have hd := st.2.2.1
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v
  · have := (ke.splitIn_iff a a' P hP C.le).1 sp 1 (one_mem _)
    rw [one_smul] at this
    exact ⟨_, (kb.sph_iff S.glob S.exp bc.2.1 uπ).1 (kb2.sph_dn_spl S B2 (.single ⟨d, st⟩) uπ uπ' bc this sph)⟩
  obtain ⟨hle, hn, wbc⟩ := bc
  have pl := AutomorphicTensorProduct.places a a' d s σ η C hd (pt a P hP).v
  obtain ⟨w, hw⟩ := pl.2.2.1.1 sp
  have e := ka.under_place_point C.le P hP
  obtain rfl : (pt a' P hP).v = w := by
    have := (pl.1 (pt a' P hP).v).2 e
    rw [hw] at this
    exact Finset.mem_singleton.1 this
  have L := (S.locN a a' d s σ η C hd _ _ hw).1 {cf π hn} {cf π' hn} (kb3.unitary_singleton_of_unitary hn uπ) (kb3.unitary_singleton_of_unitary hn uπ') wbc
  obtain ⟨_, hs⟩ := sph
  obtain ⟨Z, eZ, bZ⟩ := kb.sph_supp S.glob S.exp hn uπ' hs
  have eS := (kb2.support_isobaric_singleton hn).trans eZ
  have ps : BaseChangeAndInduction.PS (isobaricSupport {cf π hn} (pt a P hP).v) := L.2.1 fun b m => by
    rw [eS] at m
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨nu _ z, BaseChangeAndInduction.nu_cont z, by rw [AutomorphicTensorProduct.nu_comp_norm C.le _ _ e]⟩
  obtain ⟨Y, cY, e1, e2⟩ := L.1 ps
  have psv : kb3.IsobaricPrincipalSeriesAtPoint {cf π hn} P hP (Y.map fun χ => chQ (pt a P hP) χ) := by
    refine ⟨Y, e1, fun χ m => ⟨cY χ m, ?_⟩, Multiset.rel_map_right.2
      (Multiset.rel_refl_of_refl_on fun χ _ g _ => rfl)⟩
    have m' : ch (cN C.le (pt a' P hP).v χ) ∈ isobaricSupport {cf π' hn} (pt a' P hP).v := by
      rw [e2]
      exact Multiset.mem_map_of_mem (fun χ => ch (cN C.le (pt a' P hP).v χ)) m
    rw [eS] at m'
    obtain ⟨z, hz, hc⟩ := Multiset.mem_map.1 m'
    obtain ⟨s', r, n'⟩ := kg.exp_dn C.le e (cY χ m) (BaseChangeAndInduction.charClass_injective hc).symm
    exact ⟨s', r ▸ bZ z hz, n'⟩
  exact ⟨_, (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).2 (kb3.unlinkedIsobaric_of_principalSeriesAtPoint psv)⟩

theorem ps_chain (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hG : kg.C1) {K₁ : Fld}
    [NumberField K₁] {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {P P' : Ideal Zb} (hP : P.IsMaximal) (hl' : (l : Zb) ∉ P')
    (far : Far P P') (hl : (l : Zb) ∉ P) {π₁ : Cusp K₁ (Fin n)} (hn : 0 < n) (u₁ : π₁.Unitary) (sph : Sph π₁ P)
    (unr : Unram K₁ P R) {a : Fld} (t : FieldTower₃ a K₁) : ∀ [NumberField a] (_ : a ≤ K₁) (π : Cusp a (Fin n)), Rg π →
      IsAttachedIntegerExponent π ι (hf n) R → Spl a P' → IsSupercuspidalAt₂ π P' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal a) (gen R) → loc a P' ≤ Gal K₁ → IsWeakBaseChangeOf π π₁ →
      (∀ T : Subgroup G, loc K₁ P ≤ T → T ≤ loc a P → T = loc K₁ P ∨ T = loc a P) → ∃ X, IsUnlinkedPrincipalSeries π P X := by
  refine da.fieldTower_induction_bottom (Q := fun a _ _ => ∀ π : Cusp a (Fin n), Rg π → IsAttachedIntegerExponent π ι (hf n) R →
      Spl a P' → IsSupercuspidalAt₂ π P' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal a) (gen R) → loc a P' ≤ Gal K₁ → IsWeakBaseChangeOf π π₁ →
      (∀ T : Subgroup G, loc K₁ P ≤ T → T ≤ loc a P → T = loc K₁ P ∨ T = loc a P) → ∃ X, IsUnlinkedPrincipalSeries π P X)
    (fun π hr _ _ _ _ _ bc _ => ?_) (fun a b _ _ _ _ d s σ η C h st _ _ t ih π hr ha hs hc ss sp bc mx => ?_) t
  · obtain ⟨_, _, w⟩ := bc
    have e := da.weakBaseChange_unique₃ S (kb3.unitary_singleton_of_unitary hn u₁) (kb3.unitary_singleton_of_unitary hn hr.conjSelfDual₂.1) w (da.weakBaseChange_refl _ _)
    obtain ⟨hP', q⟩ := sph
    exact ⟨_, (kb.sph_iff S.glob S.exp hn hr.conjSelfDual₂.1).1 ⟨hP', (kb2.spherical_isobaric_singleton_iff hn).1 (by
      rw [← e]; exact (kb2.spherical_isobaric_singleton_iff hn).2 q)⟩⟩
  · have ta : FieldTower₃ a b := .single ⟨d, st⟩
    have lo : loc b P' ≤ Gal K₁ := fun x hx => sp (hu.loc_anti C.le P' hx)
    obtain ⟨π', u', bc', r', a', s', c', ss', -⟩ := kg.up hAt hUp hBc hG hr ha hs hc hl' ss ta
      fun x hx => Gal_anti h (sp hx)
    obtain ⟨π₂, u₂, _, _, w₃⟩ := hBc n b K₁ π' P' hn st.2.1 t u' c' lo
    have w₁ := bc.2.2
    have w₂ := bc'.2.2
    have e := da.weakBaseChange_unique₃ S (kb3.unitary_singleton_of_unitary hn u₁) (kb3.unitary_singleton_of_unitary hn u₂) w₁ (da.weakBaseChange_trans S w₂ w₃)
    have bc₃ : IsWeakBaseChangeOf π' π₁ := ⟨h, hn, by rw [e]; exact w₃⟩
    have lba : loc b P ≤ loc a P := hu.loc_anti C.le P
    rcases mx (loc b P) (hu.loc_anti h P) lba with e1 | e2
    · have unb : Unram b P R := fun g hg => unr g ⟨hg.1,
        (e1 ▸ (⟨CharactersWithLocalConditions.Ine_le_Dec _ hg.1, hg.2⟩ : g ∈ loc b P) : g ∈ loc K₁ P).2⟩
      exact ps_step S B2 C st hP hr.conjSelfDual₂.1 u' bc' (kg.chain S B2 hAt hUp hBc hG hP hl' far hl hn u₁ sph t h π' r' a' s'
        c' ss' unb lo bc₃)
    · obtain ⟨X, hX⟩ := ih π' r' a' s' c' ss' lo bc₃ fun T h1 h2 =>
        (mx T h1 (h2.trans lba)).imp id fun e => e.trans e2.symm
      have U := hUp n a b π π' hr.fd ta hr.conjSelfDual₂.1 u' bc'
      exact ⟨X, ((U.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 fun g hg => (e2 ▸ hg : g ∈ loc b P).2).2.2.2.2 X hX⟩

theorem sph_top (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit)
    (hG : kg.C1) {F L U : Fld} [NumberField F] [NumberField L] [NumberField U] {ι : Ql l ≃+* ℂ}
    {A : Cusp F (Fin n)} {A' : Cusp L (Fin n)} {π : Cusp U (Fin n)} {P P' : Ideal Zb} {R : Rep n (Ol l)}
    (hF : Fd F) (hr : Rg π) (ha : IsAttachedIntegerExponent π ι (hf n) R) (hs : Spl U P') (hc : IsSupercuspidalAt₂ π P') (hl' : (l : Zb) ∉ P')
    (far : Far P P') (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal U) (gen R)) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (tL : FieldTower₃ F L)
    (tU : FieldTower₃ F U) (u' : A'.Unitary) (bL : IsWeakBaseChangeOf A A') (bU : IsWeakBaseChangeOf A π) (sph : Sph A' P) (unr : Unram U P R) : Sph π P := by
  have hn : 0 < n := by have := hr.one; omega
  have : FiniteDimensional ℚ L := inferInstance
  obtain ⟨N, hN, fN, gN⟩ := kb.gal_closure L
  obtain ⟨K₁, t₁, f₁, c1, -, c3⟩ := kg.tow hFl hr.fd hP hc.1 far fN
    fun g hg h hh => gN.2 g (Gal_anti bot_le hg.2) h hh.2
  let := da.nf f₁
  obtain ⟨π₁, u₁, bc₁, -, -, -, -, -, -⟩ := kg.up hAt hUp hBc hG hr ha hs hc hl' ss t₁ c3
  obtain ⟨hle, _, w⟩ := bL
  obtain ⟨_, ps⟩ := kb3.exists_principalSeriesAtPoint_of_unlinked ((kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).1 ((kb.sph_iff S.glob S.exp hn u').1 sph))
  have bF : IsWeakBaseChangeOf A π₁ := ⟨bU.1.trans bc₁.1, hn, da.weakBaseChange_trans S bU.2.2 bc₁.2.2⟩
  have p1 := kg.isUnlinkedPrincipalSeries_of_decomposition_le S B2 hF hn u₁ tL (tU.trans t₁) hle bF (kb3.unitary_singleton_of_unitary hn u') w ps fun x hx => Gal_anti hN (c1 hx)
  exact kg.chain S B2 hAt hUp hBc hG hP hl' far hl hn u₁ (kb.spherical_of_principalSeries_replicate_one S.glob hn p1) t₁ (hu.le_of_fieldTower₂ t₁) π hr ha hs hc ss
    unr c3 bc₁

theorem eq_one_on_inertia_of_inT_orbX {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {q : ℕ} {ϑ : G → ℂˣ}
    (h : InT ι K P R (charPowerOrbit n q ϑ)) {g : G} (hg : g ∈ Ine P ⊓ Gal K) (h1 : ϑ g = 1) : R g = 1 := by
  obtain ⟨χ, Y, e, d⟩ := h
  have c : ∀ j, χ j g = 1 := fun j => by
    have := Multiset.mem_map_of_mem χ (Finset.mem_univ_val j)
    rw [e, charPowerOrbit, Multiset.mem_map] at this
    obtain ⟨k, -, e'⟩ := this
    rw [← e']; simp [h1]
  have e1 := d g hg
  simp only [c] at e1
  have e2 : Y * gen R g * Y⁻¹ = 1 := Units.ext (by
    have : ((Y * gen R g * Y⁻¹).val).map ι = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [e1, Matrix.diagonal_one]
    ext i j
    apply ι.injective
    have := congrFun (congrFun this i) j
    simp only [Matrix.map_apply] at this
    rw [this]
    simp [Matrix.one_apply, apply_ite])
  have e3 : gen R g = 1 := by
    have : gen R g = Y⁻¹ * (Y * gen R g * Y⁻¹) * Y := by group
    rw [this, e2]; simp
  refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
  have := congrArg (fun M : GL (Fin n) (Ql l) => M.val i j) e3
  simpa [gen, Matrix.one_apply, apply_ite] using this

end b1b
end PolarisedDeformation
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation

theorem B.potentiallySphericalType_holds (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : K.Fl) (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo)
    (hGt : K.InertialTypeCompatibility) (hG : kg.C1) : B.PotentiallySphericalType := by
  intro l n e _ F L _ _ ι A A' R P P' ϑ hr ha ss hs hc hl' far hP hl hsP ep ht cop ord hI tL uA' bcL sph
  have : Fact e.Prime := ⟨ep⟩
  have hP' := hc.1
  have hn : 0 < n := by have := hr.one; omega
  have fF : FiniteDimensional ℚ F := hr.fd.1.fd
  obtain ⟨N₁, fN₁, gN₁, iN₁, qN₁⟩ := hFl.2.1 F P n fF hP hn
  obtain ⟨U, tU, fU, u1, u2, u3⟩ := kg.tow hFl hr.fd hP hP' far fN₁
    fun g hg h hh => gN₁.2 g (Gal_anti bot_le hg.2) h hh.2
  let := da.nf fU
  have FU := hu.le_of_fieldTower₂ tU
  obtain ⟨πU, uU, bU, rU, aU, sU, cU, ssU, -⟩ := kg.up hAt hUp hBc hG hr ha hs hc hl' ss tU u3
  have eI : Ine P ⊓ Gal U = Ine P ⊓ Gal F := le_antisymm (fun g hg => ⟨hg.1, Gal_anti FU hg.2⟩)
    fun g hg => ⟨hg.1, u2 ⟨⟨CharactersWithLocalConditions.Ine_le_Dec _ hg.1, hg.2⟩, iN₁ hg.1⟩⟩
  have qU : GaloisComparison.qq U P = GaloisComparison.qq F P ^ n := by
    rw [← qN₁]
    refine ke.residueCard_eq_of_decomposition_eq fU.1.fd (fd_sup fF fN₁) hP (le_antisymm (fun g hg => ⟨hg.1, mem_Gal_sup.2
      ⟨Gal_anti FU hg.2, u1 hg⟩⟩) fun g hg => ⟨hg.1, u2 ⟨⟨hg.1, Gal_sup_le_left hg.2⟩, Gal_sup_le_right hg.2⟩⟩)
  have htU : Tm U P e ϑ := by unfold Tm; rw [eI]; exact ht
  let x : WeilDeligneTheory.Pt := pt U P hP
  have xq : Ideal.absNorm x.v.asIdeal = GaloisComparison.qq F P ^ n := by
    rw [← (WeilDeligneTheory.weil.phi x).2.2.2]; exact qU
  have he : e ∣ Ideal.absNorm x.v.asIdeal - 1 := by
    rw [xq]
    have c1 : ((GaloisComparison.qq F P ^ n : ℕ) : ZMod e) = ((1 : ℕ) : ZMod e) := by
      push_cast; rw [← ord]; exact pow_orderOf_eq_one _
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by have := hP; have := WeilDeligneTheory.one_lt_residueCard₁₃ F P; omega))).1
      ((ZMod.natCast_eq_natCast_iff _ _ _).1 c1).symm
  have hel : (e : Zb) ∉ P := fun m => ep.one_lt.ne' (Nat.Coprime.eq_one_of_dvd cop (kf.prime_dvd_residueCard fF hP ep m))
  obtain ⟨y, hy, k1, k2⟩ := b1b.kill_field x he hel htU
  have spl : Spl U P := ke.spl_of_tower tU fU hsP
  have norm : ∀ g ∈ loc (kp U) P, ∀ h ∈ loc U P ⊓ Gal y.k, g * h * g⁻¹ ∈ Gal y.k := fun g hg h hh => by
    have c := hy.2 g ⟨hg.1, spl hg⟩ h hh.1
    have := mul_mem c.2 hh.2
    simpa using this
  obtain ⟨U₂, t₂, f₂, v1, v2, v3⟩ := kg.tow hFl fU hP hP' far y.fd norm
  let := da.nf f₂
  obtain ⟨π₂, u₂, b₂, r₂, a₂, s₂, c₂, ss₂, -⟩ := kg.up hAt hUp hBc hG rU aU sU cU hl' ssU t₂ v3
  have yP : P = y.P := hy.1.2
  have eL : loc U₂ P = y.D := le_antisymm (fun g hg => ⟨yP ▸ hg.1, v1 hg⟩) fun g hg =>
    ⟨yP.symm ▸ hg.1, v2 ⟨⟨yP.symm ▸ hg.1, Gal_anti hy.1.1 hg.2⟩, hg.2⟩⟩
  have unr : Unram U₂ P R := fun g hg => b1b.eq_one_on_inertia_of_inT_orbX hI (eI ▸ ⟨hg.1, Gal_anti (hu.le_of_fieldTower₂ t₂) hg.2⟩)
    (k1 g ⟨hg.1, v1 ⟨CharactersWithLocalConditions.Ine_le_Dec _ hg.1, hg.2⟩⟩)
  have bF : IsWeakBaseChangeOf A π₂ := ⟨bU.1.trans b₂.1, hn, da.weakBaseChange_trans S bU.2.2 b₂.2.2⟩
  have sp2 := b1b.sph_top S B2 hFl hAt hUp hBc hG hr.fd r₂ a₂ s₂ c₂ hl' far ss₂ hP hl tL (tU.trans t₂) uA' bcL bF sph unr
  obtain ⟨X, hX⟩ := b1b.ps_chain S B2 hAt hUp hBc hG hP hl' far hl hn u₂ sp2 unr t₂ (hu.le_of_fieldTower₂ t₂) πU rU aU sU cU ssU
    v3 b₂ fun T h1 h2 => by
      rw [eL] at h1 ⊢
      exact k2 T h1 h2
  have pU := ((hLo n U πU P hn fU uU).2.2.2.2.2.2.2.1 X hX).1
  have pA := ((hUp n F U A πU hr.fd tU hr.conjSelfDual₂.1 uU bU).2.2.2.2.2.2 P).2.2.2.2.2.2.1 X
    (fun g hg => (eI ▸ hg : g ∈ Ine P ⊓ Gal U).2) pU
  exact ⟨ht, cop, ord, ((hGt l n F ι A R P P' hr ha hs hc hl' far ss hP hl).1 X pA).2 _ hI⟩

end PolarisedDeformation
end
end
