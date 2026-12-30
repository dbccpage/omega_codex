import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Cuspidality
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem unitary_isobaric_singleton₂ {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) : AutomorphicTensorProduct.Unit {cf π hn} :=
  fun x m => Multiset.mem_singleton.1 m ▸ u

theorem inertia_smul_le_gal_of_normal {a : Fld} (N : da.Nor a K') {P : Ideal Zb} (i : Ine P ⊓ Gal a ≤ Gal K') {g : G} (hg : g ∈ Gal a) :
    Ine (g • P) ⊓ Gal a ≤ Gal K' := fun x hx => by
  simpa [mul_assoc] using N g hg _ (i (x := g⁻¹ * x * g) (Subgroup.mem_inf.2
    ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 hx.1, mul_mem (mul_mem (inv_mem hg) (Subgroup.mem_inf.1 hx).2) hg⟩))

theorem eta_unr {a a' : Fld} [NumberField a] [NumberField a'] {d s σ η} (C : CycExt a a' d s σ η)
    (hd : d.Prime) (N : da.Nor a a') {P : Ideal Zb} (hP : P.IsMaximal) (i : Ine P ⊓ Gal a ≤ Gal a') :
    η.Unr (pt a P hP).v := by
  have := (AutomorphicTensorProduct.places a a' d s σ η C hd (pt a P hP).v).2.2.2.1.1 (ke.unrIn_of C.le fun Q hQ e => by
    obtain ⟨m, e'⟩ := WeilDeligneTheory.weil.mv (pt a P hP) (pt a Q hQ) le_rfl e
    exact (show Q = _ from e') ▸ inertia_smul_le_gal_of_normal N i m)
  exact fun u hu => (ClassFieldsTheory.H.cond_zero (η.loc_cont _)).1 this u (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (DefiniteUnitaryGroup.v_of_norm hu))

theorem spherical_descent_unramified_tower (S : da.Sp) (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal)
    (i : Ine P ⊓ Gal K ≤ Gal K') : ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (SphI A' (pt K' P hP).v → SphI A (pt K P hP).v) ∧
    (BaseChangeAndInduction.UnrS (isobaricSupport A' (pt K' P hP).v) → BaseChangeAndInduction.UnrS (isobaricSupport A (pt K P hP).v)) := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => Ine P ⊓ Gal a ≤ Gal K' → ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (SphI A' (pt K' P hP).v → SphI A (pt a P hP).v) ∧
    (BaseChangeAndInduction.UnrS (isobaricSupport A' (pt K' P hP).v) → BaseChangeAndInduction.UnrS (isobaricSupport A (pt a P hP).v)))
    (fun _ A A' u u' b => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih i A A'' uA uA'' b => ?_) t h i
  · rw [da.weakBaseChange_unique₃ S u' u b (da.weakBaseChange_refl _ _)]; exact ⟨id, id⟩
  · have i' : Ine P ⊓ Gal a' ≤ Gal K' := (inf_le_inf_left _ (Gal_anti C.le)).trans i
    have i1 : Ine P ⊓ Gal a ≤ Gal a' := fun x hx => Gal_anti h (i hx)
    have hu := eta_unr C st.2.2.1 (da.nor_of_step st) hP i1
    obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h A' uA'
    obtain rfl := da.weakBaseChange_unique₃ S uA'' u₃ b (da.weakBaseChange_trans S b' b₃)
    have L := ((S.locS a a' d s σ η C st.2.2.1 u u' A A' uA uA').2 b').2 (pt a' P hP).v
    rw [ka.under_place_point C.le P hP] at L
    obtain ⟨f1, f2⟩ := ih i' A' A'' uA' uA'' b₃
    exact ⟨fun s => L.2.1 hu (f1 s), fun s => L.2.2.2 hu (f2 s)⟩

theorem sd (S : da.Sp) : hi.SphericalDescent := fun n d K K' _ _ π π' P st uπ uπ' ⟨hle, hn, wbc⟩ i ⟨hP, hs⟩ => by
  have t : FieldTower₃ K K' := Relation.ReflTransGen.single ⟨d, st⟩
  have := (spherical_descent_unramified_tower S t hle P hP i {cf π hn} {cf π' hn} (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc).1
    (fun x m => by rw [Multiset.mem_singleton.1 m]; exact hs)
  exact ⟨hP, this _ (Multiset.mem_singleton_self _)⟩

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

def nc (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) (χ : BaseChangeAndInduction.Chr (pt K P hP)) : BaseChangeAndInduction.Chr (pt K' P hP) :=
  BaseChangeAndInduction.cN (v := (pt K P hP).v) h (pt K' P hP).v χ

theorem galoisChar_compNorm_apply_weil (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) (χ : BaseChangeAndInduction.Chr (pt K P hP)) {g : G}
    (hg : g ∈ (pt K' P hP).W) : WeilDeligneTheory.chQ (pt K' P hP) (nc h P hP χ) g = WeilDeligneTheory.chQ (pt K P hP) χ g := by
  have l := LocalCoefficients.BaseChangeRankOne.lePt h P hP
  have hw : g ∈ (pt K P hP).W := ((LocalCoefficients.wlf.weil.sub _ _ l).1.le hg).1
  lift g to (pt K' P hP).W using hg
  have n1 : LocalCoefficients.BaseChangeRankOne.nmP (AutomorphicRepresentationsGL.ptk K P hP) (AutomorphicRepresentationsGL.ptk K' P hP) h (WeilDeligneTheory.weilReciprocityMap _ g) = WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk K P hP) ⟨g, hw⟩ :=
    Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).trans (LocalCoefficients.wlf.rc.norm _ _ l ⟨g, hw⟩ g rfl).symm)
  have a1 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) (nc h P hP χ) g
  have a2 := DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) χ ⟨g, hw⟩
  exact a1.trans ((congrArg (fun z => ((χ z : ℂˣ) : ℂ)) n1).trans a2.symm)

theorem bind_map1 {α β γ : Type*} (Y : Multiset α) (c : α → β) (F : β → Multiset γ) (d : α → γ)
    (H : ∀ y ∈ Y, F (c y) = {d y}) : (Y.map c).bind F = Y.map d := by
  rw [Multiset.bind_map, Multiset.bind_congr H, Multiset.bind_singleton]

set_option maxHeartbeats 1000000 in
theorem psi_up (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') (h : K ≤ K') {A : Isob K} {A' : Isob K'}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (b : WBC h A A') {P : Ideal Zb} {X : Multiset (G → ℂ)} :
    IsUnlinkedPrincipalSeriesIsobaric A P X → IsUnlinkedPrincipalSeriesIsobaric A' P X := by
  rintro ⟨hP, Y, e, hY, hr⟩
  have hw := ka.under_place_point h P hP
  obtain ⟨F, f⟩ := exists_localBaseChange_tower S B2 t h (pt K' P hP).v _ hw
  have e1 : isobaricSupport A' (pt K' P hP).v = Y.map fun χ => BaseChangeAndInduction.ch (nc h P hP χ) := by
    rw [f.sup A A' uA uA' b]
    exact (congrArg (fun Z => Multiset.bind Z F) e).trans (bind_map1 Y _ F _ fun χ m => f.ch χ (hY χ m).1)
  have e2 : isobaricSupport A' (pt K' P hP).v = (Y.map (nc h P hP)).map BaseChangeAndInduction.ch := e1.trans (Multiset.map_map BaseChangeAndInduction.ch (nc h P hP) Y).symm
  refine ⟨hP, Y.map (nc h P hP), e2, fun χ' m => ?_, ?_⟩
  · obtain ⟨χ, hm, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨c, z, hz, hn⟩ := hY χ hm
    refine ⟨BaseChangeAndInduction.continuous_compNorm hw c, z, hz, fun a => ?_⟩
    calc ‖(nc h P hP χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu (pt K P hP) z (LocalCoefficients.BaseChangeRankOne.nmP _ _ h a) : ℂ)‖ := hn _
      _ = ‖(BaseChangeAndInduction.nu (pt K' P hP) z a : ℂ)‖ := by
        rw [kb.nu_eq (K := K) P hP z, kb.nu_eq (K := K') P hP z, ← BaseChangeAndInduction.characterCompNorm_nu hw z]; rfl
  · exact Multiset.rel_map_left.2 (hr.mono fun χ _ ξ _ H g hg =>
      (galoisChar_compNorm_apply_weil h P hP χ ((WeilDeligneTheory.weil.le (pt K' P hP)).1 hg)).trans (H g ⟨hg.1, Gal_anti h hg.2⟩))

theorem isUnlinkedPrincipalSeries_iff_isobaric {π : Cusp K (Fin n)} (hn : 0 < n) {P : Ideal Zb} {X : Multiset (G → ℂ)} :
    IsUnlinkedPrincipalSeries π P X ↔ IsUnlinkedPrincipalSeriesIsobaric {cf π hn} P X := by
  unfold IsUnlinkedPrincipalSeries IsUnlinkedPrincipalSeriesIsobaric; simp only [Multiset.singleton_bind]

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem isPotentiallyPrincipalSeries_up (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hK : Fd K) (t : FieldTower₃ K K') {π : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} {X : Multiset (G → ℂ)} :
    IsPotentiallyPrincipalSeries π P X → IsPotentiallyPrincipalSeries π' P X := by
  rintro ⟨K₂, _, h₂, hn, A₂, t₂, i₂, u₂, w₂, ps⟩
  obtain ⟨hle, _hn, wbc⟩ := bc
  have fK' := (ke.fieldTower_isUnramifiedCMField_and_le t hK).1
  have t₃ : FieldTower₃ K' (K₂ ⊔ K') := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers hK t₂ t
  have t₄ : FieldTower₃ K₂ (K₂ ⊔ K') := ke.fieldTower_sup_of_towers hK t t₂
  obtain ⟨f₃, le₃⟩ := ke.fieldTower_isUnramifiedCMField_and_le t₃ fK'
  letI := da.nf f₃
  obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t₄ le_sup_left A₂ u₂
  obtain ⟨B, uB, bB⟩ := da.exists_weakBaseChange_of_fieldTower S t₃ le₃ {cf π' hn} (unitary_isobaric_singleton₂ hn uπ')
  obtain rfl : B = A₃ := da.weakBaseChange_unique₃ S uB u₃ (da.weakBaseChange_trans S wbc bB) (da.weakBaseChange_trans S w₂ b₃)
  exact ⟨K₂ ⊔ K', inferInstance, le₃, hn, B, t₃, fun g hg => mem_Gal_sup.2 ⟨i₂ ⟨hg.1, Gal_anti hle hg.2⟩, hg.2⟩,
    uB, bB, psi_up S B2 t₄ le_sup_left u₂ uB b₃ ps⟩

theorem isPotentiallyPrincipalSeries_dn (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (i : Ine P ⊓ Gal K ≤ Gal K') {X : Multiset (G → ℂ)} : IsPotentiallyPrincipalSeries π' P X → IsPotentiallyPrincipalSeries π P X := by
  rintro ⟨K₂, _, h₂, hn, A₂, t₂, i₂, u₂, w₂, ps⟩
  obtain ⟨hle, _hn, wbc⟩ := bc
  exact ⟨K₂, inferInstance, hle.trans h₂, hn, A₂, t.trans t₂, fun g hg => i₂ ⟨hg.1, i hg⟩, u₂,
    da.weakBaseChange_trans S wbc w₂, ps⟩

theorem spherical_unramifiedSupport_tower (S : da.Sp) (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) :
    ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (SphI A (pt K P hP).v → SphI A' (pt K' P hP).v) ∧
    (BaseChangeAndInduction.UnrS (isobaricSupport A (pt K P hP).v) → BaseChangeAndInduction.UnrS (isobaricSupport A' (pt K' P hP).v)) := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    (SphI A (pt a P hP).v → SphI A' (pt K' P hP).v) ∧
    (BaseChangeAndInduction.UnrS (isobaricSupport A (pt a P hP).v) → BaseChangeAndInduction.UnrS (isobaricSupport A' (pt K' P hP).v)))
    (fun A A' u u' b => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih A A'' uA uA'' b => ?_) t h
  · rw [da.weakBaseChange_unique₃ S u' u b (da.weakBaseChange_refl _ _)]; exact ⟨id, id⟩
  · obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h A' uA'
    obtain rfl := da.weakBaseChange_unique₃ S uA'' u₃ b (da.weakBaseChange_trans S b' b₃)
    have L := ((S.locS a a' d s σ η C st.2.2.1 u u' A A' uA uA').2 b').2 (pt a' P hP).v
    rw [ka.under_place_point C.le P hP] at L
    obtain ⟨f1, f2⟩ := ih A' A'' uA' uA'' b₃
    exact ⟨fun s => f1 (L.1 s).1, fun s => f2 (L.2.2.1 s)⟩

theorem spherical_isobaric_singleton_iff {π : Cusp K (Fin n)} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} : SphI {cf π hn} v ↔ (π.loc v).Sph :=
  ⟨fun h => h _ (Multiset.mem_singleton_self _), fun h x m => by rw [Multiset.mem_singleton.1 m]; exact h⟩

theorem support_isobaric_singleton {π : Cusp K (Fin n)} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} : isobaricSupport {cf π hn} v = supp (localComponentClass π v) :=
  Multiset.singleton_bind _ _

theorem unramifiedSupport_iff_fixes_iwahori (S : da.Sp) {π : Cusp K (Fin n)} (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) :
    BaseChangeAndInduction.UnrS (isobaricSupport {cf π hn} v) ↔ AutomorphicRepresentationsGL.Fixes (π.loc v) (AutomorphicRepresentationsGL.Iw v n) := by
  rw [support_isobaric_singleton]
  exact (S.glob K n π v hn).2.2.2.2.2.2.2.2.2.2.2.1

theorem hasIwahoriFixedVector_iff (S : da.Sp) {π : Cusp K (Fin n)} (hn : 0 < n) {P : Ideal Zb} :
    HasIwahoriFixedVector π P ↔ ∃ hP, BaseChangeAndInduction.UnrS (isobaricSupport {cf π hn} (pt K P hP).v) :=
  exists_congr fun hP => (unramifiedSupport_iff_fixes_iwahori S hn _).symm

theorem one_of_bind {α β : Type*} {S : Multiset α} {F : α → Multiset β} {b : β} (h : S.bind F = {b})
    (ne : ∀ a ∈ S, F a ≠ 0) : ∃ a, S = {a} := by
  rcases Multiset.empty_or_exists_mem S with rfl | ⟨a, ha⟩
  · simp at h
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
  rcases Multiset.empty_or_exists_mem T with rfl | ⟨a', ha'⟩
  · exact ⟨a, rfl⟩
  exfalso
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem ha'
  have := congrArg Multiset.card h
  simp only [Multiset.cons_bind, Multiset.card_add, Multiset.card_singleton] at this
  have h1 := Multiset.card_pos.2 (ne a (by simp))
  have h2 := Multiset.card_pos.2 (ne a' (by simp))
  omega

theorem localComponentClass_eq_of_support_singleton (S : da.Sp) {π : Cusp K (Fin n)} (hn : 0 < n) {v : AutomorphicTensorProduct.Pl K} {c : Cl (ptV K v)} (hc : Cu c)
    (e : supp (localComponentClass π v) = {c}) : localComponentClass π v = c := by
  obtain ⟨-, -, G, d, gp, -⟩ := S.glob K n π v hn
  exact ((AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G (d.symm ▸ hn) gp).2.2.2 c hc.pos (hc.gp (G := G)) (by rw [hc.supp, e])).symm

theorem sc_dn (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)}
    (uπ : π.Unitary) (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} : IsSupercuspidalAt₂ π' P → IsSupercuspidalAt₂ π P := by
  rintro ⟨hP, hc⟩
  obtain ⟨hle, hn, wbc⟩ := bc
  obtain ⟨F, f⟩ := exists_localBaseChange_tower S B2 t hle (pt K' P hP).v _ (ka.under_place_point hle P hP)
  have e := f.sup _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc
  replace e : supp (localComponentClass π' (pt K' P hP).v) = (supp (localComponentClass π (pt K P hP).v)).bind F :=
    (support_isobaric_singleton hn).symm.trans (e.trans (congrArg (fun Z => Multiset.bind Z F) (support_isobaric_singleton hn)))
  have hc' : Cu (localComponentClass π' (pt K' P hP).v) := hc
  have cs := BaseChangeAndInduction.allCuspidal_support (x := ptV K (pt K P hP).v) (a := localComponentClass π (pt K P hP).v)
    ((S.glob K n π _ hn).2.2.2.1.symm ▸ hn)
  obtain ⟨c, hcs⟩ := one_of_bind (e.symm.trans hc'.supp) fun a m z => by
    have := f.rk a (cs a m)
    rw [z] at this
    have := (cs a m).pos
    simp [BaseChangeAndInduction.rk] at *; omega
  have cu : Cu c := cs c (by rw [hcs]; exact Multiset.mem_singleton_self _)
  have r : Cu (localComponentClass π (pt K P hP).v) := (localComponentClass_eq_of_support_singleton S hn cu hcs).symm ▸ cu
  exact ⟨hP, r⟩

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem iwa_iff_unrS_supp (S : da.Sp) {π : Cusp K (Fin n)} (hn : 0 < n) {P : Ideal Zb} :
    HasIwahoriFixedVector π P ↔ ∃ hP, BaseChangeAndInduction.UnrS (supp (localComponentClass π (pt K P hP).v)) :=
  exists_congr fun hP => ((S.glob K n π (pt K P hP).v hn).2.2.2.2.2.2.2.2.2.2.2.1).symm

section spl
variable (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
  (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} (l : loc K P ≤ Gal K')
include S t uπ uπ' bc l

theorem spl_sup : ∃ hn : 0 < n, ∀ hP : P.IsMaximal, ∃ e : (ptV K (pt K P hP).v).K ≃+* (ptV K' (pt K' P hP).v).K,
    AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧ supp (localComponentClass π' (pt K' P hP).v) = (supp (localComponentClass π (pt K P hP).v)).map (pull e.symm.toRingHom) := by
  obtain ⟨hle, hn, wbc⟩ := bc
  refine ⟨hn, fun hP => ?_⟩
  obtain ⟨e, tp, E⟩ := da.support_baseChange_tower_of_split S t hle P hP l
  exact ⟨e, tp, (support_isobaric_singleton hn).symm.trans ((E _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc).trans
    (congrArg (Multiset.map (pull e.symm.toRingHom)) (support_isobaric_singleton hn)))⟩

theorem sc_up_spl : IsSupercuspidalAt₂ π P → IsSupercuspidalAt₂ π' P := by
  rintro ⟨hP, hc⟩
  obtain ⟨hn, H⟩ := spl_sup S t uπ uπ' bc l
  obtain ⟨e, tp, E⟩ := H hP
  have hc' : Cu (localComponentClass π (pt K P hP).v) := hc
  have r := localComponentClass_eq_of_support_singleton S hn (BaseChangeAndInduction.cuspidal_pull_class tp.symm hc') (by rw [E, hc'.supp, Multiset.map_singleton])
  have r' : Cu (localComponentClass π' (pt K' P hP).v) := r.symm ▸ BaseChangeAndInduction.cuspidal_pull_class tp.symm hc'
  exact ⟨hP, r'⟩

theorem iwa_descent : HasIwahoriFixedVector π' P → HasIwahoriFixedVector π P := by
  obtain ⟨hn, H⟩ := spl_sup S t uπ uπ' bc l
  rw [iwa_iff_unrS_supp S hn, iwa_iff_unrS_supp S hn]
  rintro ⟨hP, u⟩
  obtain ⟨e, tp, E⟩ := H hP
  refine ⟨hP, fun c hc => ?_⟩
  obtain ⟨z, hz⟩ := u (pull e.symm.toRingHom c) (by rw [E]; exact Multiset.mem_map_of_mem _ hc)
  refine ⟨z, ?_⟩
  rw [← BaseChangeAndInduction.pull_symm' e c, hz, BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull tp]

end spl
end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem chars_dn {h : K ≤ K'} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} {F : Cl (ptV K v) → Multiset (Cl (ptV K' w))}
    (f : IsLocalBaseChangeMap₂ h v w F) {a : Cl (ptV K v)} {a' : Cl (ptV K' w)} (eF : supp a' = (supp a).bind F)
    {e : (ptV K v).K ≃+* (ptV K' w).K} (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) (E : supp a' = (supp a).map (pull e.symm.toRingHom))
    (Y' : Multiset (BaseChangeAndInduction.Chr (ptV K' w))) (hY' : ∀ χ ∈ Y', Continuous χ) (eY' : supp a' = Y'.map BaseChangeAndInduction.ch) :
    ∃ Y : Multiset (BaseChangeAndInduction.Chr (ptV K v)), supp a = Y.map BaseChangeAndInduction.ch ∧ Y' = Y.map (BaseChangeAndInduction.cN h w) ∧
      ∀ χ ∈ Y, Continuous χ ∧ ∃ χ' ∈ Y', ∀ b, χ b = χ' (Units.map e.toRingHom.toMonoidHom b) := by
  have memY : ∀ c ∈ supp a, pull e.symm.toRingHom c ∈ Y'.map BaseChangeAndInduction.ch := fun c hc => by
    rw [← eY', E]; exact Multiset.mem_map_of_mem _ hc
  have hch : ∀ c ∈ supp a, ∃ χ : BaseChangeAndInduction.Chr (ptV K v), Continuous χ ∧ BaseChangeAndInduction.ch χ = c := fun c hc => by
    obtain ⟨χ', m', h'⟩ := Multiset.mem_map.1 (memY c hc)
    have d1 : dm c = 1 := by rw [← BaseChangeAndInduction.rank_pull_class tp.symm c, ← h', BaseChangeAndInduction.dim_charClass (hY' χ' m')]
    exact BaseChangeAndInduction.exists_charClass_of_dim_eq_one d1
  let f0 : Cl (ptV K v) → BaseChangeAndInduction.Chr (ptV K v) := fun c =>
    if h : ∃ χ : BaseChangeAndInduction.Chr (ptV K v), Continuous χ ∧ BaseChangeAndInduction.ch χ = c then h.choose else 1
  have hf0 : ∀ c ∈ supp a, Continuous (f0 c) ∧ BaseChangeAndInduction.ch (f0 c) = c := fun c hc => by
    simp only [f0, dif_pos (hch c hc)]; exact (hch c hc).choose_spec
  have eY : supp a = ((supp a).map f0).map BaseChangeAndInduction.ch := by
    rw [Multiset.map_map]
    exact ((Multiset.map_congr rfl fun c hc => (hf0 c hc).2).trans (Multiset.map_id' _)).symm
  refine ⟨(supp a).map f0, eY, ?_, fun χ hχ => ?_⟩
  · refine Multiset.map_injective BaseChangeAndInduction.charClass_injective ?_
    have e1 : (((supp a).map f0).map BaseChangeAndInduction.ch).bind F = ((supp a).map f0).map (fun χ => BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w χ)) :=
      bind_map1 _ _ F _ fun χ m => by
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
        exact f.ch _ (hf0 c hc).1
    calc Y'.map BaseChangeAndInduction.ch = supp a' := eY'.symm
      _ = (supp a).bind F := eF
      _ = (((supp a).map f0).map BaseChangeAndInduction.ch).bind F := by rw [← eY]
      _ = _ := e1
      _ = (((supp a).map f0).map (BaseChangeAndInduction.cN h w)).map BaseChangeAndInduction.ch := (Multiset.map_map BaseChangeAndInduction.ch (BaseChangeAndInduction.cN h w) _).symm
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hχ
    refine ⟨(hf0 c hc).1, ?_⟩
    have m := memY c hc
    rw [← (hf0 c hc).2, BaseChangeAndInduction.pull_character_class] at m
    obtain ⟨χ', m', h'⟩ := Multiset.mem_map.1 m
    obtain rfl := BaseChangeAndInduction.charClass_injective h'
    refine ⟨_, m', fun b => ?_⟩
    show f0 c b = f0 c (Units.map _ (Units.map _ b))
    congr 1; exact Units.ext (by simp)

section spl
variable (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
  (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} (l : loc K P ≤ Gal K')
include S B2 t uπ uπ' bc l

set_option maxHeartbeats 2000000 in
theorem dn_spl {X : Multiset (G → ℂ)} : IsUnlinkedPrincipalSeries π' P X → IsUnlinkedPrincipalSeries π P X := by
  obtain ⟨hn, H⟩ := spl_sup S t uπ uπ' bc l
  obtain ⟨hle, _, wbc⟩ := bc
  rintro ⟨hP, Y', eY', hY', hr'⟩
  obtain ⟨e, tp, E⟩ := H hP
  obtain ⟨F, f⟩ := exists_localBaseChange_tower S B2 t hle (pt K' P hP).v _ (ka.under_place_point hle P hP)
  have eF : supp (localComponentClass π' (pt K' P hP).v) = (supp (localComponentClass π (pt K P hP).v)).bind F :=
    (support_isobaric_singleton hn).symm.trans ((f.sup _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc).trans
      (congrArg (fun Z => Multiset.bind Z F) (support_isobaric_singleton hn)))
  obtain ⟨Y, eY, eY3, hY⟩ := chars_dn f eF tp E Y' (fun χ m => (hY' χ m).1) eY'
  subst eY3
  refine ⟨hP, Y, eY, fun χ hχ => ?_, ?_⟩
  · obtain ⟨c, χ', m', hb⟩ := hY χ hχ
    obtain ⟨-, z, hz, hn'⟩ := hY' χ' m'
    refine ⟨c, z, hz, fun b => ?_⟩
    have q := congrArg (fun μ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v) => ‖(μ b : ℂ)‖) (BaseChangeAndInduction.nu_pull tp z)
    have q1 := congrArg (fun μ : BaseChangeAndInduction.Chr (pt K' P hP) => ‖(μ (Units.map e.toRingHom.toMonoidHom b) : ℂ)‖)
      (kb.nu_eq (K := K') P hP z)
    have q2 := congrArg (fun μ : BaseChangeAndInduction.Chr (pt K P hP) => ‖(μ b : ℂ)‖) (kb.nu_eq (K := K) P hP z)
    exact (congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (hb b)).trans ((hn' _).trans (q1.trans (q.trans q2.symm)))
  · exact (Multiset.rel_map_left.1 hr').mono fun χ _ ξ _ H g hg =>
      (galoisChar_compNorm_apply_weil hle P hP χ ((WeilDeligneTheory.weil.le (pt K' P hP)).1 ⟨hg.1, l ⟨Ine_le_Dec P hg.1, hg.2⟩⟩)).symm.trans
        (H g ⟨hg.1, l ⟨Ine_le_Dec P hg.1, hg.2⟩⟩)

theorem sph_dn_spl : Sph π' P → Sph π P := fun h => by
  obtain ⟨hle, hn, wbc⟩ := bc
  exact (kb.sph_iff S.glob S.exp hn uπ).2 (dn_spl S B2 t uπ uπ' ⟨hle, hn, wbc⟩ l
    ((kb.sph_iff S.glob S.exp hn uπ').1 h))

end spl
end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem exists_equiv_of_map_eq {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] (f : α → γ) (g : β → γ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card, Finset.filter_val, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun a => Equiv.ofFiberEquiv_map _ a⟩

theorem segL_of {v : AutomorphicTensorProduct.Pl K} {ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)} (g : ρ₀.Good) {M : Multiset (Cl (ptV K v) × ℕ)}
    (hs : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl (x := ptV K v) ρ₀) M) {r : ℕ} (l : Fin r → ℕ)
    (hl : Finset.univ.val.map l = M.map fun p => p.2 + 1) : AutomorphicTensorProduct.HasUnlinkedSegmentLengths ρ₀ l := by
  obtain ⟨n', ρ, β, π, Δ, gρ, e, q, un, i, hM⟩ := hs
  have hd : n' = n := by
    have h1 := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card gρ
    have h2 := LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K v) g
    rw [e] at h1
    simpa using h1.symm.trans h2
  subst hd
  have r1 : AutomorphicRepresentationsGL.IsIsomorphicRep _ ρ₀ := AutomorphicRepresentationsGL.ZelevinskyClassification.tr i (da.riso_of_cl_eq e)
  rw [hM, Multiset.map_map] at hl
  obtain ⟨E, hE⟩ := exists_equiv_of_map_eq l (fun i => (Δ i).k + 1) hl
  exact ⟨β, π, Δ, E, q, un, r1, fun j => (hE j).symm⟩

theorem eq_ch_nu_of_unrS_bind_str {x : WeilDeligneTheory.Pt} {a : Cl x} {M : Multiset (Cl x × ℕ)} (hS : supp a = M.bind AutomorphicTensorProduct.str)
    (hU : BaseChangeAndInduction.UnrS (supp a)) {p : Cl x × ℕ} (hp : p ∈ M) : ∃ z, p.1 = ch (nu x z) := by
  have m : tw (nu x (((0 : ℕ) : ℂ) - p.2 / 2)) p.1 ∈ supp a := by
    rw [hS]; exact Multiset.mem_bind.2 ⟨p, hp, Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩
  obtain ⟨z, hz⟩ := hU _ m
  refine ⟨p.2 / 2 + z, ?_⟩
  calc p.1 = tw (nu x (p.2 / 2)) (tw (nu x (((0 : ℕ) : ℂ) - p.2 / 2)) p.1) := by
        rw [AutomorphicTensorProduct.tw_nu_nu]; simp [BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one]
    _ = ch (nu x (p.2 / 2 + z)) := by rw [hz, BaseChangeAndInduction.twist_charClass, BaseChangeAndInduction.nu_add]

theorem str_F {h : K ≤ K'} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} (hw : und h w = v) {F : Cl (ptV K v) → Multiset (Cl (ptV K' w))}
    (f : IsLocalBaseChangeMap₂ h v w F) (z : ℂ) (k : ℕ) :
    (AutomorphicTensorProduct.str (ch (nu (ptV K v) z), k)).bind F = AutomorphicTensorProduct.str (ch (nu (ptV K' w) z), k) := by
  unfold AutomorphicTensorProduct.str
  refine bind_map1 _ _ F _ fun i _ => ?_
  rw [f.tw _ (BaseChangeAndInduction.cuspidal_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)) _ (WeilDeligneTheory.E.continuous_normQuasicharacter _), f.ch _ (WeilDeligneTheory.E.continuous_normQuasicharacter z), Multiset.map_singleton,
    BaseChangeAndInduction.characterCompNorm_nu hw, BaseChangeAndInduction.characterCompNorm_nu hw]

theorem exponent_normPowerChar {x : WeilDeligneTheory.Pt} (z : ℂ) : AutomorphicTensorProduct.Ex (ch (nu x z)) z.re := fun u => by
  rw [BaseChangeAndInduction.centralChar_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z), BaseChangeAndInduction.dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z), AutomorphicTensorProduct.norm_nu]; simp

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem lens_up (S : da.Sp) {h : K ≤ K'} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} (hw : und h w = v)
    {F : Cl (ptV K v) → Multiset (Cl (ptV K' w))} (f : IsLocalBaseChangeMap₂ h v w F) {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)}
    (hn : 0 < n) (uπ : π.Unitary) (eF : supp (localComponentClass π' w) = (supp (localComponentClass π v)).bind F)
    (hU : BaseChangeAndInduction.UnrS (supp (localComponentClass π v))) : ∃ r, ∃ l : Fin r → ℕ, AutomorphicTensorProduct.HasUnlinkedSegmentLengths (π.loc v) l ∧ AutomorphicTensorProduct.HasUnlinkedSegmentLengths (π'.loc w) l := by
  obtain ⟨M, hM, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global S.glob S.exp K (cf π hn) v uπ
  obtain ⟨g, -, G, d, gp, -⟩ := S.glob K n π v hn
  obtain ⟨g', -, G', d', gp', -⟩ := S.glob K' n π' w hn
  have hS : supp (localComponentClass π v) = M.bind AutomorphicTensorProduct.str := ((AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G (d.symm ▸ hn) gp).2.1 M hM).1
  let zf : Cl (ptV K v) × ℕ → ℂ := fun p => if hz : ∃ z, p.1 = ch (nu _ z) then hz.choose else 0
  have hzf : ∀ p ∈ M, p.1 = ch (nu _ (zf p)) := fun p hp => by
    simp only [zf, dif_pos (eq_ch_nu_of_unrS_bind_str hS hU hp)]; exact (eq_ch_nu_of_unrS_bind_str hS hU hp).choose_spec
  have hS' : supp (localComponentClass π' w) = (M.map fun p => (ch (nu (ptV K' w) (zf p)), p.2)).bind AutomorphicTensorProduct.str := by
    rw [eF, hS, Multiset.bind_assoc, Multiset.bind_map]
    exact Multiset.bind_congr fun p hp =>
      (congrArg (fun q => (AutomorphicTensorProduct.str q).bind F) (Prod.ext (hzf p hp) rfl :
        p = (ch (nu (ptV K v) (zf p)), p.2))).trans (str_F hw f _ _)
  have sm' : AutomorphicTensorProduct.Sm (M.map fun p => (ch (nu (ptV K' w) (zf p)), p.2)) := fun p' hp' => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hp'
    obtain ⟨-, t, ht, ht'⟩ := sm p hp
    rw [hzf p hp] at ht
    refine ⟨BaseChangeAndInduction.cuspidal_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter _), _, exponent_normPowerChar _, ?_⟩
    rw [AutomorphicTensorProduct.TensorLocalData.re_eq_of_hasCentralExponent_character ht]; exact ht'
  have hM' := (AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G' (d'.symm ▸ hn) gp').2.2.1 _ sm' hS'
  obtain ⟨n₀, ρ, β, σ, Δ, gρ, e, q, un, i, hMe⟩ := id hM
  have hl : Finset.univ.val.map (fun i => (Δ i).k + 1) = M.map fun p => p.2 + 1 := by
    rw [hMe, Multiset.map_map]; rfl
  exact ⟨β.r, fun i => (Δ i).k + 1, segL_of g hM _ hl,
    segL_of g' hM' _ (hl.trans (by rw [Multiset.map_map]; rfl))⟩

theorem unramifiedSupport_bind {h : K ≤ K'} {v : AutomorphicTensorProduct.Pl K} {w : AutomorphicTensorProduct.Pl K'} (hw : und h w = v)
    {F : Cl (ptV K v) → Multiset (Cl (ptV K' w))} (f : IsLocalBaseChangeMap₂ h v w F) {T : Multiset (Cl (ptV K v))}
    (hU : BaseChangeAndInduction.UnrS T) : BaseChangeAndInduction.UnrS (T.bind F) := fun c hc => by
  obtain ⟨c₀, h₀, hc⟩ := Multiset.mem_bind.1 hc
  obtain ⟨z, rfl⟩ := hU c₀ h₀
  rw [f.ch _ (WeilDeligneTheory.E.continuous_normQuasicharacter z), BaseChangeAndInduction.characterCompNorm_nu hw, Multiset.mem_singleton] at hc
  exact ⟨z, hc⟩

theorem iwa_parF_hookF_baseChange (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)}
    (uπ : π.Unitary) (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} (hI : HasIwahoriFixedVector π P) :
    HasIwahoriFixedVector π' P ∧ (∀ s (b : Fin s → ℕ), HasParahoricFixedVector π P b ↔ HasParahoricFixedVector π' P b) ∧ ∀ d, HasHookParahoricFixedVector π P d ↔ HasHookParahoricFixedVector π' P d := by
  obtain ⟨hle, hn, wbc⟩ := bc
  obtain ⟨hP, hU⟩ := (iwa_iff_unrS_supp S hn).1 hI
  have hw := ka.under_place_point hle P hP
  obtain ⟨F, f⟩ := exists_localBaseChange_tower S B2 t hle (pt K' P hP).v _ hw
  have eF : supp (localComponentClass π' (pt K' P hP).v) = (supp (localComponentClass π (pt K P hP).v)).bind F :=
    (support_isobaric_singleton hn).symm.trans ((f.sup _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc).trans
      (congrArg (fun Z => Multiset.bind Z F) (support_isobaric_singleton hn)))
  have hU' : BaseChangeAndInduction.UnrS (supp (localComponentClass π' (pt K' P hP).v)) := eF ▸ unramifiedSupport_bind hw f hU
  have fx := (S.glob K n π _ hn).2.2.2.2.2.2.2.2.2.2.2.1.1 hU
  have fx' := (S.glob K' n π' _ hn).2.2.2.2.2.2.2.2.2.2.2.1.1 hU'
  obtain ⟨r, l, s, s'⟩ := lens_up S hw f hn uπ eF hU
  have key : ∀ β : SymplecticTransfer.Blocks n, AutomorphicRepresentationsGL.Fixes (π.loc (pt K P hP).v) (AutomorphicTensorProduct.Par _ β) ↔
      AutomorphicRepresentationsGL.Fixes (π'.loc (pt K' P hP).v) (AutomorphicTensorProduct.Par _ β) := fun β =>
    (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l β hn (S.glob K n π _ hn).1 s fx).trans
      (AutomorphicTensorProduct.iwahori_segment_product_holds K' _ n r _ l β hn (S.glob K' n π' _ hn).1 s' fx').symm
  refine ⟨⟨hP, fx'⟩, fun s b => ⟨fun ⟨_, β, h1, h2, h3⟩ => ⟨hP, β, h1, h2, (key β).1 h3⟩,
    fun ⟨_, β, h1, h2, h3⟩ => ⟨hP, β, h1, h2, (key β).2 h3⟩⟩, fun d =>
    ⟨fun ⟨_, β, h1, h3⟩ => ⟨hP, β, h1, (key β).1 h3⟩, fun ⟨_, β, h1, h3⟩ => ⟨hP, β, h1, (key β).2 h3⟩⟩⟩

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem infChar_weakBaseChange_tower (S : da.Sp) (t : FieldTower₃ K K') (h : K ≤ K') : ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    ∀ φ : K' →+* ℂ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A' φ = BaseChangeAndInduction.isobaricInfinitesimalCharacter A (φ.comp (incl h)) := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => ∀ A A', AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' →
    ∀ φ : K' →+* ℂ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A' φ = BaseChangeAndInduction.isobaricInfinitesimalCharacter A (φ.comp (incl h)))
    (fun A A' u u' b φ => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih A A'' uA uA'' b φ => ?_) t h
  · rw [da.weakBaseChange_unique₃ S u' u b (da.weakBaseChange_refl _ _)]; rfl
  · obtain ⟨A', uA', b', -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h A' uA'
    obtain rfl := da.weakBaseChange_unique₃ S uA'' u₃ b (da.weakBaseChange_trans S b' b₃)
    rw [ih A' A'' uA' uA'' b₃ φ, (S.inf a a' d s σ η C st.2.2.1 inferInstance A A' uA uA').1 b']
    rfl

theorem inf_up (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (φ : Qb →+* ℂ) : π'.inf (rsC K' φ) = π.inf (rsC K φ) := by
  obtain ⟨hle, hn, wbc⟩ := bc
  have := infChar_weakBaseChange_tower S t hle _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc (rsC K' φ)
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at this
  exact this

theorem inf_up' (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (φ : K' →+* ℂ) : π'.inf φ = π.inf (φ.comp (incl bc.1)) := by
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
  have e : φ = rsC K' ψ := RingHom.ext fun a => (hψ a).symm
  subst e
  exact inf_up S t uπ uπ' bc ψ

theorem ap_iff (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (u : ℕ) : HasArithmeticProgressionWeights π u ↔ HasArithmeticProgressionWeights π' u := by
  refine ⟨fun h φ => (inf_up' S t uπ uπ' bc φ).trans (h _), fun h φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
  have e : φ = rsC K ψ := RingHom.ext fun a => (hψ a).symm
  subst e
  exact (inf_up S t uπ uπ' bc ψ).symm.trans (h _)

theorem regularAlgebraic_baseChange_tower (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') : π.IsRegularAlgebraic → π'.IsRegularAlgebraic := fun ⟨a, ha⟩ =>
  ⟨fun τ => a (τ.comp (incl bc.1)), fun τ => ⟨(ha _).1, (inf_up' S t uπ uπ' bc τ).trans (ha _).2⟩⟩

theorem cusp_injective_isobaric_singleton {π π' : Cusp K (Fin n)} {hn hn' : 0 < n} (h : ({cf π hn} : Isob K) = {cf π' hn'}) : π = π' := by
  have := congrArg (fun x : AutomorphicTensorProduct.CF K => x.1) (Multiset.singleton_inj.1 h)
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
  exact this

theorem isUnitaryConjSelfDual_baseChange_tower (S : da.Sp) (hK : Fd K) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)}
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') : IsUnitaryConjSelfDual π → IsUnitaryConjSelfDual π' := by
  rintro ⟨uπ, _, hc⟩
  obtain ⟨hle, hn, wbc⟩ := bc
  obtain ⟨_, -⟩ := fd_cm K' (ke.fieldTower_isUnramifiedCMField_and_le t hK).1
  refine ⟨uπ', inferInstance, ?_⟩
  have W := (S.wops K K' hle {cf π hn} {cf π hn} {cf π' hn} {cf π' hn}).2 wbc
  have w1 := W.2.2.2.2.1 (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj K').toRingEquiv
    fun a => AutomorphicTensorProduct.conj_incl hle a
  have w2 := W.2.2.1
  have e1 : cjI (IsCMField.complexConj K).toRingEquiv {cf π hn} = AutomorphicTensorProduct.dualI {cf π hn} := by
    simp only [cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton, hc]
  rw [e1] at w1
  have u1 : AutomorphicTensorProduct.Unit (cjI (IsCMField.complexConj K').toRingEquiv {cf π' hn}) := da.unitary_isobaricConj _ (unitary_isobaric_singleton₂ hn uπ')
  have u2 : AutomorphicTensorProduct.Unit (AutomorphicTensorProduct.dualI {cf π' hn}) := by
    simp only [AutomorphicTensorProduct.dualI, Multiset.map_singleton]; exact unitary_isobaric_singleton₂ hn uπ'.dual
  have := da.weakBaseChange_unique₃ S u1 u2 w1 w2
  simp only [cjI, AutomorphicTensorProduct.dualI, Multiset.map_singleton] at this
  exact cusp_injective_isobaric_singleton this

theorem sph_up (S : da.Sp) (t : FieldTower₃ K K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (uπ : π.Unitary)
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} : Sph π P → Sph π' P := by
  rintro ⟨hP, s⟩
  obtain ⟨hle, hn, wbc⟩ := bc
  exact ⟨hP, (spherical_isobaric_singleton_iff hn).1 ((spherical_unramifiedSupport_tower S t hle P hP _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc).1 ((spherical_isobaric_singleton_iff hn).2 s))⟩

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem pow_eq_pow_mod {M : Type*} [Monoid M] {a : M} {e : ℕ} (h : a ^ e = 1) (m : ℕ) : a ^ (m % e) = a ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m e, pow_add, pow_mul, h, one_pow, mul_one]

theorem pow_multiset {e n f : ℕ} {x : ZMod e} (hx : orderOf x = n) (hy : orderOf (x ^ f) = n) (hn : 0 < n) :
    (Multiset.range n).map (fun j => x ^ j) = (Multiset.range n).map (fun j => (x ^ f) ^ j) := by
  have nd : ∀ y : ZMod e, orderOf y = n → ((Multiset.range n).map fun j => y ^ j).Nodup := fun y hy =>
    Multiset.Nodup.map_on (fun a ha b hb h => pow_injOn_Iio_orderOf (x := y)
      (by rw [hy]; exact Multiset.mem_range.1 ha) (by rw [hy]; exact Multiset.mem_range.1 hb) h) (Multiset.nodup_range n)
  refine (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (nd _ hy)).2 fun z hz => ?_) (by simp)).symm
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hz
  refine Multiset.mem_map.2 ⟨f * j % n, Multiset.mem_range.2 (Nat.mod_lt _ hn), ?_⟩
  rw [← pow_mul, ← hx, pow_mod_orderOf]

theorem orbitChars_rel_of_eq_pow {H : Subgroup G} {e q q' f : ℕ} {ϑ : G → ℂˣ} (hϑ : ∀ g ∈ H, ϑ g ^ e = 1)
    (hq : orderOf (q : ZMod e) = n) (hq' : orderOf (q' : ZMod e) = n) (hn : 0 < n) (hf : q' = q ^ f) :
    Multiset.Rel (fun ξ ξ' => ∀ g ∈ H, ξ g = ξ' g) (charPowerOrbit n q ϑ) (charPowerOrbit n q' ϑ) := by
  let ψ : ZMod e → G → ℂ := fun r g => ((ϑ g ^ r.val : ℂˣ) : ℂ)
  have key : ∀ (m j : ℕ), ∀ g ∈ H, ((ϑ g ^ m ^ j : ℂˣ) : ℂ) = ψ ((m : ZMod e) ^ j) g := fun m j g hg => by
    simp only [ψ]
    rw [← Nat.cast_pow, ZMod.val_natCast, pow_eq_pow_mod (hϑ g hg)]
  have r1 : ∀ m : ℕ, Multiset.Rel (fun ξ ξ' => ∀ g ∈ H, ξ g = ξ' g) (charPowerOrbit n m ϑ)
      (((Multiset.range n).map fun j => (m : ZMod e) ^ j).map ψ) := fun m => by
    rw [charPowerOrbit, Multiset.map_map]
    exact Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun j _ g hg => key m j g hg)
  have e2 : ((Multiset.range n).map fun j => (q : ZMod e) ^ j) = (Multiset.range n).map fun j => (q' : ZMod e) ^ j := by
    rw [hf, Nat.cast_pow] at hq' ⊢
    exact pow_multiset hq hq' hn
  have r2 := r1 q'
  rw [← e2] at r2
  exact kb.rel_comp (fun a b c h1 h2 g hg => (h1 g hg).trans (h2 g hg).symm) (r1 q)
    (Multiset.rel_flip.2 r2 : Multiset.Rel (flip fun ξ ξ' => ∀ g ∈ H, ξ g = ξ' g) _ _)

theorem isPotentiallyPrincipalSeries_rel {π : Cusp K (Fin n)} {P : Ideal Zb} {X X' : Multiset (G → ℂ)} (h : IsPotentiallyPrincipalSeries π P X)
    (r : Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X X') : IsPotentiallyPrincipalSeries π P X' := by
  obtain ⟨K₂, _, h₂, hn, A₂, t₂, i₂, u₂, w₂, ⟨hP, Y, eY, hY, hr⟩⟩ := h
  exact ⟨K₂, inferInstance, h₂, hn, A₂, t₂, i₂, u₂, w₂, ⟨hP, Y, eY, hY,
    kb.rel_comp (fun χ ξ ξ' H1 H2 g hg => (H1 g hg).trans (H2 g ⟨hg.1, Gal_anti h₂ hg.2⟩)) hr r⟩⟩

theorem isDepthZeroSupercuspidalType_up (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hK : Fd K) (t : FieldTower₃ K K') {π : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ}
    (hT : IsDepthZeroSupercuspidalType π P e ϑ) (tm : Tm K' P e ϑ) (ord : orderOf (GaloisComparison.qq K' P : ZMod e) = n) : IsDepthZeroSupercuspidalType π' P e ϑ := by
  obtain ⟨-, -, ord₀, pu⟩ := hT
  have hn := bc.2.1
  have pu' := isPotentiallyPrincipalSeries_up S B2 hK t uπ' bc pu
  obtain ⟨_, _, _, _, _, _, _, _, _, hP, -⟩ := pu
  haveI := hP
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ bc.1 P
  have rel := orbitChars_rel_of_eq_pow (H := Ine P ⊓ Gal K') tm.2.2.1 ord₀ ord hn hf
  have cop : e.Coprime (GaloisComparison.qq K' P) := ((ZMod.isUnit_iff_coprime _ _).1
    (IsOfFinOrder.isUnit (orderOf_pos_iff.1 (ord ▸ hn)))).symm
  exact ⟨tm, cop, ord, isPotentiallyPrincipalSeries_rel pu' rel⟩

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation.kb2
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem sph_small (S : da.Sp) {k : Fld} [NumberField k] {m : ℕ} (ρ : Cusp k (Fin m)) (hm : 0 < m) (v : AutomorphicTensorProduct.Pl k)
    (h : ∀ c ∈ supp (localComponentClass ρ v), ∃ z : ℂ, |z.re| < 1 / 2 ∧ c = ch (nu _ z)) : (ρ.loc v).Sph := by
  let zc : Cl (ptV k v) → ℂ := fun c => if hz : ∃ z : ℂ, |z.re| < 1 / 2 ∧ c = ch (nu _ z) then hz.choose else 0
  have hzc : ∀ c ∈ supp (localComponentClass ρ v), |(zc c).re| < 1 / 2 ∧ c = ch (nu _ (zc c)) := fun c hc => by
    simp only [zc, dif_pos (h c hc)]; exact (h c hc).choose_spec
  have e : supp (localComponentClass ρ v) = ((supp (localComponentClass ρ v)).map zc).map fun z => ch (nu _ z) := by
    rw [Multiset.map_map]
    exact ((Multiset.map_congr rfl fun c hc => (hzc c hc).2.symm).trans (Multiset.map_id' _)).symm
  exact ((S.glob k m ρ v hm).2.2.2.2.2.2.2.2.2.2.1 _ e fun z hz z' hz' => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hz'
    have a := (hzc c hc).1
    have b := (hzc c' hc').1
    rw [Complex.sub_re]
    rw [abs_lt] at a b ⊢
    constructor <;> linarith).1

set_option maxHeartbeats 1000000 in
theorem isTemperedSpherical_up (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hLo : PolarisedDeformation.K.Lo) (hK : Fd K) (t : FieldTower₃ K K') {π : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} (uπ : π.Unitary) (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} {e : ℕ}
    {ϑ : G → ℂˣ} (hT : IsDepthZeroSupercuspidalType π P e ϑ) (h1 : ∀ g ∈ Ine P ⊓ Gal K', ϑ g = 1) : IsTemperedSpherical π' P := by
  have pu' := isPotentiallyPrincipalSeries_up S B2 hK t uπ' bc hT.2.2.2
  obtain ⟨K₂, _, h₂, hn, A₂, t₂, i₂, u₂, w₂, ⟨hP, Y, eY, hY, hr⟩⟩ := pu'
  have hZ : ∀ c ∈ isobaricSupport A₂ (pt K₂ P hP).v, ∃ z : ℂ, |z.re| < 1 / 2 ∧ c = ch (nu _ z) := fun c hc => by
    have hc' : c ∈ Y.map BaseChangeAndInduction.ch := eY ▸ hc
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hc'
    obtain ⟨ξ, hξ, r⟩ := Multiset.exists_mem_of_rel_of_mem hr hχ
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hξ
    obtain ⟨z, rfl⟩ := kb.unr_ex _ χ fun g hg => by
      rw [r g hg]; beta_reduce; rw [h1 g ⟨hg.1, Gal_anti h₂ hg.2⟩, one_pow, Units.val_one]
    obtain ⟨-, z', hz', hn'⟩ := hY _ hχ
    refine ⟨z, (kb.re_eq _ hn') ▸ hz', ?_⟩
    rw [kb.nu_eq (K := K₂) P hP z]
    rfl
  have sph2 : SphI A₂ (pt K₂ P hP).v := fun ρ hρ =>
    sph_small S ρ.f ρ.2 _ fun c hc => hZ c (Multiset.mem_bind.2 ⟨ρ, hρ, hc⟩)
  have sph' := (spherical_descent_unramified_tower S t₂ h₂ P hP i₂ _ _ (unitary_isobaric_singleton₂ hn uπ') u₂ w₂).1 sph2
  refine ⟨⟨hP, (spherical_isobaric_singleton_iff hn).1 sph'⟩, fun hP' α hα => ?_⟩
  obtain ⟨-, Z, hsat, hsupp⟩ := (S.glob K' n π' (pt K' P hP').v hn).2.2.2.2.2.2.2.2.2.1 ((spherical_isobaric_singleton_iff hn).1 sph')
  rw [hsat] at hα
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hα
  obtain ⟨hle, _hn2, wbc⟩ := bc
  obtain ⟨F, f⟩ := exists_localBaseChange_tower S B2 t hle (pt K' P hP').v _ (ka.under_place_point hle P hP')
  have eF : supp (localComponentClass π' (pt K' P hP').v) = (supp (localComponentClass π (pt K P hP').v)).bind F :=
    (support_isobaric_singleton hn).symm.trans ((f.sup _ _ (unitary_isobaric_singleton₂ hn uπ) (unitary_isobaric_singleton₂ hn uπ') wbc).trans
      (congrArg (fun Z => Multiset.bind Z F) (support_isobaric_singleton hn)))
  obtain ⟨_, cu⟩ := (hLo n K π P hn hK uπ).2.2.2.2.2.2.2.2.1 e ϑ hT
  have cu' : Cu (localComponentClass π (pt K P hP').v) := cu
  have m : ch (nu _ z) ∈ F (localComponentClass π (pt K P hP').v) := by
    have := hsupp ▸ Multiset.mem_map_of_mem (fun z => ch (nu (ptV K' (pt K' P hP').v) z)) hz
    rw [eF, cu'.supp, Multiset.singleton_bind] at this
    exact this
  have un := f.un _ cu' (AutomorphicTensorProduct.ex_one_iff.1 (AutomorphicTensorProduct.cc_unit uπ _)) _ m
  have hre : z.re = 0 := AutomorphicTensorProduct.TensorLocalData.re_eq_of_hasCentralExponent_character (AutomorphicTensorProduct.ex_one_iff.2 un)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast SymplecticTransfer.residueCard_pos₃ _), Complex.neg_re, hre, neg_zero,
    Real.rpow_zero]

end PolarisedDeformation.kb2
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc)
open WeilDeligneTheory (ptV)
noncomputable section
namespace PolarisedDeformation

theorem K.up (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hLo : K.Lo) : K.Up := by
  intro n K K' _ _ π π' hK t uπ uπ' bc
  have fK' := (ke.fieldTower_isUnramifiedCMField_and_le t hK).1
  have hn := bc.2.1
  have gd : Gd π → Gd π' := fun g P hP =>
    (g P hP).imp (ke.spl_of_tower t fK') (kb2.sph_up S t uπ uπ' bc)
  refine ⟨fK', kb2.isUnitaryConjSelfDual_baseChange_tower S hK t uπ' bc, kb2.inf_up S t uπ uπ' bc, gd,
    fun r => ⟨r.odd, r.one, fK', kb2.isUnitaryConjSelfDual_baseChange_tower S hK t uπ' bc r.conjSelfDual₂, kb2.regularAlgebraic_baseChange_tower S t uπ uπ' bc r.ra, gd r.gd⟩,
    kb2.ap_iff S t uπ uπ' bc, fun P => ⟨ke.spl_of_tower t fK', kb2.sph_up S t uπ uπ' bc,
      fun h => (kb2.iwa_parF_hookF_baseChange S B2 t uπ uπ' bc h).1,
      fun X h => (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).2 (kb2.psi_up S B2 t bc.1 (kb2.unitary_isobaric_singleton₂ hn uπ) (kb2.unitary_isobaric_singleton₂ hn uπ') bc.2.2
        ((kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).1 h)),
      fun h => (kb2.iwa_parF_hookF_baseChange S B2 t uπ uπ' bc h).2, kb2.sc_dn S B2 t uπ uπ' bc,
      fun X i => kb2.isPotentiallyPrincipalSeries_dn S t bc i,
      fun e ϑ hT => ⟨fun tm ord => kb2.isDepthZeroSupercuspidalType_up S B2 hK t uπ' bc hT tm ord,
        fun _ h1 => kb2.isTemperedSpherical_up S B2 hLo hK t uπ uπ' bc hT h1⟩,
      fun l => ⟨kb2.sph_dn_spl S B2 t uπ uπ' bc l, kb2.sc_up_spl S t uπ uπ' bc l, kb2.iwa_descent S t uπ uπ' bc l,
        fun X => ⟨kb2.isPotentiallyPrincipalSeries_up S B2 hK t uπ' bc, kb2.isPotentiallyPrincipalSeries_dn S t bc fun g hg => l ⟨Ine_le_Dec P hg.1, hg.2⟩⟩,
        fun X => kb2.dn_spl S B2 t uπ uπ' bc l⟩⟩⟩

end PolarisedDeformation
end
end
