import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.TypesUnderTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN cU)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb4
variable {K L : Fld} {n : ℕ} {P : Ideal Zb} {X : Multiset (G → ℂ)}

theorem satSp (S : da.Sp) : hu.SatakeBaseChangeSplit := by
  rintro n K K' _ _ π π' P hP e _ t uπ uπ' bc l ⟨_, s⟩
  obtain ⟨hn, H⟩ := kb2.spl_sup S t uπ uπ' bc l
  obtain ⟨E, tp, Eq⟩ := H hP
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph, -, -, -⟩ := S.glob K n π (pt K P hP).v hn
  obtain ⟨-, Z, hsat, hsupp⟩ := hsph s
  have hb := ((S.exp K n π (pt K P hP).v hn uπ).1 s).1
  have e3 : ∀ z ∈ Z, |z.re| < 1 / 2 := fun z hz =>
    kb.re_bound (SymplecticTransfer.one_lt_residueCard₇ _) (hb _ (hsat ▸ Multiset.mem_map_of_mem _ hz))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsph', -, -⟩ := S.glob K' n π' (pt K' P hP).v hn
  have sup' : supp (localComponentClass π' (pt K' P hP).v) = Z.map fun z => ch (nu _ z) := by
    rw [Eq, hsupp, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by
      rw [Function.comp_apply, BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull tp.symm]
  obtain ⟨-, sat'⟩ := hsph' Z sup' fun z hz z' hz' => by
    have a := abs_lt.1 (e3 z hz)
    have b := abs_lt.1 (e3 z' hz')
    rw [Complex.sub_re, abs_lt]
    constructor <;> linarith
  have q : SymplecticTransfer.qv (pt K P hP).v = SymplecticTransfer.qv (pt K' P hP).v := tp.q
  have qq : GaloisComparison.qq K' P = GaloisComparison.qq K P := by
    have a := ClassFieldsTheory.H.residueCard_cast_eq (pt K P hP)
    have b := ClassFieldsTheory.H.residueCard_cast_eq (pt K' P hP)
    exact_mod_cast (b.trans (q.symm.trans a.symm) : ((pt K' P hP).q : ℝ) = (pt K P hP).q)
  unfold hp
  rw [sat', hsat, ← q, qq]

theorem psv_smul_conjugate_prime [NumberField K] [NumberField L] (S : da.Sp) (hK : Fd K) (nL : da.Nor (kp K) L) (hL : K ≤ L) (hn : 0 < n)
    {π : Cusp K (Fin n)} {A : Isob L} (uA : AutomorphicTensorProduct.Unit A) (bA : WBC hL {cf π hn} A) {g : G} (gK : g ∈ Gal K)
    {hP : P.IsMaximal} (hQ : (g • P).IsMaximal) (ps : kb3.IsobaricPrincipalSeriesAtPoint A P hP X) :
    kb3.IsobaricPrincipalSeriesAtPoint A (g • P) hQ (X.map fun ξ y => ξ (g⁻¹ * y * g)) := by
  have hg : g ∈ Gal (kp K) := Gal_anti hK.1.le gK
  obtain ⟨e, he, te, -, f⟩ := da.isobaricConj_local_support S _ (da.below_restrictAut_smul_place nL hg P hP hQ)
  have T : WeilDeligneTheory.A.Tp (pt L P hP) (pt L (g • P) hQ) g (da.rs L g) e := ⟨da.coe_rs_apply nL hg, rfl, he⟩
  have W := (S.wops K L hL {cf π hn} {cf π hn} A A).2 bA
  have cj : cjI (da.rs L g) A = A := by
    have := W.2.2.2.2.1 1 (da.rs L g) fun x => Subtype.ext ((da.coe_rs_apply nL hg _).trans (mem_Gal.1 gK _ x.2))
    rw [da.isobaricConj_one] at this
    exact da.weakBaseChange_unique₃ S (da.unitary_isobaricConj _ uA) uA this bA
  exact kb3.psv_conj_of_support_pull nL hg te T (by rw [← (f A).1, cj]) ps

theorem ex_big {ι : Type} (T : Finset ι) (Q : ι → Fld → Prop) (mono : ∀ i N N', N ≤ N' → Q i N → Q i N')
    (H : ∀ i ∈ T, ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ Q i N) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ i ∈ T, Q i N := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨L, -, f, g⟩ := kb.gal_closure (⊥ : Fld)
    exact ⟨L, f, g, by simp⟩
  | insert a T _ ih =>
    obtain ⟨N₁, f₁, -, h₁⟩ := H a (Finset.mem_insert_self _ _)
    obtain ⟨N₂, f₂, -, h₂⟩ := ih fun i hi => H i (Finset.mem_insert_of_mem hi)
    obtain ⟨L, l, f, g⟩ := kb.gal_closure (N₁ ⊔ N₂)
    refine ⟨L, f, g, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ (le_sup_left.trans l) h₁
    · exact mono _ _ _ (le_sup_right.trans l) (h₂ i hi)
end PolarisedDeformation.kb4
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN cU)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb4
variable {K L K₁ K' : Fld} {n : ℕ} {P Q : Ideal Zb} {X : Multiset (G → ℂ)}

lemma mem_bot (g : G) : g ∈ Gal (⊥ : Fld) := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q

theorem sph_of [NumberField K] [NumberField L] [NumberField K'] (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hK : Fd K) (tL : FieldTower₃ K L)
    (hL : K ≤ L) (hn : 0 < n) {π : Cusp K (Fin n)} {A : Isob L} (uA : AutomorphicTensorProduct.Unit A) (bA : WBC hL {cf π hn} A)
    {hQ : Q.IsMaximal} {Xq : Multiset (G → ℂ)} (ps : kb3.IsobaricPrincipalSeriesAtPoint A Q hQ Xq) (t' : FieldTower₃ K K') {π' : Cusp K' (Fin n)}
    (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (l : loc K' Q ≤ Gal L)
    (triv : ∀ ξ ∈ Xq, ∀ x ∈ Ine Q ⊓ Gal K', ξ x = 1) : Sph π' Q := by
  obtain ⟨hle, _, wbc⟩ := bc
  have fL := ke.fieldTower_isUnramifiedCMField_and_le tL hK
  have t₁ : FieldTower₃ L (L ⊔ K') := ke.fieldTower_sup_of_towers hK t' tL
  have t₂ : FieldTower₃ K' (L ⊔ K') := by
    rw [sup_comm]
    exact ke.fieldTower_sup_of_towers hK tL t'
  have f₄ := ke.fieldTower_isUnramifiedCMField_and_le t₁ fL.1
  have := da.nf f₄.1
  have u' := kb3.unitary_singleton_of_unitary hn uπ'
  obtain ⟨A₄, u₄, b₄⟩ := da.exists_weakBaseChange_of_fieldTower S t₁ f₄.2 A uA
  obtain ⟨A₅, u₅, b₅⟩ := da.exists_weakBaseChange_of_fieldTower S t₂ le_sup_right {cf π' hn} u'
  obtain rfl := da.weakBaseChange_unique₃ S u₄ u₅ (da.weakBaseChange_trans S bA b₄) (da.weakBaseChange_trans S wbc b₅)
  have psK := kb3.psv_descent_of_loc_le_gal S B2 t₂ le_sup_right u' u₄ b₅ (fun x hx => mem_Gal_sup.2 ⟨l hx, (Subgroup.mem_inf.1 hx).2⟩)
    (kb3.psv_baseChange S B2 t₁ f₄.2 uA u₄ b₄ ps)
  have auxiliary_property : IsUnlinkedPrincipalSeries π' Q Xq := (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).2 (kb3.unlinkedIsobaric_of_principalSeriesAtPoint psK)
  exact kb.spherical_of_principalSeries_replicate_one S.glob hn (kb.isUnlinkedPrincipalSeries_of_rel auxiliary_property (kb.rel_rep.2 ⟨kb.card_eq_of_isUnlinkedPrincipalSeries S.glob hn auxiliary_property, fun ξ m g hg => triv ξ m g hg⟩))

def BaseChangeConditionAt [NumberField K] (π : Cusp K (Fin n)) (P₀ : Ideal Zb) (N : Fld) : Prop :=
  ∀ g ∈ Gal K, ∀ (K' : Fld) [NumberField K'] (π' : Cusp K' (Fin n)), FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf π π' →
    loc K' (g • P₀) ≤ Gal N → Sph π' (g • P₀)

theorem kill_at [NumberField K] [NumberField K₁] (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hK : Fd K) {π : Cusp K (Fin n)} {P₀ : Ideal Zb}
    (h : K ≤ K₁) (hn : 0 < n) {A₁ : Isob K₁} (t : FieldTower₃ K K₁) (u : AutomorphicTensorProduct.Unit A₁) (w : WBC h {cf π hn} A₁) (ps : IsUnlinkedPrincipalSeriesIsobaric A₁ P₀ X) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ BaseChangeConditionAt π P₀ N := by
  obtain ⟨hP, ps₁⟩ := kb3.exists_principalSeriesAtPoint_of_unlinked ps
  have tL := kb3.tower_clo hK t
  have nL : da.Nor (kp K) (kb3.clo K K₁) := kb3.nor_kp_clo hK
  have le₁ : K₁ ≤ kb3.clo K K₁ := kb3.le_clo_right
  have fL := ke.fieldTower_isUnramifiedCMField_and_le tL hK
  have := da.nf fL.1
  have t₁ : FieldTower₃ K₁ (kb3.clo K K₁) := by
    have := ke.fieldTower_sup_of_towers hK tL t
    rwa [sup_eq_right.2 le₁] at this
  obtain ⟨A, uA, bA⟩ := da.exists_weakBaseChange_of_fieldTower S t₁ le₁ A₁ u
  have psA := kb3.psv_baseChange S B2 t₁ le₁ u uA bA ps₁
  have wA := da.weakBaseChange_trans S w bA
  obtain ⟨Y, -, y2, y3⟩ := id psA
  obtain ⟨N₀, f₀, h₀⟩ := kb.ex_N_all (pt (kb3.clo K K₁) P₀ hP) Y fun χ m => (y2 χ m).1
  obtain ⟨N, lN, fN, gN⟩ := kb.gal_closure (kb3.clo K K₁ ⊔ N₀)
  have kills : ∀ ξ ∈ X, ∀ y ∈ Ine P₀ ⊓ Gal (kb3.clo K K₁), y ∈ Gal N → ξ y = 1 := fun ξ hξ y hy hN => by
    obtain ⟨χ, hχ, e⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 y3) hξ
    exact (e y hy).symm.trans (h₀ χ hχ y hy (Gal_anti (le_sup_right.trans lN) hN))
  refine ⟨N, fN, gN, fun g gK K' _ π' t' uπ' bc l => ?_⟩
  have gk := Gal_anti hK.1.le gK
  have le₂ : Gal N ≤ Gal (kb3.clo K K₁) := Gal_anti (le_sup_left.trans lN)
  refine sph_of S B2 hK tL (h.trans le₁) hn uA wA (psv_smul_conjugate_prime S hK nL (h.trans le₁) hn uA wA gK (WeilDeligneTheory.smul_max hP g) psA)
    t' uπ' bc (l.trans le₂) fun ξ m x hx => ?_
  obtain ⟨ξ₀, m₀, rfl⟩ := Multiset.mem_map.1 m
  have xN : x ∈ Gal N := l (Subgroup.mem_inf.2 ⟨Ine_le_Dec _ (Subgroup.mem_inf.1 hx).1, (Subgroup.mem_inf.1 hx).2⟩)
  exact kills ξ₀ m₀ _ (Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 (Subgroup.mem_inf.1 hx).1,
    by simpa using nL _ (inv_mem gk) _ (le₂ xN)⟩) (by simpa using gN.2 _ (mem_bot g⁻¹) _ xN)

theorem baseChangeConditionAt_mono [NumberField K] (π : Cusp K (Fin n)) (P₀ : Ideal Zb) (N N' : Fld) (h : N ≤ N') (q : BaseChangeConditionAt π P₀ N) : BaseChangeConditionAt π P₀ N' :=
  fun g gK K' _ π' t u bc l => q g gK K' π' t u bc (l.trans (Gal_anti h))

theorem killI (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) : hi.KillI := by
  intro n K _ π U B hK _ hB H
  have hD : ∀ P ∈ U, P.IsMaximal ∧ ¬ Off B P := fun P hP => by
    obtain ⟨K₁, _, h, hn, A₁, X, t, u, w, hM, -⟩ := H P hP
    exact ⟨hM, hB P hP⟩
  obtain ⟨T, -, -, hTU, hcov⟩ := ke.exists_representatives_superset_subset U K B ∅ inferInstance hD
    ⟨fun P h => absurd h (Finset.notMem_empty _), fun P h => absurd h (Finset.notMem_empty _)⟩
    (fun P h => absurd h (Finset.notMem_empty _))
  obtain ⟨N, fN, gN, hN⟩ := ex_big T (BaseChangeConditionAt π) (baseChangeConditionAt_mono π) fun P₀ h₀ => by
    obtain ⟨K₁, _, h, hn, A₁, X, t, u, w, ps⟩ := H P₀ (hTU P₀ h₀)
    exact kill_at S B2 hK h hn t u w ps
  refine ⟨N, fN, gN, fun K' _ π' t u bc P hP l => ?_⟩
  have := hcov P hP
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
  obtain ⟨P₀, h₀, g, hg, rfl⟩ := this
  exact hN P₀ h₀ g hg K' π' t u bc l
end PolarisedDeformation.kb4
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN cU)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kb4
variable {K L K' : Fld} {n : ℕ} {P Q : Ideal Zb} {X X' : Multiset (G → ℂ)}

theorem psv_unique_on_inertia [NumberField L] {A : Isob L} {hQ : Q.IsMaximal} (a : kb3.IsobaricPrincipalSeriesAtPoint A Q hQ X) (b : kb3.IsobaricPrincipalSeriesAtPoint A Q hQ X') :
    Multiset.Rel (fun ξ ξ' => ∀ x ∈ Ine Q ⊓ Gal L, ξ x = ξ' x) X X' := by
  obtain ⟨Y, y1, -, y3⟩ := a
  obtain ⟨Y', y1', -, y3'⟩ := b
  obtain rfl : Y = Y' := Multiset.map_injective BaseChangeAndInduction.charClass_injective (y1.symm.trans y1')
  exact kb.rel_comp (fun _ _ _ r p x hx => (r x hx).symm.trans (p x hx)) (Multiset.rel_flip.2 y3) y3'

def ConjugatePrimeConditions [NumberField K] (π : Cusp K (Fin n)) (P₀ : Ideal Zb) (N : Fld) : Prop :=
  ∀ g ∈ Gal K, ∀ e ϑ, IsDepthZeroSupercuspidalType π (g • P₀) e ϑ → ∀ (K' : Fld) [NumberField K'], FieldTower₃ K K' →
    loc K' (g • P₀) ≤ Gal N → GaloisComparison.qq K' (g • P₀) ≡ 1 [MOD e] ∧ ∀ x ∈ Ine (g • P₀) ⊓ Gal K', ϑ x = 1

theorem conjugatePrimeConditions_mono [NumberField K] (π : Cusp K (Fin n)) (P₀ : Ideal Zb) (N N' : Fld) (h : N ≤ N') (q : ConjugatePrimeConditions π P₀ N) : ConjugatePrimeConditions π P₀ N' :=
  fun g gK e ϑ ty K' _ t l => q g gK e ϑ ty K' t (l.trans (Gal_anti h))

theorem residueCard_smul_modEq_one [NumberField K] [NumberField K'] (hle : K ≤ K') {N₁ : Fld} (f₁ : FiniteDimensional ℚ N₁) (g₁ : GalOver ⊥ N₁)
    {P₀ : Ideal Zb} (hP : P₀.IsMaximal) (q₁ : GaloisComparison.qq (K ⊔ N₁) P₀ = GaloisComparison.qq K P₀ ^ n) {g : G} (gK : g ∈ Gal K) {e : ℕ}
    (ord : orderOf (GaloisComparison.qq K (g • P₀) : ZMod e) = n) (l : loc K' (g • P₀) ≤ Gal N₁) :
    GaloisComparison.qq K' (g • P₀) ≡ 1 [MOD e] := by
  have hQ := WeilDeligneTheory.smul_max hP g
  have nk : da.Nor K (K ⊔ N₁) := fun a ha h hh => mem_Gal_sup.2
    ⟨mul_mem (mul_mem ha (mem_Gal_sup.1 hh).1) (inv_mem ha), g₁.2 a (mem_bot a) h (mem_Gal_sup.1 hh).2⟩
  have nK : da.Nor K K := fun a ha h hh => mul_mem (mul_mem ha hh) (inv_mem ha)
  have qk : GaloisComparison.qq (K ⊔ N₁) (g • P₀) = GaloisComparison.qq (K ⊔ N₁) P₀ := (nk.tr gK).qq P₀
  have qe : GaloisComparison.qq K (g • P₀) = GaloisComparison.qq K P₀ := (nK.tr gK).qq P₀
  have := CharactersWithLocalConditions.nf (K' ⊔ (K ⊔ N₁))
  have := CharactersWithLocalConditions.nf (K ⊔ N₁)
  have s : loc K' (g • P₀) ≤ Gal (K' ⊔ (K ⊔ N₁)) := fun x hx => mem_Gal_sup.2 ⟨(Subgroup.mem_inf.1 hx).2,
    mem_Gal_sup.2 ⟨Gal_anti hle (Subgroup.mem_inf.1 hx).2, l hx⟩⟩
  have e1 := mh1.residueCard_eq_of_split₂ (le_sup_left : K' ≤ K' ⊔ (K ⊔ N₁)) hQ s
  have := hQ
  obtain ⟨f, -, e2⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (le_sup_right : K ⊔ N₁ ≤ K' ⊔ (K ⊔ N₁)) (g • P₀)
  have e3 : GaloisComparison.qq K' (g • P₀) = (GaloisComparison.qq K (g • P₀) ^ n) ^ f := by rw [← e1, e2, qk, q₁, qe]
  have e4 : (GaloisComparison.qq K (g • P₀) : ZMod e) ^ n = 1 := ord ▸ pow_orderOf_eq_one _
  rw [e3, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [e4, one_pow]

theorem exists_conjugatePrimeConditions_of_type [NumberField K] (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hK : Fd K) {π : Cusp K (Fin n)} (uπ : π.Unitary)
    {P₀ : Ideal Zb} {e₀ : ℕ} {ϑ₀ : G → ℂˣ} (h₀ : IsDepthZeroSupercuspidalType π P₀ e₀ ϑ₀) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ConjugatePrimeConditions π P₀ N := by
  obtain ⟨tm₀, -, -, pot₀⟩ := h₀
  obtain ⟨L₀, _, hL₀, hn, hP, A₀, tL₀, nL₀, iL₀, uA₀, bA₀, ps₀⟩ := kb3.isPotentiallyPrincipalSeries_L S B2 hFl hK uπ pot₀
  obtain ⟨-, ⟨N₀, fN₀, hN₀⟩, -⟩ := tm₀
  obtain ⟨N₁, f₁, g₁, -, q₁⟩ := ke.exists_unramified_residueCard_sup_eq_pow K P₀ n inferInstance hP hn
  obtain ⟨N, lN, fN, gN⟩ := kb.gal_closure (N₀ ⊔ N₁)
  refine ⟨N, fN, gN, fun g gK e ϑ ty K' _ t' l => ?_⟩
  have hQ := WeilDeligneTheory.smul_max hP g
  have gk := Gal_anti hK.1.le gK
  have hle := (ke.fieldTower_isUnramifiedCMField_and_le t' hK).2
  obtain ⟨-, -, ord, pot⟩ := ty
  refine ⟨residueCard_smul_modEq_one hle f₁ g₁ hP q₁ gK ord (l.trans (Gal_anti (le_sup_right.trans lN))), fun x hx => ?_⟩
  have psg := psv_smul_conjugate_prime S hK nL₀ hL₀ hn uA₀ bA₀ gK hQ ps₀
  obtain ⟨L₁, _, hL₁, _, hQ', A₁, tL₁, -, iL₁, uA₁, bA₁, ps₁⟩ := kb3.isPotentiallyPrincipalSeries_L S B2 hFl hK uπ pot
  have t₁ : FieldTower₃ L₀ (L₀ ⊔ L₁) := ke.fieldTower_sup_of_towers hK tL₁ tL₀
  have t₂ : FieldTower₃ L₁ (L₀ ⊔ L₁) := by
    rw [sup_comm]
    exact ke.fieldTower_sup_of_towers hK tL₀ tL₁
  have f₄ := ke.fieldTower_isUnramifiedCMField_and_le t₁ (ke.fieldTower_isUnramifiedCMField_and_le tL₀ hK).1
  have := da.nf f₄.1
  obtain ⟨A₄, u₄, b₄⟩ := da.exists_weakBaseChange_of_fieldTower S t₁ f₄.2 A₀ uA₀
  obtain ⟨A₅, u₅, b₅⟩ := da.exists_weakBaseChange_of_fieldTower S t₂ le_sup_right A₁ uA₁
  obtain rfl := da.weakBaseChange_unique₃ S u₄ u₅ (da.weakBaseChange_trans S bA₀ b₄) (da.weakBaseChange_trans S bA₁ b₅)
  have R := psv_unique_on_inertia (kb3.psv_baseChange S B2 t₂ le_sup_right uA₁ u₄ b₅ ps₁) (kb3.psv_baseChange S B2 t₁ f₄.2 uA₀ u₄ b₄ psg)
  have m : (fun y => ((ϑ y ^ GaloisComparison.qq K (g • P₀) ^ 0 : ℂˣ) : ℂ)) ∈ charPowerOrbit n (GaloisComparison.qq K (g • P₀)) ϑ :=
    Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hn, rfl⟩
  obtain ⟨ξ, hξ, E⟩ := Multiset.exists_mem_of_rel_of_mem R m
  obtain ⟨ξ₀, m₀, rfl⟩ := Multiset.mem_map.1 hξ
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m₀
  obtain ⟨x1, x2⟩ := Subgroup.mem_inf.1 hx
  have xK : x ∈ Gal K := Gal_anti hle x2
  have xI : x ∈ Ine (g • P₀) ⊓ Gal K := Subgroup.mem_inf.2 ⟨x1, xK⟩
  have x₀ : x ∈ Gal L₀ := iL₀ g gk xI
  have x₁ : x ∈ Gal L₁ := by
    have := iL₁ 1 (one_mem _)
    rw [one_smul] at this
    exact this xI
  have xN : x ∈ Gal N := l (Subgroup.mem_inf.2 ⟨Ine_le_Dec _ x1, x2⟩)
  have y1 : g⁻¹ * x * g ∈ Ine P₀ ⊓ Gal K := Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 x1, mul_mem (mul_mem (inv_mem gK) xK) gK⟩
  have y2 : g⁻¹ * x * g ∈ Gal N₀ := Gal_anti (le_sup_left.trans lN) (by simpa using gN.2 _ (mem_bot g⁻¹) _ xN)
  have z := E x (Subgroup.mem_inf.2 ⟨x1, mem_Gal_sup.2 ⟨x₀, x₁⟩⟩)
  simp only [pow_zero, pow_one, hN₀ _ y1 y2, one_pow, Units.val_one] at z
  exact Units.ext z

theorem kill (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hUp : PolarisedDeformation.K.Up) : PolarisedDeformation.K.Kill := by
  intro n K _ π U B hK uπ hB
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨L, -, f, g⟩ := kb.gal_closure (⊥ : Fld)
    exact ⟨L, f, g, fun K' _ π' _ _ bc => absurd bc.2.1 (lt_irrefl _)⟩
  obtain ⟨N₁, f₁, -, h₁⟩ := killI S B2 n K π {P | P ∈ U ∧ ∃ X, IsUnlinkedPrincipalSeries π P X} B hK uπ (fun P h => hB P h.1)
    fun P ⟨_, X, ps⟩ => ⟨K, inferInstance, le_rfl, hn, {cf π hn}, X, Relation.ReflTransGen.refl, kb3.unitary_singleton_of_unitary hn uπ,
      da.weakBaseChange_refl _ _, (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).1 ps⟩
  have hD : ∀ P ∈ {P | P ∈ U ∧ ∃ e ϑ, IsDepthZeroSupercuspidalType π P e ϑ}, P.IsMaximal ∧ ¬ Off B P := fun P ⟨h, e, ϑ, ty⟩ => by
    obtain ⟨-, -, -, K₂, _, h₂, hn₂, A₂, t₂, i₂, u₂, w₂, hM, -⟩ := ty
    exact ⟨hM, hB P h⟩
  obtain ⟨T, -, -, hTU, hcov⟩ := ke.exists_representatives_superset_subset _ K B ∅ inferInstance hD
    ⟨fun P h => absurd h (Finset.notMem_empty _), fun P h => absurd h (Finset.notMem_empty _)⟩
    (fun P h => absurd h (Finset.notMem_empty _))
  obtain ⟨N₂, f₂, -, h₂⟩ := ex_big T (ConjugatePrimeConditions π) (conjugatePrimeConditions_mono π) fun P₀ h₀ => by
    obtain ⟨-, e, ϑ, ty⟩ := hTU P₀ h₀
    exact exists_conjugatePrimeConditions_of_type S B2 hFl hK uπ ty
  obtain ⟨N, lN, fN, gN⟩ := kb.gal_closure (N₁ ⊔ N₂)
  refine ⟨N, fN, gN, fun K' _ π' t u bc P hP l => ⟨fun hX => ?_, fun ⟨e, ϑ, ty⟩ => ?_⟩⟩
  · exact h₁ K' π' t u bc P ⟨hP, hX⟩ (l.trans (Gal_anti (le_sup_left.trans lN)))
  · have := hcov P ⟨hP, e, ϑ, ty⟩
    simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
    obtain ⟨P₀, h₀, g, hg, rfl⟩ := this
    obtain ⟨c1, c2⟩ := h₂ P₀ h₀ g hg e ϑ ty K' t (l.trans (Gal_anti (le_sup_right.trans lN)))
    exact ((hUp n K K' π π' hK t uπ u bc).2.2.2.2.2.2 (g • P₀)).2.2.2.2.2.2.2.1 e ϑ ty |>.2 c1 c2
end PolarisedDeformation.kb4

namespace PolarisedDeformation
theorem hu.satSp (S : da.Sp) : hu.SatakeBaseChangeSplit := kb4.satSp S
theorem hi.killI (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) : hi.KillI := kb4.killI S B2
theorem K.kill (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : K.Fl) (hUp : K.Up) : K.Kill := kb4.kill S B2 hFl hUp
end PolarisedDeformation
end
end
