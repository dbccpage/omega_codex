import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Induction
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SplitOrInert
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
variable {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}

theorem tr_W (har : HarrisFields c L M Mt L₂ σ) (I : TensorProductLifting.IsInd L M σ θ W) {g : G} (hg : g ∈ Gal L₂) (hn : g ∉ Gal Mt) :
    (W g).val.trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  refine (I g (Gal_anti (hi.le2 har) hg) i i).trans (if_neg fun m => hn ?_)
  have s := (har.mem i).1
  have x : (σ i)⁻¹ * g * σ i ∈ Gal Mt := by
    rw [har.cap]; exact Subgroup.mem_inf.2 ⟨m, mul_mem (mul_mem (inv_mem s) hg) s⟩
  have := har.comm _ s _ (show (σ i)⁻¹ * g * σ i ∈ Gal L₂ from mul_mem (mul_mem (inv_mem s) hg) s)
  have y := mul_mem this x
  simpa [mul_assoc] using y

variable {K K' a a' : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] {n : ℕ}

def tI (A : Isob K) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (satI A (pt K P hP).v).map fun α => (GaloisComparison.qq K P : ℂ) ^ e * α else 0

theorem artin_local_uniformizer_eq_frobenius {χ : Gal K →* ℂˣ} {η : Hecke K} (hc : Continuous χ) (ha : AutomorphicRepresentationsGL.IsArt χ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (u : η.Unr (AutomorphicRepresentationsGL.ptk K P hP).v) (hw : WeilDeligneTheory.Phi K P ∈ Gal K) :
    η.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) = χ ⟨_, hw⟩ := by
  rw [LocalCoefficients.Lift.unr_eq u (LocalCoefficients.Lift.norm_phi (AutomorphicRepresentationsGL.ptk K P hP)).symm, AutomorphicRepresentationsGL.Hecke.loc_apply, ha]
  have := WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hc (AutomorphicRepresentationsGL.ptk K P hP).v P hP (AutomorphicRepresentationsGL.ptk K P hP).ov ⟨_, (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk K P hP)).1⟩ ⟨_, hw⟩ _ rfl
    (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ _)
  exact this

theorem tw_stab (S : da.Sp) {d s σ' η} (C : CycExt a a' d s σ' η) (hd : d.Prime) {A : Isob a} (uA : AutomorphicTensorProduct.Unit A)
    {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ} (rT : AutomorphicRepresentationsGL.IsRepQ (Gal a) T) (f : AutomorphicRepresentationsGL.HasFr a ι T (tI A e))
    (h0 : ∀ g ∈ Gal a, g ∉ Gal a' → (T g).val.trace = 0) : AutomorphicTensorProduct.twI η A = A := by
  obtain ⟨χ, hχ, ar⟩ := C.eta
  have hc : Continuous χ := AutomorphicRepresentationsGL.cont_fin (N := a') inferInstance fun g hg => (hχ g).2 hg
  refine S.smo _ _ _ (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C hd) uA) uA ?_
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, (satI A (pt a P hP).v).map (· * (η.loc (pt a P hP).v (SymplecticTransfer.unif _) : ℂ)) =
      satI A (pt a P hP).v := by
    refine ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f (AutomorphicRepresentationsGL.ae_Ine_le_gal (N := a') inferInstance)).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eta_unr_ae η))).mono
      fun P hP' H hP => ?_
    obtain ⟨⟨f1, i⟩, u⟩ := H
    have u := u hP
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob a P
    have q0 : (GaloisComparison.qq a P : ℂ) ^ e ≠ 0 := ka.q0 a hP e
    obtain ⟨hw, hi⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
    have e1 := artin_local_uniformizer_eq_frobenius hc ar hP u hw
    have e2 : χ ⟨φ, hφ.1⟩ * χ ⟨_, hw⟩ = 1 := by
      rw [← map_mul]; exact (hχ _).2 (i hi.1)
    set c₀ : ℂˣ := χ ⟨_, hw⟩ with hc₀
    have e3 : ∀ m : ℕ, φ ^ m ∈ Gal a' → (c₀ : ℂ) ^ m = 1 := fun m hm => by
      have h1 : χ ⟨φ, hφ.1⟩ ^ m = 1 := by
        rw [← map_pow]; exact (hχ _).2 hm
      have h2 : c₀ ^ m = 1 := by
        have := congrArg (· ^ m) e2
        simpa [mul_pow, h1] using this
      rw [← Units.val_pow_eq_pow_val, h2, Units.val_one]
    set M := tI A e P with hM
    have hM' : M = (satI A (pt a P hP).v).map fun α => (GaloisComparison.qq a P : ℂ) ^ e * α := dif_pos hP
    have ps : M.map (· * (c₀ : ℂ)) = M := AutomorphicRepresentationsGL.psum_inj fun m => by
      simp only [Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right]
      by_cases hm : φ ^ m ∈ Gal a'
      · rw [e3 m hm, mul_one]
      · have t := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (f1.2 φ hφ) m
        have g1 : ((φ⁻¹) ^ m) ∉ Gal a' := fun q => hm (by simpa using inv_mem q)
        have t0 := h0 _ (pow_mem (inv_mem hφ.1) m) g1
        rw [rT.1.pow (inv_mem hφ.1)] at t0
        have t1 : ((T φ⁻¹).val ^ m).trace = 0 := by rw [← Units.val_pow_eq_pow_val]; exact t0
        rw [t1, map_zero] at t
        rw [← t, zero_mul]
    rw [e1]
    refine Multiset.map_injective (mul_right_injective₀ q0) ?_
    rw [← hM', ← ps, hM', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => by simp [mul_assoc]
  have k2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := a) key
  filter_upwards [BaseChangeAndInduction.ae_tw S.glob A η, k2] with v e1 e2
  have e3 := e2 (ptV a v).max
  rw [ka.place_point_of_place] at e3
  rw [e1, e3]

theorem isobaricInner_nsmul_right (A B : Isob K) (d : ℕ) : ipI A (d • B) = d * ipI A B := by
  simp only [ipI, Multiset.count_nsmul, Multiset.sum_map_mul_left]

theorem isobaricInner_baseChange_of_twist_eq (S : da.Sp) {d s σ' η} (C : CycExt a a' d s σ' η) (hd : d.Prime) {A : Isob a} {A' : Isob a'}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (b : WBC C.le A A') (st : AutomorphicTensorProduct.twI η A = A) : ipI A' A' = d * ipI A A := by
  have := (((S.p1 a a' d s σ' η C hd A A A' A' uA uA uA' uA').1 b).2.2.1) b
  rw [this, BaseChangeAndInduction.TwistActionPoleCount.twistOrbitSum_of_twist_stable st d, isobaricInner_nsmul_right]

theorem rel_step {d s σ' η} (C : CycExt a a' d s σ' η) (hd : d.Prime) : (Gal a').relIndex (Gal a) = d := by
  obtain ⟨ξ, h1, h2⟩ := C.hom
  have : (Gal a').subgroupOf (Gal a) = ξ.ker := Subgroup.ext fun g => by
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, h1]
  rw [Subgroup.relIndex, this, Subgroup.index_ker]
  have sj : Function.Surjective ξ := fun y => ⟨⟨s, C.mem⟩ ^ (ZMod.val (Multiplicative.toAdd y)), by
    have := Fact.mk hd
    rw [map_pow, h2, ← ofAdd_nsmul]
    simp⟩
  rw [MonoidHom.range_eq_top.2 sj, Subgroup.card_top]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod d)

lemma isRepQ_mono_subgroup {m : ℕ} {T : Rep m (Ql l)} {H H' : Subgroup G} (h : H' ≤ H) (r : AutomorphicRepresentationsGL.IsRepQ H T) : AutomorphicRepresentationsGL.IsRepQ H' T :=
  ⟨r.1.mono h, r.2.mono h⟩

theorem hasFrobenius_of_weakBaseChange {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ} {A : Isob K} {A' : Isob K'} (h : K ≤ K')
    (rT : AutomorphicRepresentationsGL.IsRepQ (Gal K) T) (f : AutomorphicRepresentationsGL.HasFr K ι T (tI A e)) (b : WBC h A A') : AutomorphicRepresentationsGL.HasFr K' ι T (tI A' e) := by
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps m l K ι T _ inferInstance rT f
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps m l K' ι T _ inferInstance (isRepQ_mono_subgroup (Gal_anti h) rT) (F.2.2.2.1 K' h inferInstance)).2.1 _ ?_
  refine (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance b).mono fun P hP H => ?_
  have a3 : satI A' (pt K' P hP).v = (satI A (und h (pt K' P hP).v)).map (· ^ fd h (pt K' P hP).v) := H hP
  rw [ka.under_place_point, ka.fd_pt] at a3
  have := hP
  obtain ⟨f', -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  have e1 : ∀ α : ℂ, ((GaloisComparison.qq K P : ℂ) ^ e * α) ^ f' = (GaloisComparison.qq K' P : ℂ) ^ e * α ^ f' := fun α => by
    have : ((GaloisComparison.qq K P : ℂ) ^ e) ^ f' = ((GaloisComparison.qq K P : ℂ) ^ f') ^ e := by
      rw [← zpow_natCast, ← zpow_natCast (GaloisComparison.qq K P : ℂ) f', ← zpow_mul, ← zpow_mul, mul_comm]
    rw [mul_pow, hq, Nat.cast_pow, this]
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq] at a3 ⊢
  rw [tI, tI, dif_pos hP, dif_pos hP, a3, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ => e1 α

theorem isobaricInner_tower_eq_relIndex_mul (S : da.Sp) (t : FieldTower₃ K K') (h : K ≤ K') {ι : Ql l ≃+* ℂ} {m : ℕ} {T : Rep m (Ql l)} {e : ℤ}
    (rT : AutomorphicRepresentationsGL.IsRepQ (Gal K) T) (h0 : ∀ g ∈ Gal K, g ∉ Gal K' → (T g).val.trace = 0) {A : Isob K} {A' : Isob K'}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (f : AutomorphicRepresentationsGL.HasFr K ι T (tI A e)) (b : WBC h A A') :
    ipI A' A' = (Gal K').relIndex (Gal K) * ipI A A := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => AutomorphicRepresentationsGL.IsRepQ (Gal a) T → (∀ g ∈ Gal a, g ∉ Gal K' → (T g).val.trace = 0) →
      ∀ {A : Isob a}, AutomorphicTensorProduct.Unit A → AutomorphicRepresentationsGL.HasFr a ι T (tI A e) → WBC h A A' → ipI A' A' = (Gal K').relIndex (Gal a) * ipI A A)
    (fun _ _ A uA _ b => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih rT h0 A uA f b => ?_) t h rT h0 uA f b
  · rw [da.weakBaseChange_unique₃ S uA' uA b (da.weakBaseChange_refl _ _), Subgroup.relIndex_self, one_mul]
  · obtain ⟨A₁, uA₁, b₁, -⟩ := S.bc a a' d s σ η C st.2.2.1 u u' A uA
    obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h A₁ uA₁
    obtain rfl := da.weakBaseChange_unique₃ S uA' u₃ b (da.weakBaseChange_trans S b₁ b₃)
    have st' := tw_stab S C st.2.2.1 uA rT f fun g hg hn => h0 g hg fun m => hn (Gal_anti h m)
    rw [ih (isRepQ_mono_subgroup (Gal_anti C.le) rT) (fun g hg hn => h0 g (Gal_anti C.le hg) hn) uA₁ (hasFrobenius_of_weakBaseChange C.le rT f b₁) b₃,
      isobaricInner_baseChange_of_twist_eq S C st.2.2.1 uA uA₁ b₁ st', ← Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti h) (Gal_anti C.le),
      rel_step C st.2.2.1, mul_assoc]

theorem rel_c (har : HarrisFields c L M Mt L₂ σ) : (Gal Mt).relIndex (Gal L₂) = c := by
  have cos := hi.harrisFields_existsUnique_coset har
  let f : Fin c → Gal L₂ ⧸ (Gal Mt).subgroupOf (Gal L₂) := fun j => QuotientGroup.mk ⟨σ j, (har.mem j).1⟩
  have bj : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun y => ?_⟩
    · have := QuotientGroup.eq.1 e
      rw [Subgroup.mem_subgroupOf] at this
      exact (cos _ (har.mem j).1).unique (by simpa using this) (by simp)
    · obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨j, hj, -⟩ := cos g hg
      exact ⟨j, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hj)⟩
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.ofBijective f bj), Nat.card_fin]
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
variable {K K' a a' Kt : Fld} [NumberField K] [NumberField K'] [NumberField a] [NumberField a'] [NumberField Kt] {n : ℕ}

lemma rel_r {α β : Type*} {R : α → β → Prop} {s : Multiset α} {t : Multiset β} (h : Multiset.Rel R s t) {b : β}
    (hb : b ∈ t) : ∃ x ∈ s, R x b := by
  induction h with
  | zero => simp at hb
  | @cons x y s t r _ ih =>
    rcases Multiset.mem_cons.1 hb with rfl | m
    · exact ⟨x, Multiset.mem_cons_self _ _, r⟩
    · obtain ⟨z, hz, e⟩ := ih m
      exact ⟨z, Multiset.mem_cons_of_mem hz, e⟩
lemma rel_l {α β : Type*} {R : α → β → Prop} {s : Multiset α} {t : Multiset β} (h : Multiset.Rel R s t) {x : α}
    (hx : x ∈ s) : ∃ b ∈ t, R x b := by
  induction h with
  | zero => simp at hx
  | @cons x' y s t r _ ih =>
    rcases Multiset.mem_cons.1 hx with rfl | m
    · exact ⟨y, Multiset.mem_cons_self _ _, r⟩
    · obtain ⟨z, hz, e⟩ := ih m
      exact ⟨z, Multiset.mem_cons_of_mem hz, e⟩

lemma galoisChar_one_apply_inertia (x : WeilDeligneTheory.Pt) {g : G} (hg : g ∈ Ine x.P ⊓ Gal x.k) : chQ x (1 : BaseChangeAndInduction.Chr x) g = 1 :=
  (kb.chQ_inertia_trivial_iff_units x 1).2 (fun _ _ => rfl) g hg

lemma map_stab {x : WeilDeligneTheory.Pt} {Y : Multiset (BaseChangeAndInduction.Chr x)} {μ : BaseChangeAndInduction.Chr x} (h : Y.map ch = (Y.map ch).map (tw μ)) :
    Y = Y.map (μ * ·) := by
  refine Multiset.map_injective BaseChangeAndInduction.charClass_injective ?_
  rw [Multiset.map_map] at h ⊢
  exact h.trans (Multiset.map_congr rfl fun χ _ => BaseChangeAndInduction.twist_charClass _ _)

def IsobaricPrincipalSeriesAt (A : Isob K) (P : Ideal Zb) (hP : P.IsMaximal) (X : Multiset (G → ℂ)) : Prop :=
  ∃ Y : Multiset (BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)), isobaricSupport A (pt K P hP).v = Y.map ch ∧
    (∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(nu _ z a : ℂ)‖) ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K, chQ (pt K P hP) χ g = ξ g) Y X
theorem unlinkedIsobaric_of_isobaricPrincipalSeriesAt {A : Isob K} {P : Ideal Zb} {hP : P.IsMaximal} {X : Multiset (G → ℂ)} (h : IsobaricPrincipalSeriesAt A P hP X) : IsUnlinkedPrincipalSeriesIsobaric A P X := by
  obtain ⟨Y, a, b, c⟩ := h
  exact ⟨hP, Y, a, fun χ m => ⟨(b χ m).1, let ⟨z, r, e⟩ := (b χ m).2; ⟨z, r, fun x => by rw [kb.nu_eq]; exact e x⟩⟩, c⟩
theorem exists_isobaricPrincipalSeriesAt_of_unlinked {A : Isob K} {P : Ideal Zb} {X : Multiset (G → ℂ)} (h : IsUnlinkedPrincipalSeriesIsobaric A P X) : ∃ hP, IsobaricPrincipalSeriesAt A P hP X := by
  obtain ⟨hP, Y, a, b, c⟩ := h
  exact ⟨hP, Y, a, fun χ m => ⟨(b χ m).1, let ⟨z, r, e⟩ := (b χ m).2; ⟨z, r, fun x => by rw [← kb.nu_eq]; exact e x⟩⟩, c⟩
lemma mem_weilGroup_of_mem_inertia₂ (P : Ideal Zb) (hP : P.IsMaximal) {x : G} (hx : x ∈ Ine P ⊓ Gal K) : x ∈ (pt K P hP).W :=
  (WeilDeligneTheory.weil.le (pt K P hP)).1 hx
lemma galoisChar_compNorm_apply_inertia (h : K ≤ K') {P : Ideal Zb} (hP : P.IsMaximal) (μ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v)) {x : G}
    (hx : x ∈ Ine P ⊓ Gal K') : chQ (pt K' P hP) (cN h (pt K' P hP).v μ) x = chQ (pt K P hP) μ x := by
  have h1 := mem_weilGroup_of_mem_inertia₂ P hP hx
  have h2 := mem_weilGroup_of_mem_inertia₂ (K := K) P hP (inf_le_inf_left _ (Gal_anti h) hx)
  rw [DefiniteUnitaryGroup.weilCharacter_apply (x := pt K' P hP) _ ⟨x, h1⟩, DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) _ ⟨x, h2⟩]
  refine congrArg (fun z => ((μ z : ℂˣ) : ℂ)) (Units.ext ?_)
  exact (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (x := pt K P hP) (y := pt K' P hP) ⟨h, rfl⟩ _).trans
    (LocalCoefficients.Loc.WeilGroupRankOne.rc.norm (pt K P hP) (pt K' P hP) ⟨h, rfl⟩ ⟨x, h2⟩ ⟨x, h1⟩ rfl).symm

lemma pw0 {x : WeilDeligneTheory.Pt} (ν : BaseChangeAndInduction.Chr x) : ν ^ 0 = (1 : BaseChangeAndInduction.Chr x) := MonoidHom.ext fun a => by simp
lemma pws {x : WeilDeligneTheory.Pt} (ν : BaseChangeAndInduction.Chr x) (r : ℕ) : ν ^ (r + 1) = ν * ν ^ r := MonoidHom.ext fun a => by simp [pow_succ']
lemma tw_pow_fix {x : WeilDeligneTheory.Pt} {ν : BaseChangeAndInduction.Chr x} {c : Cl x} (h : tw ν c = c) (r : ℕ) : tw (ν ^ r) c = c := by
  induction r with
  | zero => rw [pw0]; exact BaseChangeAndInduction.tw_one c
  | succ r ih => rw [pws, ← BaseChangeAndInduction.tw_tw, ih, h]
lemma pow_pow_eq_self_of_mul_mod_eq_one {x : WeilDeligneTheory.Pt} {μ : BaseChangeAndInduction.Chr x} {d j r : ℕ} (pd : μ ^ d = 1) (hr : j * r % d = 1) : (μ ^ j) ^ r = μ :=
  MonoidHom.ext fun a => by
    have h' : μ a ^ d = 1 := by simpa using DFunLike.congr_fun pd a
    simp only [MonoidHom.pow_apply]
    rw [← pow_mul, pow_eq_pow_mod _ h', hr, pow_one]
lemma card_le_inner_self {x : WeilDeligneTheory.Pt} (S : Multiset (Cl x)) : Multiset.card S ≤ BaseChangeAndInduction.ip S S := by
  have := Multiset.card_nsmul_le_sum (s := S.map fun a => S.count a) (a := 1) (fun y hy => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact Multiset.one_le_count_iff_mem.2 ha)
  simpa [BaseChangeAndInduction.ip] using this

lemma ord_i {e q i : ℕ} {H : Subgroup G} {ϑ : G → ℂˣ} (ho : orderOf (q : ZMod e) = n)
    (hg : ∃ g ∈ H, orderOf (ϑ g) = e) (h : ∀ g ∈ H, ϑ g = ϑ g ^ q ^ i) (hi : i < n) : i = 0 := by
  obtain ⟨g, hg, og⟩ := hg
  have h1 := h g hg
  have q0 : 0 < q ^ i ∨ q ^ i = 0 := (Nat.eq_zero_or_pos _).symm
  have key : ((q : ZMod e)) ^ i = 1 := by
    have e1 : ϑ g ^ (q ^ i) = ϑ g ^ 1 := by rw [pow_one]; exact h1.symm
    have := (pow_inj_mod.1 e1)
    rw [og] at this
    have := (ZMod.natCast_eq_natCast_iff' _ _ e).2 this
    simpa using this
  have := orderOf_dvd_of_pow_eq_one key
  rw [ho] at this
  exact Nat.eq_zero_of_dvd_of_lt this hi

theorem inertial_character_of_stabilising_twist (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) {P : Ideal Zb} (hP : P.IsMaximal) {A : Isob a}
    {c : Cl (ptV a (pt a P hP).v)} (uA : AutomorphicTensorProduct.Unit A) (sA : isobaricSupport A (pt a P hP).v = {c}) (cu : Cu c)
    {μ : BaseChangeAndInduction.Chr (ptV a (pt a P hP).v)} (cμ : Continuous μ) (stb : tw μ c = c) {K₁ : Fld} [NumberField K₁] (h₁ : a ≤ K₁)
    (t₁ : FieldTower₃ a K₁) (i₁ : Ine P ⊓ Gal a ≤ Gal K₁) {A₁ : Isob K₁} (u₁ : AutomorphicTensorProduct.Unit A₁) (b₁ : WBC h₁ A A₁) {q : ℕ} {ϑ : G → ℂˣ}
    (ps : IsUnlinkedPrincipalSeriesIsobaric A₁ P (charPowerOrbit n q ϑ)) (hn : 0 < n) :
    ∃ i < n, ∀ g ∈ Ine P ⊓ Gal a, chQ (pt a P hP) μ g * ((ϑ g : ℂˣ) : ℂ) = ((ϑ g ^ q ^ i : ℂˣ) : ℂ) := by
  obtain ⟨hP2, psv⟩ := exists_isobaricPrincipalSeriesAt_of_unlinked ps
  obtain rfl := Subsingleton.elim hP hP2
  obtain ⟨Y, eY, -, rY⟩ := psv
  have hw := ka.under_place_point h₁ P hP
  obtain ⟨F, f⟩ := kb2.exists_localBaseChange_tower S B2 t₁ h₁ (pt K₁ P hP).v _ hw
  have e1 : isobaricSupport A₁ (pt K₁ P hP).v = F c := by rw [f.sup A A₁ uA u₁ b₁, sA, Multiset.singleton_bind]
  have e2 : F c = (F c).map (tw (cN h₁ _ μ)) := by
    conv_lhs => rw [← stb]
    exact f.tw c cu μ cμ
  have eY' : F c = Y.map ch := e1.symm.trans eY
  set μ₁ : BaseChangeAndInduction.Chr (ptV K₁ (pt K₁ P hP).v) := cN h₁ (pt K₁ P hP).v μ with hμ₁
  have e3 : Y = Y.map (μ₁ * ·) := map_stab (by have := e2; rw [eY'] at this; exact this)
  obtain ⟨(χ₀ : BaseChangeAndInduction.Chr (ptV K₁ (pt K₁ P hP).v)), m₀, r₀⟩ := rel_r rY (b := fun g => ((ϑ g ^ q ^ 0 : ℂˣ) : ℂ))
    (Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hn, rfl⟩)
  have m₁ : μ₁ * χ₀ ∈ Y := by rw [e3]; exact Multiset.mem_map_of_mem _ m₀
  obtain ⟨ξ, mξ, r₁⟩ := rel_l rY m₁
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 mξ
  refine ⟨i, Multiset.mem_range.1 hi, fun g hg => ?_⟩
  have m : g ∈ Ine P ⊓ Gal K₁ := ⟨hg.1, i₁ hg⟩
  have this' : chQ (pt K₁ P hP) (μ₁ * χ₀) g = ((ϑ g ^ q ^ i : ℂˣ) : ℂ) := r₁ g m
  have t := congrFun (LocalCoefficients.Loc.chQ_mul (x := pt K₁ P hP) (χ := μ₁) (χ' := χ₀)) g
  rw [Pi.mul_apply, r₀ g m, hμ₁, galoisChar_compNorm_apply_inertia h₁ hP μ m] at t
  rw [t] at this'
  simpa using this'

theorem no_stab (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) [IsCMField a] [IsCMField a'] {d s σ' η} (C : CycExt a a' d s σ' η)
    (st : Step d a a') (u : AutomorphicTensorProduct.IsUnramifiedCMField a) (u' : AutomorphicTensorProduct.IsUnramifiedCMField a') (hle : a' ≤ Kt) {P : Ideal Zb} (hP : P.IsMaximal)
    (ns : ¬ AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v) {A : Isob a} {c : Cl (ptV a (pt a P hP).v)} (uA : AutomorphicTensorProduct.Unit A)
    (sA : isobaricSupport A (pt a P hP).v = {c}) (cu : Cu c) (dc : dm c = n)
    (stb : tw (lch η (pt a P hP).v) c = c) {K₁ : Fld} [NumberField K₁] (h₁ : a ≤ K₁) (t₁ : FieldTower₃ a K₁)
    (i₁ : Ine P ⊓ Gal a ≤ Gal K₁) {A₁ : Isob K₁} (u₁ : AutomorphicTensorProduct.Unit A₁) (b₁ : WBC h₁ A A₁) {e q : ℕ} {ϑ : G → ℂˣ}
    (ps : IsUnlinkedPrincipalSeriesIsobaric A₁ P (charPowerOrbit n q ϑ)) (tm : Tm Kt P e ϑ) (hq : orderOf (q : ZMod e) = n) (hn : 0 < n)
    (oa : orderOf (GaloisComparison.qq a P : ZMod e) = n) (oa' : orderOf (GaloisComparison.qq a' P : ZMod e) = n) : False := by
  have hd := st.2.2.1
  set μ := lch η (pt a P hP).v with hμ
  have cμ : Continuous μ := BaseChangeAndInduction.continuous_heckeChar_localChar η _
  obtain ⟨i, hi, key⟩ := inertial_character_of_stabilising_twist S B2 hP uA sA cu cμ stb h₁ t₁ i₁ u₁ b₁ ps hn
  have hw' := ka.under_place_point C.le P hP
  have c1 : cN C.le (pt a' P hP).v μ = 1 := (BaseChangeAndInduction.characterCompNorm_eq_one_iff AutomorphicTensorProduct.places C hd hw' cμ).2 ⟨1, MonoidHom.ext fun x => by simp [hμ]⟩
  have top : ∀ g ∈ Ine P ⊓ Gal a', chQ (pt a P hP) μ g = 1 := fun g hg => by
    rw [← galoisChar_compNorm_apply_inertia C.le hP μ hg, c1]
    exact galoisChar_one_apply_inertia (pt a' P hP) hg
  have i0 : i = 0 := ord_i hq tm.2.2.2 (fun g hg => by
    have hg' : g ∈ Ine P ⊓ Gal a' := ⟨hg.1, Gal_anti hle hg.2⟩
    have hga : g ∈ Ine P ⊓ Gal a := ⟨hg.1, Gal_anti C.le hg'.2⟩
    have := key g hga
    rw [top g hg', one_mul] at this
    exact Units.ext this) hi
  subst i0
  have un : ∀ g ∈ Ine P ⊓ Gal a, chQ (pt a P hP) μ g = 1 := fun g hg => by
    have := key g hg
    simp only [pow_zero, pow_one] at this
    exact mul_right_cancel₀ (ϑ g).ne_zero (this.trans (one_mul _).symm)
  have ur := (kb.chQ_inertia_trivial_iff_units (pt a P hP) μ).1 un
  rcases BaseChangeAndInduction.UnitarityOfLifts.place_cases AutomorphicTensorProduct.places C hd (pt a P hP).v (fun v hv => ur v hv) with ⟨e4, -⟩ | ⟨w, ov1, fw, -⟩
  · exact ns ((AutomorphicTensorProduct.places a a' d s σ' η C hd _).2.1.2 e4)
  obtain rfl : (pt a' P hP).v = w := Finset.mem_singleton.1 (ov1 ▸ BaseChangeAndInduction.mem_placesOver₆.2 hw')
  have := hP
  obtain ⟨f', -, hqf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ C.le P
  rw [ka.fd_pt, AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hqf] at fw
  subst fw
  obtain ⟨B, -, b2, -, -, b5⟩ := B2 a a' _ s σ' η C hd u u' _ _ ov1
  have rk := (b2 c cu).2.1
  have bne : B c ≠ 0 := fun z => by
    rw [z] at rk
    simp [BaseChangeAndInduction.rk] at rk
    exact cu.pos.ne rk
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero bne
  have dv : f' ∣ n := ⟨dm b, by rw [← dc]; exact (b5 c cu).2.2 stb b hb⟩
  rw [hqf, Nat.cast_pow, orderOf_pow' _ hd.ne_zero, oa, Nat.gcd_eq_right dv] at oa'
  exact (Nat.div_lt_self hn hd.one_lt).ne oa'

theorem exists_support_singleton_tower (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (t : FieldTower₃ K Kt) (h : K ≤ Kt) (hK : Fd K) {P : Ideal Zb} (hP : P.IsMaximal)
    {e q : ℕ} {ϑ : G → ℂˣ} (tm : Tm Kt P e ϑ) (hq : orderOf (q : ZMod e) = n) (hn : 0 < n)
    (oK : orderOf (GaloisComparison.qq K P : ZMod e) = n) (oT : orderOf (GaloisComparison.qq Kt P : ZMod e) = n)
    {A : Isob K} {c : Cl (ptV K (pt K P hP).v)} (uA : AutomorphicTensorProduct.Unit A) (sA : isobaricSupport A (pt K P hP).v = {c}) (cu : Cu c)
    (dc : dm c = n) (H : ∃ (K₁ : Fld) (_ : NumberField K₁) (h₁ : K ≤ K₁) (A₁ : Isob K₁), FieldTower₃ K K₁ ∧ Ine P ⊓ Gal K ≤ Gal K₁ ∧
      AutomorphicTensorProduct.Unit A₁ ∧ WBC h₁ A A₁ ∧ IsUnlinkedPrincipalSeriesIsobaric A₁ P (charPowerOrbit n q ϑ)) {A' : Isob Kt} (uA' : AutomorphicTensorProduct.Unit A') (b : WBC h A A') :
    ∃ b : Cl (ptV Kt (pt Kt P hP).v), isobaricSupport A' (pt Kt P hP).v = {b} ∧ Cu b ∧ dm b = n := by
  refine da.fieldTower_induction_bottom (Q := fun a _ h => Fd a → orderOf (GaloisComparison.qq a P : ZMod e) = n → ∀ {A : Isob a} {c : Cl (ptV a (pt a P hP).v)},
      AutomorphicTensorProduct.Unit A → isobaricSupport A (pt a P hP).v = {c} → Cu c → dm c = n →
      (∃ (K₁ : Fld) (_ : NumberField K₁) (h₁ : a ≤ K₁) (A₁ : Isob K₁), FieldTower₃ a K₁ ∧ Ine P ⊓ Gal a ≤ Gal K₁ ∧
        AutomorphicTensorProduct.Unit A₁ ∧ WBC h₁ A A₁ ∧ IsUnlinkedPrincipalSeriesIsobaric A₁ P (charPowerOrbit n q ϑ)) → WBC h A A' →
      ∃ b : Cl (ptV Kt (pt Kt P hP).v), isobaricSupport A' (pt Kt P hP).v = {b} ∧ Cu b ∧ dm b = n)
    (fun _ _ A c uA sA cu dc _ b => ?_) (fun a a' _ _ _ _ d s σ η C h st u u' t ih fa oa A c uA sA cu dc H b => ?_)
    t h hK oK uA sA cu dc H b
  · rw [da.weakBaseChange_unique₃ S uA' uA b (da.weakBaseChange_refl _ _)]
    exact ⟨c, sA, cu, dc⟩
  have hd := st.2.2.1
  obtain ⟨K₁, _, h₁, A₁, t₁, i₁, u₁, b₁, ps⟩ := H
  obtain ⟨B₁, uB, bB, -⟩ := S.bc a a' d s σ η C hd u u' A uA
  have := hP
  have oa' : orderOf (GaloisComparison.qq a' P : ZMod e) = n := by
    obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ C.le P
    obtain ⟨f', -, hf'⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
    refine Nat.dvd_antisymm ?_ ?_
    · rw [hf, Nat.cast_pow, ← oa]; exact orderOf_pow_dvd _
    · conv_lhs => rw [← oT]
      rw [hf', Nat.cast_pow]; exact orderOf_pow_dvd _
  have hw := ka.under_place_point C.le P hP
  have key : ∃ c' : Cl (ptV a' (pt a' P hP).v), isobaricSupport B₁ (pt a' P hP).v = {c'} ∧ Cu c' ∧ dm c' = n := by
    by_cases sp : AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v
    · obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hd hw sp
      have tp := (BaseChangeAndInduction.splE_incl hε (BaseChangeAndInduction.fd_split AutomorphicTensorProduct.places C hd hw sp)).symm
      refine ⟨pull ε.symm.toRingHom c, ?_, BaseChangeAndInduction.cuspidal_pull_class tp cu, (BaseChangeAndInduction.rank_pull_class tp c).trans dc⟩
      rw [((S.locS a a' d s σ η C hd u u' A B₁ uA uB).2 bB).1 _ _ ε hε, sA, Multiset.map_singleton]
    · obtain ⟨w, hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd _).1 sp
      obtain rfl : (pt a' P hP).v = w := Finset.mem_singleton.1 (hw' ▸ BaseChangeAndInduction.mem_placesOver₆.2 hw)
      obtain ⟨B, e1, b2, b3, -, -⟩ := B2 a a' d s σ η C hd u u' _ _ hw'
      have ns : tw (lch η (pt a P hP).v) c ≠ c := fun stb =>
        no_stab S B2 C st u u' h hP sp uA sA cu dc stb h₁ t₁ i₁ u₁ b₁ ps tm hq hn oa oa'
      have pd : lch η (pt a P hP).v ^ d = 1 := BaseChangeAndInduction.localCharacter_pow_degree_eq_one AutomorphicTensorProduct.places C hd _
      have i1 := b3 c c cu cu
      have f1 : (Finset.range d).filter (fun j => c = tw (lch η (pt a P hP).v ^ j) c) = {0} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun j hj => ?_⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hd.pos, by rw [pw0, BaseChangeAndInduction.tw_one]⟩
        · obtain ⟨hj, ej⟩ := Finset.mem_filter.1 hj
          by_contra j0
          have cop : j.Coprime d := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hd).2
            fun q => j0 (Nat.eq_zero_of_dvd_of_lt q (Finset.mem_range.1 hj))))
          obtain ⟨r, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hd.one_lt
          refine ns ?_
          have := tw_pow_fix ej.symm r
          rwa [pow_pow_eq_self_of_mul_mod_eq_one pd hr.2] at this
      rw [f1, Finset.card_singleton] at i1
      have rk := (b2 c cu).2.1
      have bne : B c ≠ 0 := fun z => by
        rw [z] at rk
        simp [BaseChangeAndInduction.rk] at rk
        exact cu.pos.ne rk
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero bne
      have c1 : Multiset.card (B c) = 1 := by
        have := card_le_inner_self (B c)
        have p := Multiset.card_pos.2 bne
        omega
      obtain ⟨b', hb'⟩ := Multiset.card_eq_one.1 c1
      refine ⟨b', ?_, (b2 c cu).1 _ (by rw [hb']; simp), ?_⟩
      · rw [e1 A B₁ uA uB bB, sA, Multiset.singleton_bind, hb']
      · rw [hb'] at rk
        simpa [BaseChangeAndInduction.rk, dc] using rk
  obtain ⟨c', sB, cu', dc'⟩ := key
  have fK₁ := (ke.fieldTower_isUnramifiedCMField_and_le t₁ fa).1
  have ts : FieldTower₃ a a' := Relation.ReflTransGen.single ⟨d, st⟩
  have t₂ : FieldTower₃ K₁ (K₁ ⊔ a') := ke.fieldTower_sup_of_towers fa ts t₁
  have t₃ : FieldTower₃ a' (K₁ ⊔ a') := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers fa t₁ ts
  have := da.nf (ke.fieldTower_isUnramifiedCMField_and_le t₂ fK₁).1
  obtain ⟨A₂, u₂, b₂⟩ := da.exists_weakBaseChange_of_fieldTower S t₂ le_sup_left A₁ u₁
  obtain ⟨B₂, uB₂, bB₂⟩ := da.exists_weakBaseChange_of_fieldTower S t₃ le_sup_right B₁ uB
  obtain rfl := da.weakBaseChange_unique₃ S u₂ uB₂ (da.weakBaseChange_trans S b₁ b₂) (da.weakBaseChange_trans S bB bB₂)
  obtain ⟨A₃, u₃, b₃⟩ := da.exists_weakBaseChange_of_fieldTower S t h B₁ uB
  obtain rfl := da.weakBaseChange_unique₃ S uA' u₃ b (da.weakBaseChange_trans S bB b₃)
  exact ih st.2.1 oa' uB sB cu' dc' ⟨_, inferInstance, le_sup_right, A₂, t₃, fun g hg =>
    mem_Gal_sup.2 ⟨i₁ ⟨hg.1, Gal_anti C.le hg.2⟩, hg.2⟩, u₂, bB₂, kb2.psi_up S B2 t₂ le_sup_left u₁ u₂ b₂ ps⟩ b₃
end PolarisedDeformation.hv
end
end
