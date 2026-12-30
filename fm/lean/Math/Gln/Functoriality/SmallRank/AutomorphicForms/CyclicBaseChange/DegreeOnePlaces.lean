import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExactLiftsOfSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.SplitIsomorphisms
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SplitPlaceTransport
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem localNorm_map_localIso {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (c : (ptV k v).Kˣ) :
    LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h (Units.map e.toRingHom.toMonoidHom c) = c := by
  letI := (incl h).toAlgebra
  refine Units.ext ?_
  have hf : WeilDeligneTheory.F.Ex (algebraMap k k') e.toRingHom := hs
  have e0 : ((LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h (Units.map e.toRingHom.toMonoidHom c) : (ptV k v).Kˣ) : (ptV k v).K) =
      (letI := e.toRingHom.toAlgebra; Algebra.norm (ptV k v).K (e c.val : (ptV k' w).K)) := by
    refine (congrFun (congrArg DFunLike.coe (localNorm_eq hf)) _)
  rw [e0]
  letI := e.toRingHom.toAlgebra
  have hb : Function.Bijective (algebraMap (ptV k v).K (ptV k' w).K) := e.bijective
  have hr : Module.finrank (ptV k v).K (ptV k' w).K = 1 :=
    ((LinearEquiv.ofBijective (Algebra.linearMap _ _) hb).finrank_eq).symm.trans (Module.finrank_self _)
  have := Algebra.norm_algebraMap (R := (ptV k v).K) (S := (ptV k' w).K) c.val
  rw [hr, pow_one] at this
  exact this
theorem residueDegree_eq_one_of_localIso {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) : fd h w = 1 := by
  have hw := placeUnder_eq_of_splE hs
  obtain ⟨π, hπ⟩ := E.F.ex_pi (K := k') w
  obtain ⟨c, hc⟩ : ∃ c : (ptV k v).Kˣ, Units.map e.toRingHom.toMonoidHom c = π :=
    ⟨Units.map e.symm.toRingHom.toMonoidHom π, Units.ext (by simp)⟩
  have e1 := valuation_localNorm hw π
  have e2 : E.F.od c = 1 := by rw [← QuadraticCharacterInduction.od_map_eq_of_SplE hs hw c, hc]; exact hπ
  rw [← hc, localNorm_map_localIso hs, QuadraticCharacterInduction.od_map_eq_of_SplE hs hw, e2] at e1
  simpa using e1.symm
end BaseChangeAndInduction.SplitPlaceTransport
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SplitPlaceTransport
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
theorem sub_map {α β : Type*} (f : α → β) (Z : Multiset α) : ∀ s : Multiset β, s ≤ Z.map f → ∃ Z' ≤ Z, s = Z'.map f := by
  induction Z using Multiset.induction_on with
  | empty => intro s h; exact ⟨0, le_refl _, by simpa using h⟩
  | cons a Z ih =>
    intro s h
    rw [Multiset.map_cons] at h
    by_cases hm : f a ∈ s
    · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hm
      obtain ⟨Z', h1, h2⟩ := ih t ((Multiset.cons_le_cons_iff _).1 h)
      exact ⟨a ::ₘ Z', (Multiset.cons_le_cons_iff _).2 h1, by rw [Multiset.map_cons, h2]⟩
    · obtain ⟨Z', h1, h2⟩ := ih s ((Multiset.le_cons_of_notMem hm).1 h)
      exact ⟨Z', h1.trans (Multiset.le_cons_self _ _), h2⟩
variable {K : Fld} [NumberField K]
theorem sph_of_le (hG : Glob) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) {Z : Multiset ℂ}
    (hZ : ∀ z ∈ Z, |z.re| < 1 / 2) (hs : supp (localComponentClass π v) ≤ Z.map fun z => ch (nu _ z)) : (π.loc v).Sph := by
  obtain ⟨Z', h1, h2⟩ := sub_map _ Z _ hs
  have hZ' : ∀ z ∈ Z', |z.re| < 1 / 2 := fun z hz => hZ z (Multiset.mem_of_le h1 hz)
  have sp : ∀ z ∈ Z', ∀ z' ∈ Z', |(z - z').re| < 1 := fun z hz z' hz' =>
    UnitarityOfLifts.spread Z' hZ' id (fun _ _ => Or.inl rfl) z (by simpa using hz) z' (by simpa using hz')
  exact ((hG K n π v hn).2.2.2.2.2.2.2.2.2.2.1 Z' h2 sp).1
theorem mem_sph (hG : Glob) {A : Isob K} {v : AutomorphicTensorProduct.Pl K} {Z : Multiset ℂ} (hZ : ∀ z ∈ Z, |z.re| < 1 / 2)
    (hs : isobaricSupport A v = Z.map fun z => ch (nu _ z)) : ∀ π ∈ A, (π.f.loc v).Sph := fun π hπ =>
  sph_of_le hG π.f π.2 v hZ (hs ▸ Multiset.le_bind A hπ)
theorem exists_exponents_isobaricSatake_isobaricSupport (hG : Glob) (hE : LocalExponentBounds) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) : AutomorphicTensorProduct.Unit A → (∀ π ∈ A, (π.f.loc v).Sph) →
    ∃ Y : Multiset ℂ, satI A v = Y.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ isobaricSupport A v = Y.map fun z => ch (nu _ z) := by
  induction A using Multiset.induction_on with
  | empty => exact fun _ _ => ⟨0, rfl, rfl⟩
  | cons π A ih =>
    intro uA hs
    obtain ⟨Y, h1, h2⟩ := ih (fun a ha => uA a (Multiset.mem_cons_of_mem ha)) fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    obtain ⟨Y', g1, g2, -⟩ := UnitarityOfLifts.exists_satake_exponents_lt_half hG hE π.f π.2 (uA π (Multiset.mem_cons_self _ _)) v (hs π (Multiset.mem_cons_self _ _))
    refine ⟨Y' + Y, ?_, ?_⟩
    · rw [Multiset.map_add, ← g1, ← h1]; simp [satI, Multiset.cons_bind]
    · rw [Multiset.map_add, ← g2, ← h2]; simp [isobaricSupport, Multiset.cons_bind]
theorem sat_of_sup (hG : Glob) (hE : LocalExponentBounds) {A : Isob K} (uA : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl K} {Z : Multiset ℂ}
    (hZ : ∀ z ∈ Z, |z.re| < 1 / 2) (hs : isobaricSupport A v = Z.map fun z => ch (nu _ z)) :
    satI A v = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  obtain ⟨Y, h1, h2⟩ := exists_exponents_isobaricSatake_isobaricSupport hG hE A v uA (mem_sph hG hZ hs)
  rw [h1]
  exact CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq (x := ptV K v) (h2.symm.trans hs)
theorem cpow_fd {q : ℝ} (hq : 0 < q) (f : ℕ) (z : ℂ) : (((q ^ f : ℝ)) : ℂ) ^ (-z) = ((q : ℂ) ^ (-z)) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_succ, ← ih, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) hq.le]
variable {k k' k'' : Fld} [NumberField k] [NumberField k'] [NumberField k'']
theorem pull_nu {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (z : ℂ) : pull e.symm.toRingHom (ch (nu (ptV k v) z)) = ch (nu (ptV k' w) z) := by
  rw [pull_character_class, nu_pull (splE_incl hs (residueDegree_eq_one_of_localIso hs)).symm]
theorem localIso_symm_trans_of_comp {f : k →+* k'} {g : k' →+* k''} {u : AutomorphicTensorProduct.Pl k} {v : AutomorphicTensorProduct.Pl k'} {w : AutomorphicTensorProduct.Pl k''}
    {e0 : (ptV k u).K ≃+* (ptV k' v).K} {E : (ptV k u).K ≃+* (ptV k'' w).K} (h0 : IsSplitCompletionIso f u v e0) (hE : IsSplitCompletionIso (g.comp f) u w E)
    (ov : WeilDeligneTheory.F.PlaceLiesOverAlong₂ g v w) : IsSplitCompletionIso g v w (e0.symm.trans E) := by
  obtain ⟨F, hF⟩ := ov.ex
  have h1 : F.comp e0.toRingHom = E.toRingHom := (WeilDeligneTheory.F.Ex.comp hF h0).uniq hE
  have h2 : (e0.symm.trans E).toRingHom = F := by
    refine RingHom.ext fun x => ?_
    have h3 : F (e0 (e0.symm x)) = E (e0.symm x) := RingHom.congr_fun h1 (e0.symm x)
    rw [e0.apply_symm_apply] at h3
    exact h3.symm
  unfold IsSplitCompletionIso
  rw [h2]; exact hF
end BaseChangeAndInduction.SplitPlaceTransport
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SplitPlaceTransport
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' k1 k1' : Fld} [NumberField k] [NumberField k'] [NumberField k1] [NumberField k1']
def Zs (a : CF k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := Classical.epsilon fun Z : Multiset ℂ =>
  sat (a.f.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass a.f v) = (Z.map fun z => ch (nu _ z)) ∧
    ∀ z ∈ Z, |z.re| < 1 / 2
theorem sphericalExponents_spec (hG : Glob) (hE : LocalExponentBounds) (a : CF k) (ua : a.f.Unitary) (v : AutomorphicTensorProduct.Pl k) (hs : (a.f.loc v).Sph) :
    sat (a.f.loc v) = (Zs a v).map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass a.f v) = ((Zs a v).map fun z => ch (nu _ z)) ∧
      ∀ z ∈ Zs a v, |z.re| < 1 / 2 :=
  Classical.epsilon_spec (p := fun Z : Multiset ℂ => sat (a.f.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
    supp (localComponentClass a.f v) = (Z.map fun z => ch (nu _ z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2) (UnitarityOfLifts.exists_satake_exponents_lt_half hG hE a.f a.2 ua v hs)
def BaseChangeExpectedSupport (h : k ≤ k') (a : CF k) (w : AutomorphicTensorProduct.Pl k') : Multiset (Cl (ptV k' w)) :=
  if H : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e then (supp (localComponentClass a.f (und h w))).map (pull H.choose.symm.toRingHom)
  else (Zs a (und h w)).map fun z => ch (nu _ z)
theorem baseChangeExpectedSupport_of_localIso {h : k ≤ k'} (a : CF k) {w : AutomorphicTensorProduct.Pl k'} {e} (he : IsSplitCompletionIso (incl h) (und h w) w e) :
    BaseChangeExpectedSupport h a w = (supp (localComponentClass a.f (und h w))).map (pull e.symm.toRingHom) := by
  have H : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e := ⟨e, he⟩
  rw [BaseChangeExpectedSupport, dif_pos H, isSplitCompletionIso_unique H.choose_spec he]
theorem baseChangeExpectedSupport_of_spherical (hG : Glob) (hE : LocalExponentBounds) {h : k ≤ k'} (a : CF k) (ua : a.f.Unitary) (w : AutomorphicTensorProduct.Pl k')
    (hs : (a.f.loc (und h w)).Sph) : BaseChangeExpectedSupport h a w = (Zs a (und h w)).map fun z => ch (nu _ z) := by
  by_cases H : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e
  · obtain ⟨e, he⟩ := H
    rw [baseChangeExpectedSupport_of_localIso a he, (sphericalExponents_spec hG hE a ua _ hs).2.1, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pull_nu he z
  · rw [BaseChangeExpectedSupport, dif_neg H]
theorem incl_comm (h1 : k ≤ k1) (h3 : k1 ≤ k1') (h : k ≤ k') (h2 : k' ≤ k1') :
    (incl h3).comp (incl h1) = (incl h2).comp (incl h) := rfl
theorem principalSeries_map_unramifiedCharClass {x : Pt} (Z : Multiset ℂ) : PS (Z.map fun z => ch (nu x z)) := fun a ha => by
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha
  exact dim_charClass (nu_cont z)
variable {d : ℕ} {s s1 s2 s3 : G} {σ : k' ≃+* k'} {σ1 : k1 ≃+* k1} {σ2 σ3 : k1' ≃+* k1'} {η : Hecke k} {η1 : Hecke k}
  {η2 : Hecke k'} {η3 : Hecke k1}
theorem exact_step (hPl : AutomorphicTensorProduct.Places) (hL : WeakLiftNonSplitProperties) (hG : Glob) (hE : LocalExponentBounds) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (C1 : CycExt k k1 2 s1 σ1 η1) (C2 : CycExt k' k1' 2 s2 σ2 η2) (C3 : CycExt k1 k1' d s3 σ3 η3)
    (a : CF k) (ua : a.f.Unitary) {A0 : Isob k1} {A1 : Isob k1'} (uA0 : AutomorphicTensorProduct.Unit A0) (uA1 : AutomorphicTensorProduct.Unit A1)
    (wA1 : WBC C3.le A0 A1) (x0 : IsExactAtSplitPlaces C1.le {a} A0) (x1 : IsExactAtSplitPlaces C3.le A0 A1) {w : AutomorphicTensorProduct.Pl k'}
    (hw : (∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e) ∨ (a.f.loc (und C.le w)).Sph) (hs1 : SplitIn C1.le (und C.le w))
    {w1 : AutomorphicTensorProduct.Pl k1'} {e1} (he1 : IsSplitCompletionIso (incl C2.le) w w1 e1) :
    isobaricSupport A1 w1 = (BaseChangeExpectedSupport C.le a w).map (pull e1.symm.toRingHom) := by
  have hw1 : und C2.le w1 = w := placeUnder_eq_of_splE he1
  have hv1 : und C1.le (und C3.le w1) = und C.le w := by
    rw [← placeUnder_trans₂ C1.le C3.le w1, ← hw1, ← placeUnder_trans₂ C.le C2.le w1]
  obtain ⟨e0, he0⟩ : ∃ e0, IsSplitCompletionIso (incl C1.le) (und C.le w) (und C3.le w1) e0 :=
    (((hPl k k1 2 s1 σ1 η1 C1 Nat.prime_two (und C.le w)).2.2.2.2.2.1 _ hv1).2.2.2 hs1).2
  by_cases hex : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e
  · obtain ⟨e, he⟩ := hex
    have hE' : IsSplitCompletionIso ((incl C3.le).comp (incl C1.le)) (und C.le w) w1 (e.trans e1) := by
      rw [incl_comm C1.le C3.le C.le C2.le]; exact isSplitCompletionIso_comp he he1
    have hov : WeilDeligneTheory.F.PlaceLiesOverAlong₂ (incl C3.le) (und C3.le w1) w1 := (placeUnder_eq_iff_comap₂.1 rfl).symm
    have h3 := localIso_symm_trans_of_comp he0 hE' hov
    rw [x1 _ w1 _ h3, x0 _ _ e0 he0, baseChangeExpectedSupport_of_localIso a he, CuspFormLocalComponents₂.isobaricSupport_singleton₅, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ?_
    show pull _ (pull _ c) = pull _ (pull _ c)
    rw [pull_pull, pull_pull]
    congr 1
    refine RingHom.ext fun x => ?_
    show e0.symm ((e0.symm.trans (e.trans e1)).symm x) = e.symm (e1.symm x)
    simp
  · have hs : (a.f.loc (und C.le w)).Sph := hw.resolve_left hex
    obtain ⟨-, z2, z3⟩ := sphericalExponents_spec hG hE a ua _ hs
    have s0 : isobaricSupport A0 (und C3.le w1) = (Zs a (und C.le w)).map fun z => ch (nu _ z) := by
      rw [x0 _ _ e0 he0, CuspFormLocalComponents₂.isobaricSupport_singleton₅, z2, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => pull_nu he0 z
    have rhs : (BaseChangeExpectedSupport C.le a w).map (pull e1.symm.toRingHom) = (Zs a (und C.le w)).map fun z => ch (nu _ z) := by
      rw [baseChangeExpectedSupport_of_spherical hG hE a ua w hs, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => pull_nu he1 z
    rw [rhs]
    have p3 := hPl k1 k1' d s3 σ3 η3 C3 hd (und C3.le w1)
    by_cases hsp : SplitIn C3.le (und C3.le w1)
    · obtain ⟨e3, he3⟩ := ((p3.2.2.2.2.2.1 w1 rfl).2.2.2 hsp).2
      rw [x1 _ w1 e3 he3, s0, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => pull_nu he3 z
    · obtain ⟨w', hw'⟩ := p3.2.2.1.1 hsp
      have : w1 ∈ ov C3.le (und C3.le w1) := mem_placesOver₆.2 rfl
      rw [hw', Finset.mem_singleton] at this
      rw [← this] at hw'
      obtain ⟨X, -, hX1, hX2⟩ := ((hL k1 k1' d s3 σ3 η3 C3 hd _ w1 hw').1 A0 A1 uA0 uA1 wA1).1 (s0 ▸ principalSeries_map_unramifiedCharClass _)
      have hX : X = (Zs a (und C.le w)).map fun z => nu _ z := by
        refine Multiset.map_injective (charClass_injective (x := ptV k1 (und C3.le w1))) ?_
        rw [← hX1, s0, Multiset.map_map]; rfl
      rw [hX2, hX, Multiset.map_map]
      exact Multiset.map_congr rfl fun z _ => by
        show ch (cN C3.le w1 (nu _ z)) = _
        rw [characterCompNorm_nu rfl]
end BaseChangeAndInduction.SplitPlaceTransport
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SplitPlaceTransport
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem hasBaseChange_of_forall_mem (hW : WeakLiftFormalProperties) (h : k ≤ k') (A : Isob k) : (∀ a ∈ A, HasBaseChange h {a}) → HasBaseChange h A := by
  induction A using Multiset.induction_on with
  | empty => exact fun _ => ⟨0, TwistActionPoleCount.unit_zero', TwistActionPoleCount.weakBaseChange_zero₃ h, TwistActionPoleCount.exactBaseChange_zero h⟩
  | cons a A ih =>
    intro hc
    obtain ⟨B1, u1, w1, e1⟩ := hc a (Multiset.mem_cons_self a A)
    obtain ⟨B2, u2, w2, e2⟩ := ih fun b hb => hc b (Multiset.mem_cons_of_mem hb)
    refine ⟨B1 + B2, CuspFormLocalComponents₂.unit_add u1 u2, ?_, ?_⟩
    · have := ((hW k k' h {a} A B1 B2).2 w1).1 w2
      rwa [Multiset.singleton_add] at this
    · have := TwistActionPoleCount.exactBaseChange_add e1 e2
      rwa [Multiset.singleton_add] at this
theorem final_step (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ k') (a : CF k) (ua : a.f.Unitary) {A' : Isob k'} (uA' : AutomorphicTensorProduct.Unit A')
    (hD : ∀ w, ((∃ e, IsSplitCompletionIso (incl h) (und h w) w e) ∨ (a.f.loc (und h w)).Sph) → isobaricSupport A' w = BaseChangeExpectedSupport h a w) :
    HasBaseChange h {a} := by
  refine ⟨A', uA', ?_, fun v w e he => ?_⟩
  · filter_upwards [eventually_placeUnder (h := h) (CuspFormLocalComponents₂.sph_ae a.f)] with w hs
    obtain ⟨z1, z2, z3⟩ := sphericalExponents_spec hG hE a ua _ hs
    have e1 : isobaricSupport A' w = (Zs a (und h w)).map fun z => ch (nu _ z) := by
      rw [hD w (Or.inr hs), baseChangeExpectedSupport_of_spherical hG hE a ua w hs]
    rw [sat_of_sup hG hE uA' z3 e1]
    have e2 : satI {a} (und h w) = sat (a.f.loc (und h w)) := Multiset.singleton_bind _ _
    rw [e2, z1, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show (SymplecticTransfer.qv w : ℂ) ^ (-z) = ((SymplecticTransfer.qv (und h w) : ℂ) ^ (-z)) ^ fd h w
    rw [qv_eq_qv_placeUnder_pow_residueDegree h w, cpow_fd (SymplecticTransfer.residueCard_pos₃ _)]
  · have hw := placeUnder_eq_of_splE he
    subst hw
    rw [hD w (Or.inl ⟨e, he⟩), baseChangeExpectedSupport_of_localIso a he, CuspFormLocalComponents₂.isobaricSupport_singleton₅]
theorem bcc (hAI : AIc) (hB0 : BC0) (hF : CyclicLiftsFromCuspidalCase) (hP : PatchI) (hQ : QEx) (hL : WeakLiftNonSplitProperties) (hW : WeakLiftFormalProperties) (hG : Glob) (hE : LocalExponentBounds)
    (hPl : AutomorphicTensorProduct.Places) (hSF : AutomorphicTensorProduct.SplitF) : BCc := by
  intro k k' _ _ d s σ η C hd _ _ uk uk' a ua
  have ev : ∀ᶠ v in cofinite, (a.f.loc v).Sph := CuspFormLocalComponents₂.sph_ae a.f
  let Bad : Finset (AutomorphicTensorProduct.Pl k) := (Filter.eventually_cofinite.1 ev).toFinset
  have hBad : ∀ v, v ∉ Bad → (a.f.loc v).Sph := fun v hv => by
    by_contra hc; exact hv ((Set.Finite.mem_toFinset _).2 hc)
  let Gs : Set (AutomorphicTensorProduct.Pl k') := {w | (∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e) ∨ (a.f.loc (und C.le w)).Sph}
  let t : AutomorphicTensorProduct.Pl k' → Multiset ℂ := fun w => (satI {a} (und C.le w)).map (· ^ fd C.le w)
  obtain ⟨A', uA', hA'⟩ := hP k' Gs (BaseChangeExpectedSupport C.le a) t fun B => by
    obtain ⟨k1, k1', _, _, _, _, s1, σ1, η1, C1, s2, σ2, η2, C2, s3, σ3, η3, C3, u1, u1', st1, st2, sp1, sp2, sp3⟩ :=
      hQ k k' d s σ η C hd uk uk' (B.image (und C.le) ∪ Bad)
    have ai1 : ∀ b : CF k1, b.f.Unitary → HasAutomorphicInduction C1.le {b} := hAI k k1 2 s1 σ1 η1 C1 Nat.prime_two uk u1
    have ai2 : ∀ b : CF k1', b.f.Unitary → HasAutomorphicInduction C2.le {b} := hAI k' k1' 2 s2 σ2 η2 C2 Nat.prime_two uk' u1'
    have ai3 : ∀ b : CF k1', b.f.Unitary → HasAutomorphicInduction C3.le {b} := hAI k1 k1' d s3 σ3 η3 C3 hd u1 u1'
    have bc2 : ∀ b : CF k', b.f.Unitary → HasBaseChange C2.le {b} := fun b ub =>
      hB0 k' k1' 2 s2 σ2 η2 C2 Nat.prime_two uk' u1' ai2 b ub fun v hv => Or.inl (st2 v hv)
    obtain ⟨A0, uA0, wA0, x0⟩ := hB0 k k1 2 s1 σ1 η1 C1 Nat.prime_two uk u1 ai1 a ua fun v hv => Or.inl (st1 v hv)
    have hyp : ∀ v1 : AutomorphicTensorProduct.Pl k1, Split v1 ∨ ∀ π ∈ A0, (π.f.loc v1).Sph := fun v1 => by
      by_cases hs : Split v1
      · exact Or.inl hs
      · refine Or.inr ?_
        have n1 : und C1.le v1 ∉ B.image (und C.le) ∪ Bad := fun hm => hs (sp2 v1 hm)
        have hsph := hBad _ fun hm => n1 (Finset.mem_union_right _ hm)
        have n2 : ¬ Split (und C1.le v1) := fun h' => hs ((hSF k k1 k1 C1.le le_rfl).2.2.2.2.2.2 v1 h')
        have n3 : SplitIn C1.le (und C1.le v1) := by_contra fun h' => n2 (st1 _ h')
        obtain ⟨e0, he0⟩ := (((hPl k k1 2 s1 σ1 η1 C1 Nat.prime_two (und C1.le v1)).2.2.2.2.2.1 v1 rfl).2.2.2 n3).2
        obtain ⟨-, z2, z3⟩ := sphericalExponents_spec hG hE a ua _ hsph
        refine mem_sph hG z3 ?_
        rw [x0 _ _ e0 he0, CuspFormLocalComponents₂.isobaricSupport_singleton₅, z2, Multiset.map_map]
        exact Multiset.map_congr rfl fun z _ => pull_nu he0 z
    obtain ⟨A1, uA1, wA1, x1⟩ := hasBaseChange_of_forall_mem hW C3.le A0 fun π hπ =>
      hB0 k1 k1' d s3 σ3 η3 C3 hd u1 u1' ai3 π (uA0 π hπ) fun v1 _ =>
        (hyp v1).imp id fun h' => h' π hπ
    refine ⟨k1', inferInstance, s2, σ2, η2, C2, A1, hF k' k1' 2 s2 σ2 η2 C2 Nat.prime_two ai2 bc2,
      TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp hW C2.le bc2, uA1, ?_, fun w hB hGw => ?_⟩
    · have tr := ((hW k k1 C1.le {a} {a} A0 A0).2 wA0).2.2.2.2.2 k1' C3.le A1 wA1
      filter_upwards [tr] with w1 h1
      refine h1.trans ?_
      change (satI {a} (und (C.le.trans C2.le) w1)).map (· ^ fd (C.le.trans C2.le) w1) =
        ((satI {a} (und C.le (und C2.le w1))).map (· ^ fd C.le (und C2.le w1))).map (· ^ fd C2.le w1)
      rw [placeUnder_trans₂ C.le C2.le w1, fd_trans C.le C2.le w1, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => pow_mul _ _ _
    · have hv : und C.le w ∈ B.image (und C.le) ∪ Bad := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB)
      exact ⟨sp3 w hv, fun w1 e1 he1 => exact_step hPl hL hG hE C hd C1 C2 C3 a ua uA0 uA1 wA1 x0 x1 hGw (sp1 _ hv) he1⟩
  exact final_step hG hE C.le a ua uA' hA'
end BaseChangeAndInduction.SplitPlaceTransport
end
end
section
namespace BaseChangeAndInduction
theorem bcc (hAI : AIc) (hB0 : BC0) (hF : CyclicLiftsFromCuspidalCase) (hP : PatchI) (hQ : QEx) (hL : WeakLiftNonSplitProperties) (hW : WeakLiftFormalProperties) (hG : Glob) (hE : LocalExponentBounds)
    (hPl : AutomorphicTensorProduct.Places) (hSF : AutomorphicTensorProduct.SplitF) : BCc :=
  SplitPlaceTransport.bcc hAI hB0 hF hP hQ hL hW hG hE hPl hSF
end BaseChangeAndInduction
end
