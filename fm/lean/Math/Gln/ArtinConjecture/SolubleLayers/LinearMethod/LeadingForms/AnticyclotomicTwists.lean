import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Layers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Tower
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Lines Expansion Lead.Groups
open Lead (full)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {O O' ι : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] {L B : D.Layer} {Q Q' : Finset D.Probe} {S S' : LagrangianBundles.Lev D} {w : Place p} {Z : Set (Place p)}

variable (D) in
def AllGood (T : Set (Place p)) : Prop := ∀ w ∈ T, w ∉ pPlaces p → D.Good w

theorem AllGood.union {Y} (h : AllGood D Z) (k : AllGood D Y) : AllGood D (Z ∪ Y) := fun w => Or.rec (h w) (k w)
theorem allGood_lev (S : LagrangianBundles.Lev D) : AllGood D S.S := fun w m n => (S.good w m n).1
theorem AllGood.probe (h : AllGood D Z) (q : D.Probe) : q.w ∉ Z := fun m => q.not_good (h _ m q.notMem_pPlaces)
theorem AllGood.marked (h : AllGood D Z) (q : D.Probe) (g) : (L.marked q g).w ∉ Z := fun m =>
  q.not_good ((D.good_smul (D.K_le_F (L.lift g).2)).1 (h _ m (by simpa [R.Setting.Layer.marked] using q.notMem_pPlaces)))

theorem exists_level_unramifiedOutside_allGood (L : D.Layer) : ∃ T : KuriharaNumbers.KuriharaLevel D.K, D.pR ⊆ T.S ∧ UnramOutside D.K L.U T.S ∧ AllGood D T.S := by
  obtain ⟨T, hT, uT⟩ := L.U.exists_level
  refine ⟨⟨D.pR ∪ {w ∈ T | D.Good w}, D.isGoodModulus_basePlaces.toIsLevel.union
    ⟨fun g hg w hw => ⟨hT.stable g trivial w hw.1, (D.good_smul (D.K_le_F hg)).2 hw.2⟩, hT.finite.subset (Set.image_mono fun _ h => h.1)⟩⟩,
    Set.subset_union_left, fun w hw g hg => ?_, .union D.isGoodModulus_basePlaces.good fun _ m _ => m.2⟩
  by_cases h : w ∈ T
  exacts [L.unram w (fun a => hw (.inl (.inl a))) (fun a => hw (.inr ⟨h, a⟩)) hg, uT w h hg.1]

variable (X S) in
theorem transcendental_frob (g : D.Good w) {φ : D.GK} (h : w.IsFrob D.K φ) : Transcendental X.Λ (Iwasawa.of X.Λ (D.toT S.S φ)) := by
  rintro ⟨P, ne, z⟩
  obtain ⟨P', e, n⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 1
  rw [e, map_mul, map_pow] at z
  refine mul_ne_zero (pow_ne_zero _ fun z => ((D.good_iff g.1 h).1 g).2 ?_) (fun z => n (Polynomial.dvd_iff_isRoot.2 ?_)) z
  · have : D.toT S.S φ = 1 := Iwasawa.of_injective (p := p) (A := X.Λ) (by simpa [sub_eq_zero] using z)
    simpa using congrArg (D.TorusToGamma S.level.pPlaces_subset) this
  · simpa [← Polynomial.aeval_algHom_apply] using congrArg (Iwasawa.aug X.Λ _) z

section
variable {U : LimitField p} [D.B.Over U.toSubgroup] (hU : U ≤ D.K) {T T' : KuriharaNumbers.KuriharaLevel U} (h : S.S ⊆ T.S) (H : Place p → Polynomial X.Λ)

theorem toTorus_toCl₂ {Y} (h : Y ⊆ Z) (g : U.toSubgroup) : D.toTorus hU h (toCl _ Z g) = D.toT Y ⟨g, hU g.2⟩ := by
  rw [← cl_coe, D.toTorus_cl _ _ g.2]

theorem isHom_anti : (Fam.edge D.B U T.S).IsHom S.edge (D.toTorus hU h) := Lead.isHom_of D.B hU _ fun _ _ g _ => toTorus_toCl₂ hU h g

variable (X T) in
abbrev antiTw : KuriharaNumbers.BoundaryTwist D.B U X.Λ (S.edge.𝔸 X.Λ) := ⟨T, Edge.map (isHom_anti hU h) (.id _)⟩

theorem anticyclotomicTwist_iwasawa_apply (a) : (antiTw X hU T h).iwasawaTwist a = algebraMap _ _ (Iwasawa.push X.Λ (D.toTorus hU h) a) :=
  (Edge.map_algebraMap (isHom_anti hU h) _ a).trans (by rw [Iwasawa.mapCoeff_id])

theorem anti_coef (a) : (antiTw X hU T h).coef a = algebraMap (Iwasawa X.Λ (D.T S.S)) _ (algebraMap _ _ a) :=
  (anticyclotomicTwist_iwasawa_apply hU h _).trans (by rw [AlgHom.commutes])

theorem anticyclotomicTwist_character_apply {g} (m : g ∈ U) : (antiTw X hU T h).ch g = algebraMap _ _ (Iwasawa.of X.Λ (D.toT S.S ⟨g, hU m⟩)) :=
  (anticyclotomicTwist_iwasawa_apply hU h _).trans (by rw [Iwasawa.push_of, D.toTorus_cl _ _ m])

theorem tw_eq {G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
    {E : Edge p G} {E' : Edge p G'} {φ ψ χ} (a : (Fam.edge D.B U T.S).IsHom E φ) (b : E.IsHom E' ψ) (c : (Fam.edge D.B U T.S).IsHom E' χ)
    (e : ∀ g, ψ (φ (toCl _ _ g)) = χ (toCl _ _ g)) :
    KuriharaNumbers.BoundaryTwist.mk T ((Edge.map b (.id X.Λ)).comp (Edge.map a (.id X.Λ))) = ⟨T, Edge.map c (.id X.Λ)⟩ :=
  congrArg _ (RingHom.ext (Lead.map_map a b c ((toCl_surjective _ _).forall.2 e)))

theorem anti_raise (l : T ≤ T') : (antiTw X hU T h).raise l = antiTw X hU T' (h.trans l) :=
  tw_eq (Fam.isHom_map D.B le_rfl (show T.S ⊆ T'.S from l)) (isHom_anti hU h) (isHom_anti hU (h.trans l)) fun g => by
    simp only [← cl_coe, System.map_cl, D.toTorus_cl hU _ g.2]

theorem anti_res {U' : LimitField p} [D.B.Over U'.toSubgroup] (l : U' ≤ U) : (antiTw X hU T h).res l = antiTw X (l.trans hU) (T.res l) h :=
  tw_eq (T := T.res l) (Fam.isHom_map D.B l (show T.S ⊆ (T.res l).S from subset_rfl)) (isHom_anti hU h) (isHom_anti (T := T.res l) (l.trans hU) h) fun g => by
    refine Eq.trans ?_ (toTorus_toCl₂ (l.trans hU) h g).symm
    rw [← cl_coe, Cl.map_cl _ _ g.2, D.toTorus_cl hU _ (l g.2)]

theorem anti_map (l : S' ≤ S) : (antiTw X hU T h).map (LagrangianBundles.Lev.res X.Λ l) = antiTw X hU T (subset_trans (b := S.S) l h) :=
  tw_eq (isHom_anti hU h) (LagrangianBundles.Lev.isHom l) (isHom_anti hU (subset_trans (b := S.S) l h)) fun g => by
    rw [toTorus_toCl₂, toTorus_toCl₂]; exact Tor.map_toTor ..

variable (S) in
def torusEulerFactor (Z : Set (Place p)) : Iwasawa X.Λ (D.T S.S) := Iwasawa.push X.Λ (D.toTorus hU subset_rfl) ((Lead.zero U H).eul S.S Z)

theorem torusEulerFactor_eq_push {Y} (h : S.S ⊆ Y) (k : IsPrimeSet U.toSubgroup Z) : torusEulerFactor S hU H Z = Iwasawa.push X.Λ (D.toTorus hU h) ((Lead.zero U H).eul Y Z) := by
  rw [torusEulerFactor, ← System.lower_eul _ h k]; simp only [R.Setting.toTorus, ← Iwasawa.push_push, System.push_push_map]

theorem anti_eul (θ : KuriharaNumbers.Sys D.B U X.Λ) (k : IsPrimeSet U.toSubgroup Z) : θ.eul (antiTw X hU T h) Z = algebraMap _ _ (torusEulerFactor S hU θ.H Z) := by
  rw [torusEulerFactor_eq_push hU _ h k]; exact anticyclotomicTwist_iwasawa_apply hU h _

theorem torusEulerFactor_mem (N : Submonoid (Iwasawa X.Λ (D.T S.S))) (n : ∀ w ∈ Z, w ∉ S.S)
    (k : ∀ w ∈ Z, ∀ φ : D.GK, w.IsFrob D.K φ → ∀ f ≠ 0, (H w).aeval (Iwasawa.of X.Λ (D.toT S.S φ) ^ (f : ℕ)) ∈ N) : torusEulerFactor S hU H Z ∈ N :=
  (Lead.zero U H).eul_mem (N.comap (Iwasawa.push X.Λ (D.toTorus hU subset_rfl))) fun w m φ hφ => by
    obtain ⟨ψ, hψ⟩ : ∃ ψ : D.GK, w.IsFrob D.K ψ := ⟨_, D.isFrob_someFrob D.K le_rfl w⟩
    have := toTorus_toCl₂ le_rfl (subset_refl S.S) ((ψ ^ (w.resDeg U / w.resDeg D.K))⁻¹ * ⟨φ, hU hφ.1⟩)
    rw [toCl_inertia (n w m) (hψ.of_le hφ hU).1, map_one] at this
    have e := inv_mul_eq_one.1 (this.trans ((map_mul (D.toT S.S) (ψ ^ _)⁻¹ ⟨φ, hU hφ.1⟩).trans (by rw [map_inv]))).symm
    rw [Submonoid.mem_comap, System.euler, ← Polynomial.aeval_algHom_apply, Iwasawa.push_of, D.toTorus_cl _ _ hφ.1, ← e, map_pow, map_pow]
    exact k w m ψ hψ _ ((Nat.div_ne_zero_iff_of_dvd (w.resDeg_dvd hU)).2 ⟨(w.resDeg_pos _).ne', (w.resDeg_pos _).ne'⟩)

theorem torusEulerFactor_ne_zero (g : AllGood D Z) (n : ∀ w ∈ Z, w ∉ S.S ∧ (H w).coeff 0 = 1) : torusEulerFactor S hU H Z ≠ 0 :=
  nonZeroDivisors.ne_zero <| torusEulerFactor_mem hU H _ (fun w m => (n w m).1) fun w m _ h _ f => mem_nonZeroDivisors_of_ne_zero fun z =>
    (transcendental_frob X S (g w m ((n w m).1 <| S.level.pPlaces_subset ·)) h).pow (Nat.pos_of_ne_zero f) ⟨_, fun e => by simpa [e] using (n w m).2, z⟩
end

instance overLayer (L : D.Layer) : D.B.Over L.U.toSubgroup := D.isOver (L.le_K.trans D.K_le_kF)

abbrev marks (L : D.Layer) (Q : Finset D.Probe) (z : L.Places Q) : Marked p := L.marked z.1 z.2

variable (X L S) in
abbrev layerLevel : KuriharaNumbers.KuriharaLevel L.U := ⟨S.S ∪ X.level L, (S.level.union (by
  unfold R.Slice.level; split_ifs; exacts [(isLevel_pPlaces _).toIsPrimeSet, D.isGoodModulus_basePlaces.toIsPrimeSet])).mono L.le_K⟩

variable (X L S) in
theorem allGood_layerLevel : AllGood D (layerLevel X L S).S := (allGood_lev S).union fun w m => D.isGoodModulus_basePlaces.good w (X.level_subset L m)

def Meas.layerSystem (M : Meas X) (t : Bool) (s : L.Safe) : KuriharaNumbers.Sys D.B L.U X.Λ := M.sys t false (.of (lay s))

open Classical in
def Meas.layerLeadingForm (M : Meas X) (S : LagrangianBundles.Lev D) (L : D.Layer) (Q : Finset D.Probe) (t : Bool) : Finset (L.Places Q) → S.edge.𝔸 X.Λ :=
  if s : L.Safe then (M.layerSystem t s).lead (antiTw X L.le_K (layerLevel X L S) Set.subset_union_left) (marks L Q) else 0

def Meas.layerEulerFactor (M : Meas X) (S : LagrangianBundles.Lev D) (s : L.Safe) := torusEulerFactor S L.le_K (M.layerSystem true s).H

theorem Meas.sys_const (t b F) : ((M.sys t b F).H w).coeff 0 = (M.H F w).coeff 0 := by
  simp only [Meas.sys, R.Setting.eulerPoly, Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one]

theorem Meas.sys_frob (t b) (F : Fld D) (n : w ∉ pPlaces p) {φ : D.GK} (h : w.IsFrob F.U φ) : (M.sys t b F).H w = D.eulerPoly b φ (M.H F w) :=
  D.eulerPoly_congr n (D.isFrob_someFrob _ _ _) h _ _

namespace Meas.Layers
variable (hM : M.Layers) (s : L.Safe) (hQ : L.Splits Q) (t : Bool) {T : KuriharaNumbers.KuriharaLevel L.U}
include hM

theorem const (n : w ∉ X.level L) : ((M.layerSystem t s).H w).coeff 0 = 1 := (M.sys_const _ _ _).trans (hM.LayerPolynomial_coeff_zero s w n)

theorem layerEulerFactor_ne_zero (g : AllGood D Z) (n : ∀ w ∈ Z, w ∉ (layerLevel X L S).S) : M.layerEulerFactor S s Z ≠ 0 :=
  torusEulerFactor_ne_zero _ _ g fun w m => ⟨n w m ∘ .inl, hM.const s _ (n w m ∘ .inr)⟩

include s hQ

theorem H_marks (z) : (M.layerSystem t s).H (marks L Q z).w = X.H z.1.1.w := by
  have sp := hQ.split _ z.1.2
  have d := R.Setting.Layer.marked_isDeep sp z.2
  have n := AllGood.marked D.isGoodModulus_basePlaces.good z.1.1 z.2
  refine (M.sys_frob t false (.of (lay s)) (n ∘ .inl) (φ := ⟨_, L.le_K d.isFrob.1⟩) d.isFrob).trans ?_
  rw [D.eulerPoly_deep_Kω (φ := ⟨_, L.le_K d.isFrob.1⟩) ((d.isFrob.isDeep_iff (n ∘ .inl)).1 d.deep) (L.le_Kω d.isFrob.1), hM.LayerPolynomial_split s _ n]
  · exact hM.H_smul _ (z.1.1.notMem D.isGoodModulus_basePlaces) _ (L.lift z.2).2
  intro x hx
  have hg := (L.lift z.2).2
  simpa [mul_assoc] using L.conj_mem _ (D.setting_le_conjugationFixedField hg) _
    (sp ⟨Place.mem_D_smul.1 hx.1, D.K.toSubgroup.mul_mem (D.K.toSubgroup.mul_mem (D.K.toSubgroup.inv_mem hg) hx.2) hg⟩)

theorem layerSystem_through_anticyclotomicTwist (l : (layerLevel X L S).S ⊆ T.S) (g : AllGood D T.S) : (M.layerSystem t s).Thru (antiTw X L.le_K T (Set.subset_union_left.trans l)) (marks L Q) where
  odd := D.p_ne_two
  complex := D.K_complex.mono L.le_K
  norm := KuriharaNumbers.Sys.NormRel.mono (S := X.level L) (by
    unfold R.Slice.level; split_ifs with c; exacts [hM.clean t s c, hM.normRel t false (.of (lay s)) nofun]) (Set.subset_union_right.trans l)
  const _ n := hM.const s t (n <| l <| .inr ·)
  new := ⟨fun z => R.Setting.Layer.marked_isDeep (hQ.split _ z.1.2) _, fun _ => g.marked _ _, hQ.isReps.inj⟩
  root z := by rw [hM.H_marks s hQ, hM.eval_one_H_probe_eq_zero₂]
  one z := by
    rw [anticyclotomicTwist_character_apply _ _ (R.Setting.Layer.marked_isDeep (hQ.split _ z.1.2) z.2).isFrob.1]
    change algebraMap _ _ (Iwasawa.of X.Λ (D.toT S.S (L.lift z.2 * z.1.1.φK * (L.lift z.2)⁻¹))) = 1
    rw [map_mul (D.toT _), map_mul (D.toT _), map_inv, mul_inv_cancel_comm,
      z.1.1.toT_eq_one_of_mem_decomposition ((allGood_lev S).probe _) (g := z.1.1.φK) z.1.1.isDeep.isFrob.mem_D, map_one, map_one]

theorem lead_eq (l : (layerLevel X L S).S ⊆ T.S) (g : AllGood D T.S) (J) :
    (M.layerSystem t s).lead (antiTw X L.le_K T (Set.subset_union_left.trans l)) (marks L Q) J =
      algebraMap _ _ (M.layerEulerFactor S s (T.S \ (layerLevel X L S).S)) * M.layerLeadingForm S L Q t J := by
  have := (hM.layerSystem_through_anticyclotomicTwist s hQ t subset_rfl (allGood_layerLevel X L S)).lead_raise (T := T) l (fun _ => g.marked _ _) J
  rw [anti_raise, anti_eul _ _ _ (Lead.ps T.lev (layerLevel X L S).lev)] at this
  rw [layerLeadingForm, dif_pos s]; exact this

theorem norm_relation_layer (h : S ≤ S') : ∃ e ∈ LagrangianBundles.Lev.eulerFactorSubmonoid S S' X.Λ, e ≠ 0 ∧
    ∀ t J, LagrangianBundles.Lev.res X.Λ h (M.layerLeadingForm S' L Q t J) = algebraMap _ _ e * M.layerLeadingForm S L Q t J := by
  have g := allGood_layerLevel X L S'
  refine ⟨M.layerEulerFactor S s ((layerLevel X L S').S \ (layerLevel X L S).S), torusEulerFactor_mem _ _ _ (fun _ m => m.2 ∘ .inl) fun w m φ hφ f n => ?_,
    hM.layerEulerFactor_ne_zero s (fun w m => g w m.1) fun _ m => m.2, fun t J => ?_⟩
  · exact Submonoid.subset_closure ⟨w, ⟨m.1.resolve_right (m.2 ∘ .inr), m.2 ∘ .inl⟩, φ, Polynomial.expand _ f ((M.layerSystem true s).H w), hφ,
      by simp [Polynomial.coeff_expand (Nat.pos_of_ne_zero n), hM.const s true (m.2 ∘ .inr)], (Polynomial.expand_aeval _ _ _).symm⟩
  · rw [← hM.lead_eq s hQ t (T := layerLevel X L S') (Set.union_subset_union_left _ h) g, layerLeadingForm, dif_pos s,
      ← (hM.layerSystem_through_anticyclotomicTwist s hQ t subset_rfl g).lead_map, anti_map]

theorem drop (h : Q' ⊆ Q) : ∃ I : Finset (L.Places Q), ∀ S t J, M.layerLeadingForm S L Q t (Finset.image (LagrangianBundles.placesInclusion h) J) =
    algebraMap (Iwasawa X.Λ (D.T S.S)) _ (algebraMap _ _ (∏ z ∈ I, -(X.H z.1.1.w).derivative.eval 1)) * M.layerLeadingForm S L Q' t J := by
  let e : L.Places Q' ↪ L.Places Q := ⟨LagrangianBundles.placesInclusion h, Injective.prodMap (fun _ _ e => Subtype.ext (Subtype.mk.inj e)) injective_id⟩
  refine ⟨(Finset.univ.map e)ᶜ, fun S t J => ?_⟩
  have := (hM.layerSystem_through_anticyclotomicTwist s hQ t subset_rfl (allGood_layerLevel X L S)).lead_comp e J
  rw [anti_coef, Finset.map_eq_image] at this
  simp only [layerLeadingForm, dif_pos s, ← hM.H_marks s hQ t]; exact this

end Meas.Layers
end ArtinSoluble.L.SliceTheory
