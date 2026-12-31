import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Isomorphism
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Images
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrattiniOpenness.Statement
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Main
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.LevelMonotonicity

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthLevels

open B FrattiniFrame LabelledGroupData GeneralFamilyTypeFiniteness LevelPointProjections DatumProjection

variable (F : Fam)

theorem e0_mono (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hF : PrimeCharFamilyHypotheses F) (j : ℕ) (o o' : MarkedFamilyMember F)
    (h : Same (objectDatum F (j + 1) o) (objectDatum F (j + 1) o')) :
    Same (objectDatum F j o) (objectDatum F j o') := by
  obtain ⟨hac, hcp, -, hl, hl0, hi⟩ := hF.1
  have hlp : F.l ≠ F.p := fun e => hl0 (by rw [e]; exact CharP.cast_eq_zero _ _)
  have dh : ∀ o : MarkedFamilyMember F, FramedObjectHypotheses (A := F.A o.i) F.l F.m F.b (F.S o.i) (F.nu o.i) (F.ze o.i) o.P :=
    fun o => ⟨hac, (hi o.i).1, (hi o.i).2.2.2.2.1, (hi o.i).2.2.2.2.2.1, hl, hl0, (hi o.i).2.2.1,
      o.inj, o.off, (hi o.i).2.2.2.2.2.2.1, (hi o.i).2.2.2.2.2.2.2.1, (hi o.i).2.2.2.2.2.2.2.2⟩
  have hop : ∀ o : MarkedFamilyMember F, IsOpen (frattiniSeries₂ (towerGaloisGroup₂ F.k (F.L o.i) (F.A o.i) F.l (labelledPlaces (F.S o.i) o.P)) F.l
      (max j F.m + 1) : Set (towerGaloisGroup₂ F.k (F.L o.i) (F.A o.i) F.l (labelledPlaces (F.S o.i) o.P))) :=
    fun o => hOp F.k (F.L o.i) (F.A o.i) F.p F.l hac hcp hF.2 hl hlp (hi o.i).1
      (hi o.i).2.2.2.2.1 (hi o.i).2.2.2.2.2.1 _
      ((Set.finite_range _).union (Set.finite_range _)) _
  have d1 := ProjectionTheorems.dnLev_holds _ _ _ F.l F.m F.b j F.n o.s F.Q (F.S o.i) (F.nu o.i) (F.ze o.i)
    o.P (dh o) (hop o)
  have d1' := ProjectionTheorems.dnLev_holds _ _ _ F.l F.m F.b j F.n o'.s F.Q (F.S o'.i) (F.nu o'.i)
    (F.ze o'.i) o'.P (dh o') (hop o')
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he', -⟩ := IsoDescent.descend_holds F.Q _ _ _ _ _ _ _ _ Set.univ d1 d1' e he
    (FrattiniNormalClosureImage.groupFrattiniSeries_map _ _ e F.l (max j F.m))
  exact ⟨e', he'⟩

theorem e0_le (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hF : PrimeCharFamilyHypotheses F) {a b : ℕ} (hab : a ≤ b) (o o' : MarkedFamilyMember F)
    (h : Same (objectDatum F b o) (objectDatum F b o')) : Same (objectDatum F a o) (objectDatum F a o') := by
  induction hab with
  | refl => exact h
  | step _ ih => exact ih (e0_mono F hOp hF _ o o' h)

def objectPointsInMember {ix : F.I} (o : MarkedFamilyMember F) (h : o.i = ix) {N : ℕ} (hs : o.s = N) (a : Fin N) :
    HPlace F.k (F.L ix) :=
  cast (congrArg (fun j => HPlace F.k (F.L j)) h) (o.P (Fin.cast hs.symm a))

theorem transportedPoint_congr {ix : F.I} (o : MarkedFamilyMember F) (h : o.i = ix) {N N' : ℕ} (hs : o.s = N) (hs' : o.s = N')
    (a : ℕ) (ha : a < N) (ha' : a < N') : objectPointsInMember F o h hs ⟨a, ha⟩ = objectPointsInMember F o h hs' ⟨a, ha'⟩ := by
  subst hs; subst hs'; rfl

theorem objectPoints_spec {ix : F.I} (o : MarkedFamilyMember F) (h : o.i = ix) {N : ℕ} (hs : o.s = N) :
    Function.Injective (objectPointsInMember F o h hs) ∧ (∀ a c, objectPointsInMember F o h hs a ≠ F.S ix c) ∧
    ∀ j, Same (objectDatum F j o)
      (dat F.k (F.L ix) (F.A ix) F.l F.m F.b j (F.S ix) (F.nu ix) (F.ze ix) (objectPointsInMember F o h hs)) := by
  obtain ⟨i0, s0, P, inj, off⟩ := o
  dsimp only at h hs
  subst h; subst hs
  have e : objectPointsInMember F ⟨i0, s0, P, inj, off⟩ rfl rfl = P := funext fun a => rfl
  rw [e]
  exact ⟨inj, off, fun j => LimitLayers.same_refl _⟩

theorem extension_transportedPoint_castSucc {ix : F.I} (o x : MarkedFamilyMember F) (hE : Ext F o x) (h : o.i = ix) {N : ℕ} (hs : o.s = N) :
    ∃ (hx : x.i = ix) (hxs : x.s = N + 1), ∀ a : Fin N,
      objectPointsInMember F x hx hxs a.castSucc = objectPointsInMember F o h hs a := by
  obtain ⟨i0, s0, P, inj, off⟩ := o
  obtain ⟨i1, s1, P1, inj1, off1⟩ := x
  obtain ⟨hi, hss, hP⟩ := hE
  dsimp only at h hs hi hss hP
  subst hi; subst h; subst hs; subst hss
  exact ⟨rfl, rfl, fun a => hP a⟩

theorem ext_pt {ix : F.I} (o : MarkedFamilyMember F) (h : o.i = ix) {N : ℕ} (hs : o.s = N) (y : HPlace F.k (F.L ix))
    (hy : ∀ a, y ≠ objectPointsInMember F o h hs a) (hy' : ∀ c, y ≠ F.S ix c) :
    ∃ x, Ext F o x ∧ ∃ (hx : x.i = ix) (hxs : x.s = N + 1), objectPointsInMember F x hx hxs (Fin.last N) = y := by
  obtain ⟨i0, s0, P, inj, off⟩ := o
  dsimp only at h hs
  subst h; subst hs
  have hyP : y ∉ Set.range P := fun ⟨a, ha⟩ => hy a ha.symm
  refine ⟨⟨i0, s0 + 1, Fin.snoc P y, Fin.snoc_injective_of_injective inj hyP, ?_⟩,
    ⟨rfl, rfl, fun a => ?_⟩, rfl, rfl, ?_⟩
  · intro a c
    induction a using Fin.lastCases with
    | cast a => simpa only [Fin.snoc_castSucc] using off a c
    | last => simpa only [Fin.snoc_last] using hy' c
  · simp [Fin.snoc_castSucc]
  · show Fin.snoc (α := fun _ => HPlace F.k (F.L i0)) P y (Fin.cast rfl (Fin.last s0)) = y
    simp

theorem rel_ae (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (hF : PrimeCharFamilyHypotheses F) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (s t : ℕ → MarkedFamilyMember F)
    (h : ∀ i, FrameLevelRelation.rel (fr F U) i (F.m + i) (s i) (t i)) :
    ∀ r, ∀ᶠ i in (U : Filter ℕ), FrameLevelRelation.rel (fr F U) r (F.m + r) (s i) (t i) := by
  intro r
  have hge : ∀ᶠ i in (U : Filter ℕ), r ≤ i :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop r)
  refine hge.mono fun i hi => ?_
  have h1 := LevelMonotonicity₂.lev_le _ _ hi _ _ (h i)
  exact LevelMonotonicity₂.lev_mono _ _ _ (fun a b hab => e0_le F hOp hF (by omega) a b hab) r _ _ h1

end BackAndForthLevels

namespace BackAndForthLevels

theorem PZ_apply_eq_dite {k L : Type} [Field k] [Field L] [Algebra k L] {s : ℕ} (P : Fin s → B.HPlace k L)
    (z : ℕ → B.HPlace k L) : ∀ (N a : ℕ) (ha : a < s + N),
    CurveSequenceStatements.AppendedPlaces P z N ⟨a, ha⟩ = if h : a < s then P ⟨a, h⟩ else z (a - s)
  | 0, a, ha => by
    have h : a < s := by omega
    simp only [CurveSequenceStatements.AppendedPlaces, dif_pos h]
  | N + 1, a, ha => by
    rcases Nat.lt_or_ge a (s + N) with h | h
    · have e : (⟨a, ha⟩ : Fin (s + (N + 1))) = Fin.castSucc (⟨a, h⟩ : Fin (s + N)) := rfl
      rw [CurveSequenceStatements.AppendedPlaces, e, Fin.snoc_castSucc, PZ_apply_eq_dite P z N a h]
    · have ha' : a = s + N := by omega
      subst ha'
      have e : (⟨s + N, ha⟩ : Fin (s + (N + 1))) = Fin.last (s + N) := rfl
      rw [CurveSequenceStatements.AppendedPlaces, e]
      erw [Fin.snoc_last]
      simp

end BackAndForthLevels
end G
end PadicSections
