import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InfiniteLevelPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
open CategoryTheory Limits AlgebraicGeometry NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrLegsFinite
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG

variable {c : Cx} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : c.O₀ →+* Ω}

theorem isUnit_discriminant₄ (c : Cx) (s : c.O₀ →+* Ω) : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s

theorem rel_one (p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)) : Rel 1 p p := (Done.relCalc c.k c.D Ω (s.comp c.s₀)).1 p

theorem rel_mul {δ δ' : c.D.G} {p p' p'' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} (h : Rel δ p p') (h' : Rel δ' p' p'') :
    Rel (δ * δ') p p'' := (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.1 _ _ _ _ _ h h'

theorem rel_inv {δ : c.D.G} {p p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} (h : Rel δ p p') : Rel δ⁻¹ p' p :=
  (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.2.1 _ _ _ h

theorem rel_free {a : c.D.G} {p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} (ha : a ∈ c.i.K) (h : Rel a p p) : a = 1 :=
  (Done.relCalc c.k c.D Ω (s.comp c.s₀)).2.2.2.2.2 c.i a p ha h

theorem rel_ex (p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)) (δ : c.D.G) : ∃ p', Rel δ p p' :=
  Done.act c.k c.D Ω (s.comp c.s₀) p δ (isUnit_discriminant₄ c s)

theorem sc_cancel {T : Type} [CommRing T] {x x' : Sp T ⟶ c.S.X} (h : x ≫ c.S.c = x' ≫ c.S.c) : x = x' :=
  haveI := c.S.cl
  (cancel_mono c.S.c).1 h

theorem exists_markedPoint_of_geometricPoint (oa : ObjAt) (hs : Function.Injective s) {x : Sp Ω ⟶ c.S.X} (hx : x ≫ c.S.f = spm s) :
    ∃ p : InfiniteLevelPoint₃ c.D (s.comp c.s₀), c.IsImageOfInfiniteLevelPoint s p x := by
  obtain ⟨u, hu⟩ := (oa c).1 Ω s _ hx
  have ad := (c.S.adm s u hs).1 ⟨_, hu⟩
  obtain ⟨q, hq⟩ := ((Done.levelStructureCalculus_holds₃ c.k c.D Ω (s.comp c.s₀) c.i (isUnit_discriminant₄ c s)).1 u).1 ad
  exact ⟨q, u, hq, hu⟩

theorem point_eq_of_markedPoint_rel {p p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {x x' : Sp Ω ⟶ c.S.X} {a : c.D.G} (ha : a ∈ c.i.K)
    (hr : Rel a p p') (h : c.IsImageOfInfiniteLevelPoint s p x) (h' : c.IsImageOfInfiniteLevelPoint s p' x') : x = x' := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨u', hu', e'⟩ := h'
  have := (Done.levelStructureCalculus_holds₃ c.k c.D Ω (s.comp c.s₀) c.i (isUnit_discriminant₄ c s)).2.2 p p' u u' hu hu'
  exact sc_cancel (e.trans (((c.S.pt_iff s u u').2 (this.2 ⟨a, ha, hr⟩)).trans e'.symm))

theorem exists_rel_of_same_point {p p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (h : c.IsImageOfInfiniteLevelPoint s p x) (h' : c.IsImageOfInfiniteLevelPoint s p' x) :
    ∃ a ∈ c.i.K, Rel a p p' := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨u', hu', e'⟩ := h'
  exact ((Done.levelStructureCalculus_holds₃ c.k c.D Ω (s.comp c.s₀) c.i (isUnit_discriminant₄ c s)).2.2 p p' u u' hu hu').1
    ((c.S.pt_iff s u u').1 (e.symm.trans e'))

variable {w : c.D.I} {j : ℕ} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}

section
variable (J : HeckeCorrespondenceScheme₂ c w j) (lw : LocalDataAtPlace₂ c.D c.L w v) (dc : IsogenyLatticeDictionary₂) (cp : HeckeCorrGeometricPoints) (hs : Function.Injective s) (h₁ : 1 ≤ j)
  (h₂ : j ≤ 4)
include J lw dc cp hs h₁ h₂

theorem inc_k (a : LocalGL4 v) : lw.inc a ∈ c.i.K ↔ a ∈ KLf v :=
  (dc c.k c.D c.i c.L w E v lw Ω (s.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_discriminant₄ c s) le_rfl (by omega)).1 a

theorem z_two {p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsImageOfInfiniteLevelPoint s p x) {δ : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) :
    ∃ (z : Sp Ω ⟶ J.C) (p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)), IsPt J s (lw.inc δ) z p p' ∧ z ≫ J.c₂ = x := by
  have P := cp c w j J E v lw Ω s h₁ h₂ hs δ hδ
  obtain ⟨p', hp⟩ := rel_ex p (lw.inc δ)
  obtain ⟨z, hz, -⟩ := P.1 _ _ hp
  exact ⟨z, p', hz, point_eq_of_markedPoint_rel c.i.K.one_mem (rel_one _) (P.2.1 z _ _ hz).1 hx⟩

theorem same_z {p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {δ δ' : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) (hδ' : δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) {z z' q q'}
    (hz : IsPt J s (lw.inc δ) z p q) (hz' : IsPt J s (lw.inc δ') z' p q') : z = z' ↔ δ⁻¹ * δ' ∈ KLf v := by
  rw [(cp c w j J E v lw Ω s h₁ h₂ hs δ hδ).2.2.2.2 δ' hδ' _ _ _ _ _ _ hz hz',
    ← inc_k J lw dc cp hs h₁ h₂, map_mul, map_inv]
  constructor
  · rintro ⟨a, ha, hr, h⟩
    obtain rfl := rel_free ha hr
    simpa using h
  · exact fun h => ⟨1, c.i.K.one_mem, rel_one _, by simpa using h⟩

theorem card_two {p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsImageOfInfiniteLevelPoint s p x) :
    ∃ f : {d : LocalGL4 v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} → {z : Sp Ω ⟶ J.C // z ≫ J.c₂ = x}, Function.Bijective f := by
  choose g q hI h2 using fun d : {d : LocalGL4 v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} => z_two J lw dc cp hs h₁ h₂ hx d.2
  refine ⟨fun d => ⟨g d, h2 d⟩, fun d d' e => ?_, fun z => ?_⟩
  · have := (same_z J lw dc cp hs h₁ h₂ d.2 d'.2 (hI d) (hI d')).1 (congrArg Subtype.val e)
    exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' _)))
  · obtain ⟨δ₀, h₀⟩ := DerivedPatching.InfiniteLevelPointLifts.heckeDoubleCoset_nonempty (v := v) j
    have hof : c.IsImageOfInfiniteLevelPoint s p (z.1 ≫ J.c₂) := by rw [z.2]; exact hx
    obtain ⟨δ, hδ, p', hI'⟩ := (cp c w j J E v lw Ω s h₁ h₂ hs δ₀ h₀).2.2.2.1 z.1 _ hof
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) δ
    have hm : (δ : LocalGL4 v ⧸ KLf v).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j := by rw [hk]; exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 hδ
    refine ⟨⟨_, hm⟩, Subtype.ext ((same_z J lw dc cp hs h₁ h₂ hm hδ (hI ⟨_, hm⟩) hI').2 ?_)⟩
    rw [hk, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem k.2

theorem z_one {p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsImageOfInfiniteLevelPoint s p' x) {η : LocalGL4 v} (hη : η⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) :
    ∃ (z : Sp Ω ⟶ J.C) (p : InfiniteLevelPoint₃ c.D (s.comp c.s₀)), Rel (lw.inc η) p' p ∧ IsPt J s (lw.inc η⁻¹) z p p' ∧ z ≫ J.c₁ = x := by
  have P := cp c w j J E v lw Ω s h₁ h₂ hs _ hη
  obtain ⟨p, hp⟩ := rel_ex p' (lw.inc η)
  have hr : Rel (lw.inc η⁻¹) p p' := by rw [map_inv]; exact rel_inv hp
  obtain ⟨z, hz, -⟩ := P.1 _ _ hr
  exact ⟨z, p, hp, hz, point_eq_of_markedPoint_rel c.i.K.one_mem (rel_one _) (P.2.1 z _ _ hz).2 hx⟩

theorem same_one {p' p q : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {η η' : LocalGL4 v} (hη : η⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) (hη' : η'⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j)
    (r : Rel (lw.inc η) p' p) (r' : Rel (lw.inc η') p' q) {z z' : Sp Ω ⟶ J.C} (hz : IsPt J s (lw.inc η⁻¹) z p p')
    (hz' : IsPt J s (lw.inc η'⁻¹) z' q p') (e : z = z') : η⁻¹ * η' ∈ KLf v := by
  obtain ⟨a, ha, hr, hk⟩ := ((cp c w j J E v lw Ω s h₁ h₂ hs _ hη).2.2.2.2 _ hη' _ _ _ _ _ _ hz hz').1 e
  rw [map_inv, map_inv, inv_inv] at hk
  have h1 := rel_free hk (rel_mul (rel_mul r hr) (rel_inv r'))
  have h2 : a = lw.inc (η⁻¹ * η') := by
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq]
    exact mul_inv_eq_one.1 h1
  exact (inc_k J lw dc cp hs h₁ h₂ _).1 (h2 ▸ ha)

theorem fix_tgt {p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {z : Sp Ω ⟶ J.C} (hf : z ≫ J.c₂ ≫ c.S.f = spm s) (hp : c.IsImageOfInfiniteLevelPoint s p' (z ≫ J.c₁)) :
    ∃ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∃ q, IsPt J s (lw.inc δ') z q p' := by
  obtain ⟨δ₀, h₀⟩ := DerivedPatching.InfiniteLevelPointLifts.heckeDoubleCoset_nonempty (v := v) j
  have P := cp c w j J E v lw Ω s h₁ h₂ hs δ₀ h₀
  obtain ⟨p₀, p₀', hI⟩ := P.2.2.1 z hf
  obtain ⟨a, ha, hr⟩ := exists_rel_of_same_point (P.2.1 z _ _ hI).2 hp
  obtain ⟨β, hβ, hc⟩ := (dc c.k c.D c.i c.L w E v lw Ω (s.comp c.s₀) 1 c.hn c.ht c.hm (isUnit_discriminant₄ c s) le_rfl
    (by omega)).2.1 a ha
  have hβK := (inc_k J lw dc cp hs h₁ h₂ β).2 hβ
  obtain ⟨e, rfl⟩ : ∃ e, a = e * lw.inc β := ⟨a * (lw.inc β)⁻¹, by group⟩
  have hc' : e * lw.inc δ₀ = lw.inc δ₀ * e := by simpa using (hc δ₀).eq
  have he : e ∈ c.i.K := by simpa using c.i.K.mul_mem ha (c.i.K.inv_mem hβK)
  obtain ⟨q, hq⟩ := rel_ex p₀ e
  have h' : δ₀ * β ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j := UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hβ h₀
  have r : Rel (lw.inc (δ₀ * β)) q p' := by
    have r₀ := rel_mul (rel_mul (rel_inv hq) hI.1) hr
    have e₀ : e⁻¹ * lw.inc δ₀ * (e * lw.inc β) = lw.inc (δ₀ * β) := by
      rw [map_mul, mul_assoc e⁻¹, ← mul_assoc (lw.inc δ₀), ← hc', mul_assoc e, inv_mul_cancel_left]
    rwa [e₀] at r₀
  obtain ⟨z', hz', -⟩ := (cp c w j J E v lw Ω s h₁ h₂ hs _ h').1 _ _ r
  have : z = z' := (P.2.2.2.2 _ h' _ _ _ _ _ _ hI hz').2 ⟨e, he, hq, by
    rw [map_mul, ← mul_assoc, mul_assoc _ e, hc', mul_assoc, mul_assoc, inv_mul_cancel_left]
    exact ha⟩
  exact ⟨_, h', q, this ▸ hz'⟩

theorem card_one {p' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {x : Sp Ω ⟶ c.S.X} (hx : c.IsImageOfInfiniteLevelPoint s p' x) (hf : x ≫ c.S.f = spm s) :
    ∃ f : {d : LocalGL4 v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} → {z : Sp Ω ⟶ J.C // z ≫ J.c₁ = x}, Function.Bijective f := by
  choose g q hr hI h1 using fun d : {d : LocalGL4 v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} => z_one J lw dc cp hs h₁ h₂ hx d.2
  refine ⟨fun d => ⟨g d, h1 d⟩, fun d d' e => ?_, fun z => ?_⟩
  · have := same_one J lw dc cp hs h₁ h₂ d.2 d'.2 (hr d) (hr d') (hI d) (hI d') (congrArg Subtype.val e)
    exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 this).trans (QuotientGroup.out_eq' _)))
  · have hf' : z.1 ≫ J.c₂ ≫ c.S.f = spm s := by rw [← J.ov, ← Category.assoc, z.2, hf]
    obtain ⟨δ', h', q', hz'⟩ := fix_tgt J lw dc cp hs h₁ h₂ hf' (z.2.symm ▸ hx)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) δ'⁻¹
    have hm : ((δ'⁻¹ : LocalGL4 v) : LocalGL4 v ⧸ KLf v).out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j := by
      rw [hk, mul_inv_rev, inv_inv]
      exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_left (inv_mem k.2) h'
    have hkK := (inc_k J lw dc cp hs h₁ h₂ (k : LocalGL4 v)).2 k.2
    have r₁ := rel_mul hz'.1 (hr ⟨_, hm⟩)
    have e₁ : lw.inc δ' * lw.inc ((δ'⁻¹ : LocalGL4 v) : LocalGL4 v ⧸ KLf v).out = lw.inc (k : LocalGL4 v) := by
      rw [← map_mul, hk, mul_inv_cancel_left]
    rw [e₁] at r₁
    refine ⟨⟨_, hm⟩, Subtype.ext ((((cp c w j J E v lw Ω s h₁ h₂ hs _ h').2.2.2.2 _ hm _ _ _ _ _ _ hz' (hI ⟨_, hm⟩)).2
      ⟨_, hkK, r₁, ?_⟩).symm)⟩
    rw [hk, mul_inv_rev, inv_inv, map_mul, map_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]
    exact c.i.K.one_mem
end

theorem fin_two (v : AutomorphyLiftingStatement.Pl E) (j : ℕ) : Finite {d : LocalGL4 v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} := by
  have h := (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := v) (N := 4) j).2
  simp only [UnitarySimilitudeShimura.CC.mem_T_iff] at h
  exact h.to_subtype

theorem fin_one (v : AutomorphyLiftingStatement.Pl E) {j : ℕ} (hj : j ≤ 4) : Finite {d : LocalGL4 v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j} := by
  have := fin_two v (4 - j)
  have key : ∀ d : {d : LocalGL4 v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j},
      ((UnitarySimilitudeShimura.CC.zs v 4 * d.1.out : LocalGL4 v) : LocalGL4 v ⧸ KLf v).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 (4 - j) := fun d => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf v) (UnitarySimilitudeShimura.CC.zs v 4 * d.1.out)
    rw [hk]
    exact UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right k.2 ((UnitarySimilitudeShimura.CC.inv_T hj _).1 d.2)
  refine Finite.of_injective (fun d => (⟨_, key d⟩ : {d : LocalGL4 v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 (4 - j)})) fun d d' e => ?_
  have e' := QuotientGroup.eq.1 (congrArg Subtype.val e)
  have e'' : d.1.out⁻¹ * d'.1.out ∈ KLf v := by simpa [mul_assoc] using e'
  exact Subtype.ext ((QuotientGroup.out_eq' _).symm.trans ((QuotientGroup.eq.2 e'').trans (QuotientGroup.out_eq' _)))
end MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrLegsFinite
