import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open R.Construct (mem_sup samePl_iff mem_k quadChar quadChar_complexConjugation_eq_one_iff isOver)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam (Datum Coef Lies DatumOf F0 ArisesFromData ToGerm Germ)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B}

theorem samePl_mono {A A' : Fld} (le : A ≤ A') {P Q : Ideal AlgebraicIntegers₃} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (h : LieOverSamePlace A' P Q) : LieOverSamePlace A P Q :=
  (samePl_iff (w := ⟨P, hP⟩) (v := ⟨Q, hQ⟩)).2 (((samePl_iff (w := ⟨P, hP⟩) (v := ⟨Q, hQ⟩)).1 h).imp fun _ k => ⟨Gal_anti le k.1, k.2⟩)

theorem exists_ind (Bz : Z.Base B.p) {j : Qb →+* PadicHodge.Qp B.p} {P} (h : DworkFamily.St.Ind j P) : ∃ g, j = Bz.emb g ∧ P = (Bz.inducedPlace g).ideal := by
  obtain ⟨g, rfl⟩ := Bz.emb_bijective.2 j
  exact ⟨g, rfl, Ideal.ext fun x => (h x).trans (Bz.ind_inducedPlace g x).symm⟩

open ArtinGalois.Fam in
theorem evF_unique (hS : WeightRingProperties) {D : Datum B} {n χ φ} (hl : Arith.Lev (D := D) χ n) (hu : ∀ w, UnrAt w φ) {f f' : AbstractLevelHeckeAlgebra D c n →+* PadicHodge.Qp B.p}
    (h : EvF n χ φ f) (h' : EvF n χ φ f') : f = f' := by
  have e1 := (((hS B D c).2.2.1 χ).2 n hl).1.unique h.1 h'.1
  have e2 : ∀ w i, f (AbstractLevelHeckeAlgebra.mk D c (.X (.inl (w, i)))) = f' (AbstractLevelHeckeAlgebra.mk D c (.X (.inl (w, i)))) := fun w i => by
    obtain ⟨a, ha⟩ := hu w.1
    have := (h.2 w (i + 1) a (by omega) i.2 ha).trans (h'.2 w (i + 1) a (by omega) i.2 ha).symm
    rwa [ArtinGalois.Fam.T, dif_pos ⟨by omega, i.2⟩] at this
  refine Ideal.Quotient.ringHom_ext (I := heckeRelationIdeal D c n) (MvPolynomial.ringHom_ext (RingHom.congr_fun e1) ?_)
  rintro (⟨w, i⟩ | w)
  · exact e2 w i
  obtain ⟨i, k⟩ : ∃ i, (AbstractLevelHeckeAlgebra.mk D c (.X (.inl (w, i))) * AbstractLevelHeckeAlgebra.mk D c (.X (.inr w)) : AbstractLevelHeckeAlgebra D c n) = 1 :=
    ⟨_, (Ideal.Quotient.eq (I := heckeRelationIdeal D c n)).2 (Ideal.subset_span ⟨w, rfl⟩)⟩
  have a := congrArg f k
  have b := congrArg f' k
  rw [map_mul, map_one] at a b
  rw [e2] at a
  exact inv_unique a b

def origin (G : Ground Δ c) : G.fam.TT →+* c.O := (Iwasawa.aug c.O G.A.Wax).toRingHom.comp G.axis.α

theorem isOrigin (hF : FamilyTheorems) (G : Ground Δ c) : G.fam.χ0.IsOrigin := (((hF.f10_1 B G.D G.A c G.φ0 G.seed).2 _ G.fam.can).2 G.fam).1

theorem atOrigin_iff_eq_origin (hF : FamilyTheorems) (hS : ArtinGalois.Fam.WeightRingProperties) (G : Ground Δ c) {x} : G.fam.LiesOverAnchor x ↔ x = (ArtinGalois.Fam.Oof B c.Ep).subtype.comp (origin G) := by
  have o := isOrigin hF G
  suffices k : G.fam.LiesOverAnchor ((ArtinGalois.Fam.Oof B c.Ep).subtype.comp (origin G)) from
    ⟨fun h => (hF.f9_2b B G.D c G.𝔊 G.φ0 G.fam o).2.1.unique h k, fun h => h ▸ k⟩
  obtain ⟨χ, h1, h2, -, ⟨f, f1, f2⟩, -⟩ := G.axis.cl 1 ((ArtinGalois.Fam.Oof B c.Ep).subtype.comp (Iwasawa.aug c.O G.A.Wax).toRingHom) G.φ0 .one
    ⟨by simp, by simp⟩ G.seed.2.2.2
  obtain rfl : χ = G.fam.χ0 := (hS B G.D c).2.2.2.2.1 _ _ (h1.trans o.1.symm) (h2.2.2.2.1.trans o.2.symm)
  obtain ⟨f', g1, g2⟩ := G.fam.hx0.1.2
  refine RingHom.ext (G.fam.surj.forall.2 fun t => tendsto_nhds_unique_of_eventuallyEq (f2 t) (g2 t) ?_)
  filter_upwards [f1, g1] with n a b
  rw [evF_unique hS a.1.2.1 (hF.f10_1 B G.D G.A c G.φ0 G.seed).1.2 a.2 b.2]

variable (Δ) in
def swap {u : Ideal AlgebraicIntegers₃} (h : ArtinGalois.Data.Over B.p u ∧ LieOverSamePlace Δ.d2.k u Δ.d3.v0) : Data B :=
  have s := (Δ.d8.small u h.1 h.2).choose_spec
  { Δ with
    d7 := { Δ.d7 with fv := u, hfv := h }
    d8 := { Δ.d8 with Pv := _, hPv := ⟨s.1, s.2.1, s.2.2⟩ }
    d9 := { Δ.d9 with }
    d10 := { Δ.d10 with }
    d11 := { Δ.d11 with } }

theorem eta_conj (Δ : Data B) : quadChar (-(Δ.d2.q1 : ℚ)) Qb.conj = -1 :=
  (Int.units_eq_one_or _).resolve_left (by simp [quadChar_complexConjugation_eq_one_iff R.Setting.Aux.isComplexConjugation_conj₇, Δ.d2.prime.1.ne_zero])

variable (Δ) in
theorem exists_other : ∃ u, (ArtinGalois.Data.Over B.p u ∧ LieOverSamePlace Δ.d2.k u Δ.d3.v0) ∧ ¬ LieOverSamePlace Δ.d7.kk u Δ.d7.fv := by
  have le := Gal_anti Δ.d7.st2.1.1
  obtain ⟨g, g1, g2, g3⟩ : ∃ g ∈ Gal Δ.d2.kp, g ∉ Gal Δ.d7.s2 ∧ quadChar (-(Δ.d2.q1 : ℚ)) g = 1 := by
    obtain ⟨g, g1, g2⟩ := SetLike.exists_of_lt (le.lt_of_ne fun e => by
      have a := congrArg Subgroup.index e
      have : 0 < Module.finrank ℚ Δ.d2.kp := Module.finrank_pos
      rw [R.Construct.index_Gal, R.Construct.index_Gal, Δ.d7.deg2] at a
      exact absurd ((mul_eq_right₀ this.ne').1 a) (by decide))
    have cc : Qb.conj ∈ Gal Δ.d7.s2 := mem_Gal.2 (Δ.d7.st2.1.2.2.2.1 _ R.Setting.Aux.isComplexConjugation_conj₇)
    rcases Int.units_eq_one_or (quadChar (-(Δ.d2.q1 : ℚ)) g) with e | e
    exacts [⟨g, g1, g2, e⟩, ⟨_, mul_mem g1 (le cc), by rwa [Subgroup.mul_mem_cancel_right _ cc], by simp [e, eta_conj]⟩]
  let v : QPlace := ⟨_, Δ.d7.hfv.1.1⟩
  refine ⟨(g • v).ideal, ⟨isOver (by rw [QPlace.char_smul]; exact QPlace.char_eq_of_mem B.fp.out Δ.d7.hfv.1.2),
    Eq.trans ((samePl_iff (v := v)).2 ⟨g, (mem_k g1).2 g3, rfl⟩) Δ.d7.hfv.2⟩, fun h => g2 ?_⟩
  obtain ⟨s, hs, e⟩ := (samePl_iff (v := v)).1 h
  have s2 := (mem_sup.1 (mem_sup.1 hs).2).1
  have hD : s⁻¹ * g ∈ v.D := QPlace.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul])
  rw [QPlace.D_eq] at hD
  simpa using mul_mem s2 (mem_Gal.2 (Δ.d7.split2 _ Δ.d7.hfv.1 _ ⟨hD, (Gal Δ.d2.kp).mul_mem (inv_mem (le s2)) g1⟩))

theorem exists_level (D E : Datum B) (hF : E.F = D.F) (hK : E.K = D.K) (s : D.S0p) (s' : E.S0p) (ok : E.SatisfiesStandingConditions) :
    ∃ hkk nn hnn, (D.chg E.kk hkk E.vv E.hvv E.usesPlaceSet nn hnn).SatisfiesStandingConditions := by
  have { F, K, S0, nn, hnn, hkk, .. } := E
  dsimp only at hF hK
  subst hF hK
  obtain rfl : S0 = D.S0 := Finset.ext fun v => (s' v).trans (s v).symm
  exact ⟨hkk, nn, hnn, ok⟩

theorem agree_E (Δ : Data B) (Bz : Z.Base B.p) {j j' : Qb →+* PadicHodge.Qp B.p} {P P'} (h : DworkFamily.St.Ind j P) (h' : DworkFamily.St.Ind j' P') (s : LieOverSamePlace B.E P P') :
    ∀ x ∈ B.E, j x = j' x := fun x hx => by
  obtain ⟨g, rfl, rfl⟩ := exists_ind Bz h
  obtain ⟨g', rfl, rfl⟩ := exists_ind Bz h'
  obtain ⟨a, ha, e⟩ := samePl_iff.1 s
  obtain ⟨t, rfl⟩ := (Bz.inducedPlace_eq_iff (g * a) g').1 (by rw [Bz.inducedPlace_mul, ← e, inv_smul_smul])
  have hD : Bz.loc (g * a) t ∈ DworkFamily.St.DecompositionGroupAt (Bz.inducedPlace (g * a)).ideal :=
    ((PadicHodge.trans B.p).range _ _ (Bz.ind_inducedPlace _)).le ⟨t, by rw [Bz.loc_eq_res]⟩
  have k : Bz.loc (g * a) t x = x := Δ.d3.split _ (Bz.inducedPlace _).isMaximal (isOver (Bz.char_inducedPlace _)).2 _ hD 1 x
    (le_sup_left (a := Δ.d2.E) (Δ.base.2.2.2.2.le hx))
  rw [Bz.emb_mul, k, Bz.emb_mul, mem_Gal.1 ha x hx]

theorem ground_le {F Ω F' : Fld} (h : ArtinGalois.Data.Ground F Ω F') : F ≤ F' := by
  obtain ⟨m, t, rfl, rfl, h⟩ := h
  induction m with
  | zero => rfl
  | succ m ih => exact (ih fun i k => h i (by omega)).trans (h m (by omega)).2.choose_spec.1

theorem large_swap (hc : Δ.Large c) (G : Ground Δ c) (low : G.D.F = Δ.d9.F) {u} (h) : (swap Δ (u := u) h).Large c :=
  { hc with
    ψ := fun D A hD hA g hg => by
      have le : G.D.F ≤ D.F := low.trans_le (ground_le hD.1)
      have := G.seed.2.2.1 g
      rw [G.initialFamilyOf.1, G.initialFamilyOf.2.2.2.1] at this
      rw [hA.2.2.2.1] at hg
      rw [hA.1]
      exact this (Gal_anti (sup_le_sup (sup_le_sup_left le _) (sup_le_sup_right le _)) hg) }

set_option maxHeartbeats 600000 in
theorem exists_swap (hF : FamilyTheorems) (Bz : Z.Base B.p) (G : Ground Δ c) {u} (h) {x} {g : G.fam.TT →+* Germ G.D c} (hx : G.fam.LiesOverAnchor x) (hg : ToGerm x g) :
    ∃ (G' : Ground (swap Δ (u := u) h) c) (x' : _) (g' : G'.fam.TT →+* Germ G.D c), G'.D.F = G.D.F ∧ G'.D.K = G.D.K ∧ G'.fam.LiesOverAnchor x' ∧
      (∀ o : c.O, g' (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G'.D c) _ (algebraMap c.O _ o)) = .C ⟨o.1, o.2.1⟩) ∧ (∀ t, ((g' t).constantCoeff : c.Ep) = x' t) ∧
      (∀ v : ℕ → Ideal AlgebraicIntegers₃, (∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n) (G'.D.q i n)) ↔ ∃ i, ∀ᶠ n in NatHyperfilter, Lies (v n) (G.D.q i n)) ∧
      ∀ w, ArtinGalois.Fam.Off G.D w → ∃ w' : ℕ → RamanujanSelberg.Pl G'.D.K, (∀ n P, Lies P (w n) → Lies P (w' n)) ∧ (G'.fam.FamilyHeckePolynomial w').map g' = (G.fam.FamilyHeckePolynomial w).map g := by
  obtain ⟨j1, j2⟩ := hF.f0_join B _ _ _ _ _ _ _ _ _ _ (swap Δ h).d11 (swap Δ h).base
  obtain ⟨a1, a2, -, -, -, a6, -, -, a9⟩ := G.datumOf
  obtain ⟨E, eF, -, e2, e3, e4, e5, e6, e7, e8, -⟩ := j1 G.D.F a1
  obtain ⟨hkk, nn, hnn, ok⟩ := exists_level G.D E eF (by rw [e2, a2, eF]; rfl) a6 e6 ⟨e7, e8⟩
  let D := G.D.chg E.kk hkk E.vv E.hvv E.usesPlaceSet nn hnn
  have hD : DatumOf (swap Δ h).d11 D := ⟨a1, a2, e3, e4, e5, a6, ok.1, ok.2, a9⟩
  obtain ⟨A, hA, hΩ, seed⟩ : ∃ A : F0 D, ArisesFromData D (swap Δ h).d8 A ∧ A.IsDisjointTotallyRealField Δ.d10.Ω ∧ ArtinGalois.Fam.Seed A c G.φ0 := by
    obtain ⟨A, ⟨b1, -, -, b4, -, b6⟩, -⟩ := j2 D hD
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := G.initialFamilyOf
    have eM : A.M = G.A.M := b4.trans c4.symm
    have least : ∀ σ P, DworkFamily.St.Ind σ P → LieOverSamePlace A.Gv P A.Pv → G.A.w σ = -(B.b * B.κ : ℤ) := fun σ P i s => by
      have ov : ArtinGalois.Data.Over B.p P := by obtain ⟨g, -, rfl⟩ := exists_ind Bz i; exact isOver (Bz.char_inducedPlace g)
      have i0 : DworkFamily.St.Ind B.jp Δ.d3.P := Δ.base.2.2.2.1 ▸ Δ.d3.hP
      have ag := agree_E Δ Bz i i0 (A.vp P _ ⟨ov.1, Eq.trans (samePl_mono A.hGv.1 ov.1 A.hPv.1 s) A.hPv.2⟩ i0)
      have t := A.ht P ov σ i ag 1
      rw [eM, b1.trans c1.symm] at t
      have : Multiset.count (-A.w σ) {-G.A.w σ} = Multiset.count (-A.w σ) {-A.w σ} := (G.A.ht P ov σ i ag 1 _).trans (t _).symm
      rw [← A.least σ P i s, eq_comm]
      simpa [Multiset.count_singleton] using this
    exact ⟨{ G.A with usesPlaceSet := A.usesPlaceSet, hE := A.hE, vp := A.vp, Gv := A.Gv, hGv := eM ▸ A.hGv, Pv := A.Pv, hPv := A.hPv, small := eM ▸ A.small,
                      least := least, c0 := A.c0, hc0 := A.hc0, dW := A.dW, a := A.a, isW := eM ▸ A.isW },
      ⟨c1, c2, c3, c4, c5, b6⟩, G.isOmega₂, ok, G.seed.2⟩
  obtain ⟨𝔊, h𝔊⟩ := hF.complexes B D c ok
  obtain ⟨⟨f⟩, ha⟩ := (hF.f10_1 B D A c G.φ0 seed).2 𝔊 h𝔊
  obtain ⟨-, ⟨x', hx', -⟩, k, -⟩ := hF.f9_2b B D c 𝔊 G.φ0 f (ha f).1
  obtain ⟨g', hg', -⟩ := k x' hx'
  have res : ∀ {D : Datum B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ} {f : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {x} {g : f.TT →+* Germ D c}, f.LiesOverAnchor x → ToGerm x g →
      ToGerm f.x0 (g.comp (algebraMap f.A f.TT)) ∧ ∀ w, (f.FamilyHeckePolynomial w).map g = (f.H w).map (g.comp (algebraMap f.A f.TT)) := fun a b =>
    ⟨⟨b.1, b.2.1, b.2.2.1, fun t => (b.2.2.2 _).trans (RingHom.congr_fun a t)⟩, fun w => by
      rw [ArtinGalois.Fam.FamilyThroughAnchor.FamilyHeckePolynomial, ArtinGalois.Fam.Cmp.H, Polynomial.map_map, Polynomial.map_map]; rfl⟩
  refine ⟨⟨D, hD, A, hA, hΩ, 𝔊, G.φ0, seed, f, (ha f).2.1.some⟩, x', g', rfl, rfl, hx', hg'.1, hg'.2.2.2, fun _ => .rfl, fun w hw => ⟨w, fun _ _ => id, ?_⟩⟩
  exact ((res hx' hg').2 w).trans (((res hx hg).2 w).trans ((hF.f9_2b B G.D c G.𝔊 G.φ0 G.fam (isOrigin hF G)).2.2.2
    E.kk hkk E.vv E.hvv E.usesPlaceSet nn hnn 𝔊 f _ _ (ha f).1 (res hx hg).1 (res hx' hg').1 w hw)).symm

end ArtinSoluble.Main.CrystallineBoundaryPoints
