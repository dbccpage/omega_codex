import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermFibreProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.LocalSheets
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.GermsStrictlyHenselian
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace GermFibreAcyclic
open GermRingSpectrum GermFibreProduct
set_option linter.unusedSectionVars false
variable {Λ : Type} [CommRing Λ]
theorem subsingleton_of_injective₂ {α β : Type*} {f : α → β} (hf : Function.Injective f) (h : Subsingleton β) : Subsingleton α :=
  ⟨fun a b => hf (h.elim _ _)⟩
theorem subsingleton_of_surjective₂ {α β : Type*} {f : α → β} (hf : Function.Surjective f) (h : Subsingleton α) : Subsingleton β :=
  ⟨fun a b => by obtain ⟨a', rfl⟩ := hf a; obtain ⟨b', rfl⟩ := hf b; rw [h.elim a' b']⟩
theorem tri_acyc {X : SmallScheme₂} {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (h : ∀ n, Subsingleton (EtaleHypercohomology K₃ n)) :
    T.a.Acyc := by
  intro m n hk
  obtain rfl : n = m := by omega
  have e : ∀ c : EtaleHypercohomology K₁ n, T.a.act c n hk = T.a.comp c (𝟙 X) n := fun c => DerivedArrowOver.act_id_map _ _ _
  simp only [e]
  refine ⟨fun c c' hc => ?_, fun x => ?_⟩
  · have h0 : T.a.comp (c - c') (𝟙 X) n = 0 := by
      have := DerivedArrowOver.comp_add T.a (c - c') c' (fg := 𝟙 X) (k := n) (by simp) (by simp)
      rw [sub_add_cancel] at this
      simp only at hc
      rw [hc] at this
      simpa using this
    obtain ⟨y, hy⟩ := T.ex₁ (n - 1) n (by omega) (done Λ X) (c - c') h0
    have : y = 0 := (h (n - 1)).elim _ _
    rw [this, DerivedArrowOver.comp_zero] at hy
    exact sub_eq_zero.1 hy.symm
  · have hb : T.b.comp x (𝟙 X) n = 0 := (h n).elim _ _
    obtain ⟨y, hy⟩ := T.ex₂ n (done Λ X) x hb
    exact ⟨y, hy⟩
theorem cone_zero {X Zc : SmallScheme₂} (i : Zc ⟶ X) [IsClosedImmersion i] {M P C : D Λ X}
    {q : DerivedArrowOver i 0 ((derivedEtalePullback Λ i).obj M) P} (hq : q.IsPush) {e : DerivedArrowOver (𝟙 X) 0 P M} (he : q.comp e i 0 = DerivedArrowOver.cartesianArrow i M)
    (T : Tri M P C) (hT : T.a = e) : IsZero ((derivedEtalePullback Λ i).obj C) := by
  obtain ⟨T0, A⟩ := T.exists_pull i (DerivedArrowOver.cartesianArrow i M) (DerivedArrowOver.cartesianArrow i P) (DerivedArrowOver.cartesianArrow i C) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hqc : q.IsCartesianOfDegree := hq.isCartesianOfDegree_closed
  obtain ⟨u, hu⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree i P).bij (𝟙 _) i (by simp) 0 0 (by simp) ((derivedEtalePullback Λ i).obj M)).2 q
  simp only at hu
  have huc : u.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hu ▸ hqc) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 : ((DerivedArrowOver.cartesianArrow i P).comp e i 0).IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp_left huc ?_
    rw [← DerivedArrowOver.comp_assoc (ef := i) (a := 0) (b := 0) (c := 0) u (DerivedArrowOver.cartesianArrow i P) e (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hu, he]
    exact DerivedArrowOver.cart_isCartesianOfDegree _ _
  have h2 : T0.a.IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := i) (k := 0) (by simp) (by simp) ?_ (DerivedArrowOver.cart_isCartesianOfDegree i M)
    rw [A.a, hT]
    exact h1
  exact T0.isCartesianOfDegree_a_iff.1 h2
theorem hypercohomology_empty {W : SmallScheme₂} [IsEmpty W] (K : D Λ W) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  have hb := @HH_disjoint_union_bijective Λ _ W Empty _ (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun x => (IsEmpty.false x).elim) K n
  exact ⟨fun a b => hb.1 (funext fun i => i.elim)⟩
variable {T T' Y : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
  [TopologicalSpace Y] [CHaus Y]
theorem pointwiseZero_push (hSH : ∀ x : T', SH (gm x)) (φ : C(T', T)) (t : T) (ι : C(Y, T'))
    (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t) (hr : Set.range ι = φ ⁻¹' {t}) {C : D Λ (germFibreProduct₂ φ t)} (hC : Bdd C)
    (h0 : IsZero ((derivedEtalePullback Λ (fibreToGermFibreProduct φ t ι h)).obj C)) {L : D Λ (SpecContinuousFunctions T')} {p : DerivedArrowOver (zj φ t) 0 C L} (hp : p.IsPush) :
    ZeroAtClosedPoints L := by
  intro x
  haveI := hSH x
  haveI := qsZ φ t
  haveI := qsC T'
  refine stalk_zero x (hp.bdd hC) fun n => ?_
  by_cases hx : φ x = t
  · obtain ⟨l, hl⟩ := factor φ t x hx
    have sq : IsPullback l (𝟙 _) (zj φ t) (lc x) := by
      have := ((IsPullback.of_horiz_isIso (CommSq.mk (show 𝟙 (Sp (gm x)) ≫ l = l ≫ 𝟙 (germFibreProduct₂ φ t) by simp))).paste_vert
        (IsKernelPair.id_of_mono (zj φ t))).flip
      rw [Category.comp_id, hl] at this
      exact this
    obtain ⟨ψ, hψ⟩ := exists_isBC sq p (DerivedArrowOver.cartesianArrow l C) (DerivedArrowOver.cartesianArrow (lc x) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hψp : ψ.IsPush := bcAlong_of_isProEt (zj φ t) (lc x) (lc_proEt x) ψ p _ _ hψ hC hp
    refine subsingleton_of_injective₂ (hψp.acyc n n (by simp)).1 ?_
    obtain ⟨y, hy⟩ : x ∈ Set.range ι := by rw [hr]; exact hx
    have hz : pt x ≫ l = evalPoint y ≫ fibreToGermFibreProduct φ t ι h := by
      rw [← cancel_mono (zj φ t), Category.assoc, hl, pt_lc, Category.assoc, iz_comp_zj, evc_comp_spc, hy]
    have hA : AcycMap Λ (pt x) := acycMap_sh (gm x) (rho x)
    have hB : Bdd ((derivedEtalePullback Λ l).obj C) := (DerivedArrowOver.cart_isCartesianOfDegree l C).bdd hC
    refine subsingleton_of_injective₂ (hA _ hB n n (by simp)).1 ?_
    have hZ : IsZero ((derivedEtalePullback Λ (pt x)).obj ((derivedEtalePullback Λ l).obj C)) :=
      (Functor.map_isZero (derivedEtalePullback Λ (evalPoint y)) h0).of_iso
        (((derivedPullbackCompIso Λ (pt x) l _ hz).app C).trans ((derivedPullbackCompIso Λ (evalPoint y) (fibreToGermFibreProduct φ t ι h) _ rfl).app C).symm)
    exact (isZero_iff_hypercohomology _).1 hZ n
  · haveI := empty φ t x hx
    obtain ⟨ψ, hψ⟩ := exists_isBC (IsPullback.of_hasPullback (zj φ t) (lc x)) p (DerivedArrowOver.cartesianArrow _ C)
      (DerivedArrowOver.cartesianArrow (lc x) L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hψp : ψ.IsPush := bcAlong_of_isProEt (zj φ t) (lc x) (lc_proEt x) ψ p _ _ hψ hC hp
    exact subsingleton_of_injective₂ (hψp.acyc n n (by simp)).1 (hypercohomology_empty (W := wS φ t x) _ n)
theorem key (hCP : VanishingOfZeroAtClosedPoints Λ) (hSH : ∀ x : T', SH (gm x)) (φ : C(T', T)) (t : T) (ι : C(Y, T'))
    (h : spc ι ≫ spc φ = specStructureMap Y ≫ evalPoint t) (hι : Function.Injective ι) (hr : Set.range ι = φ ⁻¹' {t}) :
    AcycMap Λ (fibreToGermFibreProduct φ t ι h) := by
  haveI := isClosedImmersion_iz φ t ι h hι
  intro M hM
  obtain ⟨a, ha⟩ := hM
  haveI : ((derivedEtalePullback Λ (fibreToGermFibreProduct φ t ι h)).obj M).IsGE a := EtaleCohomologyTheory.IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree _ M) a a (by simp)
  obtain ⟨P, q, -, hq⟩ := DerivedArrowOver.exists_push (fibreToGermFibreProduct φ t ι h) ((derivedEtalePullback Λ (fibreToGermFibreProduct φ t ι h)).obj M) a
  obtain ⟨e, he⟩ := (hq.bij (𝟙 _) (fibreToGermFibreProduct φ t ι h) (by simp) 0 0 (by simp) M).2 (DerivedArrowOver.cartesianArrow _ M)
  simp only at he
  obtain ⟨C, Tr, hTr⟩ := Tri.exists_cone e
  have hP : Bdd P := hq.bdd ⟨a, inferInstance⟩
  have hC : Bdd C := Tr.bdd₃ ⟨a, ha⟩ hP
  have h0 := cone_zero (fibreToGermFibreProduct φ t ι h) hq he Tr hTr
  obtain ⟨b, hb⟩ := hC
  obtain ⟨L, p, -, hp⟩ := DerivedArrowOver.exists_push (zj φ t) C b
  have hN := pointwiseZero_push hSH φ t ι h hr ⟨b, hb⟩ h0 hp
  have hL := hCP T' L (hp.bdd ⟨b, hb⟩) hN
  have hCs : ∀ n, Subsingleton (EtaleHypercohomology C n) := fun n => subsingleton_of_surjective₂ (hp.acyc n n (by simp)).2 (hL n)
  have heA : e.Acyc := by rw [← hTr]; exact tri_acyc Tr hCs
  rw [← he]
  exact hq.acyc.comp heA _ _
end GermFibreAcyclic
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
open GermRingSpectrum GermFibreProduct GermFibreAcyclic
variable (Λ : Type) [CommRing Λ]
theorem pushforwardStalkAcyclic_of_closedPoint (hCP : VanishingOfZeroAtClosedPoints Λ) : PushforwardStalkAcyclic Λ := by
  intro T T' _ _ _ _ φ n K' K a hK' ha t Y _ _ ι hι hr h b hb
  haveI : SH (gm t) := strictlyHenselian_germ t
  have hSH : ∀ x : T', SH (gm x) := fun x => strictlyHenselian_germ x
  haveI := qsC T
  haveI := qsC T'
  obtain ⟨aG, haG⟩ := exists_isBC (z_sq φ t) a (DerivedArrowOver.cartesianArrow (zj φ t) K') (DerivedArrowOver.cartesianArrow (lc t) K) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have haGp : aG.IsPush := bcAlong_of_isProEt (spc φ) (lc t) (lc_proEt t) aG a _ _ haG hK' ha
  have htr : (DerivedArrowOver.tr K' (fibreToGermFibreProduct φ t ι h) (zj φ t) (spc ι) (iz_comp_zj φ t ι h)).Acyc :=
    (key hCP hSH φ t ι h hι hr).acyc (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) ((DerivedArrowOver.cart_isCartesianOfDegree (zj φ t) K').bdd hK')
  have hE : (DerivedArrowOver.tr K (pt t) (lc t) (evalPoint t) (pt_lc t)).Acyc :=
    (acycMap_sh (gm t) (rho t)).acyc (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) ((DerivedArrowOver.cart_isCartesianOfDegree (lc t) K).bdd (ha.bdd hK'))
  have e1 : specStructureMap Y ≫ pt t ≫ lc t = specStructureMap Y ≫ evalPoint t := by rw [pt_lc]
  have key2 : b.comp (DerivedArrowOver.tr K (pt t) (lc t) (evalPoint t) (pt_lc t)) (specStructureMap Y ≫ pt t) n =
      (DerivedArrowOver.tr K' (fibreToGermFibreProduct φ t ι h) (zj φ t) (spc ι) (iz_comp_zj φ t ι h)).comp aG (specStructureMap Y ≫ pt t) n (iz_comp_zp φ t ι h) := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree (lc t) K).bij (specStructureMap Y ≫ pt t) (specStructureMap Y ≫ evalPoint t) (by rw [Category.assoc, pt_lc]) n n
      (by simp) _).1
    simp only
    rw [DerivedArrowOver.comp_assoc (fg := evalPoint t) (a := n) (b := 0) (c := n) b _ (DerivedArrowOver.cartesianArrow (lc t) K) rfl (pt_lc t)
        (by rw [Category.assoc, pt_lc]) (by simp) (by simp) (by simp), DerivedArrowOver.tr_comp_cart_eq_cart, hb,
      DerivedArrowOver.comp_assoc (fg := zj φ t ≫ spc φ) (a := n) (b := n) (c := n) _ aG (DerivedArrowOver.cartesianArrow (lc t) K) (iz_comp_zp φ t ι h)
        (z_sq φ t).w.symm (by rw [Category.assoc, pt_lc]) (by simp) (by simp) (by simp), haG.w,
      ← DerivedArrowOver.comp_assoc (ef := spc ι) (a := 0) (b := n) (c := n) _ (DerivedArrowOver.cartesianArrow (zj φ t) K') a (iz_comp_zj φ t ι h) rfl h
        (by simp) (by simp) (by simp), DerivedArrowOver.tr_comp_cart_eq_cart]
  have hcomp : (b.comp (DerivedArrowOver.tr K (pt t) (lc t) (evalPoint t) (pt_lc t)) (specStructureMap Y ≫ pt t) n).Acyc := by
    rw [key2]; exact htr.comp haGp.acyc _ _
  exact DerivedArrowOver.Acyc.of_comp_right _ _ hcomp hE
theorem topologicalProperBaseChange_of_closedPoint (hCP : VanishingOfZeroAtClosedPoints Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) : TopologicalProperBaseChange Λ := topologicalProperBaseChange_of_stalkAcyclic Λ (pushforwardStalkAcyclic_of_closedPoint Λ hCP) closedPointIsoCriterion₂
end UniformisedCohomology
end
end
