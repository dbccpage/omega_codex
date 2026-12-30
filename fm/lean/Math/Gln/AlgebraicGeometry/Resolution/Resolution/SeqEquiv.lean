import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Resolution.StrongResolution
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem mem_specMap_asIdeal {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    (q : PrimeSpectrum B) (a : A) :
    a ∈ ((Spec.map ψ) q).asIdeal ↔ (ConcreteCategory.hom ψ) a ∈ q.asIdeal := Iff.rfl

private theorem vanishing_specMap {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ]
    (W : Set (PrimeSpectrum A)) :
    PrimeSpectrum.vanishingIdeal (⇑(Spec.map φ) ⁻¹' W)
      = Ideal.map (ConcreteCategory.hom φ) (PrimeSpectrum.vanishingIdeal W) := by
  have hinv : ∀ p : PrimeSpectrum (A : Type u),
      ((Spec.map φ) ((Spec.map (inv φ)) p) : PrimeSpectrum (A : Type u)) = p := by
    intro p
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro a
    constructor
    · intro hmem
      have h1 : (ConcreteCategory.hom (inv φ)) ((ConcreteCategory.hom φ) a) ∈ p.asIdeal :=
        (mem_specMap_asIdeal (inv φ) p _).mp ((mem_specMap_asIdeal φ _ a).mp hmem)
      rwa [IsIso.hom_inv_id_apply] at h1
    · intro hmem
      refine (mem_specMap_asIdeal φ _ a).mpr ?_
      refine (mem_specMap_asIdeal (inv φ) p _).mpr ?_
      rw [IsIso.hom_inv_id_apply]
      exact hmem
  apply le_antisymm
  · intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    have hmem : (ConcreteCategory.hom (inv φ)) a ∈ PrimeSpectrum.vanishingIdeal W := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro p hp
      have h1 : (Spec.map φ) ((Spec.map (inv φ)) p) ∈ W :=
        cast (congrArg (fun x : PrimeSpectrum (A : Type u) => x ∈ W) (hinv p)).symm hp
      exact (mem_specMap_asIdeal (inv φ) p a).mp (ha _ h1)
    have h3 : (ConcreteCategory.hom φ) ((ConcreteCategory.hom (inv φ)) a) = a := by
      rw [IsIso.inv_hom_id_apply]
    have h5 := Ideal.mem_map_of_mem (ConcreteCategory.hom φ) hmem
    rwa [h3] at h5
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [PrimeSpectrum.mem_vanishingIdeal] at ha
    rw [Ideal.mem_comap, PrimeSpectrum.mem_vanishingIdeal]
    intro q hq
    exact (mem_specMap_asIdeal φ q a).mp (ha _ hq)

private theorem vanishing_transfer {Y Y' : Scheme.{u}} (ψ : Y' ⟶ Y) [IsIso ψ]
    (T : Set Y) (U : Y.affineOpens) (hV : IsAffineOpen (ψ ⁻¹ᵁ (U : Y.Opens))) :
    PrimeSpectrum.vanishingIdeal (⇑hV.fromSpec ⁻¹' (⇑ψ ⁻¹' T))
      = Ideal.map (ConcreteCategory.hom (ψ.app (U : Y.Opens)))
          (PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' T)) := by
  have : IsIso (ψ.app (U : Y.Opens)) := inferInstance
  have hU : IsAffineOpen (U : Y.Opens) := U.2
  have happ : ψ.appLE (U : Y.Opens) (ψ ⁻¹ᵁ (U : Y.Opens)) le_rfl = ψ.app (U : Y.Opens) := by
    simp [Scheme.Hom.appLE]
  have hsq : Spec.map (ψ.app (U : Y.Opens)) ≫ hU.fromSpec = hV.fromSpec ≫ ψ := by
    rw [← happ]
    exact AlgebraicGeometry.IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV le_rfl
  have hpt : ∀ z, ψ (hV.fromSpec z) = hU.fromSpec ((Spec.map (ψ.app (U : Y.Opens))) z) := by
    intro z
    have h := congrArg
      (fun m : Spec Γ(Y', ψ ⁻¹ᵁ (U : Y.Opens)) ⟶ Y => ⇑m z) hsq
    simpa using h.symm
  refine Eq.trans ?_ (vanishing_specMap (ψ.app (U : Y.Opens)) (⇑hU.fromSpec ⁻¹' T))
  exact congrArg PrimeSpectrum.vanishingIdeal
    (Set.ext fun z => iff_of_eq (congrArg (fun y => y ∈ T) (hpt z)))

private theorem maximalIdeal_transfer {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {a : R}
    (h : a ∈ IsLocalRing.maximalIdeal R) : e a ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  intro hu
  exact h (by simpa using hu.map (e.symm : S →+* R))

private theorem isRegularSystemOfParameters_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : IsRegularSystemOfParameters R n x) :
    IsRegularSystemOfParameters S n (fun i => e (x i)) := by
  obtain ⟨hspan, hdim⟩ := h
  have hle : Ideal.span (Set.range fun i => e (x i)) ≤ IsLocalRing.maximalIdeal S := by
    rw [Ideal.span_le]
    rintro z ⟨i, rfl⟩
    show e (x i) ∈ IsLocalRing.maximalIdeal S
    refine maximalIdeal_transfer e ?_
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hge : IsLocalRing.maximalIdeal S ≤ Ideal.span (Set.range fun i => e (x i)) := by
    intro y hy
    have h1 : Ideal.span (Set.range x)
        ≤ Ideal.comap (e : R →+* S) (Ideal.span (Set.range fun i => e (x i))) := by
      rw [Ideal.span_le]
      rintro z ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe]
      exact Ideal.subset_span ⟨i, rfl⟩
    have h2 : e.symm y ∈ IsLocalRing.maximalIdeal R := maximalIdeal_transfer e.symm hy
    have h3 : e.symm y ∈ Ideal.span (Set.range x) := by rw [hspan]; exact h2
    have h4 := h1 h3
    rw [Ideal.mem_comap] at h4
    simpa using h4
  exact ⟨le_antisymm hle hge, hdim.trans (ringKrullDim_eq_of_ringEquiv e)⟩

private theorem isRegularSystemOfParameters_congr {R : Type u} [CommRing R] [IsLocalRing R]
    (n : ℕ) {x y : Fin n → R} (h : ∀ i, x i = y i) (hy : IsRegularSystemOfParameters R n y) :
    IsRegularSystemOfParameters R n x := by
  have hxy : x = y := funext h
  rw [hxy]
  exact hy

private theorem iso_inv_comp_eq_comp_inv {W Y Z T : Scheme.{u}} (a : W ≅ Y) (b : Z ≅ T)
    (p : W ⟶ Z) (q : Y ⟶ T) (hw : a.hom ≫ q = p ≫ b.hom) :
    a.inv ≫ p = q ≫ b.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem eqToIso_hom_comp_structMap {X : Scheme.{u}} (s : BlowupSeq X) {i j : ℕ}
    (hij : i = j) : (eqToIso (congrArg s.obj hij)).hom ≫ s.structMap j = s.structMap i := by
  subst hij
  simp

private theorem iso_hom_comp_structMap {X : Scheme.{u}} {B B' : BlowupSeq X}
    (e : ∀ i : ℕ, i ≤ B.length → (B.obj i ≅ B'.obj i))
    (h0 : (e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom)
    (hstep : ∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.blowupMap i = B.blowupMap i ≫ (e i hi.le).hom) :
    ∀ (i : ℕ) (hi : i ≤ B.length), (e i hi).hom ≫ B'.structMap i = B.structMap i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [B'.structMap_zero, B.structMap_zero]
    exact h0
  | succ n ih =>
    intro hi
    have hn : n < B.length := hi
    rw [B'.structMap_succ, B.structMap_succ, ← Category.assoc]
    show ((e (n + 1) hn).hom ≫ B'.blowupMap n) ≫ B'.structMap n
      = B.blowupMap n ≫ B.structMap n
    rw [hstep n hn, Category.assoc, ih hn.le]

private theorem mem_support_of_mem_support_comap {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    (I : Z.IdealSheafData) {x : Y} (hx : x ∈ (I.comap g).support) : g x ∈ I.support := by
  have h := Scheme.IdealSheafData.support_comap I g
  rw [h] at hx
  exact hx

private theorem mem_support_comap_of_iso {Y Z : Scheme.{u}} (g : Y ≅ Z) (I : Z.IdealSheafData)
    {x : Z} (hx : x ∈ I.support) : g.inv x ∈ (I.comap g.hom).support := by
  have hI : (I.comap g.hom).comap g.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hx' : x ∈ ((I.comap g.hom).comap g.inv).support := by rw [hI]; exact hx
  exact mem_support_of_mem_support_comap g.inv (I.comap g.hom) hx'

private theorem isIso_restrict_congr {Y Z : Scheme.{u}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (U : Z.Opens) (h : IsIso (f₁ ∣_ U)) : IsIso (f₂ ∣_ U) := by
  subst hf
  exact h

private theorem isOpenMap_iso_hom {Y Z : Scheme.{u}} (g : Y ≅ Z) : IsOpenMap (⇑g.hom) :=
  (Scheme.homeoOfIso g).isOpenMap

private theorem resolution_lemma55 {Y Y' X : Scheme.{u}} (g : Y ≅ Y') (p : Y ⟶ X)
    (S : TopologicalSpace.Closeds X) (hS : ResolutionDef8 (reducedPreimage p S)) :
    ResolutionDef8 (reducedPreimage (g.inv ≫ p) S) := by
  intro y'
  obtain ⟨hreg, U, hy, n, fs, J, hrsp, hideal⟩ := hS (g.inv.base y')
  have hsi : IsIso (g.inv.stalkMap y') := inferInstance
  have hV : IsAffineOpen (g.inv ⁻¹ᵁ (U : Y.Opens)) := U.2.preimage_of_isIso g.inv
  have he : ∀ t, (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv t
      = (ConcreteCategory.hom (g.inv.stalkMap y')) t := fun _ => rfl
  have hnat : ∀ s : Γ(Y, (U : Y.Opens)),
      (ConcreteCategory.hom (Y'.presheaf.germ (g.inv ⁻¹ᵁ (U : Y.Opens)) y' hy))
          ((ConcreteCategory.hom (g.inv.app (U : Y.Opens))) s)
        = (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
            ((ConcreteCategory.hom (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) s) := by
    intro s
    rw [he]
    simp
  refine ⟨?_, ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩, hy, n,
    fun i => (ConcreteCategory.hom (g.inv.app (U : Y.Opens))) (fs i), J, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv
  · refine isRegularSystemOfParameters_congr n (fun i => hnat (fs i)) ?_
    exact isRegularSystemOfParameters_ringEquiv
      (asIso (g.inv.stalkMap y')).commRingCatIsoToRingEquiv n
      (fun i => (ConcreteCategory.hom
        (Y.presheaf.germ (U : Y.Opens) (g.inv.base y') hy)) (fs i)) hrsp
  · have h1 : (reducedPreimage (g.inv ≫ p) S).ideal ⟨g.inv ⁻¹ᵁ (U : Y.Opens), hV⟩
        = PrimeSpectrum.vanishingIdeal
            (⇑hV.fromSpec ⁻¹' (⇑(g.inv ≫ p) ⁻¹' (S : Set X))) := by
      simp [reducedPreimage, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have h2 : (reducedPreimage p S).ideal U
        = PrimeSpectrum.vanishingIdeal (⇑U.2.fromSpec ⁻¹' (⇑p ⁻¹' (S : Set X))) := by
      simp [reducedPreimage, Scheme.IdealSheafData.vanishingIdeal_ideal]
    have hcomp : (⇑(g.inv ≫ p) ⁻¹' (S : Set X)) = ⇑g.inv ⁻¹' (⇑p ⁻¹' (S : Set X)) := by
      ext z
      simp
    rw [h1, hcomp, vanishing_transfer g.inv (⇑p ⁻¹' (S : Set X)) U hV, ← h2, hideal,
      Ideal.map_span]
    simp [map_prod]

theorem BlowupSeq.Equiv.symm {X : Scheme.{u}} {B B' : BlowupSeq X}
    (h : B.Equiv B') : B'.Equiv B := by
  obtain ⟨hL, e, h0, hstep, descentField1⟩ := h
  have p1 : (e 0 (Nat.zero_le _)).inv ≫ B.isoZero.hom = B'.isoZero.hom := by
    rw [Iso.inv_comp_eq]
    exact h0.symm
  have p2 : ∀ (i : ℕ) (hi : i < B'.length),
      (e (i + 1) (by omega)).inv ≫ B.blowupMap i
        = B'.blowupMap i ≫ (e i (by omega)).inv := by
    intro i hi
    have hi' : i < B.length := by omega
    exact iso_inv_comp_eq_comp_inv (e (i + 1) hi') (e i hi'.le) (B.blowupMap i)
      (B'.blowupMap i) (hstep i hi')
  have p3 : ∀ (i : ℕ) (hi : i < B'.length),
      (B.center i).comap (e i (by omega)).inv = B'.center i := by
    intro i hi
    have hi' : i < B.length := by omega
    rw [← descentField1 i hi', ← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  exact ⟨hL.symm, fun i hi => (e i (by omega)).symm, p1, p2, p3⟩

theorem BlowupSeq.Equiv.trans {X : Scheme.{u}} {B B' B'' : BlowupSeq X}
    (h : B.Equiv B') (h' : B'.Equiv B'') : B.Equiv B'' := by
  obtain ⟨hL, e, h0, hstep, descentField1⟩ := h
  obtain ⟨hL', g, g0, gstep, gcen⟩ := h'
  have p1 : ((e 0 (Nat.zero_le _)).hom ≫ (g 0 (Nat.zero_le _)).hom) ≫ B''.isoZero.hom
      = B.isoZero.hom := by
    rw [Category.assoc, g0, h0]
  have p2 : ∀ (i : ℕ) (hi : i < B.length),
      ((e (i + 1) hi).hom ≫ (g (i + 1) (by omega)).hom) ≫ B''.blowupMap i
        = B.blowupMap i ≫ ((e i hi.le).hom ≫ (g i (by omega)).hom) := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Category.assoc, gstep i hi', ← Category.assoc, hstep i hi, Category.assoc]
  have p3 : ∀ (i : ℕ) (hi : i < B.length),
      (B''.center i).comap ((e i hi.le).hom ≫ (g i (by omega)).hom) = B.center i := by
    intro i hi
    have hi' : i < B'.length := by omega
    rw [Scheme.IdealSheafData.comap_comp, gcen i hi', descentField1 i hi]
  exact ⟨hL.trans hL', fun i hi => (e i hi) ≪≫ (g i (by omega)), p1, p2, p3⟩

theorem BlowupSeq.Equiv.exists_topIso {X : Scheme.{u}} {B B' : BlowupSeq X}
    (h : B.Equiv B') :
    ∃ e : B.top ≅ B'.top, e.hom ≫ B'.topMap = B.topMap := by
  obtain ⟨hL, e, h0, hstep, _⟩ := h
  refine ⟨e B.length le_rfl ≪≫ eqToIso (congrArg B'.obj hL), ?_⟩
  rw [BlowupSeq.topMap_eq_structMap, BlowupSeq.topMap_eq_structMap, Iso.trans_hom,
    Category.assoc, eqToIso_hom_comp_structMap B' hL]
  exact iso_hom_comp_structMap e h0 hstep B.length le_rfl

theorem IsStrongResolution.of_equiv (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    {B B' : BlowupSeq X} (h : B.Equiv B') (hB : IsStrongResolution k X f B) :
    IsStrongResolution k X f B' := by
  obtain ⟨ε, hε⟩ := h.exists_topIso
  obtain ⟨hs, hp, hiso, hd, hc, hsnc⟩ := hB
  have hmap : B'.topMap = ε.inv ≫ B.topMap := by
    rw [← hε, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have q1 : AlgebraicGeometry.Smooth (B'.topMap ≫ f) := by
    have := hs
    rw [hmap, Category.assoc]
    infer_instance
  have q2 : AlgebraicGeometry.IsProper B'.topMap := by
    have := hp
    rw [hmap]
    infer_instance
  have q3 : CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict B'.topMap f.smoothLocus) := by
    have hres : IsIso (ε.hom ∣_ (B'.topMap ⁻¹ᵁ f.smoothLocus)) := inferInstance
    have hA : IsIso (ε.hom ∣_ (B'.topMap ⁻¹ᵁ f.smoothLocus) ≫ B'.topMap ∣_ f.smoothLocus) := by
      have h0 : IsIso ((ε.hom ≫ B'.topMap) ∣_ f.smoothLocus) :=
        isIso_restrict_congr hε.symm f.smoothLocus hiso
      rw [AlgebraicGeometry.morphismRestrict_comp] at h0
      exact h0
    exact IsIso.of_isIso_comp_left (ε.hom ∣_ (B'.topMap ⁻¹ᵁ f.smoothLocus))
      (B'.topMap ∣_ f.smoothLocus)
  have q4 : Dense (⇑B'.topMap ⁻¹' (f.smoothLocus : Set X)) := by
    have hpre : ⇑B'.topMap ⁻¹' (f.smoothLocus : Set X)
        = ⇑ε.inv ⁻¹' (⇑B.topMap ⁻¹' (f.smoothLocus : Set X)) := by
      rw [hmap]
      ext x
      simp
    rw [hpre]
    exact hd.preimage (isOpenMap_iso_hom ε.symm)
  have q5 : B'.CentersOver ((singularLocus f : TopologicalSpace.Closeds X) : Set X) := by
    obtain ⟨hL, eiso, h0, hstep, descentField1⟩ := h
    intro i hi x hx
    have hi' : i < B.length := by omega
    have hy := mem_support_comap_of_iso (eiso i hi'.le) (B'.center i) hx
    rw [descentField1 i hi'] at hy
    have hpt := hc i hi' _ hy
    have hkey : (eiso i hi'.le).hom ≫ B'.structMap i = B.structMap i :=
      iso_hom_comp_structMap eiso h0 hstep i hi'.le
    have hinv : (eiso i hi'.le).inv ≫ B.structMap i = B'.structMap i := by
      rw [← hkey, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hval : B'.structMap i x = B.structMap i ((eiso i hi'.le).inv x) := by
      rw [← hinv]
      simp
    rw [hval]
    exact hpt
  have q6 : ResolutionDef8 (reducedPreimage B'.topMap (singularLocus f)) := by
    rw [hmap]
    exact resolution_lemma55 ε B.topMap (singularLocus f) hsnc
  exact ⟨q1, q2, q3, q4, q5, q6⟩

end Hironaka

end
