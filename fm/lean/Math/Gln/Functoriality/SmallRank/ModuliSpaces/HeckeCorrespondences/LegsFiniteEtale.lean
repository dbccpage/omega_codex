import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.LegsFormallyUnramified
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.FibresAsCosets
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusLattice
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace CorrespondenceLegEtale

theorem exists_ring {T R : Type} [CommRing T] [CommRing R] (m : Sp T ⟶ Sp R) : ∃ s : R →+* T, spm s = m :=
  ⟨(Spec.preimage m).hom, Spec.map_preimage m⟩

theorem fin_of_geom {X Y : SmallScheme₄} (d : X ⟶ Y) [IsProper d]
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y), {x : Sp Ω ⟶ X | x ≫ d = y}.Finite) : IsFinite d := by
  suffices LocallyQuasiFinite d from IsFinite.of_isProper_of_locallyQuasiFinite d
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨w, hw⟩ := _root_.UnitaryShimuraModels.Hf.ex_geom (d x)
  have hf : (d ⁻¹' {d x}).Finite := by
    convert _root_.UnitaryShimuraModels.ValuativeTestSquares.finite_fibre d w (h _ w) (IsLocalRing.closedPoint _) using 3
    exact (hw _).symm
  exact _root_.UnitaryShimuraModels.ValuativeTestSquares.quasiFiniteAt_of_finite_fibre d x hf

def fibre {Ω : Type} [Field Ω] {C Xe Ce Y : SmallScheme₄} {cc : C ⟶ Y} {g : Xe ⟶ Y} {gC : Ce ⟶ C} {d : Ce ⟶ Xe}
    (pb : IsPullback gC d cc g) (x : Sp Ω ⟶ Xe) :
    {z : Sp Ω ⟶ Ce // z ≫ d = x} ≃ {y : Sp Ω ⟶ C // y ≫ cc = x ≫ g} where
  toFun z := ⟨z.1 ≫ gC, by rw [Category.assoc, pb.w, ← Category.assoc, z.2]⟩
  invFun y := ⟨pb.lift y.1 x y.2, pb.lift_snd _ _ _⟩
  left_inv z := Subtype.ext (pb.hom_ext (pb.lift_fst _ _ _) ((pb.lift_snd _ _ _).trans z.2.symm))
  right_inv y := Subtype.ext (pb.lift_fst _ _ _)

theorem leg_et (c : Cx) {C : SmallScheme₄} (cc : C ⟶ c.S.X) [hp : IsProper cc] (N : ℕ)
    (hN : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s' : c.O₀ →+* Ω) (x : Sp Ω ⟶ c.S.X),
      Function.Injective s' → x ≫ c.S.f = spm s' →
      Finite {y : Sp Ω ⟶ C // y ≫ cc = x} ∧ Nat.card {y : Sp Ω ⟶ C // y ≫ cc = x} = N)
    (hU : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s' : c.O₀ →+* T) (I : Ideal T) (y y' : Sp T ⟶ C), I * I = ⊥ →
      IsUnit (c.L.l : T) → (y ≫ cc) ≫ c.S.f = spm s' → y ≫ cc = y' ≫ cc →
      spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y' → y = y')
    {K : Type} [Field K] [CharZero K] (s : c.O₀ →+* K) {Xe Ce : SmallScheme₄} (g : Xe ⟶ c.S.X) (fe : Xe ⟶ Sp K)
    (gC : Ce ⟶ C) (d : Ce ⟶ Xe) (hs : Function.Injective s) (sq : IsPullback g fe c.S.f (spm s))
    (pb : IsPullback gC d cc g) : IsFinite d ∧ Etale d := by
  have hpd : IsProper d := MorphismProperty.of_isPullback pb hp
  have hsm : Smooth fe := MorphismProperty.of_isPullback sq (SmoothOfRelativeDimension.smooth c.D.g c.S.f)
  have hl : LocallyOfFiniteType fe := inferInstance
  have : IsLocallyNoetherian Xe := LocallyOfFiniteType.isLocallyNoetherian fe
  have : IsReduced Xe := DerivedPatching.FrobeniusClosedPointReduction.red_smooth fe hsm
  have geo : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Xe),
      Finite {z : Sp Ω ⟶ Ce // z ≫ d = x} ∧ Nat.card {z : Sp Ω ⟶ Ce // z ≫ d = x} = N := fun Ω _ _ x => by
    obtain ⟨t, ht⟩ := exists_ring (x ≫ fe)
    have : CharZero Ω := charZero_of_injective_ringHom t.injective
    have hf : (x ≫ g) ≫ c.S.f = spm (t.comp s) := by
      rw [Category.assoc, sq.w, ← Category.assoc, ← ht, ← AbS.specMap_comp₂₈]
    obtain ⟨a, b⟩ := hN Ω (t.comp s) (x ≫ g) (t.injective.comp hs) hf
    exact ⟨Finite.of_equiv _ (fibre pb x).symm, (Nat.card_congr (fibre pb x)).trans b⟩
  have hfin : IsFinite d := fin_of_geom d fun Ω _ _ y => Set.finite_coe_iff.1 (geo Ω y).1
  refine ⟨hfin, etCount.2 Ce Xe d N (fun T _ _ _ I z z' hI hd hm => ?_) fun Ω _ _ x => (geo Ω x).2⟩
  obtain ⟨t, ht⟩ := exists_ring (z ≫ d ≫ fe)
  have hlu : IsUnit (c.L.l : T) := by
    have h0 : (c.L.l : K) ≠ 0 := Nat.cast_ne_zero.2 c.L.prime.ne_zero
    simpa using h0.isUnit.map t
  have e₁ : ∀ z₀ : Sp T ⟶ Ce, (z₀ ≫ gC) ≫ cc = (z₀ ≫ d) ≫ g := fun z₀ => by
    rw [Category.assoc, pb.w, Category.assoc]
  refine pb.hom_ext (hU T (t.comp s) I _ _ hI hlu ?_ ?_ ?_) hd
  · rw [e₁, Category.assoc, Category.assoc, sq.w, AbS.specMap_comp₂₈, ht]
    simp only [Category.assoc]
  · rw [e₁, e₁, hd]
  · rw [← Category.assoc, hm, Category.assoc]
end CorrespondenceLegEtale

theorem heckeCorrLegsFiniteEtale_of_proper₂ (cp : HeckeCorrGeometricPoints) (pr : HeckeCorrLegsProper) (dc : IsogenyLatticeDictionary₂) (oa : ObjAt) (kt : LocalIsogenyCalculus₂) : HeckeCorrLegsFiniteEtale := by
  intro c w j J E _ _ v lw K _ _ s Xe Ce g fe gC d h₁ h₂ hs sq leg
  rcases leg with pb | pb
  · have := (pr c w j J).2
    refine CorrespondenceLegEtale.leg_et c J.c₂ (Nat.card {d : LocalGL4 v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j}) ?_
      (fun T _ _ s' I y y' hI hl hf h hm => HeckeCorrLegLiftUnique.leg_two J oa kt hI hl hf h hm) s g fe gC d hs sq pb
    intro Ω _ _ _ s' x hi hx
    obtain ⟨p, hp⟩ := HeckeCorrLegsFinite.exists_markedPoint_of_geometricPoint oa hi hx
    obtain ⟨f, hf⟩ := HeckeCorrLegsFinite.card_two J lw dc cp hi h₁ h₂ hp
    have := HeckeCorrLegsFinite.fin_two v j
    exact ⟨Finite.of_surjective f hf.2, (Nat.card_congr (Equiv.ofBijective f hf)).symm⟩
  · have := (pr c w j J).1
    refine CorrespondenceLegEtale.leg_et c J.c₁ (Nat.card {d : LocalGL4 v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j}) ?_
      (fun T _ _ s' I y y' hI hl hf h hm => HeckeCorrLegLiftUnique.leg_one J oa kt hI hl hf h hm) s g fe gC d hs sq pb
    intro Ω _ _ _ s' x hi hx
    obtain ⟨p, hp⟩ := HeckeCorrLegsFinite.exists_markedPoint_of_geometricPoint oa hi hx
    obtain ⟨f, hf⟩ := HeckeCorrLegsFinite.card_one J lw dc cp hi h₁ h₂ hp hx
    have := HeckeCorrLegsFinite.fin_one v h₂
    exact ⟨Finite.of_surjective f hf.2, (Nat.card_congr (Equiv.ofBijective f hf)).symm⟩
end MiddleDegreeVanishing.HeckeCorrespondence
