import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace GenericFibreUniqueness
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem ext_aff {M Y : SmallScheme₄} {a b : M ⟶ Y} (h : ∀ (T : Type) [CommRing T] (x : Sp T ⟶ M), x ≫ a = x ≫ b) :
    a = b := by
  refine Scheme.Cover.hom_ext M.affineCover _ _ fun j => ?_
  obtain ⟨B, _, ⟨e⟩⟩ := Md.aff_iso (M.affineCover.X j)
  rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc]
  exact h _ _

theorem exists_hom {M Y : SmallScheme₄} (tr : ∀ (T : Type) [CommRing T], (Sp T ⟶ M) → (Sp T ⟶ Y))
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (φ : T →+* T') (x : Sp T ⟶ M),
      tr T' (spm φ ≫ x) = spm φ ≫ tr T x) :
    ∃ h : M ⟶ Y, ∀ (T : Type) [CommRing T] (x : Sp T ⟶ M), x ≫ h = tr T x := by
  let 𝒰 := M.affineCover
  have ex : ∀ j, ∃ (B : Type) (_ : CommRing B), Nonempty (Sp B ≅ 𝒰.X j) := fun j => Md.aff_iso (𝒰.X j)
  choose B cB e using ex
  let E : ∀ j, Sp (B j) ≅ 𝒰.X j := fun j => (e j).some
  let m : ∀ j, 𝒰.X j ⟶ Y := fun j => (E j).inv ≫ tr (B j) ((E j).hom ≫ 𝒰.f j)
  have hm : ∀ (j) (T : Type) [CommRing T] (z : Sp T ⟶ 𝒰.X j), z ≫ m j = tr T (z ≫ 𝒰.f j) := fun j T _ z => by
    obtain ⟨α, hα⟩ := Md.exists_specMap_eq (z ≫ (E j).inv)
    change z ≫ (E j).inv ≫ tr (B j) ((E j).hom ≫ 𝒰.f j) = _
    rw [← Category.assoc, ← hα, ← nat, hα]
    simp
  have hc : ∀ U V, pullback.fst (𝒰.f U) (𝒰.f V) ≫ m U = pullback.snd (𝒰.f U) (𝒰.f V) ≫ m V := fun U V => by
    refine ext_aff fun T _ x => ?_
    calc x ≫ pullback.fst (𝒰.f U) (𝒰.f V) ≫ m U = (x ≫ pullback.fst (𝒰.f U) (𝒰.f V)) ≫ m U :=
          (Category.assoc _ _ _).symm
      _ = tr T ((x ≫ pullback.fst (𝒰.f U) (𝒰.f V)) ≫ 𝒰.f U) := hm _ _ _
      _ = tr T ((x ≫ pullback.snd (𝒰.f U) (𝒰.f V)) ≫ 𝒰.f V) := by
          rw [Category.assoc, Category.assoc, pullback.condition]
      _ = (x ≫ pullback.snd (𝒰.f U) (𝒰.f V)) ≫ m V := (hm _ _ _).symm
      _ = _ := Category.assoc _ _ _
  refine ⟨𝒰.glueMorphisms m hc, fun T _ x => ?_⟩
  have hU : ∀ j, 𝒰.f j ≫ 𝒰.glueMorphisms m hc = m j := fun j => 𝒰.ι_glueMorphisms m hc j
  have key : ∀ (j : 𝒰.I₀) (T' : Type) [CommRing T'] (z : Sp T' ⟶ 𝒰.X j),
      (z ≫ 𝒰.f j) ≫ 𝒰.glueMorphisms m hc = tr T' (z ≫ 𝒰.f j) := fun j T' _ z => by
    rw [Category.assoc, hU, hm]
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ x) _ _ fun j => ext_aff fun T' _ y => ?_
  obtain ⟨φ, hφ⟩ := Md.exists_specMap_eq (y ≫ (𝒰.pullback₁ x).f j)
  have h1 : (𝒰.pullback₁ x).f j ≫ x = 𝒰.pullbackHom x j ≫ 𝒰.f j := (𝒰.pullbackHom_map x j).symm
  have h2 : spm φ ≫ x = (y ≫ 𝒰.pullbackHom x j) ≫ 𝒰.f j := by
    rw [hφ, Category.assoc, Category.assoc, h1]
  have h3 : (spm φ ≫ x) ≫ 𝒰.glueMorphisms m hc = tr T' (spm φ ≫ x) := by
    rw [h2]; exact key j T' _
  have h5 : y ≫ (𝒰.pullback₁ x).f j ≫ x ≫ 𝒰.glueMorphisms m hc = (spm φ ≫ x) ≫ 𝒰.glueMorphisms m hc := by
    rw [hφ]; simp only [Category.assoc]
  have h6 : y ≫ (𝒰.pullback₁ x).f j ≫ tr T x = spm φ ≫ tr T x := by rw [hφ, Category.assoc]
  exact h5.trans (h3.trans ((nat _ _ _ _).trans h6.symm))

theorem specMap_injective₆ {A B : Type} [CommRing A] [CommRing B] {a b : A →+* B} (h : spm a = spm b) : a = b := by
  have := Spec.map_injective h
  exact CommRingCat.hom_ext_iff.1 this |> fun e => by simpa using e

variable {i : Lev D} {R : Type} [CommRing R]

theorem mod_hom (hOB : ModuliObjectBaseChange) (A B : Mod i R) : ∃ h : A.M ⟶ B.M, h ≫ B.π = A.π ∧
    ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), A.pt s u ≫ h = B.pt s u := by
  have sur : ∀ (T : Type) [CommRing T] (x : Sp T ⟶ A.M), ∃ (s : R →+* T) (u : NaiveModuliObject₂ i T), x = A.pt s u := by
    intro T _ x
    obtain ⟨s, hs⟩ := Md.exists_specMap_eq (x ≫ A.π)
    obtain ⟨u, hu⟩ := A.pt_surj s x hs.symm
    exact ⟨s, u, hu.symm⟩
  have ex : ∀ (T : Type) [CommRing T] (x : Sp T ⟶ A.M), ∃ y : Sp T ⟶ B.M,
      ∀ (s : R →+* T) (u : NaiveModuliObject₂ i T), x = A.pt s u → y = B.pt s u := by
    intro T _ x
    obtain ⟨s, u, rfl⟩ := sur T x
    refine ⟨B.pt s u, fun s' u' h => ?_⟩
    have e : s = s' := specMap_injective₆ (by
      have := congrArg (· ≫ A.π) h
      simpa only [A.pt_over] using this)
    subst e
    exact (B.pt_iff s u u').2 ((A.pt_iff s u u').1 h)
  choose tr htr using ex
  have nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (φ : T →+* T') (x : Sp T ⟶ A.M),
      tr T' (spm φ ≫ x) = spm φ ≫ tr T x := by
    intro T T' _ _ φ x
    obtain ⟨s, u, rfl⟩ := sur T x
    obtain ⟨u', gA, hbc⟩ := (hOB k D T T' φ).1 i u
    rw [htr T _ s u rfl, htr T' _ (φ.comp s) u' (A.pt_bc s φ u u' gA hbc).symm, B.pt_bc s φ u u' gA hbc]
  obtain ⟨h, hh⟩ := exists_hom tr nat
  have hp : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), A.pt s u ≫ h = B.pt s u :=
    fun {T} _ s u => (hh T _).trans (htr T _ s u rfl)
  refine ⟨h, ext_aff fun T _ x => ?_, hp⟩
  obtain ⟨s, u, rfl⟩ := sur T x
  rw [← Category.assoc, hp, B.pt_over, A.pt_over]

theorem mod_iso (hOB : ModuliObjectBaseChange) (A B : Mod i R) : ∃ e : A.M ≅ B.M, e.hom ≫ B.π = A.π ∧
    ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), A.pt s u ≫ e.hom = B.pt s u := by
  obtain ⟨h, h1, h2⟩ := mod_hom hOB A B
  obtain ⟨h', h1', h2'⟩ := mod_hom hOB B A
  have sur : ∀ (C : Mod i R) (T : Type) [CommRing T] (x : Sp T ⟶ C.M),
      ∃ (s : R →+* T) (u : NaiveModuliObject₂ i T), x = C.pt s u := by
    intro C T _ x
    obtain ⟨s, hs⟩ := Md.exists_specMap_eq (x ≫ C.π)
    obtain ⟨u, hu⟩ := C.pt_surj s x hs.symm
    exact ⟨s, u, hu.symm⟩
  refine ⟨⟨h, h', ext_aff fun T _ x => ?_, ext_aff fun T _ x => ?_⟩, h1, h2⟩
  · obtain ⟨s, u, rfl⟩ := sur A T x
    rw [← Category.assoc, h2, h2', Category.comp_id]
  · obtain ⟨s, u, rfl⟩ := sur B T x
    rw [← Category.assoc, h2', h2, Category.comp_id]

theorem geom_pt {X : SmallScheme₄} (y : X) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (p : Sp Ω ⟶ X),
    p.base (IsLocalRing.closedPoint Ω) = y := by
  refine ⟨AlgebraicClosure (X.residueField y), inferInstance, inferInstance,
    spm (algebraMap (X.residueField y) (AlgebraicClosure (X.residueField y))) ≫ X.fromSpecResidueField y, ?_⟩
  simp only [Scheme.Hom.comp_base]
  exact Scheme.fromSpecResidueField_apply y _

theorem inj_of_gen {X : SmallScheme₄} [IsDomain R] {f : X ⟶ Sp R} {Ω : Type} [Field Ω] {p : Sp Ω ⟶ X} {s : R →+* Ω}
    (hs : spm s = p ≫ f) (h : (f.base (p.base (IsLocalRing.closedPoint Ω))).asIdeal = ⊥) :
    Function.Injective s := by
  have e : (spm s).base (IsLocalRing.closedPoint Ω) = f.base (p.base (IsLocalRing.closedPoint Ω)) := by
    rw [hs]; rfl
  have e2 : ((spm s).base (IsLocalRing.closedPoint Ω)).asIdeal = RingHom.ker s := by
    ext x
    change s x ∈ IsLocalRing.maximalIdeal Ω ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot]; rfl
  rw [RingHom.injective_iff_ker_eq_bot, ← e2, e, h]

variable [IsDomain R] {s₀ : 𝓞 k →+* R}

theorem sh_range (hs₀ : Function.Injective s₀) (S S' : Sh i s₀) (e : S.M ≅ S'.M)
    (he : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), S.pt s u ≫ e.hom = S'.pt s u) (x : S.X) :
    ∃ x' : S'.X, S'.c.base x' = e.hom.base (S.c.base x) := by
  have := S'.cl
  have hcl : IsClosed (Set.range S'.c.base) := S'.c.isClosedEmbedding.isClosed_range
  have hZ : IsClosed ((S.c ≫ e.hom).base ⁻¹' Set.range S'.c.base) :=
    hcl.preimage (S.c ≫ e.hom).continuous
  have := S.flat
  obtain ⟨y, hy, hyg⟩ := SpecialisationLifting.exists_specializes_generic_of_flat R S.X S.f x
  suffices hyZ : y ∈ (S.c ≫ e.hom).base ⁻¹' Set.range S'.c.base by
    obtain ⟨x', hx'⟩ := hy.mem_closed hZ hyZ
    exact ⟨x', hx'.trans rfl⟩
  obtain ⟨Ω, _, _, p, rfl⟩ := geom_pt y
  obtain ⟨s, hs⟩ := Md.exists_specMap_eq (p ≫ S.f)
  have hinj : Function.Injective s := inj_of_gen hs hyg
  have : CharZero Ω := charZero_of_injective_ringHom (f := s.comp s₀) (hinj.comp hs₀)
  obtain ⟨u, hu⟩ := S.pt_surj s (p ≫ S.c) (by rw [Category.assoc]; exact hs.symm)
  obtain ⟨x', hx'⟩ := (S'.adm s u hinj).2 ((S.adm s u hinj).1 ⟨p, hu.symm⟩)
  refine ⟨x'.base (IsLocalRing.closedPoint Ω), ?_⟩
  have : x' ≫ S'.c = p ≫ S.c ≫ e.hom := by rw [hx', ← he, hu, Category.assoc]
  exact congrArg (fun h : Sp Ω ⟶ S'.M => h.base (IsLocalRing.closedPoint Ω)) this

theorem sh_iso (hOB : ModuliObjectBaseChange) (hs₀ : Function.Injective s₀) (S S' : Sh i s₀) :
    ∃ (eM : S.M ≅ S'.M) (e : S.X ≅ S'.X), eM.hom ≫ S'.π = S.π ∧ e.hom ≫ S'.c = S.c ≫ eM.hom ∧
      e.hom ≫ S'.f = S.f ∧
      ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), S.pt s u ≫ eM.hom = S'.pt s u := by
  obtain ⟨eM, h1, h2⟩ := mod_iso hOB S.toMod S'.toMod
  have := S.cl
  have := S'.cl
  let a := S.c ≫ eM.hom
  have hf : Surjective (pullback.fst a S'.c) := ⟨fun x => by
    obtain ⟨x', hx'⟩ := sh_range hs₀ S S' eM h2 x
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := S'.c) x x' hx'.symm
    exact ⟨z, hz⟩⟩
  have hg : Surjective (pullback.snd a S'.c) := ⟨fun x' => by
    have h2' : ∀ {T : Type} [CommRing T] (s : R →+* T) (u : NaiveModuliObject₂ i T), S'.pt s u ≫ eM.symm.hom = S.pt s u :=
      fun s u => by rw [← h2, Iso.symm_hom, Category.assoc, eM.hom_inv_id, Category.comp_id]
    obtain ⟨x, hx⟩ := sh_range hs₀ S' S eM.symm h2' x'
    have : a.base x = S'.c.base x' := by
      change eM.hom.base (S.c.base x) = _
      rw [hx]
      exact congrArg (fun h : S'.M ⟶ S'.M => h.base (S'.c.base x')) eM.inv_hom_id
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := a) (g := S'.c) x x' this
    exact ⟨z, hz⟩⟩
  have := S.red
  have := S'.red
  have : IsIso (pullback.fst a S'.c) := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (pullback.snd a S'.c) := isIso_of_isClosedImmersion_of_surjective _
  let e : S.X ≅ S'.X := (asIso (pullback.fst a S'.c)).symm ≪≫ asIso (pullback.snd a S'.c)
  have hc : e.hom ≫ S'.c = S.c ≫ eM.hom := by
    change inv (pullback.fst a S'.c) ≫ pullback.snd a S'.c ≫ S'.c = a
    rw [← pullback.condition, IsIso.inv_hom_id_assoc]
  refine ⟨eM, e, h1, hc, ?_, h2⟩
  change e.hom ≫ S'.c ≫ S'.π = S.c ≫ S.π
  rw [← Category.assoc, hc, Category.assoc, h1]

end GenericFibreUniqueness
end UnitaryShimuraModels
