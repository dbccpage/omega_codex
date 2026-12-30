import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Genus

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.HyperellipticExample
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.SchemesToFields

variable {K : Type} [Field K] {X : Over (Spec (.of K))} {B F : Type} [CommRing B] [Algebra K B] [Field F] [Algebra K F]

theorem factor {R : Type} [CommRing R] [Algebra K R] {j : Spec (.of B) ⟶ X.left} [IsOpenImmersion j]
    (hj : j ≫ X.hom = sp (algebraMap K B)) {f : Spec (.of R) ⟶ X.left} (hf : f ≫ X.hom = sp (algebraMap K R))
    (h : Set.range f ⊆ Set.range j) : ∃ ψ : B →ₐ[K] R, sp (ψ : B →+* R) ≫ j = f := by
  obtain ⟨ψ, hψ⟩ := exists_specMap_eq₃ (IsOpenImmersion.lift j f h)
  have e : sp ψ ≫ j = f := hψ ▸ IsOpenImmersion.lift_fac j f h
  have e' : ψ.comp (algebraMap K B) = algebraMap K R := specMap_injective₁₂ (by rw [← sp_comp, ← hj, ← Category.assoc, e, hf])
  exact ⟨⟨ψ, fun a => congr($e' a)⟩, e⟩

theorem factor_local {R : Type} [CommRing R] [IsLocalRing R] [Algebra K R] {j : Spec (.of B) ⟶ X.left} [IsOpenImmersion j]
    (hj : j ≫ X.hom = sp (algebraMap K B)) {f : Spec (.of R) ⟶ X.left} (hf : f ≫ X.hom = sp (algebraMap K R))
    (h : f (IsLocalRing.closedPoint R) ∈ Set.range j) : ∃ ψ : B →ₐ[K] R, sp (ψ : B →+* R) ≫ j = f :=
  factor hj hf (by
    rintro _ ⟨p, rfl⟩
    exact top_le_of_closedPoint f (U := j.opensRange) h (Set.mem_univ p))

def fs {U : X.left.Opens} (hU : IsAffineOpen U) : Spec (.of (Fn X U)) ⟶ X.left := hU.fromSpec
instance instIsOpenImmersionFs {U : X.left.Opens} (hU : IsAffineOpen U) : IsOpenImmersion (fs hU) := hU.isOpenImmersion_fromSpec
theorem fs_over {U : X.left.Opens} (hU : IsAffineOpen U) : fs hU ≫ X.hom = sp (algebraMap K (Fn X U)) := fromSpec_over hU

variable (B) in
def Reg (G : Generic X F) (ω : Ω[F⁄K]) : Prop :=
  ∀ p : X.left, ∃ (j : Spec (.of B) ⟶ X.left) (_ : IsOpenImmersion j) (φ : B →ₐ[K] F), p ∈ Set.range j ∧
    j ≫ X.hom = sp (algebraMap K B) ∧ sp (φ : B →+* F) ≫ j = G.η ∧ ∃ ω₀, kaehlerMap φ ω₀ = ω

theorem Reg.exists_kaehlerMap_eq {G : Generic X F} {ω : Ω[F⁄K]} (H : Reg B G ω) {V : X.left.Opens} (hV : IsAffineOpen V)
    (h : ⊤ ≤ G.η ⁻¹ᵁ V) : ∃ ω₀, kaehlerMap (evK G.overK hV h) ω₀ = ω := by
  let e := evK G.overK hV h
  let I : Ideal (Fn X V) :=
    { carrier := {a | ∃ ω₀, kaehlerMap e ω₀ = e a • ω}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb, map_add, add_smul]⟩
      smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c • a, by rw [kaehlerMap_smul, ha, smul_eq_mul, map_mul, mul_smul]⟩ }
  suffices hI : I = ⊤ by simpa using (show ∃ ω₀, kaehlerMap e ω₀ = e 1 • ω from (Ideal.eq_top_iff_one I).1 hI)
  rw [← Ideal.radical_eq_top, ← Ideal.span_eq I.radical]
  refine (hV.self_le_iSup_basicOpen_iff (s := (I.radical : Set (Fn X V)))).1 fun p hp => ?_
  obtain ⟨j, _, φ, hpj, hj, hφ, ω₀, rfl⟩ := H p
  obtain ⟨g, hg, hpg⟩ := hV.exists_basicOpen_le ⟨p, show p ∈ j.opensRange from hpj⟩ hp
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g, ?_⟩, hpg⟩
  have hW := hV.basicOpen g
  have hle := X.left.basicOpen_le g
  have h' := G.top_le ⟨p, hpg⟩
  obtain ⟨ψ, hψ⟩ := factor hj (fs_over hW) (hW.range_fromSpec.le.trans hg)
  have e1 : (evK G.overK hW h').comp ψ = φ := by
    refine AlgHom.coe_ringHom_injective (specMap_injective₁₂ ((cancel_mono j).1 ?_))
    rw [hφ, AlgHom.comp_toRingHom, ← specMap_comp_assoc₂, hψ]
    exact specMap_ev_comp_fromSpec _ hW h'
  letI := (res X hle).toAlgebra
  haveI : IsScalarTower K (Fn X V) (Fn X (X.left.basicOpen g)) := .of_algHom (res X hle)
  let g' : Fn X V := g
  haveI : IsLocalization.Away g' (Fn X (X.left.basicOpen g)) := hV.isLocalization_basicOpen g
  haveI := KaehlerDifferential.isLocalizedModule_map K (Fn X V) (Fn X (X.left.basicOpen g)) (.powers g')
  obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := IsLocalizedModule.surj (.powers g')
    (KaehlerDifferential.map K K (Fn X V) (Fn X (X.left.basicOpen g))) (kaehlerMap ψ ω₀)
  have hm' : res X hle (g' ^ n) • kaehlerMap ψ ω₀ = kaehlerMap (res X hle) m := (algebraMap_smul _ (g' ^ n) _).trans hm
  refine ⟨n, m, ?_⟩
  change kaehlerMap (evK G.overK hV h) m = evK G.overK hV h (g' ^ n) • kaehlerMap φ ω₀
  rw [← evalAlgHom_comp_res G.overK hV hW hle h h', ← kaehlerMap_kaehlerMap₂, ← hm', kaehlerMap_smul, kaehlerMap_kaehlerMap₂, e1]
  rfl

theorem kmap_evK_injective_of_isAffineOpen [SmoothOfRelativeDimension 1 X.hom] (G : Generic X F) {V : X.left.Opens} (hV : IsAffineOpen V)
    (h : (V : Set X.left).Nonempty) : Function.Injective (kaehlerMap (evK G.overK hV (G.top_le h))) := by
  haveI := G.dedekind hV h
  haveI := SmoothOfRelativeDimension.smooth 1 X.hom
  haveI : Algebra.Smooth K (Fn X V) :=
    (RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of K)).inv _).2
      (X.hom.smooth_appLE (isAffineOpen_top _) hV le_top)
  exact kaehlerMap_injective _ (G.frac hV h)

theorem Reg.exists_forms [SmoothOfRelativeDimension 1 X.hom] {G : Generic X F} {ω : Ω[F⁄K]} (H : Reg B G ω) :
    ∃ s : forms X, ∀ (V : X.left.affineOpens) (h : ⊤ ≤ G.η ⁻¹ᵁ V.1), kaehlerMap (evK G.overK V.2 h) (s.1 V) = ω := by
  have (V : X.left.affineOpens) : ∃ ω₀, ∀ h : ⊤ ≤ G.η ⁻¹ᵁ V.1, kaehlerMap (evK G.overK V.2 h) ω₀ = ω := by
    by_cases h : ⊤ ≤ G.η ⁻¹ᵁ V.1
    · exact (H.exists_kaehlerMap_eq V.2 h).imp fun _ e _ => e
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using this
  refine ⟨⟨s, fun U V hle => ?_⟩, hs⟩
  rcases (V.1 : Set X.left).eq_empty_or_nonempty with hV | hV
  · haveI : Subsingleton (Fn X V.1) := by
      rw [show V.1 = ⊥ from TopologicalSpace.Opens.ext hV]
      exact inferInstanceAs (Subsingleton Γ(X.left, ⊥))
    haveI := Module.subsingleton (Fn X V.1) Ω[Fn X V.1⁄K]
    exact Subsingleton.elim _ _
  · refine kmap_evK_injective_of_isAffineOpen G V.2 hV ?_
    change kaehlerMap _ (kaehlerMap (res X hle) (s U)) = _
    rw [kaehlerMap_kaehlerMap₂, evalAlgHom_comp_res G.overK U.2 V.2 hle (G.top_le (hV.mono hle)), hs, hs]

theorem two_le_genus [SmoothOfRelativeDimension 1 X.hom] {G : Generic X F} {ω ω' : Ω[F⁄K]} (H : Reg B G ω) (H' : Reg B G ω')
    (hi : ∀ a b : K, a • ω + b • ω' = 0 → a = 0 ∧ b = 0) : 2 ≤ genus X := by
  obtain ⟨s, hs⟩ := H.exists_forms
  obtain ⟨s', hs'⟩ := H'.exists_forms
  obtain ⟨U, hU, -, h⟩ := exists_affine G.η
  have : LinearIndependent K ![s, s'] := LinearIndependent.pair_iff.2 fun a b e => hi a b (by
    have e' : a • s.1 ⟨U, hU⟩ + b • s'.1 ⟨U, hU⟩ = 0 := congr(($e).1 ⟨U, hU⟩)
    rw [← hs ⟨U, hU⟩ h, ← hs' ⟨U, hU⟩ h, ← map_smul, ← map_smul, ← map_add, e', map_zero])
  simpa [genus] using this.cardinal_le_rank

end SectionsAndComplements.HyperellipticExample
