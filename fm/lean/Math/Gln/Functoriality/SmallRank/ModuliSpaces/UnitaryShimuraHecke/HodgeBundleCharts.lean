import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B B' T T' : Type} [CommRing B] [CommRing B'] [CommRing T] [CommRing T'] {R : Type} [CommRing R]
theorem tan_ex {g : ℕ} {X : AbS T g} {X₁ : AbS T' g} {ψ : T →+* T'} {a : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ a) (d : X.Lie)
    (d₁ : X₁.Lie) {I : Type} (f : I → d.V) : ∃ f₁, IsTangentBaseChange ψ d d₁ a f f₁ := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, -⟩ := tan_e hb d d₁
  exact ⟨fun j => e (1 ⊗ₜ f j), tangentBaseChange_iff_forall.2 fun j => h1 _⟩
theorem fr_ex (ob : ModuliObjectBaseChange) (C : LieVectorFamily₂ i B) (φ : B →+* T) :
    ∃ (v : NaiveModuliObject₂ i T) (e : v.X.Lie) (g : v.X.A ⟶ C.u.X.A) (b : Fin D.N → e.V), IsFr C φ v e g b ∧ C.u.IsNaiveObjectBaseChange₂ φ v g := by
  obtain ⟨v, g, hv⟩ := (ob k D B T φ).1 i C.u
  obtain ⟨⟨e⟩, -⟩ := lieEx_holds T D.g v.X
  obtain ⟨b, hb⟩ := tan_ex hv.1 C.d e C.f
  exact ⟨v, e, g, b, ⟨moduli_localBaseChange_of_baseChange hv, hb⟩, hv⟩
theorem fr_iso {C : LieVectorFamily₂ i B} {φ : B →+* T} {v v₂ : NaiveModuliObject₂ i T} {e : v.X.Lie} {g : v.X.A ⟶ C.u.X.A} {b : Fin D.N → e.V}
    (h : IsFr C φ v e g b) {θ : v₂.X.A ⟶ v.X.A} (hθ : Md.NaiveObjectLocalBaseChange (RingHom.id T) v v₂ θ) (e₂ : v₂.X.Lie) :
    ∃ b₂, IsFr C φ v₂ e₂ (θ ≫ g) b₂ := by
  obtain ⟨b₂, hb⟩ := tan_ex hθ.b.bc e e₂ b
  have := tan_comp h.2 hb
  rw [RingHom.id_comp] at this
  exact ⟨b₂, h.1.comp hθ (RingHom.id_comp _), this⟩
theorem moduliPoint_comp_of_localBaseChange (ob : ModuliObjectBaseChange) (M : Mod i R) (s : R →+* B) {φ : B →+* T} {u : NaiveModuliObject₂ i B} {v : NaiveModuliObject₂ i T}
    {g : v.X.A ⟶ u.X.A} (h : Md.NaiveObjectLocalBaseChange φ u v g) : M.pt (φ.comp s) v = spm φ ≫ M.pt s u := by
  obtain ⟨v₀, g₀, h₀⟩ := (ob k D B T φ).1 i u
  obtain ⟨G, -, hG⟩ := moduli_localBaseChange_cancel h (moduli_localBaseChange_of_baseChange h₀) (RingHom.id_comp _)
  rw [← M.pt_bc s φ u v₀ g₀ h₀]
  exact ((M.pt_iff _ _ _).2 (Md.NaiveObjectLocalBaseChange.iso_iff.2 ⟨G, hG⟩)).symm
def ev {X : SmallScheme₄} (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* T :=
  ((x.appLE U ⊤ h) ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom).hom
theorem ev_apply {X : SmallScheme₄} (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (c : Γ(X, U)) :
    ev x U h c = evalAt x U h c := rfl
theorem ev_spec {X : SmallScheme₄} (x : Sp T ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    spm (ev x U h) ≫ hU.fromSpec = x := by
  have := hU.SpecMap_appLE_fromSpec x (isAffineOpen_top _) h
  simp only [ev, spm, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, this]
  simp [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec]
theorem ring_ext {X : SmallScheme₄} {U : X.Opens} (hU : IsAffineOpen U) {ρ ρ' : Γ(X, U) →+* T}
    (h : spm ρ ≫ hU.fromSpec = spm ρ' ≫ hU.fromSpec) : ρ = ρ' :=
  SpecialisationMapLemmas.eq_of_specMap_eq₃ ((cancel_mono hU.fromSpec).1 h)
theorem ev_of {X : SmallScheme₄} {U : X.Opens} (hU : IsAffineOpen U) (ρ : Γ(X, U) →+* T) {x : Sp T ⟶ X} (h : ⊤ ≤ x ⁻¹ᵁ U)
    (hx : spm ρ ≫ hU.fromSpec = x) : ev x U h = ρ := ring_ext hU ((ev_spec x hU h).trans hx.symm)
theorem top_le_fromSpec {X : SmallScheme₄} {U V : X.Opens} (hV : IsAffineOpen V) (h : V ≤ U) : ⊤ ≤ hV.fromSpec ⁻¹ᵁ U := by
  intro y _
  have : y ∈ hV.fromSpec ⁻¹ᵁ V := by rw [hV.fromSpec_preimage_self]; trivial
  exact h this
abbrev res {X : SmallScheme₄} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom
theorem res_spec {X : SmallScheme₄} {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    spm (res h) ≫ hU.fromSpec = hV.fromSpec := hU.map_fromSpec hV _
variable {s₀ : 𝓞 k →+* R} {S : Sh i s₀}
structure Ch (S : Sh i s₀) {U : S.X.Opens} (hU : IsAffineOpen U) : Type 1 where
  str : R →+* Γ(S.X, U)
  hs : hU.fromSpec ≫ S.f = spm str
  C : LieVectorFamily₂ i Γ(S.X, U)
  hu : hU.fromSpec ≫ S.c = S.pt str C.u
  Da : Module.End Γ(S.X, U) C.d.V
  hD : Lie.IsDifferentialOf C.d C.d (End.h (C.u.ι D.a)) Da
  fr : Fr C.f Da (str (s₀ (D.τ D.a)))
variable {U U' : S.X.Opens} {hU : IsAffineOpen U} {hU' : IsAffineOpen U'}
theorem chart_structureMap_comp_eq (K : Ch S hU) (K' : Ch S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) : φ.comp K.str = φ'.comp K'.str := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  have : spm φ ≫ hU.fromSpec ≫ S.f = spm φ' ≫ hU'.fromSpec ≫ S.f := by rw [← Category.assoc, hx, Category.assoc]
  rw [SpecialisationMapLemmas.specMap_comp₂₄, SpecialisationMapLemmas.specMap_comp₂₄, ← K.hs, ← K'.hs]; exact this
theorem two_charts (ob : ModuliObjectBaseChange) (K : Ch S hU) (K' : Ch S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) {v : NaiveModuliObject₂ i T} {e : v.X.Lie} {g : v.X.A ⟶ K.C.u.X.A}
    {b : Fin D.N → e.V} (h : IsFr K.C φ v e g b) : ∃ g' b', IsFr K'.C φ' v e g' b' := by
  obtain ⟨v', e', g'', b'', h', -⟩ := fr_ex ob K'.C φ'
  have p1 := moduliPoint_comp_of_localBaseChange ob S.toMod K.str h.1
  have p2 := moduliPoint_comp_of_localBaseChange ob S.toMod K'.str h'.1
  rw [← K.hu, ← Category.assoc, hx, Category.assoc, K'.hu, ← p2, ← chart_structureMap_comp_eq K K' hx] at p1
  obtain ⟨θ, hθ⟩ := Md.NaiveObjectLocalBaseChange.iso_iff.1 ((S.pt_iff _ _ _).1 p1)
  obtain ⟨b', hb⟩ := fr_iso h' hθ e
  exact ⟨_, b', hb⟩
theorem fr_of (hs : IsUnit ((s₀ D.dis))) (K : Ch S hU) {φ : Γ(S.X, U) →+* T} {v : NaiveModuliObject₂ i T} {e : v.X.Lie}
    {g : v.X.A ⟶ K.C.u.X.A} {b : Fin D.N → e.V} (h : IsFr K.C φ v e g b) {De : Module.End T e.V}
    (hDe : Lie.IsDifferentialOf e e (End.h (v.ι D.a)) De) : Fr b De ((φ.comp K.str) (s₀ (D.τ D.a))) :=
  isEigenspaceFrame_baseChange h.1.b.bc h.1.ι K.hD hDe (K.str.comp s₀) (hs.map K.str) K.fr h.2
def Chg (K : Ch S hU) (K' : Ch S hU') (c : Γ(S.X, U ⊓ U')) : Prop :=
  ∀ (T : Type) [CommRing T] (φ : Γ(S.X, U) →+* T) (φ' : Γ(S.X, U') →+* T) (v : NaiveModuliObject₂ i T) (e : v.X.Lie)
    (g : v.X.A ⟶ K.C.u.X.A) (g' : v.X.A ⟶ K'.C.u.X.A) (b b' : Fin D.N → e.V)
    (h : ⊤ ≤ (spm φ ≫ hU.fromSpec) ⁻¹ᵁ (U ⊓ U')), IsFr K.C φ v e g b → IsFr K'.C φ' v e g' b' →
    spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec →
    ∃ m : Matrix (Fin D.N) (Fin D.N) T, (∀ j, b j = ∑ l, m j l • b' l) ∧ m.det = evalAt _ _ h c
theorem mat_of (hs : IsUnit (s₀ D.dis)) (K : Ch S hU) (K' : Ch S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) {v : NaiveModuliObject₂ i T} {e : v.X.Lie} {g : v.X.A ⟶ K.C.u.X.A}
    {g' : v.X.A ⟶ K'.C.u.X.A} {b b' : Fin D.N → e.V} (h : IsFr K.C φ v e g b) (h' : IsFr K'.C φ' v e g' b') :
    ∃ (De : Module.End T e.V) (c : T), Lie.IsDifferentialOf e e (End.h (v.ι D.a)) De ∧ Fr b De c ∧ Fr b' De c := by
  obtain ⟨De, hDe, -⟩ := lieD_holds T D.g D.g v.X v.X e e (End.h (v.ι D.a))
  exact ⟨De, _, hDe, fr_of hs K h hDe, by rw [chart_structureMap_comp_eq K K' hx]; exact fr_of hs K' h' hDe⟩
theorem chg_ex (ob : ModuliObjectBaseChange) (hs : IsUnit (s₀ D.dis)) (hn : IsUnit (i.n : R)) (hW : IsAffineOpen (U ⊓ U'))
    (K : Ch S hU) (K' : Ch S hU') : ∃ c : Γ(S.X, U ⊓ U')ˣ, Chg K K' c := by
  let r₁ : Γ(S.X, U) →+* Γ(S.X, U ⊓ U') := res inf_le_left
  let r₂ : Γ(S.X, U') →+* Γ(S.X, U ⊓ U') := res inf_le_right
  have s₁ : spm r₁ ≫ hU.fromSpec = hW.fromSpec := res_spec hU hW _
  have s₂ : spm r₂ ≫ hU'.fromSpec = hW.fromSpec := res_spec hU' hW _
  obtain ⟨v, e, g, b, h, -⟩ := fr_ex ob K.C r₁
  obtain ⟨g', b', h'⟩ := two_charts ob K K' (s₁.trans s₂.symm) h
  obtain ⟨De, c, hDe, f1, f2⟩ := mat_of hs K K' (s₁.trans s₂.symm) h h'
  obtain ⟨m, m', hm, hm', hmm⟩ := fr_mat f1 f2
  have hd : m.det * m'.det = 1 := by rw [← Matrix.det_mul, hmm, Matrix.det_one]
  refine ⟨⟨m.det, m'.det, hd, by rw [mul_comm]; exact hd⟩, ?_⟩
  intro T _ φ φ' v₂ e₂ g₂ g₂' b₂ b₂' hh h₂ h₂' hx
  let ψ := ev _ _ hh
  have hψ : spm ψ ≫ hW.fromSpec = spm φ ≫ hU.fromSpec := ev_spec _ hW hh
  have t1 : ψ.comp r₁ = φ := ring_ext hU (by
    rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, s₁]; exact hψ)
  have t2 : ψ.comp r₂ = φ' := ring_ext hU' (by
    rw [SpecialisationMapLemmas.specMap_comp₂₄, Category.assoc, s₂, ← hx]; exact hψ)
  have hn' : IsUnit (i.n : T) := by
    have := hn.map (φ.comp K.str)
    simpa using this
  have h₃ : IsFr K.C (ψ.comp r₁) v₂ e₂ g₂ b₂ := by rw [t1]; exact h₂
  have h₃' : IsFr K'.C (ψ.comp r₂) v₂ e₂ g₂' b₂' := by rw [t2]; exact h₂'
  refine ⟨ψ.mapMatrix m, fun j => ?_, ?_⟩
  · exact pair h h' (fun a b => m a b) hm h₃ h₃' hn' j
  · rw [← RingHom.map_det]; rfl
end Om
end UnitaryShimuraModels
