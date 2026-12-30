import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HasseInvariant
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ModuliSchemeExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ObjectBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.ShimuraVarietyExistence
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LieAlgebraStatements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieD_holds IsTangentBaseChange)
open AbS
namespace Om
open _root_.UnitaryShimuraModels.Om
export _root_.UnitaryShimuraModels.Om (Fr tangentBaseChange_iff_forall tan_cancel tan_e tan_lin tan_uniq)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B B' T T' T'' : Type} [CommRing B] [CommRing B'] [CommRing T] [CommRing T'] [CommRing T'']
theorem nb_of_baseChange₃ {φ : T →+* T'} {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {g : u'.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange₃ φ u' g) :
    Md.IsNaiveBaseChangeMorphism φ u u' g :=
  ⟨⟨h.1, Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
theorem exists_factor_nb_of_comp {φ : T →+* T'} {ψ : T' →+* T''} {χ : T →+* T''} {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {u'' : NaiveModuliObject₃ i T''}
    {a : u'.X.A ⟶ u.X.A} {c : u''.X.A ⟶ u.X.A} (h : Md.IsNaiveBaseChangeMorphism φ u u' a) (h' : Md.IsNaiveBaseChangeMorphism χ u u'' c) (e : ψ.comp φ = χ) :
    ∃ b, b ≫ a = c ∧ Md.IsNaiveBaseChangeMorphism ψ u' u'' b := by
  subst e
  obtain ⟨b, hb, hB⟩ := h.b.cancel h'.b rfl
  refine ⟨b, hb, hB, fun r => ?_, fun j => ?_⟩
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, hb, h'.ι, Category.assoc, h.ι, ← Category.assoc, hb]
    · have w := hB.bc.pb.w
      have o1 : Md.em (u'.ι r) ≫ u'.X.f = u'.X.f := Hom.over _
      have o2 : Md.em (u''.ι r) ≫ u''.X.f = u''.X.f := Hom.over _
      rw [Category.assoc, w, ← Category.assoc, o2, Category.assoc, o1, w]
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, hb, h'.Q, Category.assoc, h.Q, Cl.specMap_comp_eq₁₃, Category.assoc]
    · have w := hB.bc.pb.w
      rw [Category.assoc, w, ← Category.assoc, (u''.Q j).2, Category.assoc, (u'.Q j).2]; simp
section
variable {g : ℕ} {X : AbS T g} {X₁ : AbS T' g} {X₂ : AbS T'' g}
end
theorem frame_of_tangent_baseChange₂ {ψ : T →+* T'} {X : AbS T D.g} {X₁ : AbS T' D.g} {gA : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ gA)
    {d : X.Lie} {d₁ : X₁.Lie} {N : ℕ} {f : Fin N → d.V} {f₁ : Fin N → d₁.V} (hf : Fr f (0 : Module.End T d.V) 0)
    (ht : IsTangentBaseChange ψ d d₁ gA f f₁) : Fr f₁ (0 : Module.End T' d₁.V) 0 := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, he⟩ := tan_e hb d d₁
  have h3 := Fr.bc e (0 : Module.End T d.V) 0 1 (by rw [zero_sub]; exact isUnit_one.neg) (by simp) hf
  rw [map_zero, map_zero] at h3
  have hf₁ : f₁ = fun j => e (1 ⊗ₜ f j) := funext fun j => tan_uniq hb (tangentBaseChange_iff_forall.1 ht j) (h1 _)
  rw [hf₁]; exact h3
structure LieVectorFamily₃ (i : Lev D) (B : Type) [CommRing B] : Type 1 where
  u : NaiveModuliObject₃ i B
  d : u.X.Lie
  f : Fin D.g → d.V
def IsFr (C : LieVectorFamily₃ i B) (φ : B →+* T) (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (g : v.X.A ⟶ C.u.X.A) (b : Fin D.g → e.V) : Prop :=
  Md.IsNaiveBaseChangeMorphism φ C.u v g ∧ IsTangentBaseChange φ C.d e g C.f b
theorem pair {C : LieVectorFamily₃ i B} {C' : LieVectorFamily₃ i B'} {φ : B →+* T} {φ' : B' →+* T} {v : NaiveModuliObject₃ i T} {e : v.X.Lie}
    {g : v.X.A ⟶ C.u.X.A} {g' : v.X.A ⟶ C'.u.X.A} {b b' : Fin D.g → e.V} (h : IsFr C φ v e g b)
    (h' : IsFr C' φ' v e g' b') (m : Fin D.g → Fin D.g → T) (hm : ∀ j, b j = ∑ l, m j l • b' l) {ψ : T →+* T'}
    {v₂ : NaiveModuliObject₃ i T'} {e₂ : v₂.X.Lie} {g₂ : v₂.X.A ⟶ C.u.X.A} {g₂' : v₂.X.A ⟶ C'.u.X.A} {b₂ b₂' : Fin D.g → e₂.V}
    (h₂ : IsFr C (ψ.comp φ) v₂ e₂ g₂ b₂) (h₂' : IsFr C' (ψ.comp φ') v₂ e₂ g₂' b₂') (hn : IsUnit (i.n : T')) :
    ∀ j, b₂ j = ∑ l, ψ (m j l) • b₂' l := by
  obtain ⟨G, hG, nG⟩ := exists_factor_nb_of_comp h.1 h₂.1 rfl
  obtain ⟨G', hG', nG'⟩ := exists_factor_nb_of_comp h'.1 h₂'.1 rfl
  obtain rfl : G = G' := nG.b.uniq i.hn hn nG'.b
  have t1 : IsTangentBaseChange ψ e e₂ G b b₂ := tan_cancel h.1.b.bc nG.b.bc h.2 (by rw [hG]; exact h₂.2)
  have t2 : IsTangentBaseChange ψ e e₂ G b' b₂' := tan_cancel h'.1.b.bc nG.b.bc h'.2 (by rw [hG']; exact h₂'.2)
  exact tan_lin nG.b.bc t1 t2 m hm
end Om
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieD_holds lieEx_holds evalAt spm)
open AbS
namespace Om
open _root_.UnitaryShimuraModels.Om
export _root_.UnitaryShimuraModels.Om (Fr ev ev_spec fr_mat res res_spec ring_ext tan_comp tan_ex)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B B' T T' : Type} [CommRing B] [CommRing B'] [CommRing T] [CommRing T'] {R : Type} [CommRing R]
theorem fr_ex (ob : ObjectBaseChangeCompatibility) (C : LieVectorFamily₃ i B) (φ : B →+* T) :
    ∃ (v : NaiveModuliObject₃ i T) (e : v.X.Lie) (g : v.X.A ⟶ C.u.X.A) (b : Fin D.g → e.V), IsFr C φ v e g b ∧ C.u.IsNaiveObjectBaseChange₃ φ v g := by
  obtain ⟨v, g, hv⟩ := (ob k D B T φ).1 i C.u
  obtain ⟨⟨e⟩, -⟩ := lieEx_holds T D.g v.X
  obtain ⟨b, hb⟩ := tan_ex hv.1 C.d e C.f
  exact ⟨v, e, g, b, ⟨nb_of_baseChange₃ hv, hb⟩, hv⟩
theorem fr_iso {C : LieVectorFamily₃ i B} {φ : B →+* T} {v v₂ : NaiveModuliObject₃ i T} {e : v.X.Lie} {g : v.X.A ⟶ C.u.X.A} {b : Fin D.g → e.V}
    (h : IsFr C φ v e g b) {θ : v₂.X.A ⟶ v.X.A} (hθ : Md.IsNaiveBaseChangeMorphism (RingHom.id T) v v₂ θ) (e₂ : v₂.X.Lie) :
    ∃ b₂, IsFr C φ v₂ e₂ (θ ≫ g) b₂ := by
  obtain ⟨b₂, hb⟩ := tan_ex hθ.b.bc e e₂ b
  have := tan_comp h.2 hb
  rw [RingHom.id_comp] at this
  exact ⟨b₂, h.1.comp hθ (RingHom.id_comp _), this⟩
theorem moduli_point_comp_of_nb (ob : ObjectBaseChangeCompatibility) (M : Mod i R) (s : R →+* B) {φ : B →+* T} {u : NaiveModuliObject₃ i B} {v : NaiveModuliObject₃ i T}
    {g : v.X.A ⟶ u.X.A} (h : Md.IsNaiveBaseChangeMorphism φ u v g) : M.pt (φ.comp s) v = spm φ ≫ M.pt s u := by
  obtain ⟨v₀, g₀, h₀⟩ := (ob k D B T φ).1 i u
  obtain ⟨G, -, hG⟩ := exists_factor_nb_of_comp h (nb_of_baseChange₃ h₀) (RingHom.id_comp _)
  rw [← M.pt_bc s φ u v₀ g₀ h₀]
  exact ((M.pt_iff _ _ _).2 (Md.IsNaiveBaseChangeMorphism.iso_iff.2 ⟨G, hG⟩)).symm
variable {s₀ : 𝓞 k →+* R} {S : Sh i s₀}
structure Ch (S : Sh i s₀) {U : S.X.Opens} (hU : IsAffineOpen U) : Type 1 where
  str : R →+* Γ(S.X, U)
  hs : hU.fromSpec ≫ S.f = spm str
  C : LieVectorFamily₃ i Γ(S.X, U)
  hu : hU.fromSpec ≫ S.c = S.pt str C.u
  fr : Fr C.f (0 : Module.End Γ(S.X, U) C.d.V) 0
variable {U U' : S.X.Opens} {hU : IsAffineOpen U} {hU' : IsAffineOpen U'}
theorem framedAffineChart_str_comp_eq (K : Ch S hU) (K' : Ch S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) : φ.comp K.str = φ'.comp K'.str := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  have : spm φ ≫ hU.fromSpec ≫ S.f = spm φ' ≫ hU'.fromSpec ≫ S.f := by rw [← Category.assoc, hx, Category.assoc]
  rw [SpecialisationMapLemmas.specMap_comp₂₄, SpecialisationMapLemmas.specMap_comp₂₄, ← K.hs, ← K'.hs]; exact this
theorem two_charts (ob : ObjectBaseChangeCompatibility) (K : Ch S hU) (K' : Ch S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) {v : NaiveModuliObject₃ i T} {e : v.X.Lie} {g : v.X.A ⟶ K.C.u.X.A}
    {b : Fin D.g → e.V} (h : IsFr K.C φ v e g b) : ∃ g' b', IsFr K'.C φ' v e g' b' := by
  obtain ⟨v', e', g'', b'', h', -⟩ := fr_ex ob K'.C φ'
  have p1 := moduli_point_comp_of_nb ob S.toMod K.str h.1
  have p2 := moduli_point_comp_of_nb ob S.toMod K'.str h'.1
  rw [← K.hu, ← Category.assoc, hx, Category.assoc, K'.hu, ← p2, ← framedAffineChart_str_comp_eq K K' hx] at p1
  obtain ⟨θ, hθ⟩ := Md.IsNaiveBaseChangeMorphism.iso_iff.1 ((S.pt_iff _ _ _).1 p1)
  obtain ⟨b', hb⟩ := fr_iso h' hθ e
  exact ⟨_, b', hb⟩
theorem fr_of (hs : IsUnit ((s₀ D.dis))) (K : Ch S hU) {φ : Γ(S.X, U) →+* T} {v : NaiveModuliObject₃ i T} {e : v.X.Lie}
    {g : v.X.A ⟶ K.C.u.X.A} {b : Fin D.g → e.V} (h : IsFr K.C φ v e g b) : Fr b (0 : Module.End T e.V) 0 :=
  frame_of_tangent_baseChange₂ h.1.b.bc K.fr h.2
def Chg (K : Ch S hU) (K' : Ch S hU') (c : Γ(S.X, U ⊓ U')) : Prop :=
  ∀ (T : Type) [CommRing T] (φ : Γ(S.X, U) →+* T) (φ' : Γ(S.X, U') →+* T) (v : NaiveModuliObject₃ i T) (e : v.X.Lie)
    (g : v.X.A ⟶ K.C.u.X.A) (g' : v.X.A ⟶ K'.C.u.X.A) (b b' : Fin D.g → e.V)
    (h : ⊤ ≤ (spm φ ≫ hU.fromSpec) ⁻¹ᵁ (U ⊓ U')), IsFr K.C φ v e g b → IsFr K'.C φ' v e g' b' →
    spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec →
    ∃ m : Matrix (Fin D.g) (Fin D.g) T, (∀ j, b j = ∑ l, m j l • b' l) ∧ m.det = evalAt _ _ h c
theorem mat_of (hs : IsUnit (s₀ D.dis)) (K : Ch S hU) (K' : Ch S hU') {φ : Γ(S.X, U) →+* T} {φ' : Γ(S.X, U') →+* T}
    (hx : spm φ ≫ hU.fromSpec = spm φ' ≫ hU'.fromSpec) {v : NaiveModuliObject₃ i T} {e : v.X.Lie} {g : v.X.A ⟶ K.C.u.X.A}
    {g' : v.X.A ⟶ K'.C.u.X.A} {b b' : Fin D.g → e.V} (h : IsFr K.C φ v e g b) (h' : IsFr K'.C φ' v e g' b') :
    ∃ (De : Module.End T e.V) (c : T), Fr b De c ∧ Fr b' De c :=
  ⟨0, 0, fr_of hs K h, fr_of hs K' h'⟩
theorem chg_ex (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (hn : IsUnit (i.n : R)) (hW : IsAffineOpen (U ⊓ U'))
    (K : Ch S hU) (K' : Ch S hU') : ∃ c : Γ(S.X, U ⊓ U')ˣ, Chg K K' c := by
  let r₁ : Γ(S.X, U) →+* Γ(S.X, U ⊓ U') := res inf_le_left
  let r₂ : Γ(S.X, U') →+* Γ(S.X, U ⊓ U') := res inf_le_right
  have s₁ : spm r₁ ≫ hU.fromSpec = hW.fromSpec := res_spec hU hW _
  have s₂ : spm r₂ ≫ hU'.fromSpec = hW.fromSpec := res_spec hU' hW _
  obtain ⟨v, e, g, b, h, -⟩ := fr_ex ob K.C r₁
  obtain ⟨g', b', h'⟩ := two_charts ob K K' (s₁.trans s₂.symm) h
  obtain ⟨De, c, f1, f2⟩ := mat_of hs K K' (s₁.trans s₂.symm) h h'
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
end SG

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
open scoped TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS lieEx_holds Sp evalAt spm)
open AbS
namespace Om
open _root_.UnitaryShimuraModels.Om
export _root_.UnitaryShimuraModels.Om (Fr ev_of exists_basis_away ker_proj mat_eq res res_spec tan_e top_le_fromSpec)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R}
theorem exists_framedAffineChart (sx : ShEx) (ob : ObjectBaseChangeCompatibility) [IsDedekindDomain R] (hi : Function.Injective s₀) (hok : i.Ok s₀) (S : Sh i s₀)
    (x : S.X) : ∃ (U : S.X.Opens) (hU : IsAffineOpen U), x ∈ U ∧ Nonempty (Ch S hU) := by
  obtain ⟨U₀, hU₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : S.X.Opens) from trivial)
  let e₀ : Sp Γ(S.X, U₀) ⟶ Sp R := hU₀.fromSpec ≫ S.f
  let str₀ : R →+* Γ(S.X, U₀) := (Spec.preimage e₀).hom
  have hs₀ : hU₀.fromSpec ≫ S.f = spm str₀ := (Spec.map_preimage e₀).symm
  obtain ⟨u, hu⟩ := S.pt_surj str₀ (hU₀.fromSpec ≫ S.c) (by rw [Category.assoc]; exact hs₀)
  obtain ⟨⟨d⟩, hR⟩ := lieEx_holds Γ(S.X, U₀) D.g u.X
  have hu' : IsUnit ((0 : Γ(S.X, U₀)) - 1) := by rw [zero_sub]; exact isUnit_one.neg
  have hq : ((0 : Module.End Γ(S.X, U₀) d.V) - algebraMap Γ(S.X, U₀) (Module.End Γ(S.X, U₀) d.V) 0) *
      (0 - algebraMap Γ(S.X, U₀) (Module.End Γ(S.X, U₀) d.V) 1) = 0 := by simp
  obtain ⟨f1, f2⟩ := ker_proj (0 : Module.End Γ(S.X, U₀) d.V) _ _ hu' hq
  let 𝔭 := hU₀.primeIdealOf ⟨x, hx⟩
  have hr : Module.rankAtStalk (LinearMap.ker ((0 : Module.End Γ(S.X, U₀) d.V) -
      algebraMap Γ(S.X, U₀) (Module.End Γ(S.X, U₀) d.V) 0)) 𝔭 = D.g :=
    (congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofTop _ (by simp))) 𝔭).trans (hR d 𝔭)
  obtain ⟨r, hr𝔭, hB⟩ := exists_basis_away D.g 𝔭 hr
  have hU := hU₀.basicOpen r
  have hxU : x ∈ S.X.basicOpen r := by
    have h1 : 𝔭 ∈ hU₀.fromSpec ⁻¹ᵁ S.X.basicOpen r := by
      rw [hU₀.fromSpec_preimage_basicOpen]; exact hr𝔭
    have h2 : hU₀.fromSpec 𝔭 = x := hU₀.fromSpec_primeIdealOf ⟨x, hx⟩
    rw [← h2]; exact h1
  haveI := hU₀.isLocalization_basicOpen r
  obtain ⟨bas⟩ := hB Γ(S.X, S.X.basicOpen r)
  let al := algebraMap Γ(S.X, U₀) Γ(S.X, S.X.basicOpen r)
  obtain ⟨u₁, g, h₁⟩ := (ob k D Γ(S.X, U₀) Γ(S.X, S.X.basicOpen r) al).1 i u
  obtain ⟨⟨d₁⟩, -⟩ := lieEx_holds Γ(S.X, S.X.basicOpen r) D.g u₁.X
  obtain ⟨e, -, he⟩ := tan_e h₁.1 d d₁
  obtain ⟨f₁, hf⟩ := Fr.of_basis e (0 : Module.End Γ(S.X, U₀) d.V) _ _ hu' hq bas
  rw [map_zero, map_zero] at hf
  have hal : spm al ≫ hU₀.fromSpec = hU.fromSpec := res_spec hU₀ hU (S.X.basicOpen_le r)
  refine ⟨_, hU, hxU, ⟨Ch.mk (al.comp str₀) ?_ ⟨u₁, d₁, f₁⟩ ?_ hf⟩⟩
  · rw [SpecialisationMapLemmas.specMap_comp₂₄, ← hs₀, ← hal, Category.assoc]
  · show _ = S.pt (al.comp str₀) u₁
    rw [S.pt_bc str₀ al u u₁ g h₁, hu, ← hal, Category.assoc]
variable {S : Sh i s₀} {U₁ U₂ U₃ : S.X.Opens} {h₁ : IsAffineOpen U₁} {h₂ : IsAffineOpen U₂} {h₃ : IsAffineOpen U₃}
theorem transition_cocycle_on_triple_inf (ob : ObjectBaseChangeCompatibility) (hs : IsUnit (s₀ D.dis)) (h12 : IsAffineOpen (U₁ ⊓ U₂)) (h23 : IsAffineOpen (U₂ ⊓ U₃))
    (h13 : IsAffineOpen (U₁ ⊓ U₃)) (hW : IsAffineOpen ((U₁ ⊓ U₂) ⊓ U₃)) (K₁ : Ch S h₁) (K₂ : Ch S h₂) (K₃ : Ch S h₃)
    {c12 : Γ(S.X, U₁ ⊓ U₂)} {c23 : Γ(S.X, U₂ ⊓ U₃)} {c13 : Γ(S.X, U₁ ⊓ U₃)} (g12 : Chg K₁ K₂ c12)
    (g23 : Chg K₂ K₃ c23) (g13 : Chg K₁ K₃ c13) :
    S.X.presheaf.map (homOfLE (inf_le_left : (U₁ ⊓ U₂) ⊓ U₃ ≤ _)).op c12 *
      S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃)).op c23 =
    S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ ⊓ U₃)).op c13 := by
  have l1 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ := inf_le_left.trans inf_le_left
  have l2 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ := inf_le_left.trans inf_le_right
  have l3 : (U₁ ⊓ U₂) ⊓ U₃ ≤ U₃ := inf_le_right
  have s1 : spm (res l1) ≫ h₁.fromSpec = hW.fromSpec := res_spec h₁ hW _
  have s2 : spm (res l2) ≫ h₂.fromSpec = hW.fromSpec := res_spec h₂ hW _
  have s3 : spm (res l3) ≫ h₃.fromSpec = hW.fromSpec := res_spec h₃ hW _
  obtain ⟨v, e, g, b, f1, -⟩ := fr_ex ob K₁.C (res l1)
  obtain ⟨g', b', f2⟩ := two_charts ob K₁ K₂ (s1.trans s2.symm) f1
  obtain ⟨g'', b'', f3⟩ := two_charts ob K₁ K₃ (s1.trans s3.symm) f1
  have t12 : ⊤ ≤ (spm (res l1) ≫ h₁.fromSpec) ⁻¹ᵁ (U₁ ⊓ U₂) := by
    rw [s1]; exact top_le_fromSpec hW inf_le_left
  have t13 : ⊤ ≤ (spm (res l1) ≫ h₁.fromSpec) ⁻¹ᵁ (U₁ ⊓ U₃) := by
    rw [s1]; exact top_le_fromSpec hW (le_inf l1 l3)
  have t23 : ⊤ ≤ (spm (res l2) ≫ h₂.fromSpec) ⁻¹ᵁ (U₂ ⊓ U₃) := by
    rw [s2]; exact top_le_fromSpec hW (le_inf l2 l3)
  obtain ⟨m12, a12, d12⟩ := g12 _ _ _ v e g g' b b' t12 f1 f2 (s1.trans s2.symm)
  obtain ⟨m13, a13, d13⟩ := g13 _ _ _ v e g g'' b b'' t13 f1 f3 (s1.trans s3.symm)
  obtain ⟨m23, a23, d23⟩ := g23 _ _ _ v e g' g'' b' b'' t23 f2 f3 (s2.trans s3.symm)
  obtain ⟨De, c, -, q3⟩ := mat_of hs K₁ K₃ (s1.trans s3.symm) f1 f3
  have hm : m12 * m23 = m13 := mat_eq q3.1 fun j => by
    rw [← a13 j, a12 j]
    simp only [Matrix.mul_apply, Finset.sum_smul, a23, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  have e12 : evalAt _ _ t12 c12 = S.X.presheaf.map (homOfLE (inf_le_left : (U₁ ⊓ U₂) ⊓ U₃ ≤ _)).op c12 :=
    congrArg (fun ρ : _ →+* _ => ρ c12) (ev_of h12 (res inf_le_left) t12 ((res_spec h12 hW _).trans s1.symm))
  have e13 : evalAt _ _ t13 c13 = S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₁ ⊓ U₃)).op c13 :=
    congrArg (fun ρ : _ →+* _ => ρ c13) (ev_of h13 (res _) t13 ((res_spec h13 hW _).trans s1.symm))
  have e23 : evalAt _ _ t23 c23 = S.X.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        (U₁ ⊓ U₂) ⊓ U₃ ≤ U₂ ⊓ U₃)).op c23 :=
    congrArg (fun ρ : _ →+* _ => ρ c23) (ev_of h23 (res _) t23 ((res_spec h23 hW _).trans s2.symm))
  rw [← e12, ← e13, ← e23, ← d12, ← d23, ← d13, ← hm, Matrix.det_mul]
end Om
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open NumberField
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Coc sep_of)
open _root_.MiddleDegreeVanishing.SG.Om
open _root_.UnitaryShimuraModels.Om hiding Ch Chg LieVectorFamily₂ IsFr exists_hodgeBundleChart chart_structureMap_comp_eq chg_ex transition_cocycle isEigenspaceFrame_baseChange fr_ex fr_iso fr_of mat_of moduli_localBaseChange_cancel moduli_localBaseChange_of_baseChange moduliPoint_comp_of_localBaseChange pair two_charts
open AbS
theorem sh_sep {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsSeparated S.f := by
  have : IsSeparated S.π := by
    obtain ⟨m, N, h, j, hf, hj, hq, e⟩ := S.qp
    rw [← e]; infer_instance
  haveI := S.cl
  show IsSeparated (S.c ≫ S.π)
  infer_instance
theorem hodgeBundleExists_of_shimura_exists (sx : ShEx) (ob : ObjectBaseChangeCompatibility) : HodgeBundleExists₃ := by
  intro k _ _ D i R _ _ s₀ S hi hok
  have := ShimuraModelExistence.of_qproj S.π S.qp
  haveI := S.cl
  haveI : QuasiCompact S.f := by show QuasiCompact (S.c ≫ S.π); infer_instance
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI := sh_sep S
  haveI : S.X.IsSeparated := sep_of S.f
  choose U hU hxU hCh using exists_framedAffineChart sx ob hi hok S
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set S.X)) (fun x => (U x).2)
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let K : ∀ a : t, Ch S (hU a.1) := fun a => (hCh a.1).some
  choose c hc using fun a a' : t => chg_ex ob hok.2.2 hok.1 ((hU a.1).inf (hU a'.1)) (K a) (K a')
  let ω : Coc S.X :=
    { I := t
      U := fun a => U a.1
      aff := fun a => hU a.1
      cov := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
        obtain ⟨hyt, hx⟩ := Set.mem_iUnion.1 hy
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hyt⟩, hx⟩
      c := c
      coc := fun a b e => transition_cocycle_on_triple_inf ob hok.2.2 ((hU a.1).inf (hU b.1)) ((hU b.1).inf (hU e.1)) ((hU a.1).inf (hU e.1))
        (((hU a.1).inf (hU b.1)).inf (hU e.1)) (K a) (K b) (K e) (hc a b) (hc b e) (hc a e) }
  refine ⟨ω, ⟨⟨fun a => (K a).str, fun a => (K a).C.u, fun a => (K a).hu, fun a => (K a).C.d,
    fun a => Module.Basis.mk (K a).fr.1 (by rw [(K a).fr.2]; simp), ?_⟩⟩⟩
  intro a a' T _ φ φ' v e g g' b b' h hb hb' hx t1 t2
  rw [Module.Basis.coe_mk] at t1 t2
  exact hc a a' T φ φ' v e g g' b b' h ⟨nb_of_baseChange₃ hb, t1⟩ ⟨nb_of_baseChange₃ hb', t2⟩ hx
end SG

end
end
end MiddleDegreeVanishing
end
end
