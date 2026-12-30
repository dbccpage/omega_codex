import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.ShiftsAndRoofs
import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.InductionTateEquivalence
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {I J : Type} [SmallCategory I] [SmallCategory J]
  {Γ Λ : Type} [Group Γ] [CommGroup Λ]

theorem Twist.finPd_square_res {R : Type} [CommRing R] (u : J ⥤ I) {P Q P' Q' : I ⥤ Twist.ModuleChainComplex R} {f : P ⟶ Q} {f' : P' ⟶ Q'} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (w : f ≫ b = a ≫ f') (ha : ∀ i, QuasiIso (a.app i)) (hb : ∀ i, QuasiIso (b.app i)) :
    ConeFiniteProjDim (Functor.whiskerLeft u f) ↔ ConeFiniteProjDim (Functor.whiskerLeft u f') :=
  finPd_square (a := Functor.whiskerLeft u a) (b := Functor.whiskerLeft u b) (congrArg (Functor.whiskerLeft u) w) (fun _ => ha _) fun _ => hb _

theorem Twist.finPd_induced {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Injective u) (c : Δ) {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟]
    {K : 𝒞 ⥤ 𝒟} {F : 𝒞 ⥤ SingleObj Γ ⥤ ModuleChainComplex κ} {G : 𝒟 ⥤ SingleObj Δ ⥤ ModuleChainComplex κ} (e : K ⋙ G ≅ F ⋙ (Functor.whiskeringLeft _ _ _).obj u.toFunctor)
    {B X : 𝒞} (g : B ⟶ X) {Y Z B' : 𝒟} {a : Y ⟶ B'} {f : Y ⟶ Z} {s : Z ⟶ K.obj X} (hs : ∀ i, QuasiIso ((G.map s).app i))
    (ha : ConeFiniteProjDim (Functor.whiskerLeft (cyc c) (G.map a))) (hf : ConeFiniteProjDim (Functor.whiskerLeft (cyc c) (G.map f))) (hB : B' = K.obj B)
    (w : a ≫ eqToHom hB ≫ K.map g = f ≫ s) : ConeFiniteProjDim (Functor.whiskerLeft (cyc (u c)) (F.map g)) := by
  subst hB
  rw [eqToHom_refl, Category.id_comp] at w
  have h : ConeFiniteProjDim (Functor.whiskerLeft (cyc c) (G.map (K.map g))) := by
    rw [← ha.comp_iff_right, ← Functor.whiskerLeft_comp, ← G.map_comp, w, G.map_comp, Functor.whiskerLeft_comp, hf.comp_iff_right]
    exact finPd_of_quasiIso fun _ => hs _
  let v := ((Subgroup.zpowers c).equivMapOfInjective u hu).trans (.subgroupCongr (u.map_zpowers c))
  exact (finPd_res_iff v.toMonoidHom v.bijective _).1 ((finPd_square_res (cyc c) (e.hom.naturality g) inferInstance inferInstance).1 h)

theorem Approx.induce {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Injective u) (c : Δ) (hc : orderOf c = p)
    (hfix : ∀ x : Γ, x⁻¹ * u c * x ∈ u.range → x ∈ u.range) {Y : UnitsActionSSetDiagram κ (SingleObj Δ)} {X : KSp κ (SingleObj Γ)}
    (hY : Tr.FinDim (space Y)) (h : Approx p (cyc c) Y ((scalarDiagramRestriction κ u.toFunctor).obj X)) :
    ∃ B : UnitsActionSSetDiagram κ (SingleObj Γ), Tr.FinDim (space B) ∧ Approx p (cyc (u c)) B X ∧
      ∀ (g : Δ), c ∈ Subgroup.zpowers g → ∀ (Λ : Type) [CommGroup Λ] (ρ : Λ →* Δ), (∀ t, Commute g (ρ t)) →
        Nonempty (fixDiag (act B (u g)) ((act B).comp (u.comp ρ)) ≅ fixDiag (act Y g) ((act Y).comp ρ)) := by
  obtain ⟨Y, rfl⟩ : ∃ Y', Cell.toK.obj Y' = Y := ⟨_, Cell.toK_ofK Y⟩
  obtain ⟨d, hd⟩ := Cell.finDim_iff.1 hY
  obtain ⟨S⟩ := Twist.nonempty_cosets hu
  refine ⟨Cell.toK.obj (S.sx Y (.id Γ)), Cell.finDim_iff.2 ⟨d, S.dim_induced_simplicialSet Y _ hd⟩, ?_, fun g hg Λ _ => S.fixDiag_iso Y g fun _ => S.eq_o hfix hg⟩
  obtain ⟨Z, f, s, hs, hf⟩ := h
  obtain ⟨C, i, j, r, hm, hi, hj, hr⟩ := exists_cylinder s
  have wr : stableHomologyEquivalences p _ r := fun a => (hr a).of_algebra ℤ _
  have wi : stableHomologyEquivalences p _ i := (stableHomologyEquivalences p _).of_postcomp i r wr (hi ▸ hs)
  have wj : stableHomologyEquivalences p _ j := (stableHomologyEquivalences p _).of_postcomp j r wr (hj ▸ (stableHomologyEquivalences p _).id_mem _)
  have m : Mono i := by rw [← coprod.inl_desc i j]; infer_instance
  obtain ⟨Z', t, (e : C ⟶ (scalarDiagramRestriction κ u.toFunctor).obj Z'), ht, (w : i ≫ e = (scalarDiagramRestriction κ u.toFunctor).map t)⟩ := S.exists_extend (X := X) i m wi
  have we : stableHomologyEquivalences p _ e := (stableHomologyEquivalences p _).of_precomp i e wi (by rw [w]; exact fun _ => ht _)
  obtain ⟨g, hg⟩ := S.exists_free Y (X := Z') (f ≫ j ≫ e)
  obtain ⟨α, q, n⟩ := Twist.exists_twistedChainsDiagram (Twist.faithful_coe κ) (SingleObj Δ)
  exact ⟨Z', g, t, ht, Twist.finPd_induced u hu c (twistedChainsRestrictIso _ u.toFunctor) g (quasiIso_twistedChainDiagram_map ((stableHomologyEquivalences p _).comp_mem j e wj we))
    ((Twist.finPd_square_res (cyc c) (n (Cell.toK.map (S.incl Y))) (q _) (q _)).2 (S.finPd _ hc hfix hd)) hf rfl hg⟩

end ArtinAllFields.GammaSpaceModel
