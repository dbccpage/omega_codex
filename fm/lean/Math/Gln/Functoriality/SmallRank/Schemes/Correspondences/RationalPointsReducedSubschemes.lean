import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace RationalPointReducedLift
variable {κ : Type} [Field κ]

theorem pt_ext {X : SmallScheme₂} {f : X ⟶ Sp κ} {x y : Sp κ ⟶ X} (hx : x ≫ f = 𝟙 _) (hy : y ≫ f = 𝟙 _)
    (h : x (closedPoint κ) = y (closedPoint κ)) : x = y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x (closedPoint κ))) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hr : ∀ z : Sp κ ⟶ X, z (closedPoint κ) ∈ U → Set.range z ⊆ Set.range hU.fromSpec := by
    rintro z hz _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (closedPoint κ), IsAffineOpen.range_fromSpec]
    exact hz
  let x' := IsOpenImmersion.lift hU.fromSpec x (hr x hxU)
  let y' := IsOpenImmersion.lift hU.fromSpec y (hr y (h ▸ hxU))
  have ex : x' ≫ hU.fromSpec = x := IsOpenImmersion.lift_fac _ _ _
  have ey : y' ≫ hU.fromSpec = y := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective x'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective y'
  obtain ⟨s, hs⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
  have e1 : s ≫ φ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hs, hφ, ← Category.assoc, ex, hx, Spec.map_id])
  have e2 : s ≫ ψ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hs, hψ, ← Category.assoc, ey, hy, Spec.map_id])
  let c₀ : Sp κ := closedPoint κ
  have hp : x' c₀ = y' c₀ := hU.fromSpec.isOpenEmbedding.injective (by
    have e1 := Scheme.Hom.comp_apply x' hU.fromSpec c₀
    have e2 := Scheme.Hom.comp_apply y' hU.fromSpec c₀
    rw [ex] at e1
    rw [ey] at e2
    exact e1.symm.trans (h.trans e2))
  have hk : RingHom.ker φ.hom = RingHom.ker ψ.hom := by
    have key : ∀ (g : Γ(X, U) ⟶ CommRingCat.of κ) (w : PrimeSpectrum Γ(X, U)), w = (Spec.map g c₀ : Spec Γ(X, U)) →
        w.asIdeal = RingHom.ker g.hom := fun g w e => by
      subst e
      ext r
      show g.hom r ∈ maximalIdeal κ ↔ _
      simp [RingHom.mem_ker]
    rw [← key φ (x' c₀) (by rw [hφ]), ← key ψ (y' c₀) (by rw [hψ]), hp]
  have : φ = ψ := by
    ext r
    have h1 : φ.hom (s.hom (φ.hom r)) = φ.hom r := congrArg (fun g => g.hom (φ.hom r)) e1
    have h2 : ψ.hom (s.hom (φ.hom r)) = φ.hom r := congrArg (fun g => g.hom (φ.hom r)) e2
    have h3 : r - s.hom (φ.hom r) ∈ RingHom.ker ψ.hom := by
      rw [← hk, RingHom.mem_ker, map_sub, h1, sub_self]
    rw [RingHom.mem_ker, map_sub, h2, sub_eq_zero] at h3
    exact h3.symm
  rw [← ex, ← ey, ← hφ, ← hψ, this]

theorem lift_pt [IsAlgClosed κ] {V Y : SmallScheme₂} {π : V ⟶ Sp κ} {ρ : Y ⟶ Sp κ} [LocallyOfFiniteType π] [CompactSpace V]
    [IsSeparated ρ] (h : V ⟶ Y) (e : h ≫ ρ = π) (S : Set V) (hS : IsClosed S) (y : RationalPointOver ρ) (hy : y.pt ∈ h '' S) :
    ∃ x : RationalPointOver π, x.pt ∈ S ∧ x.1 ≫ h = y.1 := by
  have hc : IsClosed ({y.pt} : Set Y) := by
    have : IsClosedImmersion (y.1 ≫ ρ) := by rw [y.2]; infer_instance
    have h1 : IsClosedImmersion y.1 := .of_comp y.1 ρ
    have h2 := y.1.isClosedEmbedding.isClosed_range
    convert h2
    ext w
    constructor
    · rintro rfl; exact ⟨_, rfl⟩
    · rintro ⟨u, rfl⟩
      rw [Subsingleton.elim u (closedPoint κ)]; rfl
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨c, ⟨hcS, hcy⟩, hcc⟩ := (hS.inter (hc.preimage h.continuous)).exists_closed_singleton ⟨s, hs, hsy⟩
  obtain ⟨x, hx, hxc⟩ := UnitaryShimuraModels.AffineOrdinaryLocusAux.rat_of_closed π c hcc
  have hxe : x (closedPoint κ) = c := hxc
  refine ⟨⟨x, hx⟩, ?_, pt_ext (f := ρ) (by rw [Category.assoc, e, hx]) y.2 ?_⟩
  · show x (closedPoint κ) ∈ S
    rw [hxe]; exact hcS
  · have e1 := Scheme.Hom.comp_apply x h (closedPoint κ)
    rw [hxe] at e1
    exact e1.trans hcy

theorem lift_red {G Y : SmallScheme₂} (i : G ⟶ Y) [IsClosedImmersion i] (w : Sp κ ⟶ Y) (h : w (closedPoint κ) ∈ Set.range i) :
    ∃ z : Sp κ ⟶ G, z ≫ i = w := by
  obtain ⟨g, hg⟩ := h
  have : Surjective (pullback.snd i w) := ⟨fun x => by
    rw [Subsingleton.elim x (closedPoint κ)]
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := w) g (closedPoint κ : Sp κ) hg
    exact ⟨z, hz⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd i w)
  exact ⟨inv (pullback.snd i w) ≫ pullback.fst i w, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem red_sub {Y : SmallScheme₂} (S : Set Y) (hS : IsClosed S) :
    ∃ (G : SmallScheme₂) (i : G ⟶ Y), IsClosedImmersion i ∧ IsReduced G ∧ Set.range i = S := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨S, hS⟩ : TopologicalSpace.Closeds Y)
  refine ⟨I.subscheme, I.subschemeι, inferInstance, ?_, ?_⟩
  · have : ∀ U : Y.affineOpens, _root_.IsReduced (Γ(Y, U) ⧸ I.ideal U) := fun U => by
      rw [← Ideal.isRadical_iff_quotient_reduced]
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    have : ∀ U : Y.affineOpens, IsReduced (I.subschemeCover.openCover.X U) := fun U => by
      have := this U
      change IsReduced (Spec (.of (Γ(Y, U) ⧸ I.ideal U)))
      infer_instance
    have h2 : ∀ U : I.subschemeCover.openCover.I₀, IsReduced (I.subschemeCover.openCover.X U) := this
    exact IsReduced.of_openCover _ I.subschemeCover.openCover
  · rw [Scheme.IdealSheafData.range_subschemeι]
    rfl

end RationalPointReducedLift
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace FinitePointsClosedSubsets
open EtaleCohomologyTheory.CoefficientVectorLinearForm FrobeniusOnProjectiveLine RationalPointReducedLift
variable {κ : Type} [Field κ]

theorem fin_pts {V : SmallScheme₂} (f : V ⟶ Sp κ) [IsFinite f] : Finite V := by
  have : IsAffine V := isAffine_of_isAffineHom f
  have hf := Scheme.Hom.finite_preimage_singleton f (closedPoint κ)
  exact Set.finite_univ_iff.1 (hf.subset fun x _ => Subsingleton.elim (f x) (closedPoint κ : Sp κ))

theorem pt_mem {P B : SmallScheme₂} {jb : B ⟶ P} {t : Sp κ ⟶ P} {b : Sp κ ⟶ B} (e : t = b ≫ jb) : t (closedPoint κ) ∈ Set.range jb :=
  ⟨b (closedPoint κ), by rw [e]; exact (Scheme.Hom.comp_apply b jb _).symm⟩

theorem chart_all (Q : P1 (Sp κ)) {B : SmallScheme₂} (jb : B ⟶ Q.P) [IsOpenImmersion jb] {τ : Γ(B, ⊤)} (h : IsAffineLineOver (jb ≫ Q.p) τ)
    (D : Set Q.P) (hD : IsClosed D) (hi : {t : RationalPointOver Q.p | t.pt ∈ D ∧ t.pt ∈ Set.range jb}.Infinite)
    (t : RationalPointOver Q.p) (ht : t.pt ∈ Set.range jb) : t.pt ∈ D := by
  by_contra hn
  have hne : jb ⁻¹' D ≠ Set.univ := fun e => by
    obtain ⟨b, hb⟩ := ht
    exact hn (hb ▸ (Set.eq_univ_iff_forall.1 e b :))
  obtain ⟨V, v, f, -, hf, hsub⟩ := h.exists_fin _ (hD.preimage jb.continuous) hne
  have := fin_pts f
  have hfin : (Set.range (v ≫ jb)).Finite := Set.finite_range _
  refine hi (Set.Finite.of_injOn (f := RationalPointOver.pt) ?_ ?_ hfin)
  · rintro s ⟨h1, b, hb⟩
    obtain ⟨w, rfl⟩ := hsub (show b ∈ jb ⁻¹' D by simpa [Set.mem_preimage, hb] using h1)
    exact ⟨w, by simpa using hb⟩
  · intro s _ s' _ e
    exact Subtype.ext (pt_ext s.2 s'.2 e)

theorem infinite_points_chart_overlap [Infinite κ] (Q : P1 (Sp κ)) : {t : RationalPointOver Q.p | t.pt ∈ Set.range Q.j ∧ t.pt ∈ Set.range Q.j'}.Infinite := by
  choose F hF hF' using fun c : κ => a1_ex Q.a1 (𝟙 (Sp κ)) c
  have hinf : ({0}ᶜ : Set κ).Infinite := (Set.finite_singleton (0 : κ)).infinite_compl
  refine Set.infinite_of_injOn_mapsTo (f := fun c => (⟨F c ≫ Q.j, by simpa using hF c⟩ : RationalPointOver Q.p)) ?_ ?_ hinf
  · intro c _ c' _ e
    have e1 : F c ≫ Q.j = F c' ≫ Q.j := congrArg Subtype.val e
    have e2 := (cancel_mono Q.j).1 e1
    rw [← hF' c, ← hF' c', e2]
  · intro c hc
    obtain ⟨a', e⟩ := switch Q (F c) (by rw [hF']; exact isUnit_iff_ne_zero.2 hc)
    exact ⟨pt_mem rfl, pt_mem e⟩

theorem closed_all [Infinite κ] (Q : P1 (Sp κ)) (D : Set Q.P) (hD : IsClosed D) (hi : {t : RationalPointOver Q.p | t.pt ∈ D}.Infinite)
    (t : RationalPointOver Q.p) : t.pt ∈ D := by
  have ha := chart_all Q Q.j Q.a1 D hD
  have ha' := chart_all Q Q.j' Q.a1' D hD
  have hc : ∀ s : RationalPointOver Q.p, s.pt ∈ Set.range Q.j ∨ s.pt ∈ Set.range Q.j' := fun s => Q.cov _
  have h2 : {s : RationalPointOver Q.p | s.pt ∈ D ∧ s.pt ∈ Set.range Q.j}.Infinite ∨
      {s : RationalPointOver Q.p | s.pt ∈ D ∧ s.pt ∈ Set.range Q.j'}.Infinite := by
    by_contra hn
    push Not at hn
    refine hi ((hn.1.union hn.2).subset fun s hs => ?_)
    exact (hc s).imp (fun h => ⟨hs, h⟩) fun h => ⟨hs, h⟩
  have hov := infinite_points_chart_overlap Q
  rcases h2 with h2 | h2
  · have h3 := ha h2
    have h4 := ha' (hov.mono fun s hs => ⟨h3 s hs.1, hs.2⟩)
    exact (hc t).elim (h3 t) (h4 t)
  · have h3 := ha' h2
    have h4 := ha (hov.mono fun s hs => ⟨h3 s hs.2, hs.1⟩)
    exact (hc t).elim (h4 t) (h3 t)

end FinitePointsClosedSubsets
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace LineIncidenceOpen
open EtaleCohomologyTheory.CoefficientVectorLinearForm FrobeniusOnProjectiveLine RationalPointReducedLift
variable {κ : Type} [Field κ]

theorem vl_spm_eq_apply {T : Type} [CommRing T] (σ : T →+* κ) (n : T) :
    vl (specMapOfRingHom₂ σ) ((Scheme.ΓSpecIso (.of T)).inv n) = σ n := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)) n
  have h' : fn (specMapOfRingHom₂ σ) ((Scheme.ΓSpecIso (.of T)).inv n) = (Scheme.ΓSpecIso (.of κ)).inv (σ n) := h.symm
  rw [vl, h']
  exact (Scheme.ΓSpecIso (.of κ)).inv_hom_id_apply _

theorem mem_basic {W : SmallScheme₂} (w : Sp κ ⟶ W) (e : Γ(W, ⊤)) : w (closedPoint κ) ∈ W.basicOpen e ↔ vl w e ≠ 0 := by
  have h1 : w (closedPoint κ) ∈ W.basicOpen e ↔ (closedPoint κ : Sp κ) ∈ (Sp κ).basicOpen (fn w e) := by
    rw [← Scheme.preimage_basicOpen_top]; rfl
  rw [h1]
  have hi : vl w e = 0 ↔ fn w e = 0 := by
    rw [vl]
    exact map_eq_zero_iff _ (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv.injective
  rw [Ne, hi]
  by_cases h0 : fn w e = 0
  · simp only [h0, Scheme.basicOpen_zero, not_true_eq_false, iff_false]
    exact fun h => (h : False)
  · have hu : IsUnit (fn w e) := by
      have : vl w e ≠ 0 := fun h => h0 (hi.1 h)
      have h2 : IsUnit (vl w e) := isUnit_iff_ne_zero.2 this
      have h3 := h2.map (Scheme.ΓSpecIso (.of κ)).inv.hom
      have h4 : (Scheme.ΓSpecIso (.of κ)).inv.hom (vl w e) = fn w e := (Scheme.ΓSpecIso (.of κ)).hom_inv_id_apply _
      rwa [h4] at h3
    rw [Scheme.basicOpen_of_isUnit _ hu]
    simp only [h0, not_false_eq_true, iff_true]
    trivial

theorem core {T : Type} [CommRing T] {G₀ B P : SmallScheme₂} {g : G₀ ⟶ Sp κ} {q : P ⟶ Sp κ} (u : Sp T ⟶ G₀) [IsOpenImmersion u]
    (jb : B ⟶ P) [IsOpenImmersion jb] (τ : Γ(B, ⊤)) (n₀ n₁ : T) (y : Sp κ ⟶ pullback g q) (σ₀ : T →+* κ) (b₀ : Sp κ ⟶ B)
    (h1 : y ≫ pullback.fst g q = specMapOfRingHom₂ σ₀ ≫ u) (h2 : y ≫ pullback.snd g q = b₀ ≫ jb) (hv : σ₀ n₀ + σ₀ n₁ * vl b₀ τ ≠ 0) :
    ∃ U : (pullback g q).Opens, y (closedPoint κ) ∈ U ∧ ∀ x : Sp κ ⟶ pullback g q, x (closedPoint κ) ∈ U →
      ∃ (σ : T →+* κ) (b : Sp κ ⟶ B), x ≫ pullback.fst g q = specMapOfRingHom₂ σ ≫ u ∧ x ≫ pullback.snd g q = b ≫ jb ∧
        σ n₀ + σ n₁ * vl b τ ≠ 0 := by
  let c := pullback.fst (u ≫ g) (jb ≫ q)
  let d := pullback.snd (u ≫ g) (jb ≫ q)
  let m : pullback (u ≫ g) (jb ≫ q) ⟶ pullback g q := pullback.map _ _ _ _ u jb (𝟙 _) (by simp) (by simp)
  have mf : m ≫ pullback.fst g q = c ≫ u := pullback.lift_fst _ _ _
  have ms : m ≫ pullback.snd g q = d ≫ jb := pullback.lift_snd _ _ _
  let e : Γ(pullback (u ≫ g) (jb ≫ q), ⊤) := fn c ((Scheme.ΓSpecIso (.of T)).inv n₀) +
    fn c ((Scheme.ΓSpecIso (.of T)).inv n₁) * fn d τ
  have val : ∀ (w : Sp κ ⟶ pullback (u ≫ g) (jb ≫ q)) (σ : T →+* κ), w ≫ c = specMapOfRingHom₂ σ →
      vl w e = σ n₀ + σ n₁ * vl (w ≫ d) τ := fun w σ hw => by
    have f1 : ∀ n, vl w (fn c ((Scheme.ΓSpecIso (.of T)).inv n)) = σ n := fun n => by
      rw [← vl_spm_eq_apply σ, ← hw]; simp only [vl, fn_comp]
    have f2 : vl w (fn d τ) = vl (w ≫ d) τ := by simp only [vl, fn_comp]
    have f3 : ∀ a b : Γ(pullback (u ≫ g) (jb ≫ q), ⊤), vl w (a + b) = vl w a + vl w b := fun a b => by
      simp only [vl, fn, map_add]
    have f4 : ∀ a b : Γ(pullback (u ≫ g) (jb ≫ q), ⊤), vl w (a * b) = vl w a * vl w b := fun a b => by
      simp only [vl, fn, map_mul]
    rw [f3, f4, f1, f1, f2]
  have hc : (specMapOfRingHom₂ σ₀ ≫ u) ≫ g = (b₀ ≫ jb) ≫ q := by
    rw [← h1, ← h2, Category.assoc, Category.assoc, pullback.condition]
  let y' : Sp κ ⟶ pullback (u ≫ g) (jb ≫ q) := pullback.lift (specMapOfRingHom₂ σ₀) b₀ (by simpa using hc)
  have y1 : y' ≫ c = specMapOfRingHom₂ σ₀ := pullback.lift_fst _ _ _
  have y2 : y' ≫ d = b₀ := pullback.lift_snd _ _ _
  have ym : y' ≫ m = y := pullback.hom_ext (by rw [Category.assoc, mf, ← Category.assoc, y1, h1])
    (by rw [Category.assoc, ms, ← Category.assoc, y2, h2])
  refine ⟨⟨m '' (pullback (u ≫ g) (jb ≫ q)).basicOpen e, m.isOpenEmbedding.isOpenMap _ (TopologicalSpace.Opens.isOpen _)⟩, ?_, ?_⟩
  · refine ⟨y' (closedPoint κ), (mem_basic y' e).2 ?_, ?_⟩
    · rw [val y' σ₀ y1, y2]; exact hv
    · rw [← ym]; exact (Scheme.Hom.comp_apply y' m _).symm
  · rintro x ⟨w₀, hw₀, e₀⟩
    have hr : Set.range x ⊆ Set.range m := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w (closedPoint κ)]
      exact ⟨w₀, e₀⟩
    let x' := IsOpenImmersion.lift m x hr
    have xm : x' ≫ m = x := IsOpenImmersion.lift_fac _ _ _
    have xw : x' (closedPoint κ) = w₀ := m.isOpenEmbedding.injective (by
      have := Scheme.Hom.comp_apply x' m (closedPoint κ)
      rw [xm] at this
      exact this.symm.trans e₀.symm)
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (x' ≫ c)
    have hφ' : x' ≫ c = specMapOfRingHom₂ φ.hom := by rw [← hφ]; rfl
    refine ⟨φ.hom, x' ≫ d, ?_, ?_, ?_⟩
    · rw [← xm, Category.assoc, mf, ← Category.assoc, hφ']
    · rw [← xm, Category.assoc, ms, Category.assoc]
    · rw [← val x' φ.hom hφ']
      exact (mem_basic x' e).1 (xw ▸ hw₀)

theorem alg_of {T : Type} [CommRing T] [Algebra κ T] {G₀ : SmallScheme₂} {g : G₀ ⟶ Sp κ} (u : Sp T ⟶ G₀)
    (hu : u ≫ g = specMapOfRingHom₂ (algebraMap κ T)) (σ : T →+* κ) (h : (specMapOfRingHom₂ σ ≫ u) ≫ g = 𝟙 _) :
    ∃ σ' : T →ₐ[κ] κ, σ'.toRingHom = σ := by
  rw [Category.assoc, hu, ← Spec.map_comp, ← Spec.map_id] at h
  have h' := Spec.map_injective h
  refine ⟨{ σ with commutes' := fun k => ?_ }, rfl⟩
  exact ConcreteCategory.congr_hom h' k

theorem pt_lift {T : Type} [CommRing T] [Algebra κ T] {G₀ : SmallScheme₂} {g : G₀ ⟶ Sp κ} (u : Sp T ⟶ G₀) [IsOpenImmersion u]
    (hu : u ≫ g = specMapOfRingHom₂ (algebraMap κ T)) (z : RationalPointOver g) (hz : z.pt ∈ Set.range u) :
    ∃ σ : T →ₐ[κ] κ, z.1 = specMapOfRingHom₂ σ.toRingHom ≫ u := by
  have hr : Set.range z.1 ⊆ Set.range u := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (closedPoint κ)]
    exact hz
  have ef : IsOpenImmersion.lift u z.1 hr ≫ u = z.1 := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift u z.1 hr)
  have hφ' : IsOpenImmersion.lift u z.1 hr = specMapOfRingHom₂ φ.hom := by rw [← hφ]; rfl
  rw [hφ'] at ef
  obtain ⟨σ, hσ⟩ := alg_of u hu φ.hom (by rw [ef]; exact z.2)
  exact ⟨σ, by rw [hσ, ef]⟩

def LocData {G₀ : SmallScheme₂} (g : G₀ ⟶ Sp κ) (ln : RationalPointOver g → Fin 2 → κ) (z₀ : RationalPointOver g) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra κ T) (u : Sp T ⟶ G₀) (_ : IsOpenImmersion u)
    (r : ℕ) (N : Matrix (Fin r) (Fin 2) T), z₀.pt ∈ Set.range u ∧ u ≫ g = specMapOfRingHom₂ (algebraMap κ T) ∧
    ∀ (σ : T →ₐ[κ] κ) (z : RationalPointOver g), z.1 = specMapOfRingHom₂ σ.toRingHom ≫ u → ∀ v : Fin 2 → κ,
      (N.map σ).mulVec v = 0 ↔ ∃ c : κ, v = c • ln z

section
variable (Q : P1 (Sp κ)) {G₀ : SmallScheme₂} (g : G₀ ⟶ Sp κ)

def firstPt (x : RationalPointOver (pullback.fst g Q.p ≫ g)) : RationalPointOver g := ⟨x.1 ≫ pullback.fst g Q.p, by simpa using x.2⟩

def lineIncidence (ln : RationalPointOver g → Fin 2 → κ) : Set (RationalPointOver (pullback.fst g Q.p ≫ g)) :=
  {x | IsHomogeneousCoordinate Q (x.1 ≫ pullback.snd g Q.p) (ln (firstPt Q g x))}

variable {g} {ln : RationalPointOver g → Fin 2 → κ}

theorem chart_case {B : SmallScheme₂} (jb : B ⟶ Q.P) [IsOpenImmersion jb] (τ : Γ(B, ⊤)) (wv : κ → Fin 2 → κ) (α β : Fin 2)
    (hon : ∀ b : Sp κ ⟶ B, IsHomogeneousCoordinate Q (b ≫ jb) (wv (vl b τ))) (hw : ∀ c, wv c ≠ 0)
    (hm : ∀ (r : ℕ) (M : Matrix (Fin r) (Fin 2) κ) (i : Fin r) (c : κ), M.mulVec (wv c) i = M i α + M i β * c)
    (hln : ∀ z, ln z ≠ 0) (hd : ∀ z₀, LocData g ln z₀) (y : RationalPointOver (pullback.fst g Q.p ≫ g)) (hy : y ∉ lineIncidence Q g ln)
    (b₀ : Sp κ ⟶ B) (hb₀ : y.1 ≫ pullback.snd g Q.p = b₀ ≫ jb) :
    ∃ U : (pullback g Q.p).Opens, y.pt ∈ U ∧ ∀ x : RationalPointOver (pullback.fst g Q.p ≫ g), x.pt ∈ U → x ∉ lineIncidence Q g ln := by
  obtain ⟨T, _, _, u, _, r, N, hz, hu, hN⟩ := hd (firstPt Q g y)
  obtain ⟨σ₀, hσ₀⟩ := pt_lift u hu _ hz
  have hO : IsHomogeneousCoordinate Q (y.1 ≫ pullback.snd g Q.p) (wv (vl b₀ τ)) := hb₀ ▸ hon b₀
  have hne : (N.map σ₀).mulVec (wv (vl b₀ τ)) ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hN σ₀ _ hσ₀ _).1 e
    have hc0 : c ≠ 0 := fun h => hw (vl b₀ τ) (by rw [hc, h, zero_smul])
    exact hy ((isHomogeneousCoordinate_iff_smul Q _ hO (hln _)).2 ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [hm] at hi
  obtain ⟨U, hU, hx⟩ := core u jb τ (N i α) (N i β) y.1 σ₀.toRingHom b₀ hσ₀ hb₀ hi
  refine ⟨U, hU, fun x hxU hxP => ?_⟩
  obtain ⟨σ, b, e1, e2, e3⟩ := hx x.1 hxU
  obtain ⟨σ', rfl⟩ := alg_of u hu σ (by rw [← e1]; simpa using x.2)
  have hO' : IsHomogeneousCoordinate Q (x.1 ≫ pullback.snd g Q.p) (wv (vl b τ)) := e2 ▸ hon b
  obtain ⟨c, hc⟩ := (isHomogeneousCoordinate_iff_smul Q _ hxP (hw _)).1 hO'
  have h0 := congrFun ((hN σ' (firstPt Q g x) e1 _).2 ⟨c, hc⟩) i
  rw [hm] at h0
  exact e3 h0

theorem lineIncidence_open (hln : ∀ z, ln z ≠ 0) (hd : ∀ z₀, LocData g ln z₀) (y : RationalPointOver (pullback.fst g Q.p ≫ g))
    (hy : y ∉ lineIncidence Q g ln) :
    ∃ U : (pullback g Q.p).Opens, y.pt ∈ U ∧ ∀ x : RationalPointOver (pullback.fst g Q.p ≫ g), x.pt ∈ U → x ∉ lineIncidence Q g ln := by
  have hl : ∀ {B : SmallScheme₂} (jb : B ⟶ Q.P) [IsOpenImmersion jb], (y.1 ≫ pullback.snd g Q.p) (closedPoint κ) ∈ Set.range jb →
      ∃ b : Sp κ ⟶ B, y.1 ≫ pullback.snd g Q.p = b ≫ jb := fun jb _ h => by
    have hr : Set.range (y.1 ≫ pullback.snd g Q.p) ⊆ Set.range jb := by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w (closedPoint κ)]
      exact h
    exact ⟨_, (IsOpenImmersion.lift_fac jb _ hr).symm⟩
  rcases Q.cov ((y.1 ≫ pullback.snd g Q.p) (closedPoint κ)) with h | h
  · obtain ⟨b, hb⟩ := hl Q.j h
    refine chart_case Q Q.j Q.t (fun c => ![1, c]) 0 1 (fun b => .inl ⟨b, rfl, one_ne_zero, ?_⟩)
      (fun c e => one_ne_zero (congrFun e 0)) (fun r M i c => ?_) hln hd y hy b hb
    · simp [vl]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · obtain ⟨b, hb⟩ := hl Q.j' h
    refine chart_case Q Q.j' Q.t' (fun c => ![c, 1]) 1 0 (fun b => .inr ⟨b, rfl, one_ne_zero, ?_⟩)
      (fun c e => one_ne_zero (congrFun e 1)) (fun r M i c => ?_) hln hd y hy b hb
    · simp [vl]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm, add_comm]
end

end LineIncidenceOpen
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace IncidenceCurvePart
open EtaleCohomologyTheory.CoefficientVectorLinearForm FrobeniusOnProjectiveLine RationalPointReducedLift FinitePointsClosedSubsets LineIncidenceOpen
variable {κ : Type} [Field κ] [IsAlgClosed κ]

theorem curve_part (Q : P1 (Sp κ)) (X G₀ : SmallScheme₂) (f : X ⟶ Sp κ) [IsSeparated f] [LocallyOfFiniteType f] (a₀ : G₀ ⟶ X)
    [IsProper (a₀ ≫ f)] (ln : RationalPointOver (a₀ ≫ f) → Fin 2 → κ) (hln : ∀ z, ln z ≠ 0) (hd : ∀ z₀, LocData (a₀ ≫ f) ln z₀) :
    (∃ (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p), IsClosedImmersion (pullback.lift a b h) ∧
        IsReduced G ∧ ∀ (y : RationalPointOver f) (t : RationalPointOver Q.p), (∃ z : Sp κ ⟶ G, z ≫ a = y.1 ∧ z ≫ b = t.1) ↔
          ∃ z : RationalPointOver (a₀ ≫ f), z.1 ≫ a₀ = y.1 ∧ IsHomogeneousCoordinate Q t.1 (ln z)) ∧
      ({t : RationalPointOver Q.p | ∃ z, IsHomogeneousCoordinate Q t.1 (ln z)}.Infinite → ∀ t : RationalPointOver Q.p, ∃ z, IsHomogeneousCoordinate Q t.1 (ln z)) := by
  let Sg : Set ↥(pullback (a₀ ≫ f) Q.p : SmallScheme₂) := closure (RationalPointOver.pt '' lineIncidence Q (a₀ ≫ f) ln)
  have hSg : IsClosed Sg := isClosed_closure
  have hcl : ∀ x : RationalPointOver (pullback.fst (a₀ ≫ f) Q.p ≫ a₀ ≫ f), x.pt ∈ Sg → x ∈ lineIncidence Q (a₀ ≫ f) ln := fun x hx => by
    by_contra hn
    obtain ⟨U, hU, hU'⟩ := lineIncidence_open Q hln hd x hn
    obtain ⟨_, h1, x', h2, rfl⟩ := mem_closure_iff.1 hx U U.isOpen hU
    exact hU' x' h1 h2
  have : IsProper a₀ := IsProper.of_comp a₀ f
  let h : pullback (a₀ ≫ f) Q.p ⟶ pullback f Q.p :=
    pullback.lift (pullback.fst _ _ ≫ a₀) (pullback.snd _ _) (by simp [pullback.condition])
  have h1 : h ≫ pullback.fst f Q.p = pullback.fst _ _ ≫ a₀ := pullback.lift_fst _ _ _
  have h2 : h ≫ pullback.snd f Q.p = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hpb : IsPullback h (pullback.fst (a₀ ≫ f) Q.p) (pullback.fst f Q.p) a₀ :=
    IsPullback.of_right (by rw [h2]; exact (IsPullback.of_hasPullback (a₀ ≫ f) Q.p).flip) h1
      (IsPullback.of_hasPullback f Q.p).flip
  have hhp : IsProper h := MorphismProperty.of_isPullback hpb.flip ‹_›
  have hS : IsClosed (h '' Sg) := h.isClosedMap _ hSg
  have hρ : h ≫ pullback.fst f Q.p ≫ f = pullback.fst (a₀ ≫ f) Q.p ≫ a₀ ≫ f := by
    rw [← Category.assoc, h1, Category.assoc]
  have hmk : ∀ (t : RationalPointOver Q.p) (z : RationalPointOver (a₀ ≫ f)), IsHomogeneousCoordinate Q t.1 (ln z) → ∃ x : RationalPointOver (pullback.fst (a₀ ≫ f) Q.p ≫ a₀ ≫ f),
      x.1 ≫ pullback.fst _ _ = z.1 ∧ x.1 ≫ pullback.snd _ _ = t.1 ∧ x.pt ∈ Sg := fun t z hz => by
    have hc : z.1 ≫ a₀ ≫ f = t.1 ≫ Q.p := z.2.trans t.2.symm
    let x : RationalPointOver (pullback.fst (a₀ ≫ f) Q.p ≫ a₀ ≫ f) := ⟨pullback.lift z.1 t.1 hc, by
      rw [← Category.assoc, pullback.lift_fst]; exact z.2⟩
    have e1 : x.1 ≫ pullback.fst _ _ = z.1 := pullback.lift_fst _ _ _
    have e2 : x.1 ≫ pullback.snd _ _ = t.1 := pullback.lift_snd _ _ _
    have e3 : firstPt Q (a₀ ≫ f) x = z := Subtype.ext e1
    refine ⟨x, e1, e2, subset_closure ⟨x, ?_, rfl⟩⟩
    show IsHomogeneousCoordinate Q (x.1 ≫ pullback.snd _ _) (ln (firstPt Q (a₀ ≫ f) x))
    rw [e2, e3]; exact hz
  have hπ : IsProper (pullback.fst (a₀ ≫ f) Q.p ≫ a₀ ≫ f) := inferInstance
  have : CompactSpace ↥(pullback (a₀ ≫ f) Q.p : SmallScheme₂) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (a₀ ≫ f) Q.p ≫ a₀ ≫ f)
  obtain ⟨G, i, hi, hred, hrange⟩ := red_sub _ hS
  refine ⟨⟨G, i ≫ pullback.fst _ _, i ≫ pullback.snd _ _, by simp [pullback.condition], ?_, hred, fun y t => ⟨?_, ?_⟩⟩, ?_⟩
  · have e : pullback.lift (i ≫ pullback.fst f Q.p) (i ≫ pullback.snd f Q.p) (by simp [pullback.condition]) = i :=
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    rw [e]; exact hi
  · rintro ⟨z, e1, e2⟩
    let w : RationalPointOver (pullback.fst f Q.p ≫ f) := ⟨z ≫ i, by
      have := y.2
      rw [← e1] at this
      simpa using this⟩
    have hw : w.pt ∈ h '' Sg := by
      rw [← hrange]
      exact ⟨z (closedPoint κ), (Scheme.Hom.comp_apply z i _).symm⟩
    obtain ⟨x, hxS, hxw⟩ := lift_pt h hρ Sg hSg w hw
    have hx := hcl x hxS
    have f1 : x.1 ≫ pullback.snd _ _ = t.1 := by rw [← h2, ← Category.assoc, hxw, ← e2, Category.assoc]
    refine ⟨firstPt Q (a₀ ≫ f) x, ?_, ?_⟩
    · have : (x.1 ≫ pullback.fst _ _) ≫ a₀ = y.1 := by
        rw [Category.assoc, ← h1, ← Category.assoc, hxw, ← e1, Category.assoc]
      exact this
    · have hx' : IsHomogeneousCoordinate Q (x.1 ≫ pullback.snd _ _) (ln (firstPt Q (a₀ ≫ f) x)) := hx
      rwa [f1] at hx'
  · rintro ⟨z, e1, e2⟩
    obtain ⟨x, f1, f2, f3⟩ := hmk t z e2
    have hr : (x.1 ≫ h) (closedPoint κ) ∈ Set.range i := by
      rw [hrange]
      exact ⟨x.pt, f3, (Scheme.Hom.comp_apply x.1 h _).symm⟩
    obtain ⟨zz, hz⟩ := lift_red i _ hr
    refine ⟨zz, ?_, ?_⟩
    · rw [← Category.assoc, hz, Category.assoc, h1, ← Category.assoc, f1, e1]
    · rw [← Category.assoc, hz, Category.assoc, h2, f2]
  · intro hinf t
    have hD : IsClosed (pullback.snd (a₀ ≫ f) Q.p '' Sg) := (pullback.snd (a₀ ≫ f) Q.p).isClosedMap _ hSg
    have : Infinite κ := IsAlgClosed.instInfinite
    have hsub : {t : RationalPointOver Q.p | ∃ z, IsHomogeneousCoordinate Q t.1 (ln z)} ⊆ {t : RationalPointOver Q.p | t.pt ∈ pullback.snd (a₀ ≫ f) Q.p '' Sg} := by
      rintro s ⟨z, hz⟩
      obtain ⟨x, f1, f2, f3⟩ := hmk s z hz
      refine ⟨_, f3, ?_⟩
      have := Scheme.Hom.comp_apply x.1 (pullback.snd (a₀ ≫ f) Q.p) (closedPoint κ)
      rw [f2] at this
      exact this.symm
    have hall := closed_all Q _ hD (hinf.mono hsub) t
    obtain ⟨x, hxS, hxt⟩ := lift_pt (pullback.snd (a₀ ≫ f) Q.p) pullback.condition.symm Sg hSg t hall
    have hx' : IsHomogeneousCoordinate Q (x.1 ≫ pullback.snd _ _) (ln (firstPt Q (a₀ ≫ f) x)) := hcl x hxS
    rw [hxt] at hx'
    exact ⟨_, hx'⟩

end IncidenceCurvePart

theorem lineCurve : LineCurve := by
  intro κ _ _ p e _ _
  obtain ⟨Q⟩ := P1.nonempty (Sp κ)
  obtain ⟨Fr, hF⟩ := FrobeniusOnProjectiveLine.exists_fr Q (p ^ e)
  refine ⟨Q, Fr, hF, FrobeniusOnProjectiveLine.existsUnique_point_isHomogeneousCoordinate Q, FrobeniusOnProjectiveLine.exists_isHomogeneousCoordinate Q, fun t v v' h hv' => FrobeniusOnProjectiveLine.isHomogeneousCoordinate_iff_smul Q _ h hv',
    fun t v h => FrobeniusOnProjectiveLine.isHomogeneousCoordinate_frobenius hF _ v h, ?_⟩
  intro X G₀ f _ _ a₀ _ ln hln hd
  exact IncidenceCurvePart.curve_part Q X G₀ f a₀ ln hln hd

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
