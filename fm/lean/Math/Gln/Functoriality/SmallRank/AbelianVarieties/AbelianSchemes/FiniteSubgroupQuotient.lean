import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace AbelianVarietyQuotientPoints

theorem alg_of {κ A : Type} [CommRing κ] [CommRing A] (q : Sp A ⟶ Sp κ) :
    ∃ _ : Algebra κ A, spm (algebraMap κ A) = q :=
  ⟨(Spec.preimage q).hom.toAlgebra, Spec.map_preimage q⟩

theorem hom_of_over {κ 𝒯 T : Type} [CommRing κ] [CommRing 𝒯] [Algebra κ 𝒯] [CommRing T] [Algebra κ T]
    (e : Sp T ⟶ Sp 𝒯) (h : e ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ T)) :
    ∃ u : 𝒯 →ₐ[κ] T, spm u.toRingHom = e := by
  have hρ : Spec.map (Spec.preimage e) = e := Spec.map_preimage e
  have h2 : CommRingCat.ofHom (algebraMap κ 𝒯) ≫ Spec.preimage e = CommRingCat.ofHom (algebraMap κ T) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hρ]
    exact h
  refine ⟨{ (Spec.preimage e).hom with commutes' := fun r => ?_ }, hρ⟩
  exact congrArg (fun f => f.hom r) h2

theorem aff_ext {Z E : SmallScheme₄} (a b : Z ⟶ E)
    (h : ∀ (A : Type) [CommRing A] (ψ : Sp A ⟶ Z), ψ ≫ a = ψ ≫ b) : a = b := by
  refine Scheme.Cover.hom_ext Z.affineCover a b fun i => ?_
  have : IsAffine (Z.affineCover.X i) := by dsimp [Scheme.affineCover]; infer_instance
  have h1 := h Γ(Z.affineCover.X i, ⊤) ((Z.affineCover.X i).isoSpec.inv ≫ Z.affineCover.f i)
  rw [Category.assoc, Category.assoc] at h1
  exact (cancel_epi _).1 h1

theorem aff_lift {E Y T : SmallScheme₄} (ι : E ⟶ Y) [Mono ι] (x : T ⟶ Y)
    (h : ∀ (A : Type) [CommRing A] (ψ : Sp A ⟶ T), ∃ e : Sp A ⟶ E, e ≫ ι = ψ ≫ x) :
    ∃ e : T ⟶ E, e ≫ ι = x := by
  have hi : ∀ i, ∃ e : T.affineCover.X i ⟶ E, e ≫ ι = T.affineCover.f i ≫ x := fun i => by
    have : IsAffine (T.affineCover.X i) := by dsimp [Scheme.affineCover]; infer_instance
    obtain ⟨e, he⟩ := h Γ(T.affineCover.X i, ⊤) ((T.affineCover.X i).isoSpec.inv ≫ T.affineCover.f i)
    refine ⟨(T.affineCover.X i).isoSpec.hom ≫ e, (Category.assoc _ _ _).trans
      ((congrArg (fun m => (T.affineCover.X i).isoSpec.hom ≫ m) he).trans ?_)⟩
    simp only [Category.assoc]
    exact Iso.hom_inv_id_assoc (T.affineCover.X i).isoSpec _
  choose e he using hi
  have hc : ∀ i j, pullback.fst (T.affineCover.f i) (T.affineCover.f j) ≫ e i =
      pullback.snd (T.affineCover.f i) (T.affineCover.f j) ≫ e j := fun i j => by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, he, he, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  refine ⟨Scheme.Cover.glueMorphisms T.affineCover e hc, ?_⟩
  refine Scheme.Cover.hom_ext T.affineCover _ _ fun i => ?_
  rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms, he]

variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g} {𝒯 : Type} [CommRing 𝒯] [Algebra κ 𝒯]

theorem mono_pt (x₀ : X.P 𝒯) (hu : ∀ (T : Type) [CommRing T] [Algebra κ T] (h h' : 𝒯 →ₐ[κ] T),
    P.map X h x₀ = P.map X h' x₀ → h = h') : Mono x₀.1 := by
  refine ⟨fun {Z} a b hab => aff_ext a b fun A _ ψ => ?_⟩
  have e1 : (ψ ≫ a) ≫ x₀.1 = (ψ ≫ b) ≫ x₀.1 := by rw [Category.assoc, Category.assoc, hab]
  obtain ⟨_, hq⟩ := alg_of ((ψ ≫ a) ≫ spm (algebraMap κ 𝒯))
  have e2 : (ψ ≫ b) ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ A) := by
    rw [hq, ← x₀.2, ← Category.assoc, ← Category.assoc, e1]
  obtain ⟨u, hu1⟩ := hom_of_over (ψ ≫ a) hq.symm
  obtain ⟨v, hv1⟩ := hom_of_over (ψ ≫ b) e2
  have e3 := hu A u v (Subtype.ext (by
    show spm u.toRingHom ≫ x₀.1 = spm v.toRingHom ≫ x₀.1
    rw [hu1, hv1, e1]))
  rw [← hu1, ← hv1, e3]

theorem lift_iff {S : PointSubfunctor₂ X} (x₀ : X.P 𝒯) [Mono x₀.1]
    (hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), S T x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x)
    {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : X.Pt t) :
    (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) ↔
      ∀ (A : Type) [CommRing A] [Algebra κ A] (ψ : Sp A ⟶ T) (h : ψ ≫ t = spm (algebraMap κ A)),
        S A (Pt.res X ψ h x) := by
  constructor
  · rintro ⟨e, he⟩ A _ _ ψ h
    have e1 : (ψ ≫ e) ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ A) := by
      rw [← x₀.2, ← h, ← x.2, ← he]
      simp only [Category.assoc]
    obtain ⟨u, hu⟩ := hom_of_over (ψ ≫ e) e1
    refine (hS A _).2 ⟨u, Subtype.ext ?_⟩
    show spm u.toRingHom ≫ x₀.1 = ψ ≫ x.1
    rw [hu, Category.assoc, he]
  · intro hA
    refine aff_lift x₀.1 x.1 fun A _ ψ => ?_
    obtain ⟨_, hq⟩ := alg_of (ψ ≫ t)
    obtain ⟨u, hu⟩ := (hS A _).1 (hA A ψ hq.symm)
    exact ⟨spm u.toRingHom, congrArg Subtype.val hu⟩

theorem pt_iff {S : PointSubfunctor₂ X} (x₀ : X.P 𝒯)
    (hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), S T x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x)
    (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) : (∃ e : Sp T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) ↔ S T x := by
  constructor
  · rintro ⟨e, he⟩
    have e1 : e ≫ spm (algebraMap κ 𝒯) = spm (algebraMap κ T) := by
      rw [← x₀.2, ← x.2, ← he, Category.assoc]
    obtain ⟨u, hu⟩ := hom_of_over e e1
    refine (hS T x).2 ⟨u, Subtype.ext ?_⟩
    show spm u.toRingHom ≫ x₀.1 = x.1
    rw [hu, he]
  · intro hx
    obtain ⟨u, hu⟩ := (hS T x).1 hx
    exact ⟨spm u.toRingHom, congrArg Subtype.val hu⟩

theorem quot_core [IsAlgClosed κ] (S : PointSubfunctor₂ X) (n : ℕ) (hg : S.IsGrp) (ho : Ord X S n) :
    ∃ (X' : AbS κ g) (φ : Hom X X'), IsIsog φ ∧
      ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), Hom.app φ _ x = 0 ↔ S T x := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, -, hu⟩ := ho
  have hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      S T x ↔ ∃ h : 𝒯 →ₐ[κ] T, P.map X h x₀ = x := fun T _ _ x => (hu T x).1
  have hmono : Mono x₀.1 := mono_pt x₀ fun T _ _ => (hu T 0).2
  have := X.bundle.proper
  have h1 : IsFinite (x₀.1 ≫ X.f) := by
    rw [x₀.2]
    exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfin)
  have h2 : Flat (x₀.1 ≫ X.f) := by
    rw [x₀.2]
    exact Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have h3 : LocallyOfFinitePresentation (x₀.1 ≫ X.f) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have h4 : IsFinite x₀.1 := IsFinite.of_comp x₀.1 X.f
  have h5 : IsClosedImmersion x₀.1 := (IsClosedImmersion.iff_isFinite_and_mono _).2 ⟨h4, hmono⟩
  have h0 : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ), ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = (0 : X.Pt t).1 := fun t =>
    (lift_iff x₀ hS t 0).2 fun A _ _ ψ h => by rw [map_zero]; exact (hg A).1
  have hneg : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : X.Pt t), (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) →
      ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = (-x).1 := fun t x hx =>
    (lift_iff x₀ hS t (-x)).2 fun A _ _ ψ h => by
      have := (hg A).2 _ _ (hg A).1 ((lift_iff x₀ hS t x).1 hx A ψ h)
      rwa [zero_sub, ← map_neg] at this
  have hadd : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x y : X.Pt t), (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1) →
      (∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = y.1) → ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = (x + y).1 := fun t x y hx hy =>
    (lift_iff x₀ hS t (x + y)).2 fun A _ _ ψ h => by
      have := (hg A).2 _ _ ((lift_iff x₀ hS t x).1 hx A ψ h) ((lift_iff x₀ hS t (-y)).1 (hneg t y hy) A ψ h)
      rwa [map_neg, sub_neg_eq_add, ← map_add] at this
  obtain ⟨P, gP, LP, p, hgP, w, hb, hc, hpf, hpfl, hplf, hps, hm, hk, -, -⟩ :=
    X.L.exists_quotient_abelianSchemePropertyBundle_of_finiteFlat_subgroup X.bundle (fun t x y => X.comm t x y)
      (X.L.forall_finset_exists_isAffineOpen_of_isAlgClosed X.bundle) x₀.1 (fun t => h0 t)
      (fun t x y a b => hadd t x y a b) (fun t x a => hneg t x a)
  let X' : AbS κ g := ⟨P, gP, LP, fun t x y => hc t x y, hb, fun s =>
    (topologicalKrullDim_preimage_eq_of_isFinite_of_surjective X.f gP p hgP s).trans (X.dim s)⟩
  let φ : Hom X X' := ⟨⟨p, hgP⟩, fun t x y => hm t x y⟩
  have hk' : ∀ {T : SmallScheme₄} (t : T ⟶ Sp κ) (x : X.Pt t), Hom.app φ t x = 0 ↔ ∃ e : T ⟶ Sp 𝒯, e ≫ x₀.1 = x.1 :=
    fun t x => hk t x
  exact ⟨X', φ, ⟨hpf, hpfl, hps⟩, fun T _ _ x => (hk' _ x).trans (pt_iff x₀ hS T x)⟩

end AbelianVarietyQuotientPoints

open _root_.UnitaryShimuraModels.LevelGroupActionPolarization in
theorem quotient_existence_holds : QuotEx := by
  intro O _ _ g κ _ _ X S n N hg ho hN hst
  obtain ⟨X', φ, hi, hk⟩ := AbelianVarietyQuotientPoints.quot_core S n hg ho
  obtain ⟨ψ, e1, -⟩ := factor_holds κ g g g X.X X' X.X φ (N • Hom.id X.X) hi (fun T _ _ x hx => by
    rw [Cl.app_nsmul_id]; exact (hst T x ((hk T x).1 hx)).1)
  have hb : ∀ b : O, ∃ c : End X', Hom.comp (End.h c) φ = Hom.comp φ (End.h (X.i b)) := fun b => by
    obtain ⟨c, hc, -⟩ := factor_holds κ g g g X.X X' X' φ (Hom.comp φ (End.h (X.i b))) hi (fun T _ _ x hx => by
      rw [Hom.comp_app]; exact (hk T _).2 ((hst T x ((hk T x).1 hx)).2 b))
    exact ⟨c, hc⟩
  choose f hf using hb
  have c : ∀ {a b : End X'}, Hom.comp (End.h a) φ = Hom.comp (End.h b) φ → a = b :=
    fun h => cancel_right φ ψ N hN e1 h
  have m1 : f 1 = 1 := c ((hf 1).trans (by rw [map_one]; exact (comp_id φ).trans (id_comp φ).symm))
  have mm : ∀ a b, f (a * b) = f a * f b := fun a b => by
    have e : Hom.comp (End.h (f a * f b)) φ = Hom.comp φ (Hom.comp (End.h (X.i a)) (End.h (X.i b))) := by
      show Hom.comp (Hom.comp (End.h (f a)) (End.h (f b))) φ = _
      rw [comp_assoc, hf, ← comp_assoc, hf, comp_assoc]
    exact c (((hf _).trans (by rw [map_mul]; rfl)).trans e.symm)
  have ma : ∀ a b, f (a + b) = f a + f b := fun a b => by
    have e : Hom.comp (End.h (f a + f b)) φ = Hom.comp φ (End.h (X.i a) + End.h (X.i b)) := by
      show Hom.comp (End.h (f a) + End.h (f b)) φ = _
      rw [LevelGroupActionPolarization.comp_add_left, LevelGroupActionPolarization.comp_add_right, hf, hf]
    exact c (((hf _).trans (by rw [map_add]; rfl)).trans e.symm)
  exact ⟨⟨X', RingHom.mk' ⟨⟨f, m1⟩, mm⟩ ma⟩, φ, ψ, fun b => (hf b).symm, e1, hk⟩

end MiddleDegreeVanishing
