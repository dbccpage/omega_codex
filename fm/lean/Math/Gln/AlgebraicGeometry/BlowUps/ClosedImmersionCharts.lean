import Gln.AlgebraicGeometry.BlowUps.Defs

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomogeneousLocalization FlatteningTheory.Chow

universe u

namespace BlowUps.ClosedImmersionCharts

lemma closed_of_gen {A B R : CommRingCat.{u}} {Q : Scheme.{u}} [IsAffine Q] (α : A ⟶ R) (β : B ⟶ R)
    (m : Spec R ⟶ Q) (p : Q ⟶ Spec A) (q : Q ⟶ Spec B) (hp : m ≫ p = Spec.map α)
    (hq : m ≫ q = Spec.map β) (h : Subring.closure (Set.range α ∪ Set.range β) = ⊤) :
    IsClosedImmersion m := by
  have key : ∀ {C : CommRingCat.{u}} (γ : C ⟶ R) (r : Q ⟶ Spec C), m ≫ r = Spec.map γ →
      Set.range γ ⊆ (m.appTop ≫ (Scheme.ΓSpecIso R).hom).hom.range := by
    rintro C γ r hr _ ⟨c, rfl⟩
    have : ev r ≫ m.appTop ≫ (Scheme.ΓSpecIso R).hom = γ := by
      rw [← Category.assoc, ← ev_comp, hr, ev, Category.assoc, Scheme.ΓSpecIso_naturality,
        Iso.inv_hom_id_assoc]
    exact ⟨ev r c, by rw [← this]; rfl⟩
  have : (m.appTop ≫ (Scheme.ΓSpecIso R).hom).hom.range = ⊤ :=
    top_le_iff.1 (h.ge.trans (Subring.closure_le.2 (Set.union_subset (key α p hp) (key β q hq))))
  refine .of_surjective_of_isAffine m fun y => ?_
  obtain ⟨z, hz⟩ := RingHom.range_eq_top.1 this ((Scheme.ΓSpecIso R).hom y)
  exact ⟨z, (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective hz⟩

lemma fibre {X P Q U : Scheme.{u}} (i : X ⟶ P) [IsSeparated i] (j : Q ⟶ P) [IsOpenImmersion j]
    (u : U ⟶ X) [IsDominant u] (m : U ⟶ Q) [IsClosedImmersion m] (h : u ≫ i = m ≫ j) {x : X}
    (hx : i x ∈ Set.range j) : x ∈ Set.range u := by
  let s := pullback.lift u m h
  have e1 : s ≫ pullback.fst i j = u := pullback.lift_fst ..
  have e2 : s ≫ pullback.snd i j = m := pullback.lift_snd ..
  have : IsClosedImmersion (s ≫ pullback.snd i j) := by rwa [e2]
  have : IsClosedImmersion s := .of_comp s (pullback.snd i j)
  have : IsDominant (s ≫ pullback.fst i j) := by rwa [e1]
  have : IsDominant s := .of_comp_of_isOpenImmersion s (pullback.fst i j)
  have : Surjective s :=
    surjective_of_isDominant_of_isClosed_range s s.isClosedEmbedding.isClosed_range
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pullback.fst i j) := by rwa [Scheme.Pullback.range_fst]
  obtain ⟨z, rfl⟩ := s.surjective y
  exact ⟨z, by rw [← Scheme.Hom.comp_apply, e1]⟩

lemma closed_of_charts {X P : Scheme.{u}} (i : X ⟶ P) [IsProper i] (𝒰 : X.OpenCover.{u})
    (h : ∀ a, IsDominant (𝒰.f a) ∧ ∃ (Q : Scheme.{u}) (j : Q ⟶ P) (m : 𝒰.X a ⟶ Q),
      IsOpenImmersion j ∧ IsClosedImmersion m ∧ 𝒰.f a ≫ i = m ≫ j) : IsClosedImmersion i := by
  have : SurjectiveOnStalks i := IsZariskiLocalAtSource.of_openCover 𝒰 fun a => by
    obtain ⟨_, Q, j, m, _, _, e⟩ := h a
    rw [e]; infer_instance
  refine ⟨.of_continuous_injective_isClosedMap i.continuous (fun x y hxy => ?_) i.isClosedMap⟩
  obtain ⟨a, x, rfl⟩ := 𝒰.exists_eq x
  obtain ⟨_, Q, j, m, _, _, e⟩ := h a
  have H (z) : i (𝒰.f a z) = (m ≫ j) z := by rw [← e, Scheme.Hom.comp_apply]
  obtain ⟨y, rfl⟩ := fibre i j _ m e (x := y) ⟨m x, by rw [← hxy, H, Scheme.Hom.comp_apply]⟩
  rw [H, H] at hxy
  rw [(m ≫ j).isEmbedding.injective hxy]

lemma glue {X P W : Scheme.{u}} [IsReduced X] [P.IsSeparated] (𝒰 : X.OpenCover.{u}) (η : W ⟶ X)
    [IsDominant η] (γ : ∀ a, W ⟶ 𝒰.X a) (hγ : ∀ a, γ a ≫ 𝒰.f a = η) (q : ∀ a, 𝒰.X a ⟶ P)
    (h : ∀ a b, γ a ≫ q a = γ b ≫ q b) : ∃ r : X ⟶ P, ∀ a, 𝒰.f a ≫ r = q a := by
  refine ⟨𝒰.glueMorphisms q fun a b => ?_, 𝒰.ι_glueMorphisms q _⟩
  let s := pullback.lift (γ a) (γ b) ((hγ a).trans (hγ b).symm)
  have : IsReduced (pullback (𝒰.f a) (𝒰.f b)) :=
    isReduced_of_isOpenImmersion (pullback.fst _ _ ≫ 𝒰.f a)
  have : IsDominant (s ≫ pullback.fst _ _ ≫ 𝒰.f a) := by rwa [pullback.lift_fst_assoc, hγ]
  have : IsDominant s := .of_comp_of_isOpenImmersion s (pullback.fst _ _ ≫ 𝒰.f a)
  refine ext_of_isDominant s ?_
  rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, h]

section
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] {B : Type u} [CommRing B]

noncomputable def lft (θ : A →+* B) (f : A) (hu : IsUnit (θ f)) : Away 𝒜 f →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away f) f hu).comp (algebraMap _ _)

lemma lft_awayMk_mul_pow (θ : A →+* B) {f : A} (hu : IsUnit (θ f)) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ) (a : A)
    (ha : a ∈ 𝒜 (n • d)) : lft 𝒜 θ f hu (Away.mk 𝒜 hf n a ha) * θ f ^ n = θ a := by
  rw [lft, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.Away.lift, mul_comm, ← map_pow]
  exact ((IsLocalization.lift_mk'_spec (M := Submonoid.powers f) (S := Localization.Away f) _ a _
    ⟨f ^ n, n, rfl⟩).1 rfl).symm

lemma chartLift_eq (θ : A →+* B) {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hu : IsUnit (θ f))
    (hv : IsUnit (θ g)) :
    Spec.map (CommRingCat.ofHom (lft 𝒜 θ f hu)) ≫ Proj.awayι 𝒜 f hf one_pos =
      Spec.map (CommRingCat.ofHom (lft 𝒜 θ g hv)) ≫ Proj.awayι 𝒜 g hg one_pos := by
  have key : ∀ {f g x : A} (hf : f ∈ 𝒜 1) (_ : g ∈ 𝒜 1) (hu : IsUnit (θ f)) (_ : x = f * g)
      (hw : IsUnit (θ x)) (h2 : x ∈ 𝒜 (1 + 1)),
      Spec.map (CommRingCat.ofHom (lft 𝒜 θ f hu)) ≫ Proj.awayι 𝒜 f hf one_pos =
      Spec.map (CommRingCat.ofHom (lft 𝒜 θ x hw)) ≫ Proj.awayι 𝒜 x h2 (by simp) := by
    intro f g x hf hg hu hx hw h2
    rw [← Proj.SpecMap_awayMap_awayι 𝒜 hf one_pos hg hx, ← Spec.map_comp_assoc]
    congr 2
    ext s
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf s
    change _ = lft 𝒜 θ x hw (awayMap 𝒜 hg hx _)
    rw [awayMap_mk, ← (hw.pow n).mul_left_inj, lft_awayMk_mul_pow, map_mul, ← lft_awayMk_mul_pow 𝒜 θ hu hf n a ha, hx,
      map_mul, map_pow, mul_pow, mul_assoc]
    rfl
  have hw : IsUnit (θ (f * g)) := by rw [map_mul]; exact hu.mul hv
  rw [key hf hg hu rfl hw (SetLike.mul_mem_graded hf hg),
    key hg hf hv (mul_comm _ _) hw (SetLike.mul_mem_graded hf hg)]

end

open MvPolynomial

noncomputable def th {σ : Type} {B : Type u} [CommRing B] (z : σ → B) :
    MvPolynomial σ (ULift.{u} ℤ) →+* B :=
  eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) z

lemma th_X {σ : Type} {B : Type u} [CommRing B] (z : σ → B) (a : σ) : th z (X a) = z a := by
  simp [th]

lemma scale {σ : Type} {B K : Type u} [CommRing B] [CommRing K] (φ : B →+* K) (t : σ → B)
    (x : σ → K) (v : K) (h : ∀ a, φ (t a) * v = x a) {d : ℕ} {F : MvPolynomial σ (ULift.{u} ℤ)}
    (hF : F.IsHomogeneous d) : φ (th t F) * v ^ d = th x F := by
  induction hF using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, add_mul, hp, hq, map_add]
  | monomial m r hr =>
    simp [th, ← hr, ← h, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

end BlowUps.ClosedImmersionCharts
