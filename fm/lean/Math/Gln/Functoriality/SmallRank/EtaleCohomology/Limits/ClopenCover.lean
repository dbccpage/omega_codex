import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.MayerVietoris
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.LocalizationProetale
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.FiniteAlgebraLocalDecomposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.HenselianRings.OfIntegralExtension
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TopologicalSpace
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem hp_sub_empty {W : SmallScheme₂} (h : IsEmpty W) (K : D Λ X) (a : W ⟶ X) (n : ℤ) : Subsingleton (PullbackHypercohomologyAlong K a n) :=
  subsingleton_derivedArrowOver_of_isZero (isZero_of_small _ fun x _ => (h.false x.pt).elim)

theorem isEmpty_of_bot {T : SmallScheme₂} (O : T.Opens) (h : O = ⊥) : IsEmpty O.toScheme := ⟨fun x => by
  have : O.ι x ∈ (O : Set T) := by rw [← Scheme.Opens.range_ι]; exact ⟨x, rfl⟩
  subst h; exact this⟩

section
variable {T : SmallScheme₂} {C : D Λ T} {m : ℤ} (c : PullbackHypercohomologyAlong C (𝟙 T) m)

def VanishesOnOpen (O : T.Opens) : Prop := c.res O.ι O.ι (Category.comp_id _) = 0

theorem res_zero_congr {U : SmallScheme₂} {a a' : U ⟶ T} (e : a = a') (h : c.res a a (Category.comp_id _) = 0) :
    c.res a' a' (Category.comp_id _) = 0 := by
  subst e; exact h

variable {c}

theorem VanishesOnOpen.of_open {U : SmallScheme₂} (u : U ⟶ T) [IsOpenImmersion u] (h : c.res u u (Category.comp_id _) = 0) :
    VanishesOnOpen c u.opensRange := by
  have e : u.opensRange.ι = u.isoOpensRange.inv ≫ u := by simp
  refine res_zero_congr c e.symm ?_
  have := PullbackHypercohomologyAlong.res_res c u u u.isoOpensRange.inv (u.isoOpensRange.inv ≫ u) (Category.comp_id _) rfl
  rw [← this, h, PullbackHypercohomologyAlong.res_zero]

theorem VanishesOnOpen.mono {O O' : T.Opens} (le : O' ≤ O) (h : VanishesOnOpen c O) : VanishesOnOpen c O' := by
  refine res_zero_congr c (T.homOfLE_ι le) ?_
  have := PullbackHypercohomologyAlong.res_res c O.ι O.ι (T.homOfLE le) (T.homOfLE le ≫ O.ι) (Category.comp_id _) rfl
  rw [← this, show c.res O.ι O.ι (Category.comp_id _) = 0 from h, PullbackHypercohomologyAlong.res_zero]

theorem VanishesOnOpen.bot : VanishesOnOpen c ⊥ :=
  (hp_sub_empty (isEmpty_of_bot ⊥ rfl) C _ m).elim _ _

theorem VanishesOnOpen.sup_of_disjoint (hC : Bdd C) {O₁ O₂ : T.Opens} (hd : O₁ ⊓ O₂ = ⊥) (h₁ : VanishesOnOpen c O₁)
    (h₂ : VanishesOnOpen c O₂) : VanishesOnOpen c (O₁ ⊔ O₂) := by
  have mv : MayerVietorisSquare₂ (T.homOfLE (le_sup_left : O₁ ≤ O₁ ⊔ O₂)) (T.homOfLE (le_sup_right : O₂ ≤ O₁ ⊔ O₂))
      (T.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁)) (T.homOfLE (inf_le_right : O₁ ⊓ O₂ ≤ O₂)) := by
    refine ⟨inferInstance, inferInstance, isPullback_opens_inf_le _ _, fun x => ?_⟩
    have hx : (O₁ ⊔ O₂).ι x ∈ (O₁ ⊔ O₂ : T.Opens) := by
      have : (O₁ ⊔ O₂).ι x ∈ Set.range (O₁ ⊔ O₂).ι := ⟨x, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    rcases (TopologicalSpace.Opens.mem_sup).1 hx with h | h
    · left
      have : (O₁ ⊔ O₂).ι x ∈ Set.range O₁.ι := by rw [Scheme.Opens.range_ι]; exact h
      obtain ⟨y, hy⟩ := this
      refine ⟨y, (O₁ ⊔ O₂).ι.isOpenEmbedding.injective ?_⟩
      rw [← hy, ← Scheme.Hom.comp_apply, T.homOfLE_ι]
    · right
      have : (O₁ ⊔ O₂).ι x ∈ Set.range O₂.ι := by rw [Scheme.Opens.range_ι]; exact h
      obtain ⟨y, hy⟩ := this
      refine ⟨y, (O₁ ⊔ O₂).ι.isOpenEmbedding.injective ?_⟩
      rw [← hy, ← Scheme.Hom.comp_apply, T.homOfLE_ι]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨δ, H1, -, -⟩ := mayerVietoris mv C hC (O₁ ⊔ O₂).ι
  set S := O₁ ⊔ O₂ with hS
  have r : ∀ (O : T.Opens) (le : O ≤ S), VanishesOnOpen c O →
      (c.res S.ι S.ι (Category.comp_id _)).res (T.homOfLE le) (T.homOfLE le ≫ S.ι) = 0 := by
    intro O le h
    rw [PullbackHypercohomologyAlong.res_res]
    exact res_zero_congr c (T.homOfLE_ι le).symm h
  obtain ⟨w, hw⟩ := (H1 n (c.res S.ι S.ι (Category.comp_id _))).1 ⟨r _ _ h₁, r _ _ h₂⟩
  have := hp_sub_empty (isEmpty_of_bot _ hd) C
    (T.homOfLE (inf_le_left : O₁ ⊓ O₂ ≤ O₁) ≫ T.homOfLE (le_sup_left : O₁ ≤ S) ≫ S.ι) n
  rw [VanishesOnOpen, ← hw, Subsingleton.elim w 0, map_zero]

theorem VanishesOnOpen.sup (hC : Bdd C) {O₁ O₂ : T.Opens} (hc : IsClosed (O₁ : Set T)) (h₁ : VanishesOnOpen c O₁)
    (h₂ : VanishesOnOpen c O₂) : VanishesOnOpen c (O₁ ⊔ O₂) := by
  let O₃ : T.Opens := O₂ ⊓ ⟨(O₁ : Set T)ᶜ, hc.isOpen_compl⟩
  have hd : O₁ ⊓ O₃ = ⊥ := by
    ext x; simp [O₃]; tauto
  have hs : O₁ ⊔ O₃ = O₁ ⊔ O₂ := by
    ext x; simp [O₃]; tauto
  rw [← hs]
  exact h₁.sup_of_disjoint hC hd (h₂.mono inf_le_left)

theorem hp_zero_of_clopen_cover [CompactSpace T] (hC : Bdd C)
    (h : ∀ t : T, ∃ O : T.Opens, t ∈ O ∧ IsClosed (O : Set T) ∧ VanishesOnOpen c O) : c = 0 := by
  classical
  choose U hm hcl hU using h
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun t => (U t : Set T))
    (fun t => (U t).isOpen.mem_nhds (hm t))
  have key : ∀ s : Finset T, ∃ O : T.Opens, IsClosed (O : Set T) ∧ VanishesOnOpen c O ∧ ∀ t ∈ s, U t ≤ O := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, by simp, VanishesOnOpen.bot, by simp⟩
    | insert a s _ ih =>
      obtain ⟨O, h1, h2, h3⟩ := ih
      refine ⟨U a ⊔ O, ?_, (hU a).sup hC (hcl a) h2, ?_⟩
      · simpa using (hcl a).union h1
      · intro t ht
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact le_sup_left
        · exact (h3 t ht).trans le_sup_right
  obtain ⟨O, -, h2, h3⟩ := key s
  have hO : O = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have : x ∈ ⋃ t ∈ s, (U t : Set T) := by rw [hs]; trivial
    simp only [Set.mem_iUnion] at this
    obtain ⟨t, ht, hx⟩ := this
    exact h3 t ht hx
  subst hO
  have hi : IsIso (⊤ : T.Opens).ι := by rw [← Scheme.topIso_hom]; infer_instance
  have e := PullbackHypercohomologyAlong.res_res c (⊤ : T.Opens).ι (⊤ : T.Opens).ι (inv (⊤ : T.Opens).ι) (𝟙 T) (Category.comp_id _) (by simp)
  rw [show c.res (⊤ : T.Opens).ι (⊤ : T.Opens).ι (Category.comp_id _) = 0 from h2, PullbackHypercohomologyAlong.res_zero] at e
  rw [PullbackHypercohomologyAlong.res_congr c _ (show inv (⊤ : T.Opens).ι ≫ (⊤ : T.Opens).ι = 𝟙 T by simp), PullbackHypercohomologyAlong.res_id] at e
  exact e.symm
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {R : Type} [CommRing R] {T : SmallScheme₂}

def LocalizationBaseChangeDiagram (y : T ⟶ Sp R) (M : Submonoid R) : SubmonoidDvdIndex M ⥤ Over T := Over.lift (AwaySpecDiagram M) (AwaySpecStructureMap M) ⋙ Over.pullback y

def LocalizationBaseChangeCone (y : T ⟶ Sp R) (M : Submonoid R) : Cone (LocalizationBaseChangeDiagram y M) :=
  (Over.pullback y).mapCone
    (Over.liftCone (AwaySpecDiagram M) (AwaySpecStructureMap M) (AwaySpecCone M) (specMapOfRingHom₂ (algebraMap R (Localization M))) (awaySpecCone_comp_structureMap M))

def PullbackAwayConeIsLimit (y : T ⟶ Sp R) (M : Submonoid R) : IsLimit (LocalizationBaseChangeCone y M) :=
  isLimitOfPreserves (Over.pullback y) (Over.isLimitLiftCone _ _ _ _ (awaySpecCone_comp_structureMap M) (AwaySpecConeIsLimit M))

theorem exists_isPullback_Ec_localization (y : T ⟶ Sp R) (M : Submonoid R) :
    ∃ z, IsPullback (LocalizationBaseChangeCone y M).pt.hom z y (specMapOfRingHom₂ (algebraMap R (Localization M))) :=
  ⟨_, (IsPullback.of_hasPullback (specMapOfRingHom₂ (algebraMap R (Localization M))) y).flip⟩

instance LocalizationBaseChange_isOpenImmersion (y : T ⟶ Sp R) (M : Submonoid R) (j : SubmonoidDvdIndex M) : IsOpenImmersion ((LocalizationBaseChangeDiagram y M).obj j).hom :=
  inferInstanceAs (IsOpenImmersion (pullback.snd (specMapOfRingHom₂ (algebraMap R (AwayLocalization j))) y))

instance LocalizationBaseChange_etale (y : T ⟶ Sp R) (M : Submonoid R) (j : SubmonoidDvdIndex M) : Etale ((LocalizationBaseChangeDiagram y M).obj j).hom :=
  inferInstanceAs (Etale (pullback.snd (specMapOfRingHom₂ (algebraMap R (AwayLocalization j))) y))

instance LocalizationBaseChange_isAffineHom (y : T ⟶ Sp R) (M : Submonoid R) (j : SubmonoidDvdIndex M) : IsAffineHom ((LocalizationBaseChangeDiagram y M).obj j).hom :=
  inferInstanceAs (IsAffineHom (pullback.snd (specMapOfRingHom₂ (algebraMap R (AwayLocalization j))) y))

theorem range_EG_eq_preimage_basicOpen (y : T ⟶ Sp R) (M : Submonoid R) (j : SubmonoidDvdIndex M) :
    Set.range ((LocalizationBaseChangeDiagram y M).obj j).hom = y ⁻¹' (PrimeSpectrum.basicOpen j.v : Set (PrimeSpectrum R)) := by
  change Set.range (pullback.snd (specMapOfRingHom₂ (algebraMap R (AwayLocalization j))) y) = _
  rw [Scheme.Pullback.range_snd]
  congr 1
  exact PrimeSpectrum.localization_away_comap_range _ _

section
variable [IsQuasiCompactSeparated T] (y : T ⟶ Sp R) (M : Submonoid R)

instance LocalizationBaseChange_qcSeparated (j : SubmonoidDvdIndex M) : IsQuasiCompactSeparated ((LocalizationBaseChangeDiagram y M).obj j).left := isQuasiCompactSeparated_of_isAffineHom ((LocalizationBaseChangeDiagram y M).obj j).hom

instance LocalizationBaseChange_map_isAffineHom {i j : SubmonoidDvdIndex M} (a : i ⟶ j) : IsAffineHom ((LocalizationBaseChangeDiagram y M).map a).left := by
  have e := Over.w ((LocalizationBaseChangeDiagram y M).map a)
  have : IsAffineHom (((LocalizationBaseChangeDiagram y M).map a).left ≫ ((LocalizationBaseChangeDiagram y M).obj j).hom) := by rw [e]; infer_instance
  exact IsAffineHom.of_comp _ ((LocalizationBaseChangeDiagram y M).obj j).hom

theorem exists_res_eq_zero_of_localization (C : D Λ T) (hC : Bdd C) {m : ℤ} (c : PullbackHypercohomologyAlong C (𝟙 T) m)
    (h : Subsingleton (PullbackHypercohomologyAlong C (LocalizationBaseChangeCone y M).pt.hom m)) :
    ∃ j : SubmonoidDvdIndex M, c.res ((LocalizationBaseChangeDiagram y M).obj j).hom ((LocalizationBaseChangeDiagram y M).obj j).hom (Category.comp_id _) = 0 := by
  let i₀ : SubmonoidDvdIndex M := SubmonoidDvdIndex.one
  let y₁ : PullbackHypercohomologyAlong C ((LocalizationBaseChangeDiagram y M).obj i₀).hom m := c.res ((LocalizationBaseChangeDiagram y M).obj i₀).hom ((LocalizationBaseChangeDiagram y M).obj i₀).hom (Category.comp_id _)
  obtain ⟨j, a, hj⟩ := lim_inj (LocalizationBaseChangeDiagram y M) (LocalizationBaseChangeCone y M) (PullbackAwayConeIsLimit y M) C hC m i₀ y₁ (h.elim _ _)
  refine ⟨j, ?_⟩
  rw [PullbackHypercohomologyAlong.res_res c _ _ _ _ _ _, PullbackHypercohomologyAlong.res_congr c _ (Over.w ((LocalizationBaseChangeDiagram y M).map a))] at hj
  exact hj

theorem exists_clopen_diesOn_of_idempotent (C : D Λ T) (hC : Bdd C) {m : ℤ} (c : PullbackHypercohomologyAlong C (𝟙 T) m)
    (h : Subsingleton (PullbackHypercohomologyAlong C (LocalizationBaseChangeCone y M).pt.hom m)) (hM : ∀ e ∈ M, IsIdempotentElem e) (t : T)
    (ht : ∀ e ∈ M, e ∉ (show PrimeSpectrum R from y t).asIdeal) :
    ∃ O : T.Opens, t ∈ O ∧ IsClosed (O : Set T) ∧ VanishesOnOpen c O := by
  obtain ⟨j, hj⟩ := exists_res_eq_zero_of_localization y M C hC c h
  have hr : (((LocalizationBaseChangeDiagram y M).obj j).hom.opensRange : Set T) =
      y ⁻¹' (PrimeSpectrum.basicOpen j.v : Set (PrimeSpectrum R)) := range_EG_eq_preimage_basicOpen y M j
  refine ⟨((LocalizationBaseChangeDiagram y M).obj j).hom.opensRange, ?_, ?_, VanishesOnOpen.of_open _ hj⟩
  · change t ∈ (((LocalizationBaseChangeDiagram y M).obj j).hom.opensRange : Set T)
    rw [hr]
    exact ht _ j.mem
  · rw [hr]
    exact ((PrimeSpectrum.isClopen_iff.2 ⟨j.v, hM _ j.mem, rfl⟩).1).preimage y.continuous
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
def idemCompl {R : Type} [CommRing R] (𝔭 : PrimeSpectrum R) : Submonoid R where
  carrier := {e | IsIdempotentElem e ∧ e ∉ 𝔭.asIdeal}
  one_mem' := ⟨.one, (Ideal.ne_top_iff_one _).1 𝔭.2.ne_top⟩
  mul_mem' ha hb := ⟨ha.1.mul hb.1, fun h => (𝔭.2.mem_or_mem h).elim ha.2 hb.2⟩

theorem Tri.acyc_a {K₁ K₂ K₃ : D Λ X} (Tr : Tri K₁ K₂ K₃) (h : ∀ m, Subsingleton (EtaleHypercohomology K₃ m)) : Tr.a.Acyc := by
  intro m k hk
  obtain rfl : k = m := by omega
  constructor
  · refine (injective_iff_map_eq_zero (DerivedArrowOver.actLinearMap Tr.a k k hk)).2 fun x hx => ?_
    change Tr.a.act x k hk = 0 at hx
    rw [DerivedArrowOver.act_id_map] at hx
    obtain ⟨z, hz⟩ := Tr.ex₁ (k - 1) k (by omega) _ x hx
    have := h (k - 1)
    rw [← hz, Subsingleton.elim z 0, DerivedArrowOver.comp_zero]
  · intro x
    have := h k
    obtain ⟨w, hw⟩ := Tr.ex₂ k _ x (Subsingleton.elim _ _)
    exact ⟨w, (DerivedArrowOver.act_id_map _ _ _).trans hw⟩

theorem acyc_of_components {R : Type} [CommRing R] {T T' : SmallScheme₂} [IsQuasiCompactSeparated T] [IsQuasiCompactSeparated T'] {f : T' ⟶ T} (y : T ⟶ Sp R) {n : ℤ}
    {K' : D Λ T'} {K : D Λ T} (φ : DerivedArrowOver f n K' K) (hK' : Bdd K') (hK : Bdd K)
    (H : ∀ (𝔭 : PrimeSpectrum R) ⦃A A' : SmallScheme₂⦄ (i : A ⟶ T) (i' : A' ⟶ T') (fa : A' ⟶ A)
      (z : A ⟶ Sp (Localization (idemCompl 𝔭))) (sq : IsPullback i' fa f i),
      IsPullback i z y (specMapOfRingHom₂ (algebraMap R _)) → φ.AcycOn i i' fa sq.w) : φ.Acyc := by
  obtain ⟨L₀, C, Tr, φ₀, hφ₀, hcomp, hC, -⟩ := push_cone φ hK' hK
  have van : ∀ (𝔭 : PrimeSpectrum R) (m : ℤ), Subsingleton (PullbackHypercohomologyAlong C (LocalizationBaseChangeCone y (idemCompl 𝔭)).pt.hom m) := by
    intro 𝔭 m
    obtain ⟨z, hz⟩ := exists_isPullback_Ec_localization y (idemCompl 𝔭)
    have sq := (IsPullback.of_hasPullback (LocalizationBaseChangeCone y (idemCompl 𝔭)).pt.hom f).flip
    obtain ⟨φU, hU⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow (pullback.snd (LocalizationBaseChangeCone y (idemCompl 𝔭)).pt.hom f) K')
      (DerivedArrowOver.cartesianArrow (LocalizationBaseChangeCone y (idemCompl 𝔭)).pt.hom K) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨φ₀U, h₀U⟩ := exists_isBC sq φ₀ (DerivedArrowOver.cartesianArrow (pullback.snd (LocalizationBaseChangeCone y (idemCompl 𝔭)).pt.hom f) K')
      (DerivedArrowOver.cartesianArrow (LocalizationBaseChangeCone y (idemCompl 𝔭)).pt.hom L₀) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    exact subsingleton_HP_cone_of_acyc Tr φ φ₀ hcomp _ _ _ pullback.condition _ φU φ₀U hU.w h₀U.w
      (H 𝔭 _ _ _ z sq hz φU hU.w)
      (acyc_lim φ₀ hK' (hφ₀.bdd hK') hφ₀ (LocalizationBaseChangeDiagram y (idemCompl 𝔭)) (LocalizationBaseChangeCone y (idemCompl 𝔭)) (PullbackAwayConeIsLimit y _) φ₀U h₀U.w) m
  have : CompactSpace T := IsQuasiCompactSeparated.qc
  have vanT : ∀ m, Subsingleton (EtaleHypercohomology C m) := by
    intro m
    refine ⟨fun a b => ?_⟩
    have acy : (DerivedArrowOver.cartesianArrow (𝟙 T) C).Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)).acyc
    have z : ∀ c : PullbackHypercohomologyAlong C (𝟙 T) m, c = 0 := fun c => hp_zero_of_clopen_cover hC fun t =>
      exists_clopen_diesOn_of_idempotent y (idemCompl (y t)) C hC c (van _ m) (fun e he => he.1) t (fun e he => he.2)
    exact (acy m m (by omega)).1 ((z _).trans (z _).symm)
  rw [← hcomp]
  exact hφ₀.acyc.comp (Tr.acyc_a vanT) _ _
end EtaleCohomologyTheory
end
end
section
open IsLocalRing
noncomputable section
namespace EtaleCohomologyTheory

theorem isLocalHom_of_integral4i {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [Algebra.IsIntegral A B] : IsLocalHom (algebraMap A B) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : (maximalIdeal B).comap (algebraMap A B) = maximalIdeal A :=
    IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal B))
  have : a ∈ (maximalIdeal B).comap (algebraMap A B) := hm ▸ hna
  exact (IsLocalRing.mem_maximalIdeal _).1 this ha

theorem sh_of_integral4i {A B : Type} [CommRing A] [CommRing B] [SH A] [IsLocalRing B] [Algebra A B]
    [Algebra.IsIntegral A B] : SH B := by
  haveI : HenselianLocalRing B := HenselianLocalRing.of_isIntegral_of_isLocalRing (R := A)
  haveI := isLocalHom_of_integral4i (A := A) (B := B)
  haveI : IsSepClosed (ResidueField A) := SH.sep
  haveI : Algebra.IsAlgebraic (ResidueField A) (ResidueField B) := ⟨fun x => by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    have h1 : IsIntegral A (residue B b) :=
      (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B (ResidueField B))
    exact (h1.tower_top (A := ResidueField A)).isAlgebraic⟩
  exact ⟨Algebra.IsAlgebraic.isSepClosed (F := ResidueField A)⟩

section comp
variable {B : Type} [CommRing B] (𝔭 : PrimeSpectrum B)

theorem algebraMap_eq_one_of_mem_idemCompl {e : B} (he : e ∈ idemCompl 𝔭) : algebraMap B (Localization (idemCompl 𝔭)) e = 1 :=
  (IsIdempotentElem.iff_eq_one_of_isUnit (IsLocalization.map_units _ ⟨e, he⟩)).1 (he.1.map _)

theorem idemCompl_surj4i : Function.Surjective (algebraMap B (Localization (idemCompl 𝔭))) := by
  intro x
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (idemCompl 𝔭) x
  refine ⟨b, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, algebraMap_eq_one_of_mem_idemCompl 𝔭 s.2, mul_one]

theorem idemCompl_local4i {A : Type} [CommRing A] [HenselianLocalRing A] [Algebra A B] [Algebra.IsIntegral A B] :
    IsLocalRing (Localization (idemCompl 𝔭)) := by
  let B₁ := Localization (idemCompl 𝔭)
  have hp := IsLocalization.isPrime_of_isPrime_disjoint (idemCompl 𝔭) B₁ 𝔭.asIdeal 𝔭.2
    (Set.disjoint_left.2 fun e he h => he.2 h)
  have : Nontrivial B₁ := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hp.ne_top (Subsingleton.elim _ _)
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨b, rfl⟩ := idemCompl_surj4i 𝔭 x
  let C := Algebra.adjoin A {b}
  have : Module.Finite A C := Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral b)
  obtain ⟨_, e, he, -, -, hloc⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite (R := A) (S := C)
  let ρ : C →+* B₁ := (algebraMap B B₁).comp C.val.toRingHom
  obtain ⟨m, hm⟩ : ∃ m, (e m : B) ∉ 𝔭.asIdeal := by
    by_contra h
    push Not at h
    have h1 : C.val (∑ m, e m) ∈ 𝔭.asIdeal := by
      rw [map_sum]; exact Ideal.sum_mem _ fun m _ => h m
    rw [he.complete, map_one] at h1
    exact 𝔭.2.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hρe : ρ (1 - e m) = 0 := by
    have : ρ (e m) = 1 := algebraMap_eq_one_of_mem_idemCompl 𝔭 ⟨(he.idem m).map C.val, hm⟩
    rw [map_sub, map_one, this, sub_self]
  have key : ∀ y : C, IsUnit (Ideal.Quotient.mk (Ideal.span {1 - e m}) y) → IsUnit (ρ y) := by
    intro y hy
    obtain ⟨z, hz⟩ := hy.exists_right_inv
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hz
    obtain ⟨d, hd⟩ := hz
    have := congrArg ρ hd
    rw [map_mul, hρe, mul_zero, map_sub, map_one, map_mul] at this
    have h2 : ρ y * ρ z = 1 := sub_eq_zero.1 this.symm
    exact ⟨⟨ρ y, ρ z, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  have hb : b ∈ C := Algebra.self_mem_adjoin_singleton A b
  rcases (hloc m).isUnit_or_isUnit_one_sub_self (Ideal.Quotient.mk _ ⟨b, hb⟩) with h | h
  · exact Or.inl (key _ h)
  · right
    have := key (1 - ⟨b, hb⟩) (by simpa using h)
    simpa [ρ] using this

theorem idemCompl_integral4i {A : Type} [CommRing A] [Algebra A B] [Algebra.IsIntegral A B] :
    Algebra.IsIntegral A (Localization (idemCompl 𝔭)) := ⟨fun x => by
  obtain ⟨b, rfl⟩ := idemCompl_surj4i 𝔭 x
  exact (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B _)⟩

end comp


section tensor
open TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [SH A] [IsLocalRing B] [Algebra A B] [Algebra.IsIntegral A B]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra A Ω] (hΩ : ∀ a ∈ maximalIdeal A, algebraMap A Ω a = 0)
include hΩ

theorem map_maximalIdeal_includeRight_le_prime (P : Ideal (Ω ⊗[A] B)) [hP : P.IsPrime] :
    (maximalIdeal B).map (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B) ≤ P := by
  let ι : B →+* Ω ⊗[A] B := (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom
  let Q := P.comap ι
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have h1 : Q.comap (algebraMap A B) = P.comap (algebraMap A (Ω ⊗[A] B)) := by
    rw [Ideal.comap_comap]; congr 1; exact (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).comp_algebraMap
  have h2 : maximalIdeal A ≤ Q.comap (algebraMap A B) := by
    rw [h1]; intro a ha
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A Ω (Ω ⊗[A] B), hΩ a ha, map_zero]
    exact P.zero_mem
  have h3 : (Q.comap (algebraMap A B)).IsMaximal := by
    have hne : Q.comap (algebraMap A B) ≠ ⊤ := (Ideal.comap_isPrime _ _).ne_top
    exact (IsLocalRing.maximalIdeal.isMaximal A).eq_of_le hne h2 ▸ IsLocalRing.maximalIdeal.isMaximal A
  have h4 : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q h3
  rw [Ideal.map_le_iff_le_comap, ← IsLocalRing.eq_maximalIdeal h4]
  exact le_rfl

theorem map_maximalIdeal_includeRight_le_nilradical : (maximalIdeal B).map (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B) ≤
    nilradical (Ω ⊗[A] B) := by
  rw [nilradical_eq_sInf]
  exact le_sInf fun P hP => map_maximalIdeal_includeRight_le_prime hΩ P (hP := hP)

end tensor

end EtaleCohomologyTheory
end
end
section
open IsLocalRing TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
section tensor
variable {A B : Type} [CommRing A] [CommRing B] [SH A] [IsLocalRing B] [Algebra A B] [Algebra.IsIntegral A B]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra A Ω] (hΩ : ∀ a ∈ maximalIdeal A, algebraMap A Ω a = 0)
include hΩ

theorem isLocalHom_of_kill4i : IsLocalHom (algebraMap A Ω) := ⟨fun a ha => by
  by_contra h; exact ha.ne_zero (hΩ a ((IsLocalRing.mem_maximalIdeal a).2 h))⟩

theorem tensor_pow_expChar_eq_algebraMap_add [Nontrivial (Ω ⊗[A] B)] (x : Ω ⊗[A] B) : ∃ n : ℕ, ∃ ω : Ω,
    ∃ j ∈ (maximalIdeal B).map (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B),
    x ^ (ringExpChar (ResidueField A)) ^ n = algebraMap Ω _ ω + j := by
  haveI := isLocalHom_of_integral4i (A := A) (B := B)
  haveI : IsSepClosed (ResidueField A) := SH.sep
  haveI : Algebra.IsAlgebraic (ResidueField A) (ResidueField B) := ⟨fun x => by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    have h1 : IsIntegral A (residue B b) :=
      (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B (ResidueField B))
    exact (h1.tower_top (A := ResidueField A)).isAlgebraic⟩
  set q := ringExpChar (ResidueField A) with hq
  haveI := isLocalHom_of_kill4i hΩ
  haveI : ExpChar Ω q := expChar_of_injective_ringHom (f := IsLocalRing.ResidueField.lift (algebraMap A Ω))
    (RingHom.injective _) q
  haveI : ExpChar (Ω ⊗[A] B) q := expChar_of_injective_algebraMap (algebraMap Ω _).injective q
  set J := (maximalIdeal B).map (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B)
  have hqpos : 0 < q := (expChar_pos (ResidueField A) q)
  have hS : ∀ y : Ω ⊗[A] B, ∀ m : ℕ, (∃ ω, ∃ j ∈ J, y = algebraMap Ω _ ω + j) →
      ∃ ω, ∃ j ∈ J, y ^ q ^ m = algebraMap Ω _ ω + j := by
    rintro y m ⟨ω, j, hj, rfl⟩
    exact ⟨ω ^ q ^ m, j ^ q ^ m, J.pow_mem_of_mem hj _ (pow_pos hqpos _), by rw [add_pow_expChar_pow, map_pow]⟩
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, 0, J.zero_mem, by simp⟩
  | tmul ω b =>
    obtain ⟨n, a', ha'⟩ := IsPurelyInseparable.pow_mem (ResidueField A) q (residue B b)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a'
    have hm : b ^ q ^ n - algebraMap A B a ∈ maximalIdeal B := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, ← ha', IsLocalRing.ResidueField.algebraMap_residue,
        sub_self]
    refine ⟨n, algebraMap A Ω a * ω ^ q ^ n, (ω ^ q ^ n) ⊗ₜ[A] (b ^ q ^ n - algebraMap A B a), ?_, ?_⟩
    · have : (ω ^ q ^ n) ⊗ₜ[A] (b ^ q ^ n - algebraMap A B a) = algebraMap Ω (Ω ⊗[A] B) (ω ^ q ^ n) *
          Algebra.TensorProduct.includeRight (b ^ q ^ n - algebraMap A B a) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl
      rw [this]; exact J.mul_mem_left _ (Ideal.mem_map_of_mem _ hm)
    · have key : (ω ^ q ^ n) ⊗ₜ[A] algebraMap A B a = algebraMap Ω (Ω ⊗[A] B) (algebraMap A Ω a * ω ^ q ^ n) := by
        rw [Algebra.algebraMap_eq_smul_one (A := B) a, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def]; rfl
      rw [Algebra.TensorProduct.tmul_pow, show b ^ q ^ n = (b ^ q ^ n - algebraMap A B a) + algebraMap A B a by ring,
        TensorProduct.tmul_add, key, sub_add_cancel]
      abel
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    obtain ⟨ω1, j1, hj1, e1⟩ := hS _ m hn
    obtain ⟨ω2, j2, hj2, e2⟩ := hS _ n hm
    refine ⟨n + m, ω1 + ω2, j1 + j2, J.add_mem hj1 hj2, ?_⟩
    rw [add_pow_expChar_pow, pow_add, pow_mul, e1, mul_comm, pow_mul, e2, map_add]
    abel

theorem tens_local4i [Nontrivial (Ω ⊗[A] B)] : IsLocalRing (Ω ⊗[A] B) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨n, ω, j, hj, e⟩ := tensor_pow_expChar_eq_algebraMap_add hΩ x
  have hjn : IsNilpotent j := mem_nilradical.1 (map_maximalIdeal_includeRight_le_nilradical hΩ hj)
  have hq : (ringExpChar (ResidueField A)) ^ n ≠ 0 :=
    pow_ne_zero _ (expChar_pos (ResidueField A) (ringExpChar (ResidueField A))).ne'
  by_cases hω : ω = 0
  · right; apply IsNilpotent.isUnit_one_sub
    obtain ⟨k, hk⟩ := hjn
    exact ⟨_ * k, by rw [pow_mul, e, hω, map_zero, zero_add, hk]⟩
  · left
    have hu : IsUnit (x ^ (ringExpChar (ResidueField A)) ^ n) := by
      rw [e]; exact hjn.isUnit_add_left_of_commute ((Ne.isUnit hω).map _) (Commute.all _ _)
    exact (isUnit_pow_iff hq).1 hu

theorem tens_localHom4i [Nontrivial (Ω ⊗[A] B)] :
    IsLocalHom (Algebra.TensorProduct.includeRight : B →ₐ[A] Ω ⊗[A] B).toRingHom := ⟨fun b hb => by
  by_contra h
  have hm : b ∈ maximalIdeal B := (IsLocalRing.mem_maximalIdeal b).2 h
  have := mem_nilradical.1 (map_maximalIdeal_includeRight_le_nilradical hΩ (Ideal.mem_map_of_mem _ hm))
  exact hb.not_isNilpotent this⟩

omit hΩ in
theorem sh_field4i (K : Type) [Field K] [IsSepClosed K] : SH K where
  sep := by
    haveI : Algebra.IsAlgebraic K (ResidueField K) := ⟨fun x => by
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
      exact isAlgebraic_algebraMap y⟩
    exact Algebra.IsAlgebraic.isSepClosed (F := K)

theorem tensorProduct_strictlyHenselian [Nontrivial (Ω ⊗[A] B)] : @SH (Ω ⊗[A] B) _ := by
  haveI := tens_local4i (B := B) hΩ
  haveI := sh_field4i Ω
  exact sh_of_integral4i (A := Ω)

end tensor
end EtaleCohomologyTheory
end
end
