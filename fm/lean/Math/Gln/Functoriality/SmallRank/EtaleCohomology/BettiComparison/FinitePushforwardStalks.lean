import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.CohomologicalDimension.DirectedUnion
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def PtIntFin (Λ : Type) [CommRing Λ] : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X Y : SmallScheme₂} {g : Y ⟶ X} [IsFinite g] {K' : D Λ Y} {L : D Λ X}
    (Φ : DerivedArrowOver g 0 K' L), Φ.IsPush → Bdd K' → ∀ x : Sp κ ⟶ X,
    ((∀ y : Sp κ ⟶ Y, y ≫ g = x → IsZero ((derivedEtalePullback Λ y).obj K')) → IsZero ((derivedEtalePullback Λ x).obj L)) ∧
    ∀ (y₀ : Sp κ ⟶ Y) (e : y₀ ≫ g = x), (∀ y : Sp κ ⟶ Y, y ≫ g = x → y ≠ y₀ → IsZero ((derivedEtalePullback Λ y).obj K')) →
      ((DerivedArrowOver.cartesianArrow y₀ K').comp Φ x 0 e).IsCartesianOfDegree
end MiddleDegreeVanishing
namespace DerivedPatching.FinitePushforwardStalks
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {X Y Z : SmallScheme₂}
theorem van (q : Z ⟶ Sp κ) [IsFinite q] {A : D Λ Z} {M : D Λ (Sp κ)} (φ : DerivedArrowOver q 0 A M) (h : φ.IsPush)
    (hz : ∀ z : Sp κ ⟶ Z, z ≫ q = 𝟙 _ → IsZero ((derivedEtalePullback Λ z).obj A)) : IsZero M := by
  refine (isZero_iff_hypercohomology M).2 fun n => ⟨fun a b => (h.acyc n n (zero_add n)).1
    ((HH_finite_scheme_bijective_points q A n).2.1 (funext fun z => ?_))⟩
  exact (subsingleton_HH_of_isZero (hz z.1 z.2) n).elim _ _
theorem res_bij (q : Z ⟶ Sp κ) [IsFinite q] (A : D Λ Z) (z₀ : Sp κ ⟶ Z) (hs : z₀ ≫ q = 𝟙 _)
    (hz : ∀ z : Sp κ ⟶ Z, z ≫ q = 𝟙 _ → z ≠ z₀ → IsZero ((derivedEtalePullback Λ z).obj A)) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology A n => (DerivedArrowOver.cartesianArrow z₀ A).act c n := by
  classical
  obtain ⟨-, hb⟩ := HH_finite_scheme_bijective_points q A n
  refine ⟨fun a b e => hb.1 (funext fun z => ?_), fun w => ?_⟩
  · by_cases h : z.1 = z₀
    · obtain ⟨z, hz'⟩ := z
      subst h
      exact e
    · exact (subsingleton_HH_of_isZero (hz z.1 z.2 h) n).elim _ _
  · obtain ⟨c, hc⟩ := hb.2 (Function.update (fun _ => 0) ⟨z₀, hs⟩ w)
    exact ⟨c, by simpa using congr_fun hc ⟨z₀, hs⟩⟩
theorem isCartesian_stalk_pushforward_section (q : Z ⟶ Sp κ) [IsFinite q] {A : D Λ Z} {M : D Λ (Sp κ)} (φ : DerivedArrowOver q 0 A M) (h : φ.IsPush)
    (z₀ : Sp κ ⟶ Z) (hs : z₀ ≫ q = 𝟙 _)
    (hz : ∀ z : Sp κ ⟶ Z, z ≫ q = 𝟙 _ → z ≠ z₀ → IsZero ((derivedEtalePullback Λ z).obj A)) :
    ((DerivedArrowOver.cartesianArrow z₀ A).comp φ (𝟙 _) 0 hs).IsCartesianOfDegree := by
  rw [DerivedArrowOver.isCartesianOfDegree_iff_acyc]
  intro n k hk
  obtain rfl : n = k := by omega
  convert (res_bij q A z₀ hs hz n).comp (h.acyc n n (zero_add n)) using 1
  funext c
  simp only [Function.comp_apply]
  rw [DerivedArrowOver.act_act _ _ c hs (zero_add n) (zero_add n) (add_zero 0)]
omit [IsAlgClosed κ] in
theorem chain {g : Y ⟶ X} {K' : D Λ Y} {L : D Λ X} (Φ : DerivedArrowOver g 0 K' L) {p : Z ⟶ Y} {q : Z ⟶ Sp κ} {x : Sp κ ⟶ X}
    {φ' : DerivedArrowOver q 0 ((derivedEtalePullback Λ p).obj K') ((derivedEtalePullback Λ x).obj L)} (b : IsBC φ' Φ (DerivedArrowOver.cartesianArrow p K') (DerivedArrowOver.cartesianArrow x L))
    {z₀ : Sp κ ⟶ Z} (hs : z₀ ≫ q = 𝟙 _) {y₀ : Sp κ ⟶ Y} (hy : z₀ ≫ p = y₀) (e : y₀ ≫ g = x)
    (hθ : ((DerivedArrowOver.cartesianArrow z₀ _).comp φ' (𝟙 _) 0 hs).IsCartesianOfDegree) : ((DerivedArrowOver.cartesianArrow y₀ K').comp Φ x 0 e).IsCartesianOfDegree := by
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree z₀ ((derivedEtalePullback Λ p).obj K')).bij (𝟙 _) z₀ (Category.id_comp _) 0 0 (add_zero 0) _).2
    (DerivedArrowOver.tr K' z₀ p y₀ hy)
  simp only at ha
  have hac : a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha ▸ DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have e1 : (DerivedArrowOver.cartesianArrow y₀ K').comp Φ x 0 e = (DerivedArrowOver.tr K' z₀ p y₀ hy).comp ((DerivedArrowOver.cartesianArrow p K').comp Φ (p ≫ g) 0) x 0
      (by rw [← Category.assoc, hy, e]) := by
    rw [← DerivedArrowOver.comp_assoc _ _ Φ hy rfl e (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart]
  have e2 : (DerivedArrowOver.tr K' z₀ p y₀ hy).comp ((DerivedArrowOver.cartesianArrow p K').comp Φ (p ≫ g) 0) x 0 (by rw [← Category.assoc, hy, e]) =
      ((DerivedArrowOver.tr K' z₀ p y₀ hy).comp φ' (𝟙 _) 0 hs).comp (DerivedArrowOver.cartesianArrow x L) x 0 (Category.id_comp _) := by
    rw [← b.w, DerivedArrowOver.comp_assoc _ φ' _ hs b.sq.w.symm (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)]
  have e3 : (DerivedArrowOver.tr K' z₀ p y₀ hy).comp φ' (𝟙 _) 0 hs =
      a.comp ((DerivedArrowOver.cartesianArrow z₀ _).comp φ' (𝟙 _) 0 hs) (𝟙 _) 0 (by simp) := by
    rw [← ha, DerivedArrowOver.comp_assoc a _ φ' (Category.id_comp _) hs hs (add_zero 0) (add_zero 0) (add_zero 0)]
  rw [e1, e2, e3]
  exact (hac.comp hθ _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
theorem isZero_pullback_pullback_of_comp {W : SmallScheme₂} {z : W ⟶ Z} {p : Z ⟶ Y} {K' : D Λ Y} (h : IsZero ((derivedEtalePullback Λ (z ≫ p)).obj K')) :
    IsZero ((derivedEtalePullback Λ z).obj ((derivedEtalePullback Λ p).obj K')) := h.of_iso ((derivedPullbackCompIso Λ z p _ rfl).app K')
end DerivedPatching.FinitePushforwardStalks
open DerivedPatching.FinitePushforwardStalks in
theorem MiddleDegreeVanishing.finitePushforward_stalk_holds {Λ : Type} [CommRing Λ] : MiddleDegreeVanishing.PtIntFin Λ := by
  intro κ _ _ X Y g _ K' L Φ hΦ hK x
  have sq := IsPullback.of_hasPullback g x
  obtain ⟨φ', b⟩ := exists_isBC sq Φ (DerivedArrowOver.cartesianArrow _ K') (DerivedArrowOver.cartesianArrow x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_integral g x φ' Φ _ _ b hK hΦ
  have hg : ∀ z : Sp κ ⟶ pullback g x, z ≫ pullback.snd g x = 𝟙 _ → (z ≫ pullback.fst g x) ≫ g = x := fun z hz => by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.id_comp]
  refine ⟨fun hz => van _ φ' hp fun z hq => isZero_pullback_pullback_of_comp (hz _ (hg z hq)), fun y₀ e hz => ?_⟩
  refine chain Φ b (pullback.lift_snd y₀ (𝟙 _) (by simp [e])) (pullback.lift_fst y₀ (𝟙 _) (by simp [e])) e
    (isCartesian_stalk_pushforward_section _ φ' hp _ _ fun z hq ne => isZero_pullback_pullback_of_comp (hz _ (hg z hq) fun h => ne ?_))
  exact pullback.hom_ext (by rw [pullback.lift_fst]; exact h) (by rw [pullback.lift_snd]; exact hq)
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace DerivedPatching.CartesianSectionVanishing
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {Z : SmallScheme₂}
theorem ret {R : Type} [CommRing R] (f : κ →+* R) (hf : f.IsIntegral) (P : Ideal R) [P.IsPrime] :
    ∃ r : R →+* κ, r.comp f = RingHom.id κ ∧ RingHom.ker r = P := by
  have hm : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f hf P (by
    rw [Ideal.eq_bot_of_prime (Ideal.comap f P)]; exact Ideal.bot_isMaximal)
  let := Ideal.Quotient.field P
  let _ : Algebra κ (R ⧸ P) := ((Ideal.Quotient.mk P).comp f).toAlgebra
  have hi : Algebra.IsIntegral κ (R ⧸ P) := ⟨fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp, h0⟩ := hf a
    have h := congrArg (Ideal.Quotient.mk P) h0
    rw [Polynomial.hom_eval₂, map_zero] at h
    exact ⟨p, hp, h⟩⟩
  let e := RingEquiv.ofBijective (algebraMap κ (R ⧸ P)) (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := κ))
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk P), ?_, ?_⟩
  · ext a
    exact e.symm_apply_apply a
  · ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
theorem sec (q : Z ⟶ Sp κ) [IsIntegralHom q] (z : Z) : ∃ s : Sp κ ⟶ Z, s ≫ q = 𝟙 _ ∧ s (closedPoint κ) = z := by
  have : IsAffine Z := isAffine_of_isAffineHom q
  obtain ⟨f, hf⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ q)
  have hi : IsIntegralHom (Spec.map f) := by rw [hf]; infer_instance
  have hP : (Z.isoSpec.hom z).asIdeal.IsPrime := (Z.isoSpec.hom z).isPrime
  obtain ⟨r, h1, h2⟩ := ret f.hom (IsIntegralHom.SpecMap_iff.1 hi) (Z.isoSpec.hom z).asIdeal
  refine ⟨Spec.map (CommRingCat.ofHom r) ≫ Z.isoSpec.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hf, ← Spec.map_comp]
    have : f ≫ CommRingCat.ofHom r = 𝟙 _ := by ext a; exact congr($h1 a)
    rw [this, Spec.map_id]
  · have : Spec.map (CommRingCat.ofHom r) (closedPoint κ) = Z.isoSpec.hom z := by
      apply PrimeSpectrum.ext
      rw [← h2]
      change Ideal.comap r (maximalIdeal κ) = _
      rw [IsLocalRing.maximalIdeal_eq_bot]
      rfl
    change Z.isoSpec.inv (Spec.map (CommRingCat.ofHom r) (closedPoint κ)) = z
    rw [this, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
theorem zero_of_sec (q : Z ⟶ Sp κ) [IsIntegralHom q] {A : D Λ Z}
    (hz : ∀ z : Sp κ ⟶ Z, z ≫ q = 𝟙 _ → IsZero ((derivedEtalePullback Λ z).obj A)) : IsZero A :=
  isZero_of_small A fun x _ => by
    obtain ⟨s, h1, h2⟩ := sec q x.pt
    exact isZero_of_pt_eq A (MiddleDegreeVanishing.LocalisedStalkCartesian.geomPointOfPoint s) x h2 (hz s h1)
theorem van (q : Z ⟶ Sp κ) [IsIntegralHom q] {A : D Λ Z} {M : D Λ (Sp κ)} (φ : DerivedArrowOver q 0 A M) (h : φ.IsPush)
    (hz : ∀ z : Sp κ ⟶ Z, z ≫ q = 𝟙 _ → IsZero ((derivedEtalePullback Λ z).obj A)) : IsZero M :=
  (isZero_iff_hypercohomology M).2 fun n => ⟨fun _ _ => (h.acyc n n (zero_add n)).1
    ((subsingleton_HH_of_isZero (zero_of_sec q hz) n).elim _ _)⟩
theorem stalk_pushforward_isCartesian_section (q : Z ⟶ Sp κ) [IsIntegralHom q] {A : D Λ Z} {M : D Λ (Sp κ)} (φ : DerivedArrowOver q 0 A M) (h : φ.IsPush)
    (z₀ : Sp κ ⟶ Z) (hs : z₀ ≫ q = 𝟙 _)
    (hz : ∀ z : Sp κ ⟶ Z, z ≫ q = 𝟙 _ → z ≠ z₀ → IsZero ((derivedEtalePullback Λ z).obj A)) :
    ((DerivedArrowOver.cartesianArrow z₀ A).comp φ (𝟙 _) 0 hs).IsCartesianOfDegree := by
  have : IsClosedImmersion (z₀ ≫ q) := hs ▸ inferInstance
  have : IsClosedImmersion z₀ := .of_comp z₀ q
  obtain ⟨P, ψ, hψ, -, -⟩ := exists_push_integral (Λ := Λ) z₀ ((derivedEtalePullback Λ z₀).obj A)
  obtain ⟨ρ, w⟩ := (hψ.bij (𝟙 Z) z₀ (Category.comp_id z₀) 0 0 (add_zero 0) A).2 (DerivedArrowOver.cartesianArrow z₀ A)
  simp only at w
  have hr : IsRes (Set.range z₀) ρ := isRes_of_push (DerivedArrowOver.cart_isCartesianOfDegree _ _) hψ w
  have hc : ρ.IsCartesianOfDegree := DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => by
    by_cases hx : x.pt ∈ Set.range z₀
    · have key : ∀ (e) (he : x.x ≫ 𝟙 Z = e), e = x.x → ((DerivedArrowOver.cartesianArrow x.x P).comp ρ e 0 he).IsCartesianOfDegree :=
        fun e he h => by subst h; exact hr.2 x hx
      exact key _ rfl (Category.comp_id _)
    · obtain ⟨s, h1, h2⟩ := sec q x.pt
      refine res_isCartesianOfDegree_of_isZero _ (hr.1 x hx) (isZero_of_pt_eq A (MiddleDegreeVanishing.LocalisedStalkCartesian.geomPointOfPoint s) (x.map (𝟙 Z))
        (by rw [GPt.res_map_pt]; exact h2) (hz s h1 fun e => hx ?_))
      exact ⟨_, e ▸ h2⟩
  rw [DerivedArrowOver.isCartesianOfDegree_iff_acyc, ← w]
  exact DerivedArrowOver.Acyc.comp (DerivedArrowOver.Acyc.comp hψ.acyc hc.isPush.acyc (Category.comp_id z₀) (add_zero 0)) h.acyc hs (add_zero 0)
end DerivedPatching.CartesianSectionVanishing
open DerivedPatching.CartesianSectionVanishing DerivedPatching.FinitePushforwardStalks in
theorem MiddleDegreeVanishing.ptInt_full {Λ : Type} [CommRing Λ] : MiddleDegreeVanishing.PtInt Λ := by
  intro κ _ _ X Y g _ K' L Φ hΦ hK x
  have sq := IsPullback.of_hasPullback g x
  obtain ⟨φ', b⟩ := exists_isBC sq Φ (DerivedArrowOver.cartesianArrow _ K') (DerivedArrowOver.cartesianArrow x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ'.IsPush := baseChangeAlong_integral g x φ' Φ _ _ b hK hΦ
  have hg : ∀ z : Sp κ ⟶ pullback g x, z ≫ pullback.snd g x = 𝟙 _ → (z ≫ pullback.fst g x) ≫ g = x := fun z hz => by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.id_comp]
  refine ⟨fun hz => DerivedPatching.CartesianSectionVanishing.van _ φ' hp fun z hq => isZero_pullback_pullback_of_comp (hz _ (hg z hq)), fun y₀ e hz => ?_⟩
  refine chain Φ b (pullback.lift_snd y₀ (𝟙 _) (by simp [e])) (pullback.lift_fst y₀ (𝟙 _) (by simp [e])) e
    (DerivedPatching.CartesianSectionVanishing.stalk_pushforward_isCartesian_section _ φ' hp _ _ fun z hq ne => isZero_pullback_pullback_of_comp (hz _ (hg z hq) fun h => ne ?_))
  exact pullback.hom_ext (by rw [pullback.lift_fst]; exact h) (by rw [pullback.lift_snd]; exact hq)
theorem MiddleDegreeVanishing.localisedArrowFunctoriality_full (Λ : Type) [CommRing Λ] : MiddleDegreeVanishing.LocalisedArrowFunctoriality Λ := MiddleDegreeVanishing.localisedArrowFunctoriality_of_pt MiddleDegreeVanishing.ptInt_full
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing Pretriangulated DerivedCategory
noncomputable section
namespace DerivedPatching.FibreCohomologyAnnihilation
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ)
  [LocallyOfFiniteType f]

theorem le_pts (K : D Λ X) (b : ℤ) (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → ((derivedEtalePullback Λ x).obj K).IsLE b) : K.IsLE b := by
  rw [isLE_iff]
  intro i hi
  refine sh_isZero_of_closed_3a Λ f _ fun x hx => ?_
  have := h x hx
  exact (isZero_of_isLE _ b i hi).of_iso (dHomIso_3a (pb Λ x) K i).symm

theorem ge_pts (K : D Λ X) (b : ℤ) (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → ((derivedEtalePullback Λ x).obj K).IsGE b) : K.IsGE b := by
  rw [isGE_iff]
  intro i hi
  refine sh_isZero_of_closed_3a Λ f _ fun x hx => ?_
  have := h x hx
  exact (isZero_of_isGE _ b i hi).of_iso (dHomIso_3a (pb Λ x) K i).symm

theorem map_zero_pts {A A' : D Λ X} (j : ℤ) [A.IsGE j] [A.IsLE j] [A'.IsGE j] [A'.IsLE j] (v : A ⟶ A')
    (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → (derivedEtalePullback Λ x).map v = 0) : v = 0 := by
  obtain ⟨F, ⟨e⟩⟩ := A.exists_iso_singleFunctor_obj_of_isGE_of_isLE j
  obtain ⟨F', ⟨e'⟩⟩ := A'.exists_iso_singleFunctor_obj_of_isGE_of_isLE j
  obtain ⟨w, hw⟩ := (singleFunctor (Sh Λ X) j).map_surjective (e.inv ≫ v ≫ e'.hom)
  have w0 : w = 0 := sh_ext_closed f w 0 fun x hx => by
    rw [Functor.map_zero]
    apply (singleFunctor (Sh Λ (Sp κ)) j).map_injective
    have n := ((pb Λ x).mapDerivedCategorySingleFunctor j).hom.naturality w
    have z : (derivedEtalePullback Λ x).map ((singleFunctor (Sh Λ X) j).map w) = 0 := by
      rw [hw]; simp [h x hx]
    simp only [Functor.comp_map] at n
    rw [z, zero_comp] at n
    rw [Functor.map_zero]
    exact (cancel_epi _).1 (by rw [← n, comp_zero])
  rw [w0, Functor.map_zero] at hw
  have : e.hom ≫ (e.inv ≫ v ≫ e'.hom) ≫ e'.inv = v := by simp
  rw [← this, ← hw]; simp

def KillsFibreCohomology (A : D Λ X) (u : A ⟶ A) (j : ℤ) : Prop := ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ →
  ∀ c : done Λ (Sp κ) ⟶ ((derivedEtalePullback Λ x).obj A)⟦j⟧, c ≫ ((derivedEtalePullback Λ x).map u)⟦j⟧' = 0

theorem pt_zero {B B' : D Λ (Sp κ)} (w : B ⟶ B') [B.IsGE 0] [B.IsLE 0] [B'.IsGE 0] [B'.IsLE 0]
    (h : ∀ c : done Λ (Sp κ) ⟶ B, c ≫ w = 0) : w = 0 := by
  obtain ⟨F, ⟨e⟩⟩ := B.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨F', ⟨e'⟩⟩ := B'.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  obtain ⟨w₀, hw⟩ := (singleFunctor (Sh Λ (Sp κ)) 0).map_surjective (e.inv ≫ w ≫ e'.hom)
  have := one_projective_3a Λ (Ω := κ)
  have hg : ∀ g : one Λ (Sp κ) ⟶ F, g ≫ w₀ = 0 := fun g => (singleFunctor (Sh Λ (Sp κ)) 0).map_injective (by
    rw [Functor.map_comp, hw, Functor.map_zero]
    have := h ((singleFunctor (Sh Λ (Sp κ)) 0).map g ≫ e.inv)
    simp only [Category.assoc] at this ⊢
    rw [reassoc_of% this, zero_comp])
  have hI : IsZero (image w₀) := one_gen_3a Λ _ fun g => by
    rw [← cancel_mono (image.ι w₀), zero_comp]
    calc g ≫ image.ι w₀ = (Projective.factorThru g (factorThruImage w₀) ≫ factorThruImage w₀) ≫ image.ι w₀ := by
          rw [Projective.factorThru_comp]
      _ = 0 := by rw [Category.assoc, image.fac]; exact hg _
  have w0 : w₀ = 0 := by rw [← image.fac w₀, hI.eq_of_src (image.ι w₀) 0, comp_zero]
  rw [w0, Functor.map_zero] at hw
  have : e.hom ≫ (e.inv ≫ w ≫ e'.hom) ≫ e'.inv = w := by simp
  rw [← this, ← hw]; simp

theorem pt_zero_j {B B' : D Λ (Sp κ)} (j : ℤ) (w : B ⟶ B') [B.IsGE j] [B.IsLE j] [B'.IsGE j] [B'.IsLE j]
    (h : ∀ c : done Λ (Sp κ) ⟶ B⟦j⟧, c ≫ w⟦j⟧' = 0) : w = 0 := by
  have := TStructure.t.isGE_shift B j j 0
  have := TStructure.t.isLE_shift B j j 0
  have := TStructure.t.isGE_shift B' j j 0
  have := TStructure.t.isLE_shift B' j j 0
  apply (shiftFunctor (D Λ (Sp κ)) j).map_injective
  rw [Functor.map_zero]
  exact pt_zero _ h

theorem lem_a {C E : Type*} [Category C] [Category E] [HasZeroMorphisms E] (F : C ⥤ E) {z : E} {a b b' d : C}
    (c : z ⟶ F.obj a) (u : a ⟶ b) (p : b ⟶ d) (p' : a ⟶ b') (w : b' ⟶ d) (e : u ≫ p = p' ≫ w)
    (q : c ≫ F.map u = 0) : (c ≫ F.map p') ≫ F.map w = 0 := by
  rw [Category.assoc, ← F.map_comp, ← e, F.map_comp, reassoc_of% q, zero_comp]

theorem lem_b {C E : Type*} [Category C] [Category E] (F : C ⥤ E) {z : E} {a b : C}
    (c : z ⟶ F.obj a) (i : a ⟶ b) (h : b ⟶ b) (h₁ : a ⟶ a) (e : i ≫ h = h₁ ≫ i) :
    (c ≫ F.map h₁) ≫ F.map i = (c ≫ F.map i) ≫ F.map h := by
  rw [Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, e]

theorem comp_u {C : Type*} [Category C] [Preadditive C] {a b c : C} (g : a ⟶ b) (e : ℤˣ) (m : b ⟶ c) :
    g ≫ (e • m) = (e • g) ≫ m := by
  obtain rfl | rfl := Int.units_eq_one_or e <;> simp

theorem comp_u0 {C : Type*} [Category C] [Preadditive C] {a b c : C} (g : a ⟶ b) (e : ℤˣ) (m : b ⟶ c)
    (h : g ≫ m = 0) : g ≫ (e • m) = 0 := by
  obtain rfl | rfl := Int.units_eq_one_or e <;> simp [h]

theorem tri_lift (T : Triangle (D Λ (Sp κ))) (hT : T ∈ distTriang _) (n : ℤ) (h1 : T.obj₁.IsLE (n - 1))
    (c : done Λ (Sp κ) ⟶ T.obj₃⟦n⟧) : ∃ c' : done Λ (Sp κ) ⟶ T.obj₂⟦n⟧, c = c' ≫ T.mor₂⟦n⟧' := by
  have hS := Triangle.shift_distinguished T hT n
  have := one_projective_3a Λ (Ω := κ)
  have := TStructure.t.isLE_shift T.obj₁ (n - 1) n (-1)
  have := TStructure.t.isLE_shift (T.obj₁⟦n⟧) (-1) 1 (-2)
  have hz := proj_zero_3a (one Λ (Sp κ)) ((T.obj₁⟦n⟧)⟦(1 : ℤ)⟧) (-2) (by norm_num)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hS c (hz _)
  refine ⟨n.negOnePow • g, ?_⟩
  rw [hg]; exact comp_u g _ _

theorem tri_inj (T : Triangle (D Λ (Sp κ))) (hT : T ∈ distTriang _) (n m : ℤ) (hn : n < m) (h3 : T.obj₃.IsGE m)
    (d : done Λ (Sp κ) ⟶ T.obj₁⟦n⟧) (hd : d ≫ T.mor₁⟦n⟧' = 0) : d = 0 := by
  have hS := Triangle.shift_distinguished T hT n
  have := TStructure.t.isGE_shift T.obj₃ m n (m - n)
  have := TStructure.t.isGE_shift (T.obj₃⟦n⟧) (m - n) (-1) (m - n + 1)
  have := TStructure.t.isGE_of_ge ((T.obj₃⟦n⟧)⟦(-1 : ℤ)⟧) 1 (m - n + 1) (by omega)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hS) d
    (comp_u0 d _ _ hd)
  have g0 : g = 0 := TStructure.t.zero_of_isLE_of_isGE g 0 1 (by norm_num) inferInstance this
  rw [hg, g0, zero_comp]; rfl

theorem layer (A : D Λ X) (j : ℤ) (hA : A.IsLE j) (u : A ⟶ A) (hQ : KillsFibreCohomology (Λ := Λ) f A u j) :
    ∃ (A₁ : D Λ X) (i : A₁ ⟶ A), A₁.IsLE (j - 1) ∧ (∀ a, A.IsGE a → A₁.IsGE a) ∧ (∃ v, v ≫ i = u) ∧
      ∀ h : A ⟶ A, ∃ h₁ : A₁ ⟶ A₁, h₁ ≫ i = i ≫ h ∧ ∀ j', j' < j → KillsFibreCohomology f A h j' → KillsFibreCohomology f A₁ h₁ j' := by
  obtain ⟨A₁, A₃, ⟨_, _, _, i, p, c, mem, -, -, -⟩, h1, h3, hge, hle⟩ := exists_trunc A (j - 1)
  have h3' : A₃.IsGE j := by simpa using h3
  have h3l : A₃.IsLE j := hle j hA
  have hz : ∀ m : A₁ ⟶ A₃, m = 0 := fun m => TStructure.t.zero m (j - 1) j (by omega)
  have pts : ∀ x : Sp κ ⟶ X, ((derivedEtalePullback Λ x).mapTriangle.obj (Triangle.mk i p c)) ∈ distTriang _ := fun x =>
    (derivedEtalePullback Λ x).map_distinguished _ mem
  obtain ⟨w, hw⟩ : ∃ w : A₃ ⟶ A₃, u ≫ p = p ≫ w := Triangle.yoneda_exact₂ _ mem (u ≫ p) (by change i ≫ u ≫ p = 0; exact hz _)
  have w0 : w = 0 := map_zero_pts f j w fun x hx => by
    have g3 : ((derivedEtalePullback Λ x).obj A₃).IsGE j := mapDerivedCategory_isGE (pb Λ x) A₃ j
    have l3 : ((derivedEtalePullback Λ x).obj A₃).IsLE j := mapDerivedCategory_isLE (pb Λ x) A₃ j
    refine pt_zero_j j _ fun c' => ?_
    obtain ⟨c'', hc⟩ := tri_lift _ (pts x) j (mapDerivedCategory_isLE (pb Λ x) A₁ (j - 1)) c'
    have e : (derivedEtalePullback Λ x).map u ≫ (derivedEtalePullback Λ x).map p = (derivedEtalePullback Λ x).map p ≫ (derivedEtalePullback Λ x).map w := by
      rw [← Functor.map_comp, ← Functor.map_comp, hw]
    have q := hQ x hx c''
    rw [hc]
    exact lem_a (shiftFunctor (D Λ (Sp κ)) j) c'' _ _ _ _ e q
  obtain ⟨v, hv⟩ : ∃ v : A ⟶ A₁, u = v ≫ i := Triangle.coyoneda_exact₂ _ mem u (by
    change u ≫ p = 0; rw [hw, w0]; exact comp_zero)
  refine ⟨A₁, i, h1, hge, ⟨v, hv.symm⟩, fun h => ?_⟩
  obtain ⟨h₁, hh⟩ : ∃ h₁ : A₁ ⟶ A₁, i ≫ h = h₁ ≫ i := Triangle.coyoneda_exact₂ _ mem (i ≫ h)
    (by change (i ≫ h) ≫ p = 0; exact hz _)
  refine ⟨h₁, hh.symm, fun j' hj' hq x hx c' => ?_⟩
  refine tri_inj _ (pts x) j' j hj' (mapDerivedCategory_isGE (pb Λ x) A₃ j) _ ?_
  have e : (derivedEtalePullback Λ x).map i ≫ (derivedEtalePullback Λ x).map h = (derivedEtalePullback Λ x).map h₁ ≫ (derivedEtalePullback Λ x).map i := by
    rw [← Functor.map_comp, ← Functor.map_comp, hh]
  have q := hq x hx (c' ≫ ((derivedEtalePullback Λ x).map i)⟦j'⟧')
  exact (lem_b (shiftFunctor (D Λ (Sp κ)) j') c' _ _ _ e).trans q

theorem nil3 (L : D Λ X) (h2 : L.IsLE 2) (h0 : L.IsGE 0) (uN h : L ⟶ L) (q2 : KillsFibreCohomology (Λ := Λ) f L uN 2)
    (q1 : KillsFibreCohomology f L h 1) (q0 : KillsFibreCohomology f L h 0) : uN ≫ h ≫ h = 0 := by
  obtain ⟨L₁, i₂, l1, g1, ⟨v₂, hv₂⟩, H⟩ := layer f L 2 h2 uN q2
  obtain ⟨h₁, e₁, Q⟩ := H h
  obtain ⟨L₀, i₁, l0, g0, ⟨v₁, hv₁⟩, H'⟩ := layer f L₁ 1 (by simpa using l1) h₁ (Q 1 (by norm_num) q1)
  obtain ⟨h₀, e₀, Q'⟩ := H' h₁
  obtain ⟨Lm, i₀, lm, gm, ⟨v₀, hv₀⟩, -⟩ := layer f L₀ 0 (by simpa using l0) h₀
    (Q' 0 (by norm_num) (Q 0 (by norm_num) q0))
  have := g1 0 h0
  have := g0 0 this
  have := gm 0 this
  have hm : IsZero Lm := TStructure.t.isZero Lm (0 - 1) 0 (by norm_num)
  have z0 : h₀ = 0 := by rw [← hv₀, hm.eq_of_src i₀ 0, comp_zero]
  calc uN ≫ h ≫ h = v₂ ≫ (i₂ ≫ h) ≫ h := by rw [← hv₂]; simp
    _ = v₂ ≫ h₁ ≫ h₁ ≫ i₂ := by rw [← e₁, Category.assoc, ← e₁]
    _ = v₂ ≫ v₁ ≫ (i₁ ≫ h₁) ≫ i₂ := by rw [← hv₁]; simp
    _ = 0 := by rw [← e₀, z0]; simp
end DerivedPatching.FibreCohomologyAnnihilation
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MiddleDegreeVanishing
noncomputable section
namespace DerivedPatching.FibreCohomologyAnnihilation
variable {Λ : Type} [CommRing Λ] {W X Y : SmallScheme₂}

theorem cart_naturality₂ (x : Y ⟶ X) {A A' : D Λ X} (r : A' ⟶ A) :
    (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map r)).comp (DerivedArrowOver.cartesianArrow x A') x 0 = (DerivedArrowOver.cartesianArrow x A).comp (DerivedArrowOver.ofD₀ r) x 0 := by
  apply DerivedArrowOver.derivedArrowOver_ext
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp_hom _ _ (add_zero 0), DerivedArrowOver.comp_ofD_hom _ _ (add_zero 0)]
  show (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)).comp (ShiftedHom.mk₀ (0 : ℤ) rfl _) _ =
    ((ShiftedHom.mk₀ (0 : ℤ) rfl r).map (derivedEtalePullback Λ x)).comp (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _)) _
  rw [ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀, Category.id_comp, Category.comp_id]

theorem act_push {a : W ⟶ X} {Ψ : W ⟶ W} (ha : Ψ ≫ a = a) {K : D Λ W} {L : D Λ X} (E : DerivedArrowOver Ψ 0 K K)
    (φ : DerivedArrowOver a 0 K L) (e : DerivedArrowOver (𝟙 X) 0 L L) (he : φ.comp e a 0 = E.comp φ a 0) (n : ℤ) (c : EtaleHypercohomology L n) :
    E.act (φ.act c n) n = φ.act (e.act c n) n := by
  rw [DerivedArrowOver.act_act E φ c ha (zero_add n) (zero_add n) (add_zero 0),
    DerivedArrowOver.act_act φ e c (Category.comp_id a) (zero_add n) (zero_add n) (add_zero 0), he]

theorem sq_eq {W₁ S : SmallScheme₂} {g : W₁ ⟶ W} {q : W₁ ⟶ S} {a : W ⟶ X} {x : S ⟶ X} {Ψ : W ⟶ W} {Ψ₁ : W₁ ⟶ W₁}
    (hw : q ≫ x = g ≫ a) (ha : Ψ ≫ a = a) (hq : Ψ₁ ≫ q = q) (hg : Ψ₁ ≫ g = g ≫ Ψ) {K : D Λ W} {K₁ : D Λ W₁}
    {L : D Λ X} {L₁ : D Λ S} (ψ : DerivedArrowOver g 0 K₁ K) (φ : DerivedArrowOver a 0 K L) (φ₁ : DerivedArrowOver q 0 K₁ L₁) (χ : DerivedArrowOver x 0 L₁ L)
    (hχ : χ.IsCartesianOfDegree) (w : φ₁.comp χ (g ≫ a) 0 hw = ψ.comp φ (g ≫ a) 0) (E : DerivedArrowOver Ψ 0 K K) (F : DerivedArrowOver Ψ₁ 0 K₁ K₁)
    (hC : ψ.comp E (g ≫ Ψ) 0 = F.comp ψ (g ≫ Ψ) 0 hg) (e : DerivedArrowOver (𝟙 X) 0 L L)
    (he : φ.comp e a 0 = E.comp φ a 0 ha) (ex : DerivedArrowOver (𝟙 S) 0 L₁ L₁) (hex : ex.comp χ x 0 = χ.comp e x 0) :
    φ₁.comp ex q 0 = F.comp φ₁ q 0 hq := by
  have hM : (g ≫ Ψ) ≫ a = g ≫ a := by rw [Category.assoc, ha]
  have hFM : Ψ₁ ≫ g ≫ a = g ≫ a := by rw [← Category.assoc, hg, hM]
  apply (hχ.bij q (g ≫ a) hw 0 0 (add_zero 0) _).1
  show (φ₁.comp ex q 0).comp χ (g ≫ a) 0 hw = (F.comp φ₁ q 0 hq).comp χ (g ≫ a) 0 hw
  calc (φ₁.comp ex q 0).comp χ (g ≫ a) 0 hw = φ₁.comp (ex.comp χ x 0) (g ≫ a) 0 hw :=
        DerivedArrowOver.comp_assoc φ₁ ex χ (Category.comp_id q) (Category.id_comp x) hw (add_zero 0) (add_zero 0) (add_zero 0)
    _ = φ₁.comp (χ.comp e x 0) (g ≫ a) 0 hw := by rw [hex]
    _ = (φ₁.comp χ (g ≫ a) 0 hw).comp e (g ≫ a) 0 :=
        (DerivedArrowOver.comp_assoc φ₁ χ e hw (Category.comp_id x) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)).symm
    _ = (ψ.comp φ (g ≫ a) 0).comp e (g ≫ a) 0 := by rw [w]
    _ = ψ.comp (φ.comp e a 0) (g ≫ a) 0 :=
        DerivedArrowOver.comp_assoc ψ φ e rfl (Category.comp_id a) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)
    _ = ψ.comp (E.comp φ a 0 ha) (g ≫ a) 0 := by rw [he]
    _ = (ψ.comp E (g ≫ Ψ) 0).comp φ (g ≫ a) 0 hM :=
        (DerivedArrowOver.comp_assoc ψ E φ rfl ha hM (add_zero 0) (add_zero 0) (add_zero 0)).symm
    _ = (F.comp ψ (g ≫ Ψ) 0 hg).comp φ (g ≫ a) 0 hM := by rw [hC]
    _ = F.comp (ψ.comp φ (g ≫ a) 0) (g ≫ a) 0 hFM :=
        DerivedArrowOver.comp_assoc F ψ φ hg rfl hM (add_zero 0) (add_zero 0) (add_zero 0)
    _ = F.comp (φ₁.comp χ (g ≫ a) 0 hw) (g ≫ a) 0 hFM := by rw [w]
    _ = (F.comp φ₁ q 0 hq).comp χ (g ≫ a) 0 hw :=
        (DerivedArrowOver.comp_assoc F φ₁ χ hq hw hw (add_zero 0) (add_zero 0) (add_zero 0)).symm

abbrev fibMap (a : W ⟶ X) (x : Y ⟶ X) (Ψ : W ⟶ W) (ha : Ψ ≫ a = a) : pullback a x ⟶ pullback a x :=
  pullback.map a x a x Ψ (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ha]) (by rw [Category.id_comp, Category.comp_id])

theorem bounded_auxObject (s : ClosedPair W) : Bdd (LocalisedConstant Λ s) :=
  LocalisedPushforwardBounded.bdd_sub (lc s _).hι (LocalisedPushforwardBounded.bdd_res (lc s _).hρ (bounded_single₂ _))

theorem fib_le {a : W ⟶ X} (x : Y ⟶ X) {Ψ : W ⟶ W} (ha : Ψ ≫ a = a) {s : ClosedPair W} (hs : s.ClosedPairMapsTo Ψ s) :
    (ClosedPair.pre (pullback.fst a x) s).ClosedPairMapsTo (fibMap a x Ψ ha) (ClosedPair.pre (pullback.fst a x) s) := by
  have hg : fibMap a x Ψ ha ≫ pullback.fst a x = pullback.fst a x ≫ Ψ := pullback.lift_fst _ _ _
  have key : ∀ A : Set W, A ⊆ Ψ.base ⁻¹' A → (pullback.fst a x).base ⁻¹' A ⊆
      (fibMap a x Ψ ha).base ⁻¹' ((pullback.fst a x).base ⁻¹' A) := fun A hA p hp => by
    show (fibMap a x Ψ ha ≫ pullback.fst a x).base p ∈ A
    rw [hg]
    exact hA hp
  exact ⟨key _ hs.1, key _ hs.2⟩

theorem fib_eq {κ : Type} [Field κ] {a : W ⟶ X} [IsQuasiCompactSeparated X] (hp : UniversalPushforwardBaseChange Λ a) {Ψ : W ⟶ W} (ha : Ψ ≫ a = a) {s : ClosedPair W}
    (hs : s.ClosedPairMapsTo Ψ s) {L : D Λ X} (φ : DerivedArrowOver a 0 (LocalisedConstant Λ s) L) (hφ : φ.IsPush) (e : DerivedArrowOver (𝟙 X) 0 L L)
    (he : φ.comp e a 0 = (lo hs (DerivedArrowOver.u Ψ)).comp φ a 0 ha) (x : Sp κ ⟶ X) :
    ∃ φ' : DerivedArrowOver (pullback.snd a x) 0 (LocalisedConstant Λ (ClosedPair.pre (pullback.fst a x) s)) ((derivedEtalePullback Λ x).obj L), φ'.IsPush ∧
      ∀ (hq : fibMap a x Ψ ha ≫ pullback.snd a x = pullback.snd a x)
        (h' : (ClosedPair.pre (pullback.fst a x) s).ClosedPairMapsTo (fibMap a x Ψ ha) (ClosedPair.pre (pullback.fst a x) s))
        (ex : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ x).obj L) ((derivedEtalePullback Λ x).obj L)), ex.comp (DerivedArrowOver.cartesianArrow x L) x 0 = (DerivedArrowOver.cartesianArrow x L).comp e x 0 →
        φ'.comp ex _ 0 = (lo h' (DerivedArrowOver.u (fibMap a x Ψ ha))).comp φ' _ 0 hq := by
  have sq := IsPullback.of_hasPullback a x
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (lo (s' := ClosedPair.pre (pullback.fst a x) s) (s := s) ⟨subset_rfl, subset_rfl⟩
    (DerivedArrowOver.u (pullback.fst a x))) (DerivedArrowOver.cartesianArrow x L) (LocalizationCartesian.lo_isCartesianOfDegree s _ (DerivedArrowOver.cst_isCartesianOfDegree _)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  refine ⟨φ', hp.baseChangeAlong_of_properBaseChange x φ' φ _ _ hbc (bounded_auxObject s) hφ, fun hq h' ex hex => ?_⟩
  have hg : fibMap a x Ψ ha ≫ pullback.fst a x = pullback.fst a x ≫ Ψ :=
    pullback.lift_fst _ _ _
  have h'' : (ClosedPair.pre (pullback.fst a x) s).ClosedPairMapsTo (pullback.fst a x ≫ Ψ) s :=
    ⟨fun p hp => by simpa using hs.1 hp, fun p hp => by simpa using hs.2 hp⟩
  refine sq_eq sq.w.symm ha hq hg _ φ φ' _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) hbc.w _ _ ?_ e he ex hex
  refine (LocalisedArrowComposition.lo_comp' _ rfl _ _ h'' _ _ (add_zero 0)).trans (Eq.trans ?_ (LocalisedArrowComposition.lo_comp' _ hg _ _ h'' _ _ (add_zero 0)).symm)
  rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]

theorem fib_act {κ : Type} [Field κ] {a : W ⟶ X} [IsQuasiCompactSeparated X] (hp : UniversalPushforwardBaseChange Λ a) {Ψ : W ⟶ W} (ha : Ψ ≫ a = a) {s : ClosedPair W}
    (hs : s.ClosedPairMapsTo Ψ s) {L : D Λ X} (φ : DerivedArrowOver a 0 (LocalisedConstant Λ s) L) (hφ : φ.IsPush) (e : DerivedArrowOver (𝟙 X) 0 L L)
    (he : φ.comp e a 0 = (lo hs (DerivedArrowOver.u Ψ)).comp φ a 0 ha) (x : Sp κ ⟶ X) (r : L ⟶ L) (hr : DerivedArrowOver.ofD₀ r = e)
    (j : ℤ) (lam : Λ) (h' : (ClosedPair.pre (pullback.fst a x) s).ClosedPairMapsTo (fibMap a x Ψ ha) (ClosedPair.pre (pullback.fst a x) s))
    (hw : ∀ w : LocallyClosedCohomology Λ (ClosedPair.pre (pullback.fst a x) s) j, localisedCohomologyPullback h' j w = lam • w) (c : EtaleHypercohomology ((derivedEtalePullback Λ x).obj L) j) :
    (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map r)).act c j = lam • c := by
  obtain ⟨φ', hp', hE⟩ := fib_eq hp ha hs φ hφ e he x
  have hq : fibMap a x Ψ ha ≫ pullback.snd a x = pullback.snd a x :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hex := hE hq h' (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map r)) (by rw [cart_naturality₂, hr])
  have t := act_push hq (lo h' (DerivedArrowOver.u _)) φ' _ hex j c
  apply (hp'.acyc j j (zero_add j)).1
  show φ'.act _ j = φ'.act (lam • c) j
  rw [← t, DerivedArrowOver.act_smul]
  exact hw _

theorem fib_sub {κ : Type} [Field κ] {a : W ⟶ X} [IsQuasiCompactSeparated X] (hp : UniversalPushforwardBaseChange Λ a) {Ψ : W ⟶ W} (ha : Ψ ≫ a = a) {s : ClosedPair W}
    (hs : s.ClosedPairMapsTo Ψ s) {L : D Λ X} (φ : DerivedArrowOver a 0 (LocalisedConstant Λ s) L) (hφ : φ.IsPush) (e : DerivedArrowOver (𝟙 X) 0 L L)
    (he : φ.comp e a 0 = (lo hs (DerivedArrowOver.u Ψ)).comp φ a 0 ha) (x : Sp κ ⟶ X) (j : ℤ)
    (hz : ∀ w : LocallyClosedCohomology Λ (ClosedPair.pre (pullback.fst a x) s) j, w = 0) : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ x).obj L) j) := by
  obtain ⟨φ', hp', -⟩ := fib_eq hp ha hs φ hφ e he x
  exact ⟨fun c c' => (hp'.acyc j j (zero_add j)).1 ((hz _).trans (hz _).symm)⟩

variable {κ : Type} [Field κ] [IsAlgClosed κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f]

theorem killsFibreCohomology_of_stalk_scalar {L : D Λ X} (e : DerivedArrowOver (𝟙 X) 0 L L) (j : ℤ) (lam : Λ) (u r : L ⟶ L)
    (hu : DerivedArrowOver.ofD₀ u = e + (-lam) • DerivedArrowOver.id L) (hr : DerivedArrowOver.ofD₀ r = e)
    (H : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → ∀ c : EtaleHypercohomology ((derivedEtalePullback Λ x).obj L) j,
      (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map r)).act c j = lam • c) : KillsFibreCohomology f L u j := by
  intro x hx c
  have e1 : DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map u) = DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map r) + (-lam) • DerivedArrowOver.id _ := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree x L).bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) _).1
    show (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map u)).comp (DerivedArrowOver.cartesianArrow x L) x 0 =
      (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map r) + (-lam) • DerivedArrowOver.id _).comp (DerivedArrowOver.cartesianArrow x L) x 0
    rw [cart_naturality₂, hu, DerivedArrowOver.comp_add, DerivedArrowOver.comp_smul, DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp, ← hr, cart_naturality₂, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  apply (DerivedArrowOver.ofD_bijective _ _ j).1
  have e2 : DerivedArrowOver.ofD (n := j) (c ≫ ((derivedEtalePullback Λ x).map u)⟦j⟧') = (DerivedArrowOver.ofD₀ ((derivedEtalePullback Λ x).map u)).comp (DerivedArrowOver.ofD (n := j) c) (𝟙 _) j := by
    unfold DerivedArrowOver.ofD₀
    rw [DerivedArrowOver.ofD_comp _ _ (zero_add j), ShiftedHom.comp_mk₀]
  show DerivedArrowOver.ofD (n := j) (c ≫ ((derivedEtalePullback Λ x).map u)⟦j⟧') = DerivedArrowOver.ofD (n := j) 0
  rw [e2, e1, DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, ← DerivedArrowOver.act_id_map, H x hx, Tri.ofD_zero', neg_smul, add_neg_cancel]
end DerivedPatching.FibreCohomologyAnnihilation
end
end
