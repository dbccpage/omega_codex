import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Functoriality.SmallRank.Schemes.Correspondences.RationalPointsReducedSubschemes
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.FieldExtensionLimit
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace SuperspecialLinearAlgebra
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem poly_int {M M₁ : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup M₁] [Module Λ M₁]
    (P : Module.End Λ M) (P₁ : Module.End Λ M₁) (r : M₁ →ₗ[Λ] M) (hr : ∀ x, P (r x) = r (P₁ x)) (N : Λ) (x : M₁) :
    ((P - LinearMap.id) ^ 2 * (P - N • LinearMap.id) : Module.End Λ M) (r x) =
      r (((P₁ - LinearMap.id) ^ 2 * (P₁ - N • LinearMap.id) : Module.End Λ M₁) x) := by
  simp [pow_two, Module.End.mul_apply, hr, map_sub, map_smul]

theorem reorder {M : Type*} [AddCommGroup M] [Module Λ M] (P : Module.End Λ M) (N : Λ) :
    ((P - LinearMap.id) ^ 3 * (P - N • LinearMap.id) : Module.End Λ M) =
      (P - LinearMap.id) ^ 2 * (P - N • LinearMap.id) * (P - LinearMap.id) := by
  have hc : Commute (P - LinearMap.id) (P - N • LinearMap.id) := by
    rw [← Module.End.one_eq_id]
    exact ((Commute.refl P).sub_right ((Commute.one_right P).smul_right N)).sub_left
      ((Commute.one_left P).sub_right ((Commute.one_left 1).smul_right N))
  rw [pow_succ, mul_assoc, hc.eq, ← mul_assoc]

theorem core (hL : LocalisedArrowFunctoriality Λ) (Φ : X ⟶ X) (s s₁ s₃ : ClosedPair X) (e₁ : s.ClosedPairMapsTo (𝟙 X) s₁) (e₃ : s₃.ClosedPairMapsTo (𝟙 X) s)
    (hT : s₁.T = s.T) (hT' : s.T' = s₃.T') (hT3 : s₃.T = s₁.T') (h : s.ClosedPairMapsTo Φ s) (h₁ : s₁.ClosedPairMapsTo Φ s₁)
    (h₃ : s₃.ClosedPairMapsTo Φ s₃) (k₁ : s.ClosedPairMapsTo Φ s₁) (k₃ : s₃.ClosedPairMapsTo Φ s) (N : Λ) (n : ℤ)
    (H3 : ∀ y, localisedCohomologyPullback (Λ := Λ) h₃ n y = y)
    (H1 : ∀ x, ((localisedCohomologyPullback (Λ := Λ) h₁ n - LinearMap.id) ^ 2 * (localisedCohomologyPullback h₁ n - N • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ s₁ n)) x = 0)
    (y : LocallyClosedCohomology Λ s n) : ((localisedCohomologyPullback (Λ := Λ) h n - LinearMap.id) ^ 3 * (localisedCohomologyPullback h n - N • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ s n)) y = 0 := by
  have c1 : ∀ x, localisedCohomologyPullback h n (localisedCohomologyPullback e₁ n x) = localisedCohomologyPullback e₁ n (localisedCohomologyPullback h₁ n x) := fun x => by
    rw [LocalizedActionBijective.localisedCohomologyPullback_trans hL Φ (Category.comp_id Φ) h e₁ k₁, LocalizedActionBijective.localisedCohomologyPullback_trans hL Φ (Category.id_comp Φ) e₁ h₁ k₁]
  have c3 : ∀ y, localisedCohomologyPullback e₃ n (localisedCohomologyPullback h n y) = localisedCohomologyPullback h₃ n (localisedCohomologyPullback e₃ n y) := fun y => by
    rw [LocalizedActionBijective.localisedCohomologyPullback_trans hL Φ (Category.id_comp Φ) e₃ h k₃, LocalizedActionBijective.localisedCohomologyPullback_trans hL Φ (Category.comp_id Φ) h₃ e₃ k₃]
  have z3 : localisedCohomologyPullback e₃ n ((localisedCohomologyPullback (Λ := Λ) h n - LinearMap.id : Module.End Λ (LocallyClosedCohomology Λ s n)) y) = 0 := by
    rw [LinearMap.sub_apply, map_sub, c3, H3, LinearMap.id_apply, sub_self]
  obtain ⟨x, hx⟩ := (LocalizationExactTriple.exact3 s₁ s s₃ e₁ e₃ n hT hT' hT3 _).1 z3
  rw [reorder, Module.End.mul_apply, ← hx, poly_int _ _ _ c1, H1, map_zero]

end SuperspecialLinearAlgebra
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def SuperspecialCubicRelation (Λ : Type) [CommRing Λ] (l : ℕ) : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (l : κ) ≠ 0 → ∀ (N : ℕ) (c : CorrespondenceWithTrace Λ f) (F Φ : X ⟶ X) (S : X ≅ X), c.Img → IsProper c.c₁ → F ≫ f = f → S.hom ≫ f = f →
  Φ = F ≫ F ≫ S.inv → ∀ (hΦf : Φ ≫ f = f) (SS B T' : Set X) (hS : IsClosed SS) (hB : IsClosed B) (hT : IsClosed T'), SS ⊆ B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → (x.1 ≫ Φ) (closedPoint κ) ∈ B) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ T' ↔ (x.1 ≫ Φ) (closedPoint κ) ∈ T') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → y.pt ∈ B) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ B → y.pt ∉ SS → ∃! x' : RationalPointOver₂ f, x'.pt ∈ SS ∧ c.Rel y x') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x') →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q N Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) ∧
      (∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b) →
  ∀ (hU : IsClosed (SS ∪ (B ∩ T')))
    (h : (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU).ClosedPairMapsTo Φ (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)) (n : ℤ)
    (y : LocallyClosedCohomology Λ (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU) n),
    ((localisedCohomologyPullback (Λ := Λ) h n - LinearMap.id) ^ 2 * (localisedCohomologyPullback (Λ := Λ) h n - (N : Λ) • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU) n)) y = 0
namespace SuperspecialFixedSubset
variable {Λ : Type} [CommRing Λ]
theorem fix_sub {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [hg : Good f] (Φ : X ⟶ X)
    (SS : Set X) (hS : IsClosed SS) (hfix : ∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) : SS ⊆ Φ.base ⁻¹' SS := by
  intro p hp
  by_contra hq
  have := hg.lft
  obtain ⟨⟨x, hx0⟩, hx⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed f (Z := SS ∩ (Φ.base ⁻¹' SS)ᶜ) ⟨p, hp, hq⟩
    (hS.isLocallyClosed.inter (hS.preimage Φ.base.hom.continuous).isOpen_compl.isLocallyClosed)
  apply hx.2
  have e : x ≫ Φ = x := hfix ⟨x, hx0⟩ hx.1
  have h1 : (x ≫ Φ) (closedPoint κ) ∈ SS := by rw [e]; exact hx.1
  exact h1
end SuperspecialFixedSubset
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace FixedPointsPullbackIdentity
variable {Λ : Type} [CommRing Λ]

theorem hom_ext_of_rationalPoints {κ : Type} [Field κ] [IsAlgClosed κ] {Z X : SmallScheme₂} (f : X ⟶ Sp κ) [IsSeparated f] (e : Z ⟶ Sp κ)
    [LocallyOfFiniteType e] [IsReduced Z] (u v : Z ⟶ X) (hu : u ≫ f = e) (hv : v ≫ f = e)
    (h : ∀ z : Sp κ ⟶ Z, z ≫ e = 𝟙 _ → z ≫ u = z ≫ v) : u = v := by
  let l := pullback.lift u v (hu.trans hv.symm)
  let p := pullback.snd (pullback.diagonal f) l
  have hsur : Function.Surjective p.base := by
    intro q
    by_contra hq
    have hc : IsClosed (Set.range p.base) := p.isClosedEmbedding.isClosed_range
    obtain ⟨z, hz⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed e (Z := (Set.range p.base)ᶜ) ⟨q, fun ⟨w, hw⟩ => hq ⟨w, hw⟩⟩
      hc.isOpen_compl.isLocallyClosed
    apply hz
    have hl : (z.1 ≫ u) ≫ pullback.diagonal f = z.1 ≫ l := by
      apply pullback.hom_ext
      · simp only [l, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
      · simp only [l, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, h z.1 z.2]
    refine ⟨(pullback.lift (z.1 ≫ u) z.1 hl) (closedPoint κ), ?_⟩
    have e3 : (pullback.lift (z.1 ≫ u) z.1 hl ≫ pullback.snd (pullback.diagonal f) l) (closedPoint κ) =
        z.1 (closedPoint κ) := by rw [pullback.lift_snd]
    exact e3
  have : Surjective p := ⟨hsur⟩
  have := isIso_of_isClosedImmersion_of_surjective p
  have hl : l = inv p ≫ pullback.fst (pullback.diagonal f) l ≫ pullback.diagonal f := by
    rw [pullback.condition, IsIso.inv_hom_id_assoc]
  have e1 : u = l ≫ pullback.fst f f := (pullback.lift_fst _ _ _).symm
  have e2 : v = l ≫ pullback.snd f f := (pullback.lift_snd _ _ _).symm
  rw [e1, e2, hl]; simp

theorem phi_fix (hL : LocalisedArrowFunctoriality Λ) {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [hg : Good f]
    (Φ : X ⟶ X) (hΦ : Φ ≫ f = f) (SS : Set X) (hS : IsClosed SS) (hfix : ∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1)
    (s : ClosedPair X) (hs : ∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → x.pt ∈ SS) (h : s.ClosedPairMapsTo Φ s) (n : ℤ) (y : LocallyClosedCohomology Λ s n) :
    localisedCohomologyPullback h n y = y := by
  have := hg.lft
  have := hg.sep
  obtain ⟨Z, i, hi, hZ, hr⟩ := HeckeCorrespondence.RationalPointReducedLift.red_sub SS hS
  have hiΦ : i ≫ Φ = i := hom_ext_of_rationalPoints f (i ≫ f) (i ≫ Φ) i (by rw [Category.assoc, hΦ]) rfl fun z hz => by
    have hm : (z ≫ i) (closedPoint κ) ∈ SS := by rw [← hr]; exact ⟨z (closedPoint κ), rfl⟩
    have := hfix ⟨z ≫ i, by rw [Category.assoc]; exact hz⟩ hm
    rw [← Category.assoc]; exact this
  have h' : (ClosedPair.pre i s).ClosedPairMapsTo i s := ⟨subset_rfl, subset_rfl⟩
  have hA := hL.2.2.2.2.2.2 f (g := i) h' (fun x hx hx' => by
      obtain ⟨z, hz⟩ := HeckeCorrespondence.RationalPointReducedLift.lift_red i x.1 (by rw [hr]; exact hs x hx hx')
      have hz' : (z ≫ i) (closedPoint κ) = x.pt := by rw [hz]; rfl
      refine ⟨z, ⟨hz, ?_, ?_⟩, fun z' hz'' => (cancel_mono i).1 (hz''.1.trans hz.symm)⟩
      · show (z ≫ i) (closedPoint κ) ∈ s.T
        rw [hz']; exact hx
      · show (z ≫ i) (closedPoint κ) ∉ s.T'
        rw [hz']; exact hx')
    (fun y _ h1 h2 => ⟨h1, h2⟩)
  apply (hA n n (by omega)).1
  show localisedCohomologyPullback h' n (localisedCohomologyPullback h n y) = localisedCohomologyPullback h' n y
  exact LocalizedActionBijective.localisedCohomologyPullback_trans hL i hiΦ h' h h' n y

end FixedPointsPullbackIdentity
theorem superspecialStep_of_cubicRelation {Λ : Type} [CommRing Λ] (l : ℕ) (hL : LocalisedArrowFunctoriality Λ) (hK : SuperspecialCubicRelation Λ l) : L5c Λ l := by
  intro κ _ _ X f _ hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 h n y
  have hU : IsClosed (SS ∪ (B ∩ T')) := hS.union (hB.inter hT)
  have hSS := SuperspecialFixedSubset.fix_sub f Φ SS hS h1
  have hBT : B ∩ T' ⊆ Φ.base ⁻¹' (B ∩ T') := h.2
  have hBB : B ⊆ Φ.base ⁻¹' B := h.1
  let s₁ : ClosedPair X := ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU
  let s₃ : ClosedPair X := ClosedPair.mk (SS ∪ (B ∩ T')) (B ∩ T') hU (hB.inter hT)
  have hsub : SS ∪ (B ∩ T') ⊆ B := Set.union_subset hSB Set.inter_subset_left
  have h₁ : s₁.ClosedPairMapsTo Φ s₁ := ⟨hBB, Set.union_subset_union hSS hBT⟩
  have h₃ : s₃.ClosedPairMapsTo Φ s₃ := ⟨Set.union_subset_union hSS hBT, hBT⟩
  have k₁ : (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)).ClosedPairMapsTo Φ s₁ := ⟨hBB, fun p hp => Or.inr (hBT hp)⟩
  have k₃ : s₃.ClosedPairMapsTo Φ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) := ⟨fun p hp => hBB (hsub hp), hBT⟩
  have e₁ : (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)).ClosedPairMapsTo (𝟙 X) s₁ := ⟨fun p hp => hp, fun p hp => Or.inr hp⟩
  have e₃ : s₃.ClosedPairMapsTo (𝟙 X) (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) := ⟨fun p hp => hsub hp, fun p hp => hp⟩
  exact SuperspecialLinearAlgebra.core hL Φ _ s₁ s₃ e₁ e₃ rfl rfl rfl h h₁ h₃ k₁ k₃ (N : Λ) n
    (FixedPointsPullbackIdentity.phi_fix hL f Φ hΦf SS hS h1 s₃ (fun x hx hx' => hx.resolve_right hx') h₃ n)
    (hK f hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 hU h₁ n) y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def SuperspecialFiniteCover (Λ : Type) [CommRing Λ] (l : ℕ) : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (l : κ) ≠ 0 → ∀ (N : ℕ) (c : CorrespondenceWithTrace Λ f) (F Φ : X ⟶ X) (S : X ≅ X), c.Img → IsProper c.c₁ → F ≫ f = f → S.hom ≫ f = f →
  Φ = F ≫ F ≫ S.inv → ∀ (hΦf : Φ ≫ f = f) (SS B T' : Set X) (hS : IsClosed SS) (hB : IsClosed B) (hT : IsClosed T'), SS ⊆ B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → (x.1 ≫ Φ) (closedPoint κ) ∈ B) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ T' ↔ (x.1 ≫ Φ) (closedPoint κ) ∈ T') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → y.pt ∈ B) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ B → y.pt ∉ SS → ∃! x' : RationalPointOver₂ f, x'.pt ∈ SS ∧ c.Rel y x') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x') →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q N Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) ∧
      (∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b) →
  ∀ (hU : IsClosed (SS ∪ (B ∩ T'))), ∃ (W : SmallScheme₂) (b : W ⟶ X) (_ : IsIntegralHom b) (Ψ : W ⟶ W)
    (_ : Ψ ≫ b = b ≫ Φ) (hW : (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)).ClosedPairMapsTo Ψ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU))),
    (∀ x : RationalPointOver₂ f, x.pt ∈ B → x.pt ∉ SS ∪ (B ∩ T') → ∃! y : Sp κ ⟶ W, y ≫ b = x.1 ∧
      y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)).T ∧ y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)).T') ∧
    (∀ y : Sp κ ⟶ W, y ≫ b ≫ f = 𝟙 _ → y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)).T →
      y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)).T' → (y ≫ b) (closedPoint κ) ∈ B ∧ (y ≫ b) (closedPoint κ) ∉ SS ∪ (B ∩ T')) ∧
    ∀ (n : ℤ) (w : LocallyClosedCohomology Λ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)) n),
      ((localisedCohomologyPullback (Λ := Λ) hW n - LinearMap.id) ^ 2 * (localisedCohomologyPullback (Λ := Λ) hW n - (N : Λ) • LinearMap.id) :
        Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.pre b (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)) n)) w = 0
namespace SuperspecialTransfer
variable {Λ : Type} [CommRing Λ]
theorem transfer (hL : LocalisedArrowFunctoriality Λ) {κ : Type} [Field κ] [IsAlgClosed κ] {X W : SmallScheme₂} (f : X ⟶ Sp κ)
    [LocallyOfFiniteType f] (b : W ⟶ X) [IsIntegralHom b] (Φ : X ⟶ X) (Ψ : W ⟶ W) (hc : Ψ ≫ b = b ≫ Φ) (s : ClosedPair X)
    (c1 : ∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∉ s.T' → ∃! y : Sp κ ⟶ W, y ≫ b = x.1 ∧ y (closedPoint κ) ∈ (ClosedPair.pre b s).T ∧
      y (closedPoint κ) ∉ (ClosedPair.pre b s).T')
    (c2 : ∀ y : Sp κ ⟶ W, y ≫ b ≫ f = 𝟙 _ → y (closedPoint κ) ∈ (ClosedPair.pre b s).T → y (closedPoint κ) ∉ (ClosedPair.pre b s).T' →
      (y ≫ b) (closedPoint κ) ∈ s.T ∧ (y ≫ b) (closedPoint κ) ∉ s.T')
    (h : s.ClosedPairMapsTo Φ s) (hW : (ClosedPair.pre b s).ClosedPairMapsTo Ψ (ClosedPair.pre b s)) (N : Λ) (n : ℤ)
    (H : ∀ w, ((localisedCohomologyPullback (Λ := Λ) hW n - LinearMap.id) ^ 2 * (localisedCohomologyPullback hW n - N • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.pre b s) n)) w = 0) (y : LocallyClosedCohomology Λ s n) :
    ((localisedCohomologyPullback (Λ := Λ) h n - LinearMap.id) ^ 2 * (localisedCohomologyPullback h n - N • LinearMap.id) : Module.End Λ (LocallyClosedCohomology Λ s n)) y = 0 := by
  have h' : (ClosedPair.pre b s).ClosedPairMapsTo b s := ⟨subset_rfl, subset_rfl⟩
  have h'' : (ClosedPair.pre b s).ClosedPairMapsTo (b ≫ Φ) s := ⟨fun p hp => h.1 hp, fun p hp => h.2 hp⟩
  have hr : ∀ x, localisedCohomologyPullback hW n (localisedCohomologyPullback h' n x) = localisedCohomologyPullback h' n (localisedCohomologyPullback h n x) := fun x => by
    rw [LocalizedActionBijective.localisedCohomologyPullback_trans hL (b ≫ Φ) hc hW h' h'', LocalizedActionBijective.localisedCohomologyPullback_trans hL (b ≫ Φ) rfl h' h h'']
  have hA := hL.2.2.2.2.2.2 f (g := b) h' c1 c2
  apply (hA n n (by omega)).1
  show localisedCohomologyPullback h' n _ = localisedCohomologyPullback h' n 0
  rw [map_zero, ← SuperspecialLinearAlgebra.poly_int _ _ _ hr, H]
end SuperspecialTransfer
theorem superspecialCubicRelation_of {Λ : Type} [CommRing Λ] (l : ℕ) (hL : LocalisedArrowFunctoriality Λ) (hW : SuperspecialFiniteCover Λ l) : SuperspecialCubicRelation Λ l := by
  intro κ _ _ X f hg hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 hU h n y
  obtain ⟨W, b, _, Ψ, hc, hW', c1, c2, H⟩ :=
    hW f hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 hU
  have := hg.lft
  exact SuperspecialTransfer.transfer hL f b Φ Ψ hc _ c1 c2 h hW' (N : Λ) n (H n) y
theorem superspecialStep_of_finiteCover {Λ : Type} [CommRing Λ] (l : ℕ) (hL : LocalisedArrowFunctoriality Λ) (hW : SuperspecialFiniteCover Λ l) : L5c Λ l :=
  superspecialStep_of_cubicRelation l hL (superspecialCubicRelation_of l hL hW)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def SuperspecialStepFiniteFibres (Λ : Type) [CommRing Λ] (l : ℕ) : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (l : κ) ≠ 0 → ∀ (N : ℕ) (c : CorrespondenceWithTrace Λ f) (F Φ : X ⟶ X) (S : X ≅ X), c.Img → IsProper c.c₁ → F ≫ f = f → S.hom ≫ f = f →
  Φ = F ≫ F ≫ S.inv → ∀ (hΦf : Φ ≫ f = f) (SS B T' : Set X) (hS : IsClosed SS) (hB : IsClosed B) (hT : IsClosed T'), SS ⊆ B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → (x.1 ≫ Φ) (closedPoint κ) ∈ B) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ T' ↔ (x.1 ≫ Φ) (closedPoint κ) ∈ T') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → y.pt ∈ B) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ B → y.pt ∉ SS → ∃! x' : RationalPointOver₂ f, x'.pt ∈ SS ∧ c.Rel y x') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x') →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q N Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) ∧
      (∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ SS → {x' : RationalPointOver₂ f | x'.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  0 < N →
  ∀ (h : (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)).ClosedPairMapsTo Φ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT))) (n : ℤ)
    (y : LocallyClosedCohomology Λ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) n),
    ((localisedCohomologyPullback (Λ := Λ) h n - LinearMap.id) ^ 3 * (localisedCohomologyPullback (Λ := Λ) h n - (N : Λ) • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) n)) y = 0
def SuperspecialReducedRelation (Λ : Type) [CommRing Λ] (l : ℕ) : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (l : κ) ≠ 0 → ∀ (N : ℕ) (c : CorrespondenceWithTrace Λ f) (F Φ : X ⟶ X) (S : X ≅ X), c.Img → IsProper c.c₁ → F ≫ f = f → S.hom ≫ f = f →
  Φ = F ≫ F ≫ S.inv → ∀ (hΦf : Φ ≫ f = f) (SS B T' : Set X) (hS : IsClosed SS) (hB : IsClosed B) (hT : IsClosed T'), SS ⊆ B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → (x.1 ≫ Φ) (closedPoint κ) ∈ B) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ T' ↔ (x.1 ≫ Φ) (closedPoint κ) ∈ T') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → y.pt ∈ B) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ B → y.pt ∉ SS → ∃! x' : RationalPointOver₂ f, x'.pt ∈ SS ∧ c.Rel y x') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x') →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q N Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) ∧
      (∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ SS → {x' : RationalPointOver₂ f | x'.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  0 < N →
  ∀ (hU : IsClosed (SS ∪ (B ∩ T'))) (W : SmallScheme₂) (i : W ⟶ c.C) [IsClosedImmersion i] [IsReduced W],
    Set.range i = c.c₂.base ⁻¹' SS → ∀ (Ψ : W ⟶ W), Ψ ≫ i ≫ c.c₁ = i ≫ c.c₁ ≫ Φ → Ψ ≫ i ≫ c.c₂ = i ≫ c.c₂ →
    ∀ (hW : (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)).ClosedPairMapsTo Ψ (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU))) (n : ℤ)
      (w : LocallyClosedCohomology Λ (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)) n),
      ((localisedCohomologyPullback (Λ := Λ) hW n - LinearMap.id) ^ 2 * (localisedCohomologyPullback (Λ := Λ) hW n - (N : Λ) • LinearMap.id) :
        Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU)) n)) w = 0
def ProperQuasiFiniteIntegral : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {W X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
  (b : W ⟶ X) [IsProper b], (∀ x : RationalPointOver₂ f, {y : Sp κ ⟶ W | y ≫ b = x.1}.Finite) → IsIntegralHom b
namespace SuperspecialEndomorphismLift
variable {Λ : Type} [CommRing Λ]
theorem exists_lift_closedImmersion_of_rationalPoints {κ : Type} [Field κ] [IsAlgClosed κ] {Z V Y : SmallScheme₂} (e : Z ⟶ Sp κ) [LocallyOfFiniteType e]
    [IsReduced Z] (j : Y ⟶ V) [IsClosedImmersion j] (g : Z ⟶ V)
    (hg : ∀ z : Sp κ ⟶ Z, z ≫ e = 𝟙 _ → (z ≫ g) (closedPoint κ) ∈ Set.range j) : ∃ t : Z ⟶ Y, t ≫ j = g := by
  let p := pullback.snd j g
  have hsur : Function.Surjective p.base := by
    intro q
    by_contra hq
    have hc : IsClosed (Set.range p.base) := p.isClosedEmbedding.isClosed_range
    obtain ⟨⟨z, hz0⟩, hz⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed e (Z := (Set.range p.base)ᶜ) ⟨q, fun ⟨w, hw⟩ => hq ⟨w, hw⟩⟩
      hc.isOpen_compl.isLocallyClosed
    apply hz
    obtain ⟨w, hw⟩ := HeckeCorrespondence.RationalPointReducedLift.lift_red j (z ≫ g) (hg z hz0)
    refine ⟨(pullback.lift w z hw) (closedPoint κ), ?_⟩
    have e3 : (pullback.lift w z hw ≫ pullback.snd j g) (closedPoint κ) = z (closedPoint κ) := by
      rw [pullback.lift_snd]
    exact e3
  have : Surjective p := ⟨hsur⟩
  have := isIso_of_isClosedImmersion_of_surjective p
  exact ⟨inv p ≫ pullback.fst j g, by rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

theorem exists_psi {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) (hI : c.Img)
    (Φ : X ⟶ X) (hΦf : Φ ≫ f = f) (SS : Set X)
    (h7 : ∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x')
    {W : SmallScheme₂} (i : W ⟶ c.C) [IsClosedImmersion i] [IsReduced W] [LocallyOfFiniteType (i ≫ c.c₁ ≫ f)]
    (hr : Set.range i = c.c₂.base ⁻¹' SS) :
    ∃ Ψ : W ⟶ W, Ψ ≫ i ≫ c.c₁ = i ≫ c.c₁ ≫ Φ ∧ Ψ ≫ i ≫ c.c₂ = i ≫ c.c₂ := by
  have : IsClosedImmersion (pullback.lift c.c₁ c.c₂ c.ov) := hI
  have eq : (i ≫ c.c₁ ≫ Φ) ≫ f = (i ≫ c.c₂) ≫ f := by simp only [Category.assoc, hΦf, c.ov]
  have hS : ∀ z : Sp κ ⟶ W, (z ≫ i ≫ c.c₂) (closedPoint κ) ∈ SS := fun z => by
    have : (z ≫ i) (closedPoint κ) ∈ Set.range i := ⟨z (closedPoint κ), rfl⟩
    rw [hr] at this
    exact this
  obtain ⟨t, ht⟩ := SuperspecialEndomorphismLift.exists_lift_closedImmersion_of_rationalPoints (i ≫ c.c₁ ≫ f) (pullback.lift c.c₁ c.c₂ c.ov) (pullback.lift _ _ eq)
    fun z hz => by
      have hy : (z ≫ i ≫ c.c₁) ≫ f = 𝟙 _ := by simpa only [Category.assoc] using hz
      have hx : (z ≫ i ≫ c.c₂) ≫ f = 𝟙 _ := by simpa only [Category.assoc, c.ov] using hz
      obtain ⟨z₂, hz1, hz2⟩ := h7 ⟨_, hy⟩ ⟨_, hx⟩ ⟨z ≫ i, by simp, by simp⟩ (hS z)
      refine ⟨z₂ (closedPoint κ), ?_⟩
      have e2 : z₂ ≫ pullback.lift c.c₁ c.c₂ c.ov = z ≫ pullback.lift _ _ eq := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst]; exact hz1
        · simp only [Category.assoc, pullback.lift_snd]; exact hz2
      have e3 : (z₂ ≫ pullback.lift c.c₁ c.c₂ c.ov) (closedPoint κ) = (z ≫ pullback.lift _ _ eq) (closedPoint κ) := by
        rw [e2]
      exact e3
  have t1 : t ≫ c.c₁ = i ≫ c.c₁ ≫ Φ := by
    have := congrArg (· ≫ pullback.fst f f) ht
    simpa only [Category.assoc, pullback.lift_fst] using this
  have t2 : t ≫ c.c₂ = i ≫ c.c₂ := by
    have := congrArg (· ≫ pullback.snd f f) ht
    simpa only [Category.assoc, pullback.lift_snd] using this
  obtain ⟨Ψ, hΨ⟩ := SuperspecialEndomorphismLift.exists_lift_closedImmersion_of_rationalPoints (i ≫ c.c₁ ≫ f) i t fun z _ => by
    rw [hr]
    have : (z ≫ t ≫ c.c₂) (closedPoint κ) ∈ SS := by rw [t2]; exact hS z
    exact this
  exact ⟨Ψ, by rw [← Category.assoc, hΨ, t1], by rw [← Category.assoc, hΨ, t2]⟩
end SuperspecialEndomorphismLift
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
theorem superspecialStepFiniteFibres_of_reducedRelation {Λ : Type} [CommRing Λ] (l : ℕ) (hL : LocalisedArrowFunctoriality Λ) (hV : SuperspecialReducedRelation Λ l) (hQ : ProperQuasiFiniteIntegral) : SuperspecialStepFiniteFibres Λ l := by
  intro κ _ _ X f hg hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hN0 h n y
  have := hg.lft
  have : IsProper c.c₁ := hP
  have : IsClosedImmersion (pullback.lift c.c₁ c.c₂ c.ov) := hI
  have hU : IsClosed (SS ∪ (B ∩ T')) := hS.union (hB.inter hT)
  obtain ⟨W, i, hi, hWr, hr⟩ := HeckeCorrespondence.RationalPointReducedLift.red_sub _ (hS.preimage c.c₂.base.hom.continuous)
  have := hi
  have := hWr
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := SuperspecialEndomorphismLift.exists_psi c hI Φ hΦf SS h7 i hr
  have hSW : ∀ z : Sp κ ⟶ W, (z ≫ i ≫ c.c₂) (closedPoint κ) ∈ SS := fun z => by
    have : (z ≫ i) (closedPoint κ) ∈ Set.range i := ⟨z (closedPoint κ), rfl⟩
    rw [hr] at this
    exact this
  have inj : ∀ u v : Sp κ ⟶ W, u ≫ i ≫ c.c₁ = v ≫ i ≫ c.c₁ → u ≫ i ≫ c.c₂ = v ≫ i ≫ c.c₂ → u = v := by
    intro u v e1 e2
    apply (cancel_mono i).1
    apply (cancel_mono (pullback.lift c.c₁ c.c₂ c.ov)).1
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst] using e1
    · simpa only [Category.assoc, pullback.lift_snd] using e2
  have kp2 : ∀ (x : RationalPointOver₂ f) (u : Sp κ ⟶ W), u ≫ i ≫ c.c₁ = x.1 → (u ≫ i ≫ c.c₂) ≫ f = 𝟙 _ := fun x u hu => by
    rw [Category.assoc, Category.assoc, ← c.ov, ← Category.assoc u, ← Category.assoc, Category.assoc u, hu, x.2]
  have fib : ∀ x : RationalPointOver₂ f, {u : Sp κ ⟶ W | u ≫ i ≫ c.c₁ = x.1}.Finite := fun x => by
    have hF' : {x' : RationalPointOver₂ f | x'.pt ∈ SS ∧ c.Rel x x'}.Finite := by
      by_cases hx : x.pt ∈ SS
      · exact h10 x hx
      by_cases hxB : x.pt ∈ B
      · obtain ⟨x0, -, u0⟩ := h6 x hxB hx
        exact (Set.finite_singleton x0).subset fun x' hx' => u0 x' hx'
      · exact Set.finite_empty.subset fun x' hx' => hxB (h5 x x' hx'.2 hx'.1)
    refine Set.Finite.of_finite_image ((hF'.image fun x' => x'.1).subset ?_) fun u hu v hv e =>
      inj u v (hu.trans hv.symm) e
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u ≫ i ≫ c.c₂, kp2 x u hu⟩, ⟨hSW u, u ≫ i, by rw [Category.assoc]; exact hu, by rw [Category.assoc]⟩, rfl⟩
  have : IsIntegralHom (i ≫ c.c₁) := hQ f (i ≫ c.c₁) fib
  have hSS := SuperspecialFixedSubset.fix_sub f Φ SS hS h1
  have hBT : B ∩ T' ⊆ Φ.base ⁻¹' (B ∩ T') := h.2
  have hBB : B ⊆ Φ.base ⁻¹' B := h.1
  let s₁ : ClosedPair X := ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU
  let s₃ : ClosedPair X := ClosedPair.mk (SS ∪ (B ∩ T')) (B ∩ T') hU (hB.inter hT)
  have hsub : SS ∪ (B ∩ T') ⊆ B := Set.union_subset hSB Set.inter_subset_left
  have h₁ : s₁.ClosedPairMapsTo Φ s₁ := ⟨hBB, Set.union_subset_union hSS hBT⟩
  have h₃ : s₃.ClosedPairMapsTo Φ s₃ := ⟨Set.union_subset_union hSS hBT, hBT⟩
  have k₁ : (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)).ClosedPairMapsTo Φ s₁ := ⟨hBB, fun p hp => Or.inr (hBT hp)⟩
  have k₃ : s₃.ClosedPairMapsTo Φ (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) := ⟨fun p hp => hBB (hsub hp), hBT⟩
  have e₁ : (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)).ClosedPairMapsTo (𝟙 X) s₁ := ⟨fun p hp => hp, fun p hp => Or.inr hp⟩
  have e₃ : s₃.ClosedPairMapsTo (𝟙 X) (ClosedPair.mk B (B ∩ T') hB (hB.inter hT)) := ⟨fun p hp => hsub hp, fun p hp => hp⟩
  have hc : Ψ ≫ i ≫ c.c₁ = (i ≫ c.c₁) ≫ Φ := by rw [hΨ1, Category.assoc]
  have hW : (ClosedPair.pre (i ≫ c.c₁) s₁).ClosedPairMapsTo Ψ (ClosedPair.pre (i ≫ c.c₁) s₁) := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · have : (Ψ ≫ i ≫ c.c₁) p ∈ B := by rw [hc]; exact h₁.1 hp
      exact this
    · have : (Ψ ≫ i ≫ c.c₁) p ∈ SS ∪ (B ∩ T') := by rw [hc]; exact h₁.2 hp
      exact this
  have c1 : ∀ x : RationalPointOver₂ f, x.pt ∈ s₁.T → x.pt ∉ s₁.T' → ∃! u : Sp κ ⟶ W, u ≫ i ≫ c.c₁ = x.1 ∧
      u (closedPoint κ) ∈ (ClosedPair.pre (i ≫ c.c₁) s₁).T ∧ u (closedPoint κ) ∉ (ClosedPair.pre (i ≫ c.c₁) s₁).T' := by
    intro x hxB hxn
    obtain ⟨x', ⟨hx'S, z, hz1, hz2⟩, u0⟩ := h6 x hxB fun h' => hxn (Or.inl h')
    have hzr : z (closedPoint κ) ∈ Set.range i := by
      rw [hr]
      have : (z ≫ c.c₂) (closedPoint κ) ∈ SS := by rw [hz2]; exact hx'S
      exact this
    obtain ⟨y0, hy0⟩ := HeckeCorrespondence.RationalPointReducedLift.lift_red i z hzr
    have hb : y0 ≫ i ≫ c.c₁ = x.1 := by rw [← Category.assoc, hy0, hz1]
    have hpt : (y0 ≫ i ≫ c.c₁) (closedPoint κ) = x.pt := by rw [hb]; rfl
    refine ⟨y0, ⟨hb, ?_, ?_⟩, fun u ⟨hu, _, _⟩ => ?_⟩
    · show (y0 ≫ i ≫ c.c₁) (closedPoint κ) ∈ B
      rw [hpt]; exact hxB
    · show (y0 ≫ i ≫ c.c₁) (closedPoint κ) ∉ SS ∪ (B ∩ T')
      rw [hpt]; exact hxn
    · have e := u0 ⟨u ≫ i ≫ c.c₂, kp2 x u hu⟩ ⟨hSW u, u ≫ i, by rw [Category.assoc]; exact hu, by rw [Category.assoc]⟩
      exact inj u y0 (hu.trans hb.symm) ((congrArg Subtype.val e).trans (by rw [← hz2, ← hy0, Category.assoc]))
  have H := hV f hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hN0 hU W i hr Ψ
    hΨ1 hΨ2 hW
  exact SuperspecialLinearAlgebra.core hL Φ _ s₁ s₃ e₁ e₃ rfl rfl rfl h h₁ h₃ k₁ k₃ (N : Λ) n
    (FixedPointsPullbackIdentity.phi_fix hL f Φ hΦf SS hS h1 s₃ (fun x hx hx' => hx.resolve_right hx') h₃ n)
    (SuperspecialTransfer.transfer hL f (i ≫ c.c₁) Φ Ψ hc s₁ c1 (fun _ _ h1 h2 => ⟨h1, h2⟩) h₁ hW (N : Λ) n (H n)) y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def FibNil (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {W X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (a : W ⟶ X) [IsProper a], UniversalPushforwardBaseChange Λ a → ∀ (Ψ : W ⟶ W) (ha : Ψ ≫ a = a) (s : ClosedPair W) (hs : s.ClosedPairMapsTo Ψ s) (N : Λ),
  (∀ (x' : RationalPointOver₂ f) (h' : (ClosedPair.pre (pullback.fst a x'.1) s).ClosedPairMapsTo (pullback.map a x'.1 a x'.1 Ψ (𝟙 _) (𝟙 _) (by rw [Category.comp_id, ha]) (by rw [Category.id_comp, Category.comp_id]))
      (ClosedPair.pre (pullback.fst a x'.1) s)) (j : ℤ) (w : LocallyClosedCohomology Λ (ClosedPair.pre (pullback.fst a x'.1) s) j),
    (j = 0 ∨ j = 1 → localisedCohomologyPullback h' j w = w) ∧ (j = 2 → localisedCohomologyPullback h' j w = N • w) ∧ (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 → w = 0)) →
  ∀ (n : ℤ) (w : LocallyClosedCohomology Λ s n), ((localisedCohomologyPullback (Λ := Λ) hs n - LinearMap.id) ^ 2 * (localisedCohomologyPullback (Λ := Λ) hs n - N • LinearMap.id) :
    Module.End Λ (LocallyClosedCohomology Λ s n)) w = 0
def SuperspecialFibreCondition (Λ : Type) [CommRing Λ] (l : ℕ) : Prop :=
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f],
  (l : κ) ≠ 0 → ∀ (N : ℕ) (c : CorrespondenceWithTrace Λ f) (F Φ : X ⟶ X) (S : X ≅ X), c.Img → IsProper c.c₁ → F ≫ f = f → S.hom ≫ f = f →
  Φ = F ≫ F ≫ S.inv → ∀ (hΦf : Φ ≫ f = f) (SS B T' : Set X) (hS : IsClosed SS) (hB : IsClosed B) (hT : IsClosed T'), SS ⊆ B →
  (∀ x : RationalPointOver₂ f, x.pt ∈ SS → x.1 ≫ Φ = x.1) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ B → (x.1 ≫ Φ) (closedPoint κ) ∈ B) →
  (∀ x : RationalPointOver₂ f, x.pt ∈ T' ↔ (x.1 ≫ Φ) (closedPoint κ) ∈ T') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → y.pt ∈ B) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ B → y.pt ∉ SS → ∃! x' : RationalPointOver₂ f, x'.pt ∈ SS ∧ c.Rel y x') →
  (∀ y x' : RationalPointOver₂ f, c.Rel y x' → x'.pt ∈ SS → c.Rel ⟨y.1 ≫ Φ, by rw [Category.assoc, hΦf, y.2]⟩ x') →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  (∀ x' : RationalPointOver₂ f, x'.pt ∈ SS → (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) ∨
    ∃ (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (G : SmallScheme₂) (a : G ⟶ X) (b : G ⟶ Q.P) (h : a ≫ f = b ≫ Q.p),
      IsFrobeniusOnProjectiveLine Q N Fr ∧ IsClosedImmersion (pullback.lift a b h) ∧ IsReduced G ∧
      (∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) ∧
      (∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1) ∧
      (∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) ∧
      (∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z') ∧
      ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b) →
  (∀ y : RationalPointOver₂ f, y.pt ∈ SS → {x' : RationalPointOver₂ f | x'.pt ∈ SS ∧ c.Rel y x'}.Finite) →
  0 < N →
  ∀ (hU : IsClosed (SS ∪ (B ∩ T'))) (W : SmallScheme₂) (i : W ⟶ c.C) [IsClosedImmersion i] [IsReduced W],
    Set.range i = c.c₂.base ⁻¹' SS → ∀ (Ψ : W ⟶ W), Ψ ≫ i ≫ c.c₁ = i ≫ c.c₁ ≫ Φ → ∀ (hΨ : Ψ ≫ i ≫ c.c₂ = i ≫ c.c₂)
    (x' : RationalPointOver₂ f), x'.pt ∈ SS → x'.pt ∉ T' → ¬ (∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS) →
    ∀ (h' : (ClosedPair.pre (pullback.fst (i ≫ c.c₂) x'.1) (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU))).ClosedPairMapsTo
      (pullback.map (i ≫ c.c₂) x'.1 (i ≫ c.c₂) x'.1 Ψ (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hΨ]) (by rw [Category.id_comp, Category.comp_id])) (ClosedPair.pre (pullback.fst (i ≫ c.c₂) x'.1) (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU))))
    (j : ℤ) (w : LocallyClosedCohomology Λ (ClosedPair.pre (pullback.fst (i ≫ c.c₂) x'.1) (ClosedPair.pre (i ≫ c.c₁) (ClosedPair.mk B (SS ∪ (B ∩ T')) hB hU))) j),
    (j = 0 ∨ j = 1 → localisedCohomologyPullback h' j w = w) ∧ (j = 2 → localisedCohomologyPullback h' j w = (N : Λ) • w) ∧ (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 → w = 0)
namespace EmptyStratumVanishing
variable {Λ : Type} [CommRing Λ]
theorem locallyClosedCohomology_eq_zero_of_rationalPoints (hL : LocalisedArrowFunctoriality Λ) {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
    (s : ClosedPair X) (hs : ∀ x : RationalPointOver₂ f, x.pt ∈ s.T → x.pt ∈ s.T') (n : ℤ) (w : LocallyClosedCohomology Λ s n) : w = 0 := by
  let s₀ : ClosedPair X := ⟨s.T, s.T, s.cT, s.cT⟩
  have hsub : s.T ⊆ s.T' := by
    intro p hp
    by_contra hq
    obtain ⟨⟨x, hx0⟩, hx⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed f (Z := s.T ∩ s.T'ᶜ) ⟨p, hp, hq⟩
      (s.cT.isLocallyClosed.inter s.cT'.isOpen_compl.isLocallyClosed)
    exact hx.2 (hs ⟨x, hx0⟩ hx.1)
  have e : s₀.ClosedPairMapsTo (𝟙 X) s := ⟨fun p hp => hp, fun p hp => hsub hp⟩
  have hA := hL.2.2.2.2.2.2 f (g := 𝟙 X) e (fun x hx hx' => absurd (hs x hx) hx') (fun _ _ h1 h2 => absurd h1 h2)
  have e0 : s₀.ClosedPairMapsTo (𝟙 X) s₀ := ⟨subset_rfl, subset_rfl⟩
  have hid : ∀ v : LocallyClosedCohomology Λ s₀ n, localisedCohomologyPullback e0 n v = v := fun v => by
    rw [LocalizationExactTriple.localisedCohomologyPullback_eq_comp, hL.2.1 s₀ (done Λ X)]; exact DerivedArrowOver.id_comp v
  have z0 : ∀ v : LocallyClosedCohomology Λ s₀ n, v = 0 := fun v => by
    have := LocalizationExactTriple.exact3 s₀ s₀ s₀ e0 e0 n rfl rfl rfl v
    rw [hid] at this
    exact this.2 ⟨v, hid v⟩
  apply (hA n n (by omega)).1
  show localisedCohomologyPullback e n w = localisedCohomologyPullback e n 0
  rw [map_zero]; exact z0 _
end EmptyStratumVanishing
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
theorem superspecialReducedRelation_of {Λ : Type} [CommRing Λ] (l : ℕ) (hL : LocalisedArrowFunctoriality Λ) (hN : FibNil Λ) (hG : SuperspecialFibreCondition Λ l) : SuperspecialReducedRelation Λ l := by
  intro κ _ _ X f hg hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hN0 hU W i _ _ hr
    Ψ hΨ1 hΨ2 hW n w
  have := hg.lft
  have hp : UniversalPushforwardBaseChange Λ (i ≫ c.c₂) := UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral i) c.pbc
  have hSW : ∀ z : Sp κ ⟶ W, (z ≫ i ≫ c.c₂) (closedPoint κ) ∈ SS := fun z => by
    have : (z ≫ i) (closedPoint κ) ∈ Set.range i := ⟨z (closedPoint κ), rfl⟩
    rw [hr] at this
    exact this
  refine hN f (i ≫ c.c₂) hp Ψ hΨ2 _ hW (N : Λ) (fun x' h' j v => ?_) n w
  have van : (∀ u : Sp κ ⟶ W, u ≫ i ≫ c.c₂ = x'.1 → (u ≫ i ≫ c.c₁) (closedPoint κ) ∈ SS ∪ (B ∩ T')) → v = 0 :=
    fun H => EmptyStratumVanishing.locallyClosedCohomology_eq_zero_of_rationalPoints hL (pullback.snd (i ≫ c.c₂) x'.1) _ (fun z _ => by
      have hu : (z.1 ≫ pullback.fst (i ≫ c.c₂) x'.1) ≫ i ≫ c.c₂ = x'.1 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, z.2, Category.id_comp]
      exact H _ hu) j v
  have triv : v = 0 → (j = 0 ∨ j = 1 → localisedCohomologyPullback h' j v = v) ∧ (j = 2 → localisedCohomologyPullback h' j v = (N : Λ) • v) ∧
      (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 → v = 0) := by
    rintro rfl
    exact ⟨fun _ => map_zero _, fun _ => by rw [map_zero, smul_zero], fun _ => rfl⟩
  have kpy : ∀ u : Sp κ ⟶ W, u ≫ i ≫ c.c₂ = x'.1 → (u ≫ i ≫ c.c₁) ≫ f = 𝟙 _ := fun u hu => by
    have e : (u ≫ i ≫ c.c₁) ≫ f = (u ≫ i ≫ c.c₂) ≫ f := by simp only [Category.assoc, c.ov]
    rw [e, hu, x'.2]
  have rel : ∀ u hu, c.Rel ⟨u ≫ i ≫ c.c₁, kpy u hu⟩ x' := fun u hu =>
    ⟨u ≫ i, by rw [Category.assoc], by rw [Category.assoc]; exact hu⟩
  by_cases hx : x'.pt ∈ SS
  · by_cases hxT : x'.pt ∈ T'
    · exact triv (van fun u hu => Or.inr ⟨h5 _ x' (rel u hu) hx, (h4 _ x' (rel u hu)).2 hxT⟩)
    · by_cases hall : ∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS
      · exact triv (van fun u hu => Or.inl (hall _ (rel u hu)))
      · exact hG f hl N c F Φ S hI hP hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hN0 hU W i hr
          Ψ hΨ1 hΨ2 x' hx hxT hall h' j v
  · exact triv (van fun u hu => absurd (by have := hSW u; rw [hu] at this; exact this) hx)
theorem superspecialStepFiniteFibres_of_fibreCondition {Λ : Type} [CommRing Λ] (l : ℕ) (hL : LocalisedArrowFunctoriality Λ) (hN : FibNil Λ) (hG : SuperspecialFibreCondition Λ l)
    (hQ : ProperQuasiFiniteIntegral) : SuperspecialStepFiniteFibres Λ l :=
  superspecialStepFiniteFibres_of_reducedRelation l hL (superspecialReducedRelation_of l hL hN hG) hQ
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace SuperspecialFibreEigenvalue
variable {Λ : Type} [CommRing Λ]
theorem fib_eig (hL : LocalisedArrowFunctoriality Λ) {κ : Type} [Field κ] [IsAlgClosed κ] {Fb G : SmallScheme₂} (fb : Fb ⟶ Sp κ)
    [LocallyOfFiniteType fb] (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) (g : G ⟶ Fb) [IsIntegralHom g] (b : G ⟶ Q.P)
    [IsIntegralHom b] (ΨF : Fb ⟶ Fb) (ΨG : G ⟶ G) (hg : ΨG ≫ g = g ≫ ΨF) (hb : ΨG ≫ b = b ≫ Fr) (E : Set Q.P)
    (hE : IsClosed E) (s : ClosedPair Fb) (hs : s.ClosedPairMapsTo ΨF s) (hFr : (ClosedPair.co E hE).ClosedPairMapsTo Fr (ClosedPair.co E hE))
    (hgs : (ClosedPair.pre b (ClosedPair.co E hE)).ClosedPairMapsTo g s)
    (c1 : ∀ x : RationalPointOver₂ fb, x.pt ∈ s.T → x.pt ∉ s.T' → ∃! y : Sp κ ⟶ G, y ≫ g = x.1 ∧
      y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.co E hE)).T ∧ y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.co E hE)).T')
    (c2 : ∀ y : Sp κ ⟶ G, y ≫ g ≫ fb = 𝟙 _ → y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.co E hE)).T →
      y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.co E hE)).T' → (y ≫ g) (closedPoint κ) ∈ s.T ∧ (y ≫ g) (closedPoint κ) ∉ s.T')
    (d1 : ∀ x : RationalPointOver₂ Q.p, x.pt ∈ (ClosedPair.co E hE).T → x.pt ∉ (ClosedPair.co E hE).T' → ∃! y : Sp κ ⟶ G, y ≫ b = x.1 ∧
      y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.co E hE)).T ∧ y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.co E hE)).T')
    (j : ℤ) (w : LocallyClosedCohomology Λ s j) :
    (∀ c : Λ, (∀ v : LocallyClosedCohomology Λ (ClosedPair.co E hE) j, localisedCohomologyPullback hFr j v = c • v) → localisedCohomologyPullback hs j w = c • w) ∧
      ((∀ v : LocallyClosedCohomology Λ (ClosedPair.co E hE) j, v = 0) → w = 0) := by
  have hbs : (ClosedPair.pre b (ClosedPair.co E hE)).ClosedPairMapsTo b (ClosedPair.co E hE) := ⟨subset_rfl, subset_rfl⟩
  have hW : (ClosedPair.pre b (ClosedPair.co E hE)).ClosedPairMapsTo ΨG (ClosedPair.pre b (ClosedPair.co E hE)) := by
    refine ⟨fun p _ => Set.mem_univ _, fun p hp => ?_⟩
    have : (ΨG ≫ b) p ∈ E := by rw [hb]; exact hFr.2 hp
    exact this
  have k1 : (ClosedPair.pre b (ClosedPair.co E hE)).ClosedPairMapsTo (g ≫ ΨF) s := ⟨fun p hp => hs.1 (hgs.1 hp), fun p hp => hs.2 (hgs.2 hp)⟩
  have k2 : (ClosedPair.pre b (ClosedPair.co E hE)).ClosedPairMapsTo (b ≫ Fr) (ClosedPair.co E hE) := ⟨fun p hp => hFr.1 (hbs.1 hp), fun p hp => hFr.2 (hbs.2 hp)⟩
  have i1 : ∀ x, localisedCohomologyPullback hgs j (localisedCohomologyPullback hs j x) = localisedCohomologyPullback hW j (localisedCohomologyPullback hgs j x) := fun x => by
    rw [LocalizedActionBijective.localisedCohomologyPullback_trans hL (g ≫ ΨF) rfl hgs hs k1, LocalizedActionBijective.localisedCohomologyPullback_trans hL (g ≫ ΨF) hg hW hgs k1]
  have i2 : ∀ x, localisedCohomologyPullback hbs j (localisedCohomologyPullback hFr j x) = localisedCohomologyPullback hW j (localisedCohomologyPullback hbs j x) := fun x => by
    rw [LocalizedActionBijective.localisedCohomologyPullback_trans hL (b ≫ Fr) rfl hbs hFr k2, LocalizedActionBijective.localisedCohomologyPullback_trans hL (b ≫ Fr) hb hW hbs k2]
  have hA := (hL.2.2.2.2.2.2 fb (g := g) hgs c1 c2) j j (by omega)
  have hB := (hL.2.2.2.2.2.2 Q.p (g := b) hbs d1 (fun y _ h1 h2 => ⟨h1, h2⟩)) j j (by omega)
  obtain ⟨v, hv⟩ := hB.2 (localisedCohomologyPullback hgs j w)
  replace hv : localisedCohomologyPullback hbs j v = localisedCohomologyPullback hgs j w := hv
  refine ⟨fun c hc => hA.1 ?_, fun hz => hA.1 ?_⟩
  · show localisedCohomologyPullback hgs j (localisedCohomologyPullback hs j w) = localisedCohomologyPullback hgs j (c • w)
    rw [i1, ← hv, ← i2, hc, map_smul, map_smul, hv]
  · show localisedCohomologyPullback hgs j w = localisedCohomologyPullback hgs j 0
    rw [← hv, hz v, map_zero, map_zero]
end SuperspecialFibreEigenvalue
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace SuperspecialProperLift
variable {Λ : Type} [CommRing Λ]
theorem exists_t {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (SS : Set X)
    (x' : RationalPointOver₂ f) (hx : x'.pt ∈ SS) {W G : SmallScheme₂} (i : W ⟶ c.C) [IsClosedImmersion i]
    (hr : Set.range i = c.c₂.base ⁻¹' SS) (a : G ⟶ X) [IsReduced G] [LocallyOfFiniteType (a ≫ f)]
    (hrel : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z₂ : Sp κ ⟶ c.C, z₂ ≫ c.c₁ = z ≫ a ∧ z₂ ≫ c.c₂ = x'.1) :
    ∃ t : G ⟶ W, t ≫ i ≫ c.c₁ = a ∧ t ≫ i ≫ c.c₂ = (a ≫ f) ≫ x'.1 := by
  have : IsClosedImmersion (pullback.lift c.c₁ c.c₂ c.ov) := hI
  have eq : a ≫ f = ((a ≫ f) ≫ x'.1) ≫ f := by rw [Category.assoc, x'.2, Category.comp_id]
  obtain ⟨t₁, ht⟩ := SuperspecialEndomorphismLift.exists_lift_closedImmersion_of_rationalPoints (a ≫ f) (pullback.lift c.c₁ c.c₂ c.ov) (pullback.lift _ _ eq) fun z hz => by
    obtain ⟨z₂, h1, h2⟩ := hrel z hz
    refine ⟨z₂ (closedPoint κ), ?_⟩
    have e2 : z₂ ≫ pullback.lift c.c₁ c.c₂ c.ov = z ≫ pullback.lift _ _ eq := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, h1]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, h2, ← Category.assoc, hz,
          Category.id_comp]
    have e3 : (z₂ ≫ pullback.lift c.c₁ c.c₂ c.ov) (closedPoint κ) = (z ≫ pullback.lift _ _ eq) (closedPoint κ) := by
      rw [e2]
    exact e3
  have t1 : t₁ ≫ c.c₁ = a := by
    have := congrArg (· ≫ pullback.fst f f) ht
    simpa only [Category.assoc, pullback.lift_fst] using this
  have t2 : t₁ ≫ c.c₂ = (a ≫ f) ≫ x'.1 := by
    have := congrArg (· ≫ pullback.snd f f) ht
    simpa only [Category.assoc, pullback.lift_snd] using this
  obtain ⟨t, htt⟩ := SuperspecialEndomorphismLift.exists_lift_closedImmersion_of_rationalPoints (a ≫ f) i t₁ fun z hz => by
    rw [hr]
    have e : z ≫ t₁ ≫ c.c₂ = x'.1 := by rw [t2, ← Category.assoc, hz, Category.id_comp]
    have : (z ≫ t₁ ≫ c.c₂) (closedPoint κ) ∈ SS := by rw [e]; exact hx
    exact this
  exact ⟨t, by rw [← Category.assoc, htt, t1], by rw [← Category.assoc, htt, t2]⟩
theorem exists_endomorphism_lift_of_rationalPoints {κ : Type} [Field κ] [IsAlgClosed κ] {X P G : SmallScheme₂} (f : X ⟶ Sp κ) (p : P ⟶ Sp κ) (Φ : X ⟶ X)
    (Fr : P ⟶ P) (hΦf : Φ ≫ f = f) (hFp : Fr ≫ p = p) (a : G ⟶ X) (b : G ⟶ P) (h : a ≫ f = b ≫ p)
    (hc : IsClosedImmersion (pullback.lift a b h)) [IsReduced G] [LocallyOfFiniteType (a ≫ f)]
    (hz : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z' : Sp κ ⟶ G, z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr) :
    ∃ Ψ : G ⟶ G, Ψ ≫ a = a ≫ Φ ∧ Ψ ≫ b = b ≫ Fr := by
  have eq : (a ≫ Φ) ≫ f = (b ≫ Fr) ≫ p := by rw [Category.assoc, hΦf, Category.assoc, hFp, h]
  obtain ⟨t, ht⟩ := SuperspecialEndomorphismLift.exists_lift_closedImmersion_of_rationalPoints (a ≫ f) (pullback.lift a b h) (pullback.lift _ _ eq) fun z hz' => by
    obtain ⟨z', h1, h2⟩ := hz z hz'
    refine ⟨z' (closedPoint κ), ?_⟩
    have e2 : z' ≫ pullback.lift a b h = z ≫ pullback.lift _ _ eq := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, h1]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, h2]
    have e3 : (z' ≫ pullback.lift a b h) (closedPoint κ) = (z ≫ pullback.lift _ _ eq) (closedPoint κ) := by rw [e2]
    exact e3
  refine ⟨t, ?_, ?_⟩
  · have := congrArg (· ≫ pullback.fst f p) ht
    simpa only [Category.assoc, pullback.lift_fst] using this
  · have := congrArg (· ≫ pullback.snd f p) ht
    simpa only [Category.assoc, pullback.lift_snd] using this
theorem proper_G {S Fb G X P : SmallScheme₂} (f : X ⟶ S) (p : P ⟶ S) (fb : Fb ⟶ S) [IsProper fb] [IsProper p] (β : Fb ⟶ X)
    (hβ : β ≫ f = fb) (g : G ⟶ Fb) (a : G ⟶ X) (b : G ⟶ P) (h : a ≫ f = b ≫ p) (hg : g ≫ β = a)
    (hc : IsClosedImmersion (pullback.lift a b h)) : IsProper (a ≫ f) := by
  have e : g ≫ fb = b ≫ p := by rw [← hβ, ← Category.assoc, hg, h]
  let m : G ⟶ pullback fb p := pullback.lift g b e
  let n : pullback fb p ⟶ pullback f p := pullback.lift (pullback.fst fb p ≫ β) (pullback.snd fb p)
    (by rw [Category.assoc, hβ, pullback.condition])
  have hm1 : m ≫ pullback.fst fb p = g := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd fb p = b := pullback.lift_snd _ _ _
  have hn1 : n ≫ pullback.fst f p = pullback.fst fb p ≫ β := pullback.lift_fst _ _ _
  have hn : n ≫ pullback.snd f p = pullback.snd fb p := pullback.lift_snd _ _ _
  have hmn : m ≫ n = pullback.lift a b h := by
    apply pullback.hom_ext
    · rw [Category.assoc, hn1, ← Category.assoc, hm1, hg]; exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hn, hm2]; exact (pullback.lift_snd _ _ _).symm
  have : IsSeparated n := by
    have : IsSeparated (n ≫ pullback.snd f p) := by rw [hn]; infer_instance
    exact IsSeparated.of_comp n (pullback.snd f p)
  have : IsProper (m ≫ n) := by rw [hmn]; infer_instance
  have : IsProper m := IsProper.of_comp m n
  have e2 : a ≫ f = m ≫ pullback.snd fb p ≫ p := by rw [← Category.assoc, hm2, h]
  rw [e2]; infer_instance
end SuperspecialProperLift
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ClosedSubsetFiniteOrAll
theorem closed_sub {κ : Type} [Field κ] [IsAlgClosed κ] {Z : SmallScheme₂} (e : Z ⟶ Sp κ) [LocallyOfFiniteType e]
    {A A' : Set Z} (hA : IsClosed A) (hA' : IsClosed A')
    (h : ∀ z : Sp κ ⟶ Z, z ≫ e = 𝟙 _ → z (closedPoint κ) ∈ A → z (closedPoint κ) ∈ A') : A ⊆ A' := by
  intro p hp
  by_contra hq
  obtain ⟨⟨z, hz0⟩, hz⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed e (Z := A ∩ A'ᶜ) ⟨p, hp, hq⟩
    (hA.isLocallyClosed.inter hA'.isOpen_compl.isLocallyClosed)
  exact hz.2 (h z hz0 hz.1)
theorem fin_or_all {κ : Type} [Field κ] [IsAlgClosed κ] {X G : SmallScheme₂} (f : X ⟶ Sp κ) (Q : P1 (Sp κ)) (a : G ⟶ X)
    (b : G ⟶ Q.P) (hab : a ≫ f = b ≫ Q.p) [IsProper b] [LocallyOfFiniteType (a ≫ f)]
    (hbij : ∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t) (y₀ : RationalPointOver₂ f)
    (hinf : {z : Sp κ ⟶ G | z ≫ a = y₀.1}.Infinite) : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → z ≫ a = y₀.1 := by
  have hy : IsClosed {y₀.pt} := CorrespondenceWeightComposition₂.isClosed_singleton_rationalPoint₂ y₀
  have hA : IsClosed (a.base ⁻¹' {y₀.pt}) := hy.preimage a.base.hom.continuous
  have hD : IsClosed (b.base '' (a.base ⁻¹' {y₀.pt})) := b.isClosedMap _ hA
  have kb : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → (z ≫ b) ≫ Q.p = 𝟙 _ := fun z hz => by
    rw [Category.assoc, ← hab]; exact hz
  have ka : ∀ z : Sp κ ⟶ G, z ≫ a = y₀.1 → z ≫ a ≫ f = 𝟙 _ := fun z hz => by
    rw [← Category.assoc, hz]; exact y₀.2
  have hi : {t : HeckeCorrespondence.RationalPointOver Q.p | t.pt ∈ b.base '' (a.base ⁻¹' {y₀.pt})}.Infinite := by
    apply Set.Infinite.of_image (fun t : HeckeCorrespondence.RationalPointOver Q.p => t.1)
    refine (hinf.image (f := fun z => z ≫ b) ?_).mono ?_
    · intro z hz z' hz' e
      exact (hbij (z ≫ b) (kb z (ka z hz))).unique rfl (Eq.symm e)
    · rintro _ ⟨z, hz, rfl⟩
      have e : (z ≫ a) (closedPoint κ) = y₀.pt := by rw [show z ≫ a = y₀.1 from hz]; rfl
      exact ⟨⟨z ≫ b, kb z (ka z hz)⟩, ⟨z (closedPoint κ), e, rfl⟩, rfl⟩
  have all := HeckeCorrespondence.FinitePointsClosedSubsets.closed_all Q _ hD hi
  intro z hz
  obtain ⟨p, hp, hpb⟩ := all ⟨z ≫ b, kb z hz⟩
  have ht : IsClosed {(z ≫ b) (closedPoint κ)} := CorrespondenceWeightComposition₂.isClosed_singleton_rationalPoint₂ (f := Q.p) ⟨z ≫ b, kb z hz⟩
  obtain ⟨⟨z', hz0⟩, hz'⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed (a ≫ f)
    (Z := a.base ⁻¹' {y₀.pt} ∩ b.base ⁻¹' {(z ≫ b) (closedPoint κ)}) ⟨p, hp, hpb⟩
    (hA.inter (ht.preimage b.base.hom.continuous)).isLocallyClosed
  have e1 : z' ≫ b = z ≫ b := HeckeCorrespondence.RationalPointReducedLift.pt_ext (kb z' hz0) (kb z hz) hz'.2
  have e2 : z' = z := (hbij (z ≫ b) (kb z hz)).unique e1 rfl
  subst e2
  exact HeckeCorrespondence.RationalPointReducedLift.pt_ext (f := f) (by rw [Category.assoc]; exact hz) y₀.2 hz'.1
end ClosedSubsetFiniteOrAll
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace SuperspecialFibreRelation
theorem fib_main {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hL : LocalisedArrowFunctoriality Λ) (hPF : ProjectiveLineFrobeniusCoef Λ l k) (hQ : ProperQuasiFiniteIntegral)
    {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [hg : Good f] (hl : (l : κ) ≠ 0) (N : ℕ)
    (hN0 : 0 < N) (c : CorrespondenceWithTrace Λ f) (hI : c.Img) (hPc : IsProper c.c₁) (Φ : X ⟶ X) (hΦf : Φ ≫ f = f) (SS B T' : Set X)
    (x' : RationalPointOver₂ f) (hx : x'.pt ∈ SS) (hxT : x'.pt ∉ T') (hall : ¬ ∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ SS)
    (h4 : ∀ y : RationalPointOver₂ f, c.Rel y x' → (y.pt ∈ T' ↔ x'.pt ∈ T')) (h5 : ∀ y : RationalPointOver₂ f, c.Rel y x' → y.pt ∈ B)
    (h8 : {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'}.Finite) (Q : P1 (Sp κ)) (Fr : Q.P ⟶ Q.P) {G : SmallScheme₂} (a : G ⟶ X)
    (b : G ⟶ Q.P) (hab : a ≫ f = b ≫ Q.p) (hFP : IsFrobeniusOnProjectiveLine Q N Fr) (hcl : IsClosedImmersion (pullback.lift a b hab))
    (hGr : IsReduced G) (hbij : ∀ t : Sp κ ⟶ Q.P, t ≫ Q.p = 𝟙 _ → ∃! z : Sp κ ⟶ G, z ≫ b = t)
    (hrel : ∀ y : RationalPointOver₂ f, c.Rel y x' ↔ ∃ z, z ≫ a = y.1)
    (hΦG : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → ∃ z', z' ≫ a = z ≫ a ≫ Φ ∧ z' ≫ b = z ≫ b ≫ Fr)
    (hinj : ∀ (y : RationalPointOver₂ f) (z z' : Sp κ ⟶ G), z ≫ a = y.1 → z' ≫ a = y.1 → y.pt ∉ SS → z = z')
    (hfx : ∀ (y : RationalPointOver₂ f) (z : Sp κ ⟶ G), z ≫ a = y.1 → y.pt ∈ SS → z ≫ b ≫ Fr = z ≫ b)
    {W Fb : SmallScheme₂} (i : W ⟶ c.C) [IsClosedImmersion i] (hr : Set.range i = c.c₂.base ⁻¹' SS) (Ψ : W ⟶ W)
    (hΨ1 : Ψ ≫ i ≫ c.c₁ = i ≫ c.c₁ ≫ Φ) (hΨ2 : Ψ ≫ i ≫ c.c₂ = i ≫ c.c₂) (pf : Fb ⟶ W) (ps : Fb ⟶ Sp κ)
    (sq : IsPullback pf ps (i ≫ c.c₂) x'.1) [IsProper ps] (ΨF : Fb ⟶ Fb) (m1 : ΨF ≫ pf = pf ≫ Ψ) (m2 : ΨF ≫ ps = ps)
    (s : ClosedPair Fb) (hsT : ∀ p, p ∈ s.T ↔ (pf ≫ i ≫ c.c₁) p ∈ B)
    (hsT' : ∀ p, p ∈ s.T' ↔ (pf ≫ i ≫ c.c₁) p ∈ SS ∪ (B ∩ T')) (h' : s.ClosedPairMapsTo ΨF s) (j : ℤ) (w : LocallyClosedCohomology Λ s j) :
    (j = 0 ∨ j = 1 → localisedCohomologyPullback h' j w = w) ∧ (j = 2 → localisedCohomologyPullback h' j w = (N : Λ) • w) ∧ (j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 → w = 0) := by
  have := hg.lft
  have := hPc
  have := hcl
  have := hGr
  have hι : IsClosedImmersion (pullback.lift c.c₁ c.c₂ c.ov) := hI
  have : LocallyOfFiniteType a := by
    have h0 : LocallyOfFiniteType (pullback.lift a b hab ≫ pullback.fst f Q.p) := inferInstance
    rwa [pullback.lift_fst] at h0
  have kab : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → (z ≫ a) ≫ f = 𝟙 _ := fun z hz => by rw [Category.assoc]; exact hz
  have kb : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → (z ≫ b) ≫ Q.p = 𝟙 _ := fun z hz => by
    rw [Category.assoc, ← hab]; exact hz
  obtain ⟨t, ht1, ht2⟩ := SuperspecialProperLift.exists_t c hI SS x' hx i hr a fun z hz => (hrel ⟨z ≫ a, kab z hz⟩).2 ⟨z, rfl⟩
  obtain ⟨ΨG, hG1, hG2⟩ := SuperspecialProperLift.exists_endomorphism_lift_of_rationalPoints f Q.p Φ Fr hΦf hFP.1 a b hab hcl hΦG
  have eqW : ∀ {T : SmallScheme₂} (u v : T ⟶ W), u ≫ i ≫ c.c₁ = v ≫ i ≫ c.c₁ → u ≫ i ≫ c.c₂ = v ≫ i ≫ c.c₂ → u = v := by
    intro T u v e1 e2
    apply (cancel_mono i).1
    apply (cancel_mono (pullback.lift c.c₁ c.c₂ c.ov)).1
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst] using e1
    · simpa only [Category.assoc, pullback.lift_snd] using e2
  obtain ⟨g, hgf, hgps⟩ : ∃ g : G ⟶ Fb, g ≫ pf = t ∧ g ≫ ps = a ≫ f :=
    ⟨sq.lift t (a ≫ f) ht2, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hβ : (pf ≫ i ≫ c.c₁) ≫ f = ps := by
    have e : (pf ≫ i ≫ c.c₁) ≫ f = (pf ≫ i ≫ c.c₂) ≫ f := by simp only [Category.assoc, c.ov]
    rw [e, sq.w, Category.assoc, x'.2, Category.comp_id]
  have hgβ : g ≫ pf ≫ i ≫ c.c₁ = a := by rw [← Category.assoc, hgf, ht1]
  have := SuperspecialProperLift.proper_G f Q.p ps (pf ≫ i ≫ c.c₁) hβ g a b hab hgβ hcl
  have : IsProper b := by
    have : IsProper (b ≫ Q.p) := by rw [← hab]; infer_instance
    exact IsProper.of_comp b Q.p
  have : IsProper g := by
    have : IsProper (g ≫ ps) := by rw [hgps]; infer_instance
    exact IsProper.of_comp g ps
  have : IsIntegralHom b := hQ Q.p b fun x =>
    Set.Subsingleton.finite fun y hy y' hy' => (hbij x.1 x.2).unique hy hy'
  have finA : ∀ y₀ : RationalPointOver₂ f, {z : Sp κ ⟶ G | z ≫ a = y₀.1}.Finite := by
    intro y₀
    by_contra hinf
    have hAll := ClosedSubsetFiniteOrAll.fin_or_all f Q a b hab hbij y₀ hinf
    push Not at hall
    obtain ⟨y, hy, hyS⟩ := hall
    obtain ⟨z, hz⟩ := (hrel y).1 hy
    have hzk : z ≫ a ≫ f = 𝟙 _ := by rw [← Category.assoc, hz]; exact y.2
    have hy0 : y.1 = y₀.1 := hz.symm.trans (hAll z hzk)
    exact hinf (Set.Subsingleton.finite fun u hu v hv =>
      hinj y u v (Eq.trans hu hy0.symm) (Eq.trans hv hy0.symm) hyS)
  have : IsIntegralHom g := hQ ps g fun v => by
    have hv : (v.1 ≫ pf ≫ i ≫ c.c₁) ≫ f = 𝟙 _ := by rw [Category.assoc, hβ]; exact v.2
    refine (finA ⟨_, hv⟩).subset fun u hu => ?_
    show u ≫ a = v.1 ≫ pf ≫ i ≫ c.c₁
    rw [← hgβ, ← Category.assoc, show u ≫ g = v.1 from hu]
  have nbr : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → (z ≫ a) (closedPoint κ) ∈ SS ∪ (B ∩ T') →
      (z ≫ a) (closedPoint κ) ∈ SS := fun z hz hU => by
    rcases hU with h | h
    · exact h
    · exact absurd ((h4 ⟨z ≫ a, kab z hz⟩ ((hrel _).2 ⟨z, rfl⟩)).1 h.2) hxT
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Set (RationalPointOver₂ Q.p), ∀ t, t ∈ Zs ↔ ∃ z : Sp κ ⟶ G, z ≫ b = t.1 ∧
      (z ≫ a) (closedPoint κ) ∈ SS ∪ (B ∩ T') := ⟨_, fun _ => Iff.rfl⟩
  have zk : ∀ (t : RationalPointOver₂ Q.p) (z : Sp κ ⟶ G), z ≫ b = t.1 → z ≫ a ≫ f = 𝟙 _ := fun t z hz => by
    rw [hab, ← Category.assoc, hz]; exact t.2
  have hZfin : Zs.Finite := by
    have norms_le_uniformBound : (⋃ y ∈ {y : RationalPointOver₂ f | y.pt ∈ SS ∧ c.Rel y x'},
        (fun z => z ≫ b) '' {z : Sp κ ⟶ G | z ≫ a = y.1}).Finite := h8.biUnion fun y _ => (finA y).image _
    refine Set.Finite.of_finite_image (f := fun t : RationalPointOver₂ Q.p => t.1) (norms_le_uniformBound.subset ?_)
      fun t _ t' _ e => Subtype.ext e
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hzU⟩ := (hZs t).1 ht
    have hzk := zk t z hz
    exact Set.mem_biUnion (x := (⟨z ≫ a, kab z hzk⟩ : RationalPointOver₂ f)) ⟨nbr z hzk hzU, (hrel _).2 ⟨z, rfl⟩⟩ ⟨z, rfl, hz⟩
  obtain ⟨E, hEd⟩ : ∃ E : Set Q.P, E = (fun t : RationalPointOver₂ Q.p => t.pt) '' Zs := ⟨_, rfl⟩
  have hEfin : E.Finite := by rw [hEd]; exact hZfin.image _
  have hE : IsClosed E := by
    have e : E = ⋃ t ∈ Zs, ({t.pt} : Set Q.P) := by
      rw [hEd]; ext p; constructor
      · rintro ⟨t, ht, rfl⟩; exact Set.mem_biUnion ht rfl
      · intro h
        obtain ⟨t, ht, hp⟩ := Set.mem_iUnion₂.1 h
        exact ⟨t, ht, (show p = t.pt from hp).symm⟩
    rw [e]; exact hZfin.isClosed_biUnion fun t _ => CorrespondenceWeightComposition₂.isClosed_singleton_rationalPoint₂ t
  have hfix : ∀ p ∈ E, Fr.base p = p := by
    intro p hp
    rw [hEd] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨z, hz, hzU⟩ := (hZs t).1 ht
    have hzk := zk t z hz
    have e2 : t.1 ≫ Fr = t.1 := by
      rw [← hz, Category.assoc]; exact hfx ⟨z ≫ a, kab z hzk⟩ z rfl (nbr z hzk hzU)
    have e3 : (t.1 ≫ Fr) (closedPoint κ) = t.1 (closedPoint κ) := by rw [e2]
    exact e3
  have hFr : (ClosedPair.co E hE).ClosedPairMapsTo Fr (ClosedPair.co E hE) :=
    ⟨fun _ _ => Set.mem_univ _, fun p hp => by show Fr.base p ∈ E; rw [hfix p hp]; exact hp⟩
  have memE : ∀ z : Sp κ ⟶ G, z ≫ a ≫ f = 𝟙 _ → (z (closedPoint κ) ∈ b.base ⁻¹' E ↔
      (z ≫ a) (closedPoint κ) ∈ SS ∪ (B ∩ T')) := fun z hzk => by
    constructor
    · intro hp
      have hp' : (z ≫ b) (closedPoint κ) ∈ E := hp
      rw [hEd] at hp'
      obtain ⟨t, ht, he⟩ := hp'
      obtain ⟨z₀, hz₀, hzU⟩ := (hZs t).1 ht
      have et : t.1 = z ≫ b := HeckeCorrespondence.RationalPointReducedLift.pt_ext t.2 (kb z hzk) he
      have e0 : z₀ = z := (hbij (z ≫ b) (kb z hzk)).unique (hz₀.trans et) rfl
      rw [← e0]; exact hzU
    · intro hu
      have : (z ≫ b) (closedPoint κ) ∈ E := by
        rw [hEd]; exact ⟨⟨z ≫ b, kb z hzk⟩, (hZs _).2 ⟨z, rfl, hu⟩, rfl⟩
      exact this
  have hgs : (ClosedPair.pre b (ClosedPair.co E hE)).ClosedPairMapsTo g s := by
    refine ⟨ClosedSubsetFiniteOrAll.closed_sub (a ≫ f) (ClosedPair.pre b (ClosedPair.co E hE)).cT (s.cT.preimage g.base.hom.continuous)
      fun z hzk _ => ?_, ClosedSubsetFiniteOrAll.closed_sub (a ≫ f) (ClosedPair.pre b (ClosedPair.co E hE)).cT'
      (s.cT'.preimage g.base.hom.continuous) fun z hzk hz => ?_⟩
    · have e : (z ≫ g ≫ pf ≫ i ≫ c.c₁) (closedPoint κ) ∈ B := by
        rw [hgβ]; exact h5 ⟨z ≫ a, kab z hzk⟩ ((hrel _).2 ⟨z, rfl⟩)
      exact (hsT _).2 e
    · have e : (z ≫ g ≫ pf ≫ i ≫ c.c₁) (closedPoint κ) ∈ SS ∪ (B ∩ T') := by
        rw [hgβ]; exact (memE z hzk).1 hz
      exact (hsT' _).2 e
  have ef : ΨG ≫ a ≫ f = a ≫ f := by rw [← Category.assoc, hG1, Category.assoc, hΦf]
  have hΨt : ΨG ≫ t = t ≫ Ψ := by
    apply eqW
    · have e : t ≫ i ≫ c.c₁ ≫ Φ = (t ≫ i ≫ c.c₁) ≫ Φ := by simp only [Category.assoc]
      rw [Category.assoc, ht1, hG1, Category.assoc, hΨ1, e, ht1]
    · have e1 : (ΨG ≫ t) ≫ i ≫ c.c₂ = (a ≫ f) ≫ x'.1 := by rw [Category.assoc, ht2, ← Category.assoc, ef]
      have e2 : (t ≫ Ψ) ≫ i ≫ c.c₂ = (a ≫ f) ≫ x'.1 := by rw [Category.assoc, hΨ2, ht2]
      exact e1.trans e2.symm
  have hgF : ΨG ≫ g = g ≫ ΨF := by
    apply sq.hom_ext
    · rw [Category.assoc, hgf, Category.assoc, m1, ← Category.assoc, hgf]; exact hΨt
    · rw [Category.assoc, hgps, Category.assoc, m2, hgps, ef]
  have c1 : ∀ x : RationalPointOver₂ ps, x.pt ∈ s.T → x.pt ∉ s.T' → ∃! y : Sp κ ⟶ G, y ≫ g = x.1 ∧
      y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.co E hE)).T ∧ y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.co E hE)).T' := by
    intro v _ hvT'
    have hvU : (v.1 ≫ pf ≫ i ≫ c.c₁) (closedPoint κ) ∉ SS ∪ (B ∩ T') := fun h => hvT' ((hsT' _).2 h)
    have hu : (v.1 ≫ pf) ≫ i ≫ c.c₂ = x'.1 := by
      rw [Category.assoc, sq.w, ← Category.assoc, v.2, Category.id_comp]
    have hv0 : (v.1 ≫ pf ≫ i ≫ c.c₁) ≫ f = 𝟙 _ := by rw [Category.assoc, hβ]; exact v.2
    have hr0 : c.Rel ⟨_, hv0⟩ x' :=
      ⟨v.1 ≫ pf ≫ i, by simp only [Category.assoc], by simpa only [Category.assoc] using hu⟩
    obtain ⟨z, hz⟩ := (hrel _).1 hr0
    replace hz : z ≫ a = v.1 ≫ pf ≫ i ≫ c.c₁ := hz
    have hzk : z ≫ a ≫ f = 𝟙 _ := by rw [← Category.assoc, hz]; exact hv0
    have hgz : z ≫ g = v.1 := by
      apply sq.hom_ext
      · rw [Category.assoc, hgf]
        apply eqW
        · rw [Category.assoc, ht1, hz, Category.assoc]
        · rw [Category.assoc, ht2, ← Category.assoc, hzk, Category.id_comp, hu]
      · rw [Category.assoc, hgps, hzk]; exact v.2.symm
    have hnU : (z ≫ a) (closedPoint κ) ∉ SS ∪ (B ∩ T') := by rw [hz]; exact hvU
    refine ⟨z, ⟨hgz, Set.mem_univ _, fun h => hnU ((memE z hzk).1 h)⟩, fun u hu' => ?_⟩
    have hua : u ≫ a = v.1 ≫ pf ≫ i ≫ c.c₁ := by rw [← hgβ, ← Category.assoc, hu'.1]
    exact hinj ⟨_, hv0⟩ u z hua hz fun h => hvU (Or.inl h)
  have c2 : ∀ y : Sp κ ⟶ G, y ≫ g ≫ ps = 𝟙 _ → y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.co E hE)).T →
      y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.co E hE)).T' → (y ≫ g) (closedPoint κ) ∈ s.T ∧
      (y ≫ g) (closedPoint κ) ∉ s.T' := by
    intro u hu e1 e2
    rw [hgps] at hu
    refine ⟨hgs.1 e1, fun h3 => e2 ((memE u hu).2 ?_)⟩
    have e : (u ≫ g ≫ pf ≫ i ≫ c.c₁) (closedPoint κ) ∈ SS ∪ (B ∩ T') := (hsT' _).1 h3
    rwa [hgβ] at e
  have d1 : ∀ x : RationalPointOver₂ Q.p, x.pt ∈ (ClosedPair.co E hE).T → x.pt ∉ (ClosedPair.co E hE).T' → ∃! y : Sp κ ⟶ G, y ≫ b = x.1 ∧
      y (closedPoint κ) ∈ (ClosedPair.pre b (ClosedPair.co E hE)).T ∧ y (closedPoint κ) ∉ (ClosedPair.pre b (ClosedPair.co E hE)).T' := by
    intro x _ hxE
    obtain ⟨z, hz, hu⟩ := hbij x.1 x.2
    refine ⟨z, ⟨hz, Set.mem_univ _, fun h => hxE ?_⟩, fun u h => hu u h.1⟩
    have e : (z ≫ b) (closedPoint κ) ∈ E := h
    rw [hz] at e
    exact e
  have hv := fun v => hPF hl Q N Fr hFP hN0 E hE hEfin hfix hFr j v
  have core := SuperspecialFibreEigenvalue.fib_eig hL ps Q Fr g b ΨF ΨG hgF hG2 E hE s h' hFr hgs c1 c2 d1 j w
  refine ⟨fun hj => ?_, fun hj => core.1 (N : Λ) fun v => (hv v).2.1 hj, fun hj => core.2 fun v => (hv v).2.2 hj⟩
  have := core.1 1 fun v => by rw [one_smul]; exact (hv v).1 hj
  rwa [one_smul] at this
end SuperspecialFibreRelation
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
theorem superspecialFibreCondition_of_projectiveLine {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hL : LocalisedArrowFunctoriality Λ) (hPF : ProjectiveLineFrobeniusCoef Λ l k) (hQ : ProperQuasiFiniteIntegral) :
    SuperspecialFibreCondition Λ l := by
  intro κ _ _ X f hg hl N c F Φ S hI hPc hF hS' hΦ hΦf SS B T' hS hB hT hSB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hN0 hU W i _ _
    hr Ψ hΨ1 hΨ2 x' hx hxT hall h' j w
  obtain ⟨Q, Fr, G, a, b, hab, hFP, hcl, hGr, hbij, hrel, hΦG, hinj, hfx⟩ := (h9 x' hx).resolve_left hall
  exact SuperspecialFibreRelation.fib_main hL hPF hQ f hl N hN0 c hI hPc Φ hΦf SS B T' x' hx hxT hall (fun y r => h4 y x' r)
    (fun y r => h5 y x' r hx) (h8 x' hx) Q Fr a b hab hFP hcl hGr hbij hrel hΦG hinj hfx i hr Ψ hΨ1 hΨ2
    (pullback.fst _ _) (pullback.snd _ _) (IsPullback.of_hasPullback _ _) _ (pullback.lift_fst _ _ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) _ (fun _ => Iff.rfl) (fun _ => Iff.rfl) h' j w
theorem superspecialStepFiniteFibres_of_functoriality {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hL : LocalisedArrowFunctoriality Λ) (hN : FibNil Λ)
    (hPF : ProjectiveLineFrobeniusCoef Λ l k) (hQ : ProperQuasiFiniteIntegral) : SuperspecialStepFiniteFibres Λ l :=
  superspecialStepFiniteFibres_of_fibreCondition l hL hN (superspecialFibreCondition_of_projectiveLine hL hPF hQ) hQ
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MiddleDegreeVanishing
noncomputable section

theorem DerivedPatching.fibNilM (Λ : Type) [CommRing Λ] : MiddleDegreeVanishing.FibNil Λ := by
  intro κ _ _ W X f hG a _ hp Ψ ha s hs N H n w
  have : IsQuasiCompactSeparated X := hG.qs
  have : LocallyOfFiniteType f := hG.lft
  obtain ⟨L, φ, hφ, -⟩ := exists_push_n a (LocalisedConstant Λ s) (DerivedPatching.FibreCohomologyAnnihilation.bounded_auxObject s) 0
  obtain ⟨e, he⟩ := (hφ 0 0 (add_zero 0) L).2 ((lo hs (DerivedArrowOver.u Ψ)).comp φ a 0 ha)
  change φ.comp e a 0 = _ at he
  obtain ⟨r, hr⟩ := ofD₀_surj4j e
  obtain ⟨u1, hu1⟩ := ofD₀_surj4j (e + (-1 : Λ) • DerivedArrowOver.id L)
  obtain ⟨uN, huN⟩ := ofD₀_surj4j (e + (-N) • DerivedArrowOver.id L)
  have fl := fun x : Sp κ ⟶ X => DerivedPatching.FibreCohomologyAnnihilation.fib_le (a := a) x ha hs
  have hle : L.IsLE 2 := DerivedPatching.FibreCohomologyAnnihilation.le_pts f L 2 fun x hx => (isLE_iff_hypercohomology _ 2).2 fun m hm =>
    DerivedPatching.FibreCohomologyAnnihilation.fib_sub hp ha hs φ hφ e he x m fun v =>
      (H ⟨x, hx⟩ (fl x) m v).2.2 ⟨by omega, by omega, by omega⟩
  have hge : L.IsGE 0 := DerivedPatching.FibreCohomologyAnnihilation.ge_pts f L 0 fun x hx => (isGE_iff_hypercohomology _ 0).2 fun m hm =>
    DerivedPatching.FibreCohomologyAnnihilation.fib_sub hp ha hs φ hφ e he x m fun v =>
      (H ⟨x, hx⟩ (fl x) m v).2.2 ⟨by omega, by omega, by omega⟩
  have q2 := DerivedPatching.FibreCohomologyAnnihilation.killsFibreCohomology_of_stalk_scalar f e 2 N uN r huN.symm hr.symm fun x hx c =>
    DerivedPatching.FibreCohomologyAnnihilation.fib_act hp ha hs φ hφ e he x r hr.symm 2 N (fl x) (fun v => (H ⟨x, hx⟩ (fl x) 2 v).2.1 rfl) c
  have q1 := DerivedPatching.FibreCohomologyAnnihilation.killsFibreCohomology_of_stalk_scalar f e 1 1 u1 r hu1.symm hr.symm fun x hx c =>
    DerivedPatching.FibreCohomologyAnnihilation.fib_act hp ha hs φ hφ e he x r hr.symm 1 1 (fl x)
      (fun v => by rw [one_smul]; exact (H ⟨x, hx⟩ (fl x) 1 v).1 (Or.inr rfl)) c
  have q0 := DerivedPatching.FibreCohomologyAnnihilation.killsFibreCohomology_of_stalk_scalar f e 0 1 u1 r hu1.symm hr.symm fun x hx c =>
    DerivedPatching.FibreCohomologyAnnihilation.fib_act hp ha hs φ hφ e he x r hr.symm 0 1 (fl x)
      (fun v => by rw [one_smul]; exact (H ⟨x, hx⟩ (fl x) 0 v).1 (Or.inl rfl)) c
  have z0 := DerivedPatching.FibreCohomologyAnnihilation.nil3 f L hle hge uN u1 q2 q1 q0
  obtain ⟨c, rfl⟩ := (hφ.acyc n n (zero_add n)).2 w
  have step : ∀ (lam : Λ) (t : DerivedArrowOver (𝟙 X) 0 L L), t = e + (-lam) • DerivedArrowOver.id L → ∀ c : EtaleHypercohomology L n,
      (localisedCohomologyPullback (Λ := Λ) hs n - lam • LinearMap.id : LocallyClosedCohomology Λ s n →ₗ[Λ] LocallyClosedCohomology Λ s n) (φ.act c n) = φ.act (t.comp c (𝟙 X) n) n := by
    intro lam t ht c
    subst ht
    have a1 := DerivedPatching.FibreCohomologyAnnihilation.act_push ha (lo hs (DerivedArrowOver.u Ψ)) φ e he n c
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    show (lo hs (DerivedArrowOver.u Ψ)).act (φ.act c n) n - lam • φ.act c n = _
    rw [a1, DerivedArrowOver.add_comp, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp, DerivedArrowOver.act_add, DerivedArrowOver.act_smul, DerivedArrowOver.act_id_map e, neg_smul, sub_eq_add_neg]
  have e1 : (localisedCohomologyPullback (Λ := Λ) hs n - LinearMap.id : LocallyClosedCohomology Λ s n →ₗ[Λ] LocallyClosedCohomology Λ s n) = localisedCohomologyPullback hs n - (1 : Λ) • LinearMap.id := by
    rw [one_smul]
  rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, e1, step N _ huN.symm, step 1 _ hu1.symm, step 1 _ hu1.symm]
  have A := DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD₀ u1) (DerivedArrowOver.ofD₀ uN) c (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
    (add_zero 0) (zero_add n) (zero_add n)
  have B := DerivedArrowOver.comp_assoc (DerivedArrowOver.ofD₀ u1) (DerivedArrowOver.ofD₀ (uN ≫ u1)) c (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (add_zero 0) (zero_add n) (zero_add n)
  rw [DerivedArrowOver.ofD₀_comp] at A B
  rw [← A, ← B, Category.assoc, z0, ofD₀_zero4h, DerivedArrowOver.zero_comp]
  exact (DerivedArrowOver.actLinearMap φ n n).map_zero
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing

theorem properQuasiFiniteIntegral_holds : ProperQuasiFiniteIntegral := by
  intro κ _ _ W X f _ b _ h
  have : IsFinite b := FiniteOfFinitePoints.fin_of_pts f b fun x hx => h ⟨x, hx⟩
  infer_instance

theorem finFib_core (O K : Type) [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] (n : ℕ) (A : SmoothAmbientOverTrait O K n)
    (c : GenericallyEtaleCorrespondence A) (p : A.Lifts) (hfin : {x' | c.Rel x' p.red}.Finite) : IsFinite (pullback.snd c.c₂ p.1) := by
  have := hO.cl
  have := hO.cl'
  have := hO.dom
  have := hO.fr
  refine FiniteOfFinitePoints.fin_two (algebraMap O K) (IsFractionRing.injective O K) (residue O) hO.two _
    (FiniteOfFinitePoints.finite_rationalPoints_pullback _ _ _ ?_) (FiniteOfFinitePoints.finite_rationalPoints_pullback _ _ _ ?_)
  · let xK : Sp K ⟶ A.Xe := A.sqe.lift (specMapOfRingHom₂ (algebraMap O K) ≫ p.1) (𝟙 _)
      (by rw [Category.assoc, p.2, Category.comp_id, Category.id_comp])
    have hxK : xK ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ p.1 := A.sqe.lift_fst _ _ _
    refine ((FiniteOfFinitePoints.pts_finite c.d₂ xK).image (· ≫ c.gC)).subset fun z hz => ?_
    have hz' : z ≫ c.c₂ = xK ≫ A.g := Eq.trans hz hxK.symm
    exact ⟨c.sq₂.lift z xK hz', c.sq₂.lift_snd _ _ _, c.sq₂.lift_fst _ _ _⟩
  · have hA : ∀ x' : A.Pts, (x'.1 ≫ A.i) ≫ A.f = specMapOfRingHom₂ (residue O) := fun x' => by
      rw [Category.assoc, A.sqs.w, ← Category.assoc, x'.2, Category.id_comp]
    have e : p.red.1 ≫ A.i = specMapOfRingHom₂ (residue O) ≫ p.1 := A.sqs.lift_fst _ _ _
    refine (hfin.biUnion fun x' _ => FiniteOfFinitePoints.pts_finite (pullback.lift c.c₁ c.c₂ c.ov)
      (pullback.lift (x'.1 ≫ A.i) (p.red.1 ≫ A.i) ((hA x').trans (hA _).symm))).subset fun z hz => ?_
    have hz' : z ≫ c.c₂ = p.red.1 ≫ A.i := Eq.trans hz e.symm
    have hf : (z ≫ c.c₁) ≫ A.f = 𝟙 _ ≫ specMapOfRingHom₂ (residue O) := by
      rw [Category.assoc, c.ov, ← Category.assoc, hz', hA, Category.id_comp]
    let x' : A.Pts := ⟨A.sqs.lift (z ≫ c.c₁) (𝟙 _) hf, A.sqs.lift_snd _ _ _⟩
    have h1 : x'.1 ≫ A.i = z ≫ c.c₁ := A.sqs.lift_fst _ _ _
    refine Set.mem_iUnion₂.2 ⟨x', ⟨z, h1.symm, hz'⟩, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h1]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hz']

end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
theorem superspecialStepFiniteFibres_of_projectiveLine {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hN : FibNil Λ) (hPF : ProjectiveLineFrobeniusCoef Λ l k) : SuperspecialStepFiniteFibres Λ l :=
  superspecialStepFiniteFibres_of_functoriality (localisedArrowFunctoriality_full Λ) hN hPF properQuasiFiniteIntegral_holds
end MiddleDegreeVanishing
end
end
