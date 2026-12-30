import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SpecialFibreModel
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SuperspecialStep
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FullLocalisation
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.ProperBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.KummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.IntegralSchemeVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.InductionLemmas
import Gln.Functoriality.SmallRank.Schemes.Correspondences.RationalPointsReducedSubschemes
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.HeckeBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LocalHeckeStatements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.FiniteFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.FinitePushforwardStalks
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusFinite
import Gln.Functoriality.SmallRank.Lattices.LatticeTypes.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.Strata
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LatticeOperatorsResultant
import Gln.Functoriality.SmallRank.Combinatorics.FiniteFieldSubspaces.ComplementCount
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace StrataFrobeniusRingIdentity
open InvariantStrata
theorem ring_step {R : Type*} [Ring R] (F S I : R) (m : ℕ) (hc : F * S = S * F) (h1 : S * I = 1) (h2 : I * S = 1)
    (h : (F * F * I - 1) ^ 3 * (F * F * I - (m : R)) = 0) : (F ^ 2 - S) ^ 3 * (F ^ 2 - (m : R) * S) = 0 := by
  set B := F * F * I with hB
  have hBS : B * S = F * F := by rw [hB, mul_assoc, h2, mul_one]
  have hSB : S * B = F * F := by
    rw [hB, ← mul_assoc, ← mul_assoc, ← hc, mul_assoc F S F, ← hc, mul_assoc, mul_assoc, h1, mul_one]
  have cB : Commute B S := hBS.trans hSB.symm
  have c1 : Commute (B - 1) S := cB.sub_left (Commute.one_left S)
  have c2 : Commute (B - (m : R)) S := cB.sub_left (Nat.commute_cast S m).symm
  have e1 : F ^ 2 - S = (B - 1) * S := by rw [sub_mul, hBS, one_mul, sq]
  have e2 : F ^ 2 - (m : R) * S = (B - (m : R)) * S := by rw [sub_mul, hBS, sq]
  rw [e1, e2, c1.mul_pow, mul_assoc, ← mul_assoc (S ^ 3), (c2.pow_right 3).eq.symm, mul_assoc, ← mul_assoc, h, zero_mul]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {ι : Type} {w : ι → AutomorphyLiftingStatement.Pl E} {G : ∀ v, Geo A (w v)}
theorem residueCard_pos₇ (w : AutomorphyLiftingStatement.Pl E) : 0 < UnitarySimilitudeShimura.qw w := Nat.pos_of_ne_zero (by
  have h := (Ideal.absNorm_eq_zero_iff (I := w.asIdeal)).not.2 w.ne_bot
  rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h)
theorem frobenius_sq_comp_inv_over_base (v : ι) : ((G v).F ≫ (G v).F ≫ (G v).S.inv) ≫ A.fs = A.fs := by
  simp only [Category.assoc, specialFibreIso_inv_comp v, (G v).F_over]
theorem inv_Phi {T : Set A.Xs} (h : IsInv G T) (v : ι) (x : A.Pts) :
    (x.1 ≫ (G v).F ≫ (G v).F ≫ (G v).S.inv) (closedPoint _) ∈ T ↔ x.pt ∈ T := by
  have e : x.1 ≫ (G v).F ≫ (G v).F ≫ (G v).S.inv =
      ((x.map (G v).F (G v).F_over).map (G v).F (G v).F_over).1 ≫ (G v).S.inv := by simp [SmoothAmbientOverTrait.Pts.map]
  rw [e]
  exact (inv_apply_mem_iff_of_isInvariant h v _).trans ((inv_F h v _).trans (inv_F h v x))
theorem l5_at {Λ : Type} [CommRing Λ] {l : ℕ} (H : SuperspecialStepFiniteFibres Λ l) [IsAlgClosed (ResidueField O)] [Good A.fs]
    (hl : (l : ResidueField O) ≠ 0) (hS : Stab G) (v : ι) (c : CorrespondenceWithTrace Λ A.fs) (hi : c.Img) (hp : IsProper c.c₁)
    (hr : ∀ x' x : A.Pts, c.Rel x' x ↔ ((G v).T 1).Rel x' x) {T : Set A.Xs} (hT : IsClosed T) (iT : IsInv G T)
    (h : (ClosedPair.mk (G v).B ((G v).B ∩ T) (G v).clB ((G v).clB.inter hT)).ClosedPairMapsTo ((G v).F ≫ (G v).F ≫ (G v).S.inv)
      (ClosedPair.mk (G v).B ((G v).B ∩ T) (G v).clB ((G v).clB.inter hT))) (b : ℤ)
    (y : LocallyClosedCohomology Λ (ClosedPair.mk (G v).B ((G v).B ∩ T) (G v).clB ((G v).clB.inter hT)) b) :
    ((localisedCohomologyPullback (Λ := Λ) h b - LinearMap.id) ^ 3 * (localisedCohomologyPullback (Λ := Λ) h b - ((UnitarySimilitudeShimura.qw (w v) ^ 2 : ℕ) : Λ) • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.mk (G v).B ((G v).B ∩ T) (G v).clB ((G v).clB.inter hT)) b)) y = 0 := by
  refine H A.fs hl (UnitarySimilitudeShimura.qw (w v) ^ 2) c (G v).F _ (G v).S hi hp (G v).F_over (G v).S_over₂ rfl (frobenius_sq_comp_inv_over_base v) (G v).SS (G v).B T
    (G v).clS (G v).clB hT (G v).SubsetIntermediate ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pow_pos (residueCard_pos₇ (w v)) 2) h b y
  · intro x hx
    have e := (G v).frobeniusSqOnSupersingular x hx
    have e' : x.1 ≫ (G v).F ≫ (G v).F = x.1 ≫ (G v).S.hom := e
    rw [← Category.assoc (G v).F, ← Category.assoc x.1, e']
    simp
  · exact fun x hx => (inv_Phi (inv_B hS v) v x).2 hx
  · exact fun x => (inv_Phi iT v x).symm
  · exact fun y x' r => iT v 1 le_rfl (by omega) y x' ((hr y x').1 r)
  · exact fun y x' r hx => (G v).w_B y x' ((hr y x').1 r) hx
  · intro y hy hy'
    obtain ⟨x', ⟨h1, h2⟩, hu⟩ := (G v).w_uniq y hy hy'
    exact ⟨x', ⟨h1, (hr y x').2 h2⟩, fun x'' ⟨a, e⟩ => hu x'' ⟨a, (hr y x'').1 e⟩⟩
  · exact fun y x' r hx => (hr _ x').2 ((G v).w_phi y _ x' ((hr y x').1 r) hx rfl)
  · intro x' _
    refine ((G v).supersingularFinite 1 x').subset fun y ⟨hy, r⟩ => ⟨hy, x', rfl, Or.inr (Or.inl ⟨1, le_rfl, by omega, (hr y x').1 r⟩)⟩
  · intro x' hx
    rcases (G v).fibre x' hx with h0 | ⟨Q, Fr, Gs, a, b', hab, h1, h2, h3, h4, h5, h6, h7, h8⟩
    · exact Or.inl fun y r => h0 y ((hr y x').1 r)
    · exact Or.inr ⟨Q, Fr, Gs, a, b', hab, h1, h2, h3, h4, fun y => (hr y x').trans (h5 y), h6, h7, h8⟩
  · intro y _
    refine ((G v).supersingularFinite 1 y).subset fun x' ⟨hx, r⟩ => ⟨hx, y, rfl, Or.inl ⟨1, le_rfl, by omega, (hr y x').1 r⟩⟩
end StrataFrobeniusRingIdentity
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace StratumVanishingInjective
open InvariantStrata ClosedStrataExactness HeckeVariableTruncation
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {ι : Type} {w : ι → AutomorphyLiftingStatement.Pl E} {G : ∀ v, Geo A (w v)} {Λ : Type} [CommRing Λ]
def IsHeckeRealisation {w₀ : AutomorphyLiftingStatement.Pl E} (G₀ : Geo A w₀) (cl : ℕ → CorrespondenceWithTrace Λ A.fs) (s : ClosedPair A.Xs) (b : ℤ)
    (θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s b)) : Prop :=
  IsTh cl s b θ ∧ θ (hlp (UnitarySimilitudeShimura.qw w₀)) = 0 ∧ (∀ hS : s.ClosedPairMapsTo G₀.S.hom s, θ (MvPolynomial.X 4) = localisedCohomologyPullback hS b) ∧
    (s.T \ s.T' ⊆ G₀.Y \ G₀.B → θ (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w₀)) = 0)
abbrev sB (G : ∀ v, Geo A (w v)) (v : ι) {T : Set A.Xs} (hT : IsClosed T) : ClosedPair A.Xs :=
  ClosedPair.mk (G v).B ((G v).B ∩ T) (G v).clB ((G v).clB.inter hT)
structure LettersAtPlace (G : ∀ v, Geo A (w v)) (v : ι) (cl : ℕ → CorrespondenceWithTrace Λ A.fs) : Prop where
  rel : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x' x : A.Pts, (cl j).Rel x' x ↔ ((G v).T j).Rel x' x
  op5 : ∀ s₂ s₁ (h : s₂.ClosedPairMapsTo (G v).F s₁), ∃ h' : (cl 5).Adm s₂ s₁, ∀ n y, (cl 5).IsCorrespondenceImage h' n y (localisedCohomologyPullback h n y)
  real : ∀ (s : ClosedPair A.Xs), (∀ j, 1 ≤ j → j ≤ 5 → IsStableStratum (cl j) s) → ∀ b : ℤ, ∃ θ, IsHeckeRealisation (G v) cl s b θ
  l5 : ∀ {T : Set A.Xs} (hT : IsClosed T), IsInv G T →
    ∀ (h : (sB G v hT).ClosedPairMapsTo ((G v).F ≫ (G v).F ≫ (G v).S.inv) (sB G v hT)) (b : ℤ) (y : LocallyClosedCohomology Λ (sB G v hT) b),
    ((localisedCohomologyPullback (Λ := Λ) h b - LinearMap.id) ^ 3 * (localisedCohomologyPullback (Λ := Λ) h b - ((UnitarySimilitudeShimura.qw (w v) ^ 2 : ℕ) : Λ) • LinearMap.id) :
      Module.End Λ (LocallyClosedCohomology Λ (sB G v hT) b)) y = 0
theorem le_comp {X Y Z : SmallScheme₂} {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X} (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) :
    s''.ClosedPairMapsTo (g ≫ g') s :=
  ⟨fun x hx => by simpa using h'.1 (h.1 hx), fun x hx => by simpa using h'.2 (h.2 hx)⟩
theorem inv_univ : IsInv G Set.univ := fun _ _ _ _ _ _ _ => by simp
theorem inv_empty : IsInv G ∅ := fun _ _ _ _ _ _ _ => by simp
variable [IsAlgClosed (ResidueField O)] [Good A.fs]
theorem isStableStratum_closedPair (hJ : JacobsonStableOfStableOnPoints) {v : ι} {cl : ℕ → CorrespondenceWithTrace Λ A.fs} (hC : LettersAtPlace G v cl) {T T' : Set A.Xs} (hT : IsClosed T)
    (hT' : IsClosed T') (iT : IsInv G T) (iT' : IsInv G T') : ∀ j, 1 ≤ j → j ≤ 5 → IsStableStratum (cl j) (ClosedPair.mk T T' hT hT') := by
  intro j h1 h5
  by_cases h4 : j ≤ 4
  · exact ⟨preimage_subset_preimage_of_points_invariant hJ (cl j) hT fun x' x r => iT v j h1 h4 x' x ((hC.rel j h1 h4 x' x).1 r),
      preimage_subset_preimage_of_points_invariant hJ (cl j) hT' fun x' x r => iT' v j h1 h4 x' x ((hC.rel j h1 h4 x' x).1 r)⟩
  · obtain rfl : j = 5 := by omega
    obtain ⟨h', -⟩ := hC.op5 (ClosedPair.mk T T' hT hT') (ClosedPair.mk T T' hT hT')
      ⟨le_of hJ _ hT fun x hx => (inv_F iT v x).2 hx, le_of hJ _ hT' fun x hx => (inv_F iT' v x).2 hx⟩
    exact h'
theorem smul_id {M : Type*} [AddCommGroup M] [Module Λ M] (m : ℕ) :
    ((m : Λ) • LinearMap.id : Module.End Λ M) = (m : Module.End Λ M) := by
  ext y
  simp [Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]
theorem van_B (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints) [IsQuasiCompactSeparated A.Xs] (hO : OpFun Λ) (hE : ResultantIdealMembership) (hS : Stab G) {v : ι} {cl : ℕ → CorrespondenceWithTrace Λ A.fs}
    (hC : LettersAtPlace G v cl) {T : Set A.Xs} (hT : IsClosed T) (iT : IsInv G T) {b : ℤ}
    {θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ (sB G v hT) b)} (hθ : IsHeckeRealisation (G v) cl (sB G v hT) b θ) :
    θ (pE (UnitarySimilitudeShimura.qw (w v))) = 0 := by
  have iB := inv_B hS v
  have iBT := inv_inter iB iT
  have leg : ∀ g : A.Xs ⟶ A.Xs, (∀ {T : Set A.Xs}, IsInv G T → ∀ x : A.Pts, x.pt ∈ T → (x.1 ≫ g) (closedPoint _) ∈ T) →
      (sB G v hT).ClosedPairMapsTo g (sB G v hT) := fun g hg =>
    ⟨le_of hJ g (G v).clB (hg iB), le_of hJ g ((G v).clB.inter hT) (hg iBT)⟩
  have hF := leg (G v).F fun i x hx => (inv_F i v x).2 hx
  have hSh := leg (G v).S.hom fun i x hx => (inv_Sh i v x).2 hx
  have hSi := leg (G v).S.inv fun i x hx => (inv_apply_mem_iff_of_isInvariant i v x).2 hx
  have hid : (sB G v hT).ClosedPairMapsTo (𝟙 _) (sB G v hT) := le_id subset_rfl subset_rfl
  have eF : θ (MvPolynomial.X 5) = localisedCohomologyPullback hF b := by
    ext1 y
    obtain ⟨h', hop⟩ := hC.op5 _ _ hF
    exact (hO (cl 5) h' b y).unique (hθ.1.2 5 (by omega) le_rfl h' y) (hop b y)
  have eS : θ (MvPolynomial.X 4) = localisedCohomologyPullback hSh b := hθ.2.2.1 hSh
  have hc : θ (MvPolynomial.X 5) * θ (MvPolynomial.X 4) = θ (MvPolynomial.X 4) * θ (MvPolynomial.X 5) := by
    rw [← map_mul, ← map_mul, mul_comm]
  have h1 : θ (MvPolynomial.X 4) * localisedCohomologyPullback hSi b = 1 := by
    ext1 y
    rw [eS, Module.End.mul_apply, LocalizedActionBijective.localisedCohomologyPullback_trans hA (𝟙 _) (G v).S.hom_inv_id hSh hSi hid, CorrespondenceSumConstruction.localisedCohomologyPullback_id]; rfl
  have h2 : localisedCohomologyPullback hSi b * θ (MvPolynomial.X 4) = 1 := by
    ext1 y
    rw [eS, Module.End.mul_apply, LocalizedActionBijective.localisedCohomologyPullback_trans hA (𝟙 _) (G v).S.inv_hom_id hSi hSh hid, CorrespondenceSumConstruction.localisedCohomologyPullback_id]; rfl
  have hΦ := le_comp hF (le_comp hF hSi)
  have eΦ : localisedCohomologyPullback hΦ b = θ (MvPolynomial.X 5) * θ (MvPolynomial.X 5) * localisedCohomologyPullback hSi b := by
    ext1 y
    rw [eF, mul_assoc, Module.End.mul_apply, Module.End.mul_apply, LocalizedActionBijective.localisedCohomologyPullback_trans hA _ rfl hF hSi (le_comp hF hSi),
      LocalizedActionBijective.localisedCohomologyPullback_trans hA _ rfl hF (le_comp hF hSi) hΦ]
  have h5 : (θ (MvPolynomial.X 5) * θ (MvPolynomial.X 5) * localisedCohomologyPullback hSi b - 1) ^ 3 *
      (θ (MvPolynomial.X 5) * θ (MvPolynomial.X 5) * localisedCohomologyPullback hSi b - ((UnitarySimilitudeShimura.qw (w v) ^ 2 : ℕ) : Module.End Λ (LocallyClosedCohomology Λ (sB G v hT) b))) = 0 := by
    ext1 y
    have := hC.l5 hT iT hΦ b y
    rw [smul_id, eΦ] at this
    exact this
  have hW := StrataFrobeniusRingIdentity.ring_step _ _ _ _ hc h1 h2 h5
  obtain ⟨a, c, e⟩ := Ideal.mem_span_pair.1 (hE (UnitarySimilitudeShimura.qw (w v)))
  have e' : pE (UnitarySimilitudeShimura.qw (w v)) = _ := e.symm
  rw [e', map_add, map_mul, map_mul, hθ.2.1, mul_zero, zero_add]
  simp only [map_mul, map_pow, map_sub, map_natCast]
  rw [← Nat.cast_pow, hW, mul_zero]
theorem e_inj (hA : LocalisedArrowFunctoriality Λ) {T B : Set A.Xs} (hT : IsClosed T) (hB : IsClosed B) (b : ℤ) :
    Function.Injective (localisedCohomologyPullback (Λ := Λ) (le_id (s' := ClosedPair.mk B (B ∩ T) hB (hB.inter hT)) (s := ClosedPair.mk (T ∪ B) T (hT.union hB) hT)
      Set.subset_union_right Set.inter_subset_right) b) := by
  have := (Good.lft (f := A.fs))
  refine fun p q e => (hA.2.2.2.2.2.2 A.fs (g := 𝟙 _) (le_id (s' := ClosedPair.mk B (B ∩ T) hB (hB.inter hT))
    (s := ClosedPair.mk (T ∪ B) T (hT.union hB) hT) Set.subset_union_right Set.inter_subset_right) ?_ ?_ b b (zero_add b)).1 e
  · intro x hx hx'
    have hxB : x.pt ∈ B := hx.resolve_left hx'
    exact ⟨x.1, ⟨Category.comp_id _, hxB, fun h => hx' h.2⟩, fun y hy => by simpa using hy.1⟩
  · intro y _ hy hy'
    have e0 : (y ≫ 𝟙 _) = y := Category.comp_id _
    rw [e0]
    exact ⟨Or.inr hy, fun h => hy' ⟨hy, h⟩⟩
end StratumVanishingInjective
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace PlaceAnnihilationStep
open HeckeVariableTruncation InvariantStrata ClosedStrataExactness StratumVanishingInjective
theorem ru {X : SmallScheme₂} {T : Set X} (hT : IsClosed T) : (ClosedPair.cl T hT).ClosedPairMapsTo (𝟙 X) (ClosedPair.univ X) :=
  le_id (Set.subset_univ _) subset_rfl
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {ι : Type} {w : ι → AutomorphyLiftingStatement.Pl E} {G : ∀ v, Geo A (w v)} {Λ : Type} [CommRing Λ]
  [IsAlgClosed (ResidueField O)] [Good A.fs] [IsQuasiCompactSeparated A.Xs]
theorem kill_step (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints) (hO : OpFun Λ) (hN : OpNat Λ) {v : ι} {cl : ℕ → CorrespondenceWithTrace Λ A.fs} (hC : LettersAtPlace G v cl)
    {T₁ T₂ : Set A.Xs} (h₁ : IsClosed T₁) (h₂ : IsClosed T₂) (i₁ : IsInv G T₁) (i₂ : IsInv G T₂) (h : T₁ ⊆ T₂) {b : ℤ}
    {θu : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b)} (hθu : IsTh cl (ClosedPair.univ A.Xs) b θu)
    (P : MvPolynomial ℕ ℤ) (hP : MvPolynomial.aeval (tr 5) P = P)
    (hK : ∀ θ, IsHeckeRealisation (G v) cl (ClosedPair.mk T₂ T₁ h₂ h₁) b θ → θ P = 0) (z : LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b)
    (hz : localisedCohomologyPullback (ru h₁) b z = 0) : localisedCohomologyPullback (ru h₂) b (θu P z) = 0 := by
  have su := isStableStratum_closedPair hJ hC isClosed_univ isClosed_empty (inv_univ (G := G)) (inv_empty (G := G))
  have s2 := isStableStratum_closedPair hJ hC h₂ isClosed_empty i₂ (inv_empty (G := G))
  have sr := isStableStratum_closedPair hJ hC h₂ h₁ i₂ i₁
  obtain ⟨θ₂, hθ₂⟩ := hC.real (ClosedPair.cl T₂ h₂) s2 b
  obtain ⟨θr, hθr⟩ := hC.real (ClosedPair.mk T₂ T₁ h₂ h₁) sr b
  have hy : localisedCohomologyPullback (le_id (s' := ClosedPair.cl T₁ h₁) (s := ClosedPair.cl T₂ h₂) h subset_rfl) b (localisedCohomologyPullback (ru h₂) b z) = 0 := by
    rw [LocalizedActionBijective.localisedCohomologyPullback_trans hA (𝟙 _) (Category.comp_id _) _ _ (ru h₁)]; exact hz
  obtain ⟨x, hx⟩ := exact_cl h₂ h₁ h b _ hy
  have n1 := nat_th hO hN cl (ru h₂) hθu hθ₂.1 su s2 P z
  have n2 := nat_th hO hN cl (le_id (s' := ClosedPair.cl T₂ h₂) (s := ClosedPair.mk T₂ T₁ h₂ h₁) subset_rfl (Set.empty_subset _))
    hθr.1 hθ₂.1 sr s2 P x
  rw [hP] at n1 n2
  rw [← n1, ← hx, n2, hK θr hθr]
  simp
theorem step_E (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints) (hO : OpFun Λ) (hN : OpNat Λ) (hE : ResultantIdealMembership) (hS : Stab G) {v : ι}
    {cl : ℕ → CorrespondenceWithTrace Λ A.fs} (hC : LettersAtPlace G v cl) {T : Set A.Xs} (hT : IsClosed T) (iT : IsInv G T) {b : ℤ}
    {θu : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b)} (hθu : IsTh cl (ClosedPair.univ A.Xs) b θu)
    (z : LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b) (hz : localisedCohomologyPullback (ru hT) b z = 0) :
    localisedCohomologyPullback (ru (hT.union (G v).clB)) b (θu (pE (UnitarySimilitudeShimura.qw (w v))) z) = 0 := by
  have iB := inv_B hS v
  refine kill_step hA hJ hO hN hC hT (hT.union (G v).clB) iT (inv_union iT iB) Set.subset_union_left hθu _
    (aeval_truncation_pE 5 (by omega) _) (fun θr hθr => ?_) z hz
  ext1 x
  have sb := isStableStratum_closedPair hJ hC (G v).clB ((G v).clB.inter hT) iB (inv_inter iB iT)
  obtain ⟨θB, hθB⟩ := hC.real _ sb b
  have n := nat_th hO hN cl (le_id (s' := ClosedPair.mk (G v).B ((G v).B ∩ T) (G v).clB ((G v).clB.inter hT))
    (s := ClosedPair.mk (T ∪ (G v).B) T (hT.union (G v).clB) hT) Set.subset_union_right Set.inter_subset_right) hθr.1 hθB.1
    (isStableStratum_closedPair hJ hC (hT.union (G v).clB) hT (inv_union iT iB) iT) sb (pE (UnitarySimilitudeShimura.qw (w v))) x
  rw [aeval_truncation_pE 5 (by omega), van_B hA hJ hO hE hS hC hT iT hθB] at n
  apply e_inj hA hT (G v).clB b
  rw [← n]
  simp
theorem step_D (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints) (hO : OpFun Λ) (hN : OpNat Λ) (hS : Stab G) {v : ι}
    {cl : ℕ → CorrespondenceWithTrace Λ A.fs} (hC : LettersAtPlace G v cl) {T : Set A.Xs} (hT : IsClosed T) (iT : IsInv G T) {b : ℤ}
    {θu : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b)} (hθu : IsTh cl (ClosedPair.univ A.Xs) b θu)
    (z : LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b) (hz : localisedCohomologyPullback (ru (hT.union (G v).clB)) b z = 0) :
    localisedCohomologyPullback (ru (hT.union (G v).clY)) b (θu (pD (UnitarySimilitudeShimura.qw (w v))) z) = 0 := by
  refine kill_step hA hJ hO hN hC (hT.union (G v).clB) (hT.union (G v).clY) (inv_union iT (inv_B hS v))
    (inv_union iT (inv_Y hS v)) (Set.union_subset_union_right _ (G v).BY) hθu _ (aeval_truncation_pD 5 (by omega) _)
    (fun θr hθr => hθr.2.2.2 ?_) z hz
  rintro x ⟨h1 | h1, h2⟩
  · exact absurd (Or.inl h1) h2
  · exact ⟨h1, fun hb => h2 (Or.inr hb)⟩
theorem place_step (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints) (hO : OpFun Λ) (hN : OpNat Λ) (hE : ResultantIdealMembership) (hS : Stab G) {v : ι}
    {cl : ℕ → CorrespondenceWithTrace Λ A.fs} (hC : LettersAtPlace G v cl) {T : Set A.Xs} (hT : IsClosed T) (iT : IsInv G T) {b : ℤ}
    {θu : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b)} (hθu : IsTh cl (ClosedPair.univ A.Xs) b θu)
    (z : LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b) (hz : localisedCohomologyPullback (ru hT) b z = 0) :
    localisedCohomologyPullback (ru (hT.union (G v).clY)) b
      (θu (pD (UnitarySimilitudeShimura.qw (w v)) * pE (UnitarySimilitudeShimura.qw (w v)) * pR (UnitarySimilitudeShimura.qw (w v))) z) = 0 := by
  have su := isStableStratum_closedPair hJ hC isClosed_univ isClosed_empty (inv_univ (G := G)) (inv_empty (G := G))
  have sT := isStableStratum_closedPair hJ hC hT isClosed_empty iT (inv_empty (G := G))
  obtain ⟨θT, hθT⟩ := hC.real (ClosedPair.cl T hT) sT b
  have n := nat_th hO hN cl (ru hT) hθu hθT.1 su sT (pR (UnitarySimilitudeShimura.qw (w v))) z
  rw [aeval_truncation_pR 5 (by omega)] at n
  have z1 : localisedCohomologyPullback (ru hT) b (θu (pR (UnitarySimilitudeShimura.qw (w v))) z) = 0 := by rw [← n, hz, map_zero]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  exact step_D hA hJ hO hN hS hC hT iT hθu _ (step_E hA hJ hO hN hE hS hC hT iT hθu _ z1)
end PlaceAnnihilationStep
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace GenericHeckeElementAction
open HeckeVariableTruncation
variable {Λ : Type} [CommRing Λ]
def uL (Z : SmallScheme₂) (b : ℤ) : EtaleHypercohomology (done Λ Z) b →ₗ[Λ] LocallyClosedCohomology Λ (ClosedPair.univ Z) b :=
  (LinearEquiv.ofBijective ((lc (Λ := Λ) (ClosedPair.univ Z) (done Λ Z)).ι.actLinearMap b b)
    (FullLocalisation.ι_acyc (FullLocalisation.full_univ Z) _ b b (zero_add b))).symm.toLinearMap ∘ₗ
    (lc (Λ := Λ) (ClosedPair.univ Z) (done Λ Z)).ρ.actLinearMap b b
theorem isU_uL (Z : SmallScheme₂) (b : ℤ) (y : EtaleHypercohomology (done Λ Z) b) : IsGlobalClass y (uL Z b y) :=
  (LinearEquiv.ofBijective ((lc (Λ := Λ) (ClosedPair.univ Z) (done Λ Z)).ι.actLinearMap b b)
    (FullLocalisation.ι_acyc (FullLocalisation.full_univ Z) _ b b (zero_add b))).apply_symm_apply _
theorem link_all {M N : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {R : Type} [CommRing R]
    (Φ : R →+* Module.End Λ M) (θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ N) (U : M →ₗ[Λ] N) (τ : ℕ → R)
    (gen : ∀ j x, U (Φ (τ j) x) = θ (tr 4 j) (U x)) (P : MvPolynomial ℕ ℤ) :
    ∀ x, U (Φ (MvPolynomial.aeval τ P) x) = θ (MvPolynomial.aeval (tr 4) P) (U x) := by
  induction P using MvPolynomial.induction_on
  next a => intro x; simp
  next p q hp hq => intro x; simp only [map_add, LinearMap.add_apply, hp, hq]
  next p j hp =>
    intro x
    simp only [map_mul, MvPolynomial.aeval_X, Module.End.mul_apply]
    rw [hp, gen]
theorem link_gen {M N : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {R : Type} [CommRing R]
    (Φ : R →+* Module.End Λ M) (θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ N) (U : M →ₗ[Λ] N) (t : ℕ → R) (q : ℕ)
    (h0 : t 0 = 1) (hθ : θ (MvPolynomial.X 0) = 1)
    (hl : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, U (Φ (t j) x) = θ (MvPolynomial.X j) (U x)) (x : M) :
    U (Φ (genericHeckeElement₃ q t ^ 3) x) = θ (pD q * pE q * pR q) (U x) := by
  let τ : ℕ → R := fun j => if j ≤ 4 then t j else 0
  have gen : ∀ j x, U (Φ (τ j) x) = θ (tr 4 j) (U x) := by
    intro j x
    by_cases h4 : j ≤ 4
    · by_cases hj : j = 0
      · subst hj; simp [τ, tr, h0, hθ]
      · simpa [τ, tr, h4] using hl j (by omega) h4 x
    · simp [τ, tr, h4]
  have e1 : genericHeckeElement₃ q t = genericHeckeElement₃ q τ := genEl_congr q t τ fun j hj => by simp [τ, hj]
  have e2 : MvPolynomial.aeval (tr 4) (pD q * pE q * pR q) = pD q * pE q * pR q := by
    rw [map_mul, map_mul, aeval_truncation_pD 4 le_rfl, aeval_truncation_pE 4 le_rfl, aeval_truncation_pR 4 le_rfl]
  have := link_all Φ θ U τ gen (pD q * pE q * pR q) x
  rwa [aeval_gen, e2, ← e1] at this
end GenericHeckeElementAction
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace LiftAndImageExistence
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
theorem exists_lift [IsAlgClosed κ] {C Z : SmallScheme₂} (π : C ⟶ Z) [Surjective π] [LocallyOfFiniteType π] (z : Sp κ ⟶ Z) :
    ∃ w : Sp κ ⟶ C, w ≫ π = z := by
  have hs : Surjective (pullback.snd π z) := MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback π z) ‹_›
  obtain ⟨p, -⟩ := hs.surj (closedPoint κ)
  obtain ⟨x, hx, -⟩ := exists_rational_point_mem_opens (Λ := ZMod 2) (pullback.snd π z) ⊤ p trivial
  refine ⟨x ≫ pullback.fst π z, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.id_comp]
theorem exists_image [IsAlgClosed κ] [IsQuasiCompactSeparated X] [IsSeparated f] [LocallyOfFiniteType f]
    (hPI : ∀ (Z : SmallScheme₂) (i : Z ⟶ pullback f f) [IsClosedImmersion i], IsProper (i ≫ pullback.snd f f) →
      UniversalPushforwardBaseChange Λ (i ≫ pullback.snd f f)) (c : CorrespondenceWithTrace Λ f) (h₁ : IsProper c.c₁) :
    ∃ c' : CorrespondenceWithTrace Λ f, c'.Img ∧ IsProper c'.c₁ ∧ ∀ x' x, c'.Rel x' x ↔ c.Rel x' x := by
  obtain ⟨Z, ι, hι, hpr, π, π', e, e', hsurj⟩ := CorrespondenceImage.exists_img c c
  have hππ : π' = π := by rw [← cancel_mono ι, e, e']
  subst hππ
  have : Surjective π' := ⟨fun z => (hsurj z).elim id id⟩
  have : IsQuasiCompactSeparated Z := IsQuasiCompactSeparated.of_hom (ι ≫ pullback.snd f f)
  obtain ⟨P, φ, hφ, -⟩ := exists_push_n (ι ≫ pullback.snd f f) (done Λ Z) (bounded_single₂ _) 0
  have e₁ : π' ≫ ι ≫ pullback.fst f f = c.c₁ := by rw [← Category.assoc, e, pullback.lift_fst]
  have e₂ : π' ≫ ι ≫ pullback.snd f f = c.c₂ := by rw [← Category.assoc, e, pullback.lift_snd]
  have ov : (ι ≫ pullback.fst f f) ≫ f = (ι ≫ pullback.snd f f) ≫ f := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  let c' : CorrespondenceWithTrace Λ f := ⟨Z, ι ≫ pullback.fst f f, ι ≫ pullback.snd f f, ov, hPI Z ι hpr, P, φ, hφ, 0⟩
  have hl : pullback.lift (ι ≫ pullback.fst f f) (ι ≫ pullback.snd f f) ov = ι :=
    pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have : LocallyOfFiniteType (π' ≫ ι ≫ pullback.snd f f) := by rw [e₂]; infer_instance
  have : LocallyOfFiniteType π' := locallyOfFiniteType_of_comp π' (ι ≫ pullback.snd f f)
  have : UniversallyClosed (π' ≫ ι ≫ pullback.fst f f) := by rw [e₁]; infer_instance
  have : UniversallyClosed (ι ≫ pullback.fst f f) := UniversallyClosed.of_comp_surjective π' _
  refine ⟨c', ?_, ⟨⟩, fun x' x => ⟨?_, ?_⟩⟩
  · show IsClosedImmersion (pullback.lift (ι ≫ pullback.fst f f) (ι ≫ pullback.snd f f) ov)
    rw [hl]; exact hι
  · rintro ⟨z, h, h'⟩
    obtain ⟨w, rfl⟩ := exists_lift π' z
    have g₁ : w ≫ c.c₁ = (w ≫ π') ≫ ι ≫ pullback.fst f f := by rw [← e₁, Category.assoc]
    have g₂ : w ≫ c.c₂ = (w ≫ π') ≫ ι ≫ pullback.snd f f := by rw [← e₂, Category.assoc]
    exact ⟨w, g₁.trans h, g₂.trans h'⟩
  · rintro ⟨z, h, h'⟩
    have g₁ : (z ≫ π') ≫ ι ≫ pullback.fst f f = z ≫ c.c₁ := by rw [Category.assoc, e₁]
    have g₂ : (z ≫ π') ≫ ι ≫ pullback.snd f f = z ≫ c.c₂ := by rw [Category.assoc, e₂]
    exact ⟨z ≫ π', g₁.trans h, g₂.trans h'⟩
end LiftAndImageExistence
theorem imgOf_holds {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : ImgOf Λ l := by
  intro κ _ _ X Xb f _ fb j _ hfb hj hl c h₁
  have : IsQuasiCompactSeparated X := Good.qs (f := f)
  have : IsSeparated f := Good.sep
  have : LocallyOfFiniteType f := Good.lft
  exact LiftAndImageExistence.exists_image (fun Z i _ hp => properBaseChangeOfImage_holds (Λ := Λ) (l := l) (k := k) hl f fb j hfb hj Z i hp) c h₁
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace KummerClassPowers
variable {Λ : Type} [CommRing Λ] {Y : SmallScheme₂}
theorem kap_unit_pow_eq_smul {n : ℕ} [Tor Λ n] {ζ u : Γ(Y, ⊤)} (hζ : Prim n ζ) (hu : IsUnit u) (N : ℕ) (hN : Prim n (ζ ^ N))
    (huN : IsUnit (u ^ N)) (K : D Λ Y) : kap n hζ huN K = (N : Λ) • kap n hζ hu K := by
  obtain ⟨Y₁, π, z, h⟩ := exists_isKum n (u ^ N)
  obtain ⟨σ, hσ⟩ := kap_exists_deck h hN.1
  obtain ⟨Y₀, π₀, z₀, h₀⟩ := exists_isKum n u
  obtain ⟨σ₀, hσ₀⟩ := kap_exists_deck h₀ hζ.1
  have e : kap n hζ hu K = kap n hN huN K := by
    rw [kap_eq_mod hζ hu h₀ hσ₀, kap_eq_mod hN huN h hσ]
    have := kap_mod_nat h hN huN hσ h₀ hζ hu hσ₀ (g := 𝟙 Y) (z₀ ^ N)
      (by rw [Category.comp_id, kap_fn_pow, ← h₀.1, ← pow_mul, ← pow_mul, mul_comm])
      (by rw [Category.comp_id, kap_fn_pow, kap_fn_pow, hσ₀.z, mul_pow]) (m := 0) (k := 1) (zero_add 1) (DerivedArrowOver.id K)
    simpa using this
  rw [e]
  exact (kap_pow hζ huN N hN K).symm
theorem prim_pow {κ : Type} [Field κ] {n : ℕ} (hn : 0 < n) {ζ : κ} (h : Prim n ζ) {N : ℕ} (hc : N.Coprime n) :
    Prim n (ζ ^ N) := by
  have hp : IsPrimitiveRoot ζ n := by
    refine ⟨h.1, fun m hm => ?_⟩
    have hr : ζ ^ (m % n) = 1 := by
      have := Nat.div_add_mod m n
      rw [← this, pow_add, pow_mul, h.1, one_pow, one_mul] at hm
      exact hm
    by_contra hd
    have h0 : 0 < m % n := Nat.pos_of_ne_zero fun e => hd (Nat.dvd_of_mod_eq_zero e)
    have := h.2 _ h0 (Nat.mod_lt _ hn)
    rw [hr, sub_self] at this
    exact not_isUnit_zero this
  have hq := hp.pow_of_coprime N hc
  exact ⟨hq.pow_eq_one, fun i hi hi' =>
    (sub_ne_zero.2 (hq.pow_ne_one_of_pos_of_lt hi.ne' hi')).isUnit⟩
section field
variable {K₀ : Type} [Field K₀] {l k : ℕ} [hc : Coef K₀ l k]
include hc
theorem coef_l : (l : K₀) = 0 := by
  obtain ⟨e⟩ := hc.iso
  have h1 : ((l ^ k : ℕ) : K₀) = 0 := by
    rw [← map_natCast e.symm, ZMod.natCast_self, map_zero]
  rw [Nat.cast_pow] at h1
  exact (pow_eq_zero_iff hc.pos.ne').1 h1
theorem coef_k : k = 1 := by
  obtain ⟨e⟩ := hc.iso
  have h : ((l : ℕ) : ZMod (l ^ k)) = 0 := by
    have h2 := congrArg e (coef_l (K₀ := K₀) (l := l) (k := k))
    simpa using h2
  have hd : l ^ k ∣ l := (ZMod.natCast_eq_zero_iff _ _).1 h
  have h2 : l ^ k ∣ l ^ 1 := by simpa using hd
  have h3 := (Nat.pow_dvd_pow_iff_le_right hc.pr.one_lt).1 h2
  have := hc.pos
  omega
theorem kap_field {Y : SmallScheme₂} {ζ u : Γ(Y, ⊤)} (hζ : Prim (l ^ k) ζ) (hu : IsUnit u) (N : ℕ)
    (hN : ¬ l ∣ N → Prim (l ^ k) (ζ ^ N)) (huN : IsUnit (u ^ N)) (K : D K₀ Y) :
    kap (l ^ k) hζ huN K = (N : K₀) • kap (l ^ k) hζ hu K := by
  by_cases hd : l ∣ N
  · obtain ⟨c, rfl⟩ := hd
    have h0 := coef_l (K₀ := K₀) (l := l) (k := k)
    have hk := coef_k (K₀ := K₀) (l := l) (k := k)
    subst hk
    rw [kap_zero hζ huN (u ^ c) (by rw [← pow_mul, pow_one, mul_comm]) K, Nat.cast_mul, h0, zero_mul, zero_smul]
  · exact kap_unit_pow_eq_smul hζ hu N (hN hd) huN K
end field
theorem kap_congr {n : ℕ} [Tor Λ n] {ζ u u' : Γ(Y, ⊤)} (hζ : Prim n ζ) (e : u = u') (hu : IsUnit u) (hu' : IsUnit u')
    (K : D Λ Y) : kap n hζ hu K = kap n hζ hu' K := by
  subst e
  rfl
theorem bet_pow_eq_smul {n : ℕ} [Tor Λ n] {ζ t : Γ(Y, ⊤)} (hζ : Prim n ζ) {K P : D Λ Y} {ρ : DerivedArrowOver (𝟙 Y) 0 P K} (N : ℕ)
    (hpos : 0 < N) (hρ : IsRes (SectionZeroSet t) ρ) (hρ' : IsRes (SectionZeroSet (t ^ N)) ρ)
    (H : ∀ {U : SmallScheme₂} (j : U ⟶ Y) (hu : IsUnit (fn j t)) (huN : IsUnit (fn j (t ^ N))) (A : D Λ U),
      kap n (hζ.fn j) huN A = (N : Λ) • kap n (hζ.fn j) hu A) :
    kummerGysinArrow n hζ (t ^ N) hρ' = (N : Λ) • kummerGysinArrow n hζ t hρ := by
  obtain ⟨J, R, U, j, _, hu, A, e, k', hb', -, hj, he, hk, hb⟩ := isKummerGysinMap_bet n hζ t hρ
  subst hb'
  have hj' : Set.range j = Y.basicOpen (t ^ N) := by
    rw [hj, Scheme.basicOpen_pow _ _ hpos]
  have huN : IsUnit (fn j (t ^ N)) := by
    rw [kap_fn_pow]
    exact hu.pow N
  have := bet_eq_triangle_comp hζ (t ^ N) R hρ' j hj' huN e he ((N : Λ) • k') (by
    rw [DerivedArrowOver.comp_smul, hk, H j hu huN A, DerivedArrowOver.smul_comp])
  rw [this, hb]
  simp
end KummerClassPowers
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace PointCohomologyVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ] [IsAlgClosed κ]
open ProjectiveLineDegreeOneGluing
theorem pt_van (n : ℤ) (hn : n ≠ 0) (c : EtaleHypercohomology (done Λ (Sp κ)) n) : c = 0 := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact sheaf_cohomology_neg_eq_zero _ n h c
  · have := van_spec4h κ κ (done Λ (Sp κ)) (bounded_single₂ _) n h
    exact Subsingleton.elim _ _
variable {E : Set X} {hE : IsClosed E} {a : Sp κ ⟶ X}
theorem pt_data (ha : a (closedPoint κ) ∈ E) :
    ∃ γ : DerivedArrowOver (𝟙 (Sp κ)) 0 ((derivedEtalePullback Λ a).obj (lc (ClosedPair.cl E hE) (done Λ X)).P) (done Λ (Sp κ)),
      γ.IsCartesianOfDegree ∧ γ.comp (DerivedArrowOver.u a) a 0 = (DerivedArrowOver.cartesianArrow a _).comp (lc (ClosedPair.cl E hE) (done Λ X)).ρ a 0 := by
  have hc := (lc (ClosedPair.cl E hE) (done Λ X)).hρ.2 ⟨κ, a⟩ ha
  obtain ⟨γ, hγ⟩ := ((Loc.isCart_unit (Λ := Λ) a).bij (𝟙 _) a (Category.id_comp a) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow a _).comp (lc (ClosedPair.cl E hE) (done Λ X)).ρ a 0)
  exact ⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hγ ▸ hc) (Loc.isCart_unit a), hγ⟩
abbrev LcE (Λ : Type) [CommRing Λ] {X : SmallScheme₂} (E : Set X) (hE : IsClosed E) := lc (ClosedPair.cl E hE) (done Λ X)
theorem pt_fix (ha : a (closedPoint κ) ∈ E) {g : X ⟶ X} (hg : a ≫ g = a) (h : (ClosedPair.cl E hE).ClosedPairMapsTo g (ClosedPair.cl E hE)) :
    ((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0).comp (lo h (DerivedArrowOver.u g)) a 0 =
      (DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0 := by
  obtain ⟨γ, -, hγ⟩ := pt_data (Λ := Λ) (hE := hE) ha
  obtain ⟨ψ₁, h1, h2⟩ := lo_spec h (DerivedArrowOver.u (Λ := Λ) g)
  have s1 : ((DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P).comp (LcE Λ E hE).ρ a 0).comp (DerivedArrowOver.u g) a 0 =
      (DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P).comp (LcE Λ E hE).ρ a 0 := by
    rw [← hγ, DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp a) hg hg (add_zero 0) (add_zero 0) (add_zero 0),
      u_comp_u a g a hg]
  have hs : Set.univ ⊆ a ⁻¹' E := fun y _ => by
    have : y = closedPoint κ := Subsingleton.elim _ _
    subst this
    exact ha
  obtain ⟨χ, -, hχ⟩ := IsRes.lift (m := 0) ((DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P).comp (LcE Λ E hE).ρ a 0)
    (ind_isRes_id (T := Set.univ) (P := (derivedEtalePullback Λ a).obj (LcE Λ E hE).P) (fun _ hx => (hx trivial).elim))
    (LcE Λ E hE).hρ isClosed_univ hs
  have s2 : (DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P).comp ψ₁ a 0 = DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P := by
    refine (hχ _ ?_).trans (hχ _ ?_).symm
    · beta_reduce
      rw [DerivedArrowOver.comp_assoc _ _ _ hg (Category.comp_id g) (Category.comp_id a) (add_zero 0) (add_zero 0) (add_zero 0),
        h1, ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id a) (Category.id_comp g) hg (add_zero 0) (add_zero 0)
        (add_zero 0), s1, DerivedArrowOver.id_comp]
    · beta_reduce
      rw [DerivedArrowOver.id_comp]
  have e1 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P) (LcE Λ E hE).ι (lo h (DerivedArrowOver.u g)) (Category.comp_id a)
    (Category.id_comp g) hg (add_zero 0) (add_zero 0) (add_zero 0)
  have e2 := DerivedArrowOver.comp_assoc (DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P) ψ₁ (LcE Λ E hE).ι hg (Category.comp_id g) (Category.comp_id a)
    (add_zero 0) (add_zero 0) (add_zero 0)
  refine e1.trans ((congrArg (fun t => (DerivedArrowOver.cartesianArrow a (LcE Λ E hE).P).comp t a 0) h2).trans (e2.symm.trans ?_))
  rw [s2]
theorem g0_of {n : ℤ} (w : LocallyClosedCohomology Λ (ClosedPair.cl E hE) n)
    (hw : ((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0).act w n = 0) : w ∈ Loc.G0 a (LocalisedConstant Λ (ClosedPair.cl E hE)) n := by
  have hc := (LcE Λ E hE).hι.2 ⟨κ, a⟩ (by simp [ClosedPair.cl])
  obtain ⟨θ, hθ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a (LocalisedConstant Λ (ClosedPair.cl E hE))).bij (𝟙 _) a (Category.id_comp a) 0 0 (add_zero 0)
    _).2 ((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0)
  have hθc : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hθ ▸ hc) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hθ' : θ.comp (DerivedArrowOver.cartesianArrow a _) a 0 = (DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0 := hθ
  refine LinearMap.mem_ker.2 ?_
  show (DerivedArrowOver.cartesianArrow a _).act w n = 0
  apply (bijective_act_of_isCartesianOfDegree hθc n).1
  beta_reduce
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp a) (zero_add n) (zero_add n) (add_zero 0), hθ']
  exact hw.trans (EtaleCohomologyTheory.act_zero _ _).symm
theorem pt_zero (ha : a (closedPoint κ) ∈ E) {n : ℤ} (hn : n ≠ 0) (w : LocallyClosedCohomology Λ (ClosedPair.cl E hE) n) :
    w ∈ Loc.G0 a (LocalisedConstant Λ (ClosedPair.cl E hE)) n := by
  apply g0_of
  obtain ⟨γ, hγc, -⟩ := pt_data (Λ := Λ) (hE := hE) ha
  obtain ⟨z, hz⟩ := (bijective_act_of_isCartesianOfDegree hγc n).2 (((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0).act w n)
  exact hz.symm.trans ((congrArg (fun c => γ.act c n) (pt_van n hn z)).trans (EtaleCohomologyTheory.act_zero _ _))
theorem pt_one (ha : a (closedPoint κ) ∈ E) {g : X ⟶ X} (hg : a ≫ g = a) (h : (ClosedPair.cl E hE).ClosedPairMapsTo g (ClosedPair.cl E hE))
    (w : LocallyClosedCohomology Λ (ClosedPair.cl E hE) 0) : localisedCohomologyPullback h 0 w - w ∈ Loc.G0 a (LocalisedConstant Λ (ClosedPair.cl E hE)) 0 := by
  apply g0_of
  refine ((((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0).actLinearMap 0 0 (add_zero 0)).map_sub (localisedCohomologyPullback h 0 w) w).trans
    (sub_eq_zero.2 ?_)
  show ((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0).act ((lo h (DerivedArrowOver.u g)).act w 0) 0 =
    ((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0).act w 0
  exact (DerivedArrowOver.act_act ((DerivedArrowOver.cartesianArrow a _).comp (LcE Λ E hE).ι a 0) (lo h (DerivedArrowOver.u g)) w hg (zero_add 0) (zero_add 0)
    (add_zero 0)).trans (congrArg (fun φ => DerivedArrowOver.act φ w 0) (pt_fix ha hg h))
end PointCohomologyVanishing
theorem projectiveLine_points {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : FiniteFixedPointsCohomology Λ l k := by
  intro κ _ _ _ Q Fr hFp E hE hfin hfix h n y
  have hv : VanOn (LocalisedConstant Λ (ClosedPair.cl E hE)) Eᶜ := (LocalizationExactTriple.res_lo (ProjectiveLineDegreeOneGluing.le_cl hE) rfl (done Λ Q.P)).1
  have hfx : ∀ a : Sp κ ⟶ Q.P, a ≫ Q.p = 𝟙 _ → a (closedPoint κ) ∈ E → a ≫ Fr = a := fun a ha haE =>
    HeckeCorrespondence.RationalPointReducedLift.pt_ext (f := Q.p) (by rw [Category.assoc, hFp, ha]) ha
      (by show Fr (a (closedPoint κ)) = _; exact hfix _ haE)
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · subst hn
    exact sub_eq_zero.1 (Loc.eq_zero_supp Q.p hE hfin hv _ fun a ha haE => PointCohomologyVanishing.pt_one haE (hfx a ha haE) h y)
  · exact Loc.eq_zero_supp Q.p hE hfin hv y fun a ha haE => PointCohomologyVanishing.pt_zero haE hn y
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ProjectiveLineVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
theorem univ_van (n : ℤ) (h : ∀ c : EtaleHypercohomology (done Λ X) n, c = 0) (y : LocallyClosedCohomology Λ (ClosedPair.univ X) n) : y = 0 := by
  have hρ : (lc (ClosedPair.univ X) (done Λ X)).ρ.IsCartesianOfDegree := DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => by
    convert (lc (ClosedPair.univ X) (done Λ X)).hρ.2 x trivial using 2
    simp
  have hι : (lc (ClosedPair.univ X) (done Λ X)).ι.IsCartesianOfDegree := DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => by
    convert (lc (ClosedPair.univ X) (done Λ X)).hι.2 x (by simp [ClosedPair.univ]) using 2
    simp
  apply (bijective_act_of_isCartesianOfDegree hι n).1
  obtain ⟨z, hz⟩ := (bijective_act_of_isCartesianOfDegree hρ n).2 ((lc (ClosedPair.univ X) (done Λ X)).ι.act y n)
  exact hz.symm.trans ((congrArg (fun c => (lc (ClosedPair.univ X) (done Λ X)).ρ.act c n) (h z)).trans
    ((EtaleCohomologyTheory.act_zero _ _).trans (EtaleCohomologyTheory.act_zero _ _).symm))
theorem p1_van {l k : ℕ} [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) (Q : P1 (Sp κ))
    (n : ℤ) (hn : n < 0 ∨ 2 < n) (y : LocallyClosedCohomology Λ (ClosedPair.univ Q.P) n) : y = 0 := by
  refine univ_van n (fun c => ?_) y
  rcases hn with h | h
  · exact sheaf_cohomology_neg_eq_zero _ n h c
  · have hg : EtaleCohomologyTheory.Good Λ 1 Q.p := ⟨P1.smooth Q, Q.pr,
      properBaseChange_projLine (cpt_inv (n := l ^ k) (by push_cast; exact pow_ne_zero _ hl) (𝟙 _)) Q⟩
    have := Good.cd hl hg (one Λ Q.P) n (by omega)
    exact Subsingleton.elim _ _
end ProjectiveLineVanishing
def ProjectiveLineH1Vanishing (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (Q : P1 (Sp κ)) (y : LocallyClosedCohomology Λ (ClosedPair.univ Q.P) 1), y = 0
def P1Deg0 (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (Q : P1 (Sp κ)) (N : ℕ) (Fr : Q.P ⟶ Q.P), IsFrobeniusOnProjectiveLine Q N Fr → 0 < N →
  ∀ (h : (ClosedPair.univ Q.P).ClosedPairMapsTo Fr (ClosedPair.univ Q.P)) (y : LocallyClosedCohomology Λ (ClosedPair.univ Q.P) 0), localisedCohomologyPullback h 0 y = y
def P1Deg2 (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ],
  (l : κ) ≠ 0 → ∀ (Q : P1 (Sp κ)) (N : ℕ) (Fr : Q.P ⟶ Q.P), IsFrobeniusOnProjectiveLine Q N Fr → 0 < N →
  ∀ (h : (ClosedPair.univ Q.P).ClosedPairMapsTo Fr (ClosedPair.univ Q.P)) (y : LocallyClosedCohomology Λ (ClosedPair.univ Q.P) 2), localisedCohomologyPullback h 2 y = (N : Λ) • y
theorem projectiveLine_cohomology_of_degrees {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (h1 : ProjectiveLineH1Vanishing Λ l k) (h0 : P1Deg0 Λ l k)
    (h2 : P1Deg2 Λ l k) : ProjectiveLinePowerMapCohomology Λ l k := by
  intro κ _ _ hl Q N Fr hF hN h n y
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · subst hn
    exact h0 hl Q N Fr hF hN h y
  · subst hn
    exact h2 hl Q N Fr hF hN h y
  · rcases lt_trichotomy n 1 with h' | rfl | h'
    · exact ProjectiveLineVanishing.p1_van hl Q n (Or.inl (by omega)) y
    · exact h1 hl Q y
    · exact ProjectiveLineVanishing.p1_van hl Q n (Or.inr (by omega)) y
theorem projectiveLineFrobenius' {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (h1 : ProjectiveLineH1Vanishing Λ l k) (h0 : P1Deg0 Λ l k)
    (h2 : P1Deg2 Λ l k) : ProjectiveLineFrobeniusCoef Λ l k :=
  projectiveLineFrobenius'_of (projectiveLine_cohomology_of_degrees h1 h0 h2) projectiveLine_points
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace PointRestrictionUniversal
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ] [IsAlgClosed κ]
open ProjectiveLineDegreeOneGluing PointCohomologyVanishing
variable {E : Set X} {C : D Λ X} {ρ : DerivedArrowOver (𝟙 X) 0 C (done Λ X)} {a : Sp κ ⟶ X}
theorem res_pt (hρ : IsRes E ρ) (ha : a (closedPoint κ) ∈ E) :
    ∃ γ : DerivedArrowOver (𝟙 (Sp κ)) 0 ((derivedEtalePullback Λ a).obj C) (done Λ (Sp κ)),
      γ.IsCartesianOfDegree ∧ γ.comp (DerivedArrowOver.u a) a 0 = (DerivedArrowOver.cartesianArrow a C).comp ρ a 0 := by
  have hc := hρ.2 ⟨κ, a⟩ ha
  obtain ⟨γ, hγ⟩ := ((Loc.isCart_unit (Λ := Λ) a).bij (𝟙 _) a (Category.id_comp a) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow a C).comp ρ a 0)
  exact ⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hγ ▸ hc) (Loc.isCart_unit a), hγ⟩
theorem res_zero (f : X ⟶ Sp κ) [IsProper f] (hE : IsClosed E) (hfin : E.Finite) (hρ : IsRes E ρ) {n : ℤ} (hn : n ≠ 0)
    (y : EtaleHypercohomology C n) : y = 0 := by
  refine Loc.eq_zero_supp f hE hfin hρ.1 y fun a _ haE => LinearMap.mem_ker.2 ?_
  show (DerivedArrowOver.cartesianArrow a C).act y n = 0
  obtain ⟨γ, hγ, -⟩ := res_pt hρ haE
  obtain ⟨z, hz⟩ := (bijective_act_of_isCartesianOfDegree hγ n).2 ((DerivedArrowOver.cartesianArrow a C).act y n)
  exact hz.symm.trans ((congrArg (fun c => γ.act c n) (pt_van n hn z)).trans (EtaleCohomologyTheory.act_zero _ _))
theorem res_s2 (hρ : IsRes E ρ) (ha : a (closedPoint κ) ∈ E) {g : X ⟶ X} (hg : a ≫ g = a) {F : DerivedArrowOver g 0 C C}
    (hF : F.comp ρ g 0 = ρ.comp (DerivedArrowOver.u g) g 0) : (DerivedArrowOver.cartesianArrow a C).comp F a 0 = DerivedArrowOver.cartesianArrow a C := by
  obtain ⟨γ, -, hγ⟩ := res_pt hρ ha
  have s1 : ((DerivedArrowOver.cartesianArrow a C).comp ρ a 0).comp (DerivedArrowOver.u g) a 0 = (DerivedArrowOver.cartesianArrow a C).comp ρ a 0 := by
    rw [← hγ, DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp a) hg hg (add_zero 0) (add_zero 0) (add_zero 0),
      u_comp_u a g a hg]
  have hs : Set.univ ⊆ a ⁻¹' E := fun y _ => by
    have : y = closedPoint κ := Subsingleton.elim _ _
    subst this
    exact ha
  obtain ⟨χ, -, hχ⟩ := IsRes.lift (m := 0) ((DerivedArrowOver.cartesianArrow a C).comp ρ a 0)
    (ind_isRes_id (T := Set.univ) (P := (derivedEtalePullback Λ a).obj C) (fun _ hx => (hx trivial).elim)) hρ isClosed_univ hs
  refine (hχ _ ?_).trans (hχ _ ?_).symm
  · beta_reduce
    rw [DerivedArrowOver.comp_assoc _ _ _ hg (Category.comp_id g) (Category.comp_id a) (add_zero 0) (add_zero 0) (add_zero 0),
      hF, ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id a) (Category.id_comp g) hg (add_zero 0) (add_zero 0)
      (add_zero 0), s1, DerivedArrowOver.id_comp]
  · beta_reduce
    rw [DerivedArrowOver.id_comp]
theorem res_fix (f : X ⟶ Sp κ) [IsProper f] (hE : IsClosed E) (hfin : E.Finite) (hρ : IsRes E ρ) {g : X ⟶ X}
    (hg : ∀ a : Sp κ ⟶ X, a ≫ f = 𝟙 _ → a (closedPoint κ) ∈ E → a ≫ g = a) {F : DerivedArrowOver g 0 C C}
    (hF : F.comp ρ g 0 = ρ.comp (DerivedArrowOver.u g) g 0) (y : EtaleHypercohomology C 0) : F.act y 0 = y := by
  refine sub_eq_zero.1 (Loc.eq_zero_supp f hE hfin hρ.1 _ fun a ha haE => LinearMap.mem_ker.2 ?_)
  refine ((((DerivedArrowOver.cartesianArrow a C).actLinearMap 0 0 (add_zero 0))).map_sub (F.act y 0) y).trans (sub_eq_zero.2 ?_)
  show (DerivedArrowOver.cartesianArrow a C).act (F.act y 0) 0 = (DerivedArrowOver.cartesianArrow a C).act y 0
  rw [DerivedArrowOver.act_act _ _ _ (hg a ha haE) (zero_add 0) (zero_add 0) (add_zero 0), res_s2 hρ haE (hg a ha haE) hF]
theorem univ_isCartesianOfDegree : (lc (ClosedPair.univ X) (done Λ X)).ρ.IsCartesianOfDegree ∧ (lc (ClosedPair.univ X) (done Λ X)).ι.IsCartesianOfDegree := by
  refine ⟨isCartesianOfDegree_of_isRes_univ (fun _ => trivial) (lc (ClosedPair.univ X) (done Λ X)).hρ, DerivedArrowOver.isCartesianOfDegree_of_small _ fun x _ => ?_⟩
  convert (lc (ClosedPair.univ X) (done Λ X)).hι.2 x (by simp [ClosedPair.univ]) using 2
  simp
theorem localisedCohomologyPullback_univ_eq_smul {g : X ⟶ X} (h : (ClosedPair.univ X).ClosedPairMapsTo g (ClosedPair.univ X)) (n : ℤ) (r : Λ)
    (H : ∀ c : EtaleHypercohomology (done Λ X) n, (DerivedArrowOver.u g).act c n = r • c) (y : LocallyClosedCohomology Λ (ClosedPair.univ X) n) : localisedCohomologyPullback h n y = r • y := by
  obtain ⟨hρ, hι⟩ := univ_isCartesianOfDegree (Λ := Λ) (X := X)
  obtain ⟨ψ₁, h1, h2⟩ := lo_spec h (DerivedArrowOver.u (Λ := Λ) g)
  apply (bijective_act_of_isCartesianOfDegree hι n).1
  obtain ⟨z, hz⟩ := (bijective_act_of_isCartesianOfDegree hρ n).2 ((lc (ClosedPair.univ X) (done Λ X)).ι.act y n)
  have hz' : (lc (ClosedPair.univ X) (done Λ X)).ρ.act z n = (lc (ClosedPair.univ X) (done Λ X)).ι.act y n := hz
  have e1 := DerivedArrowOver.act_act (lc (ClosedPair.univ X) (done Λ X)).ι (lo h (DerivedArrowOver.u g)) y (Category.id_comp g) (zero_add n)
    (zero_add n) (add_zero 0)
  have e2 := DerivedArrowOver.act_act ψ₁ (lc (ClosedPair.univ X) (done Λ X)).ι y (Category.comp_id g) (zero_add n) (zero_add n) (add_zero 0)
  have e3 := DerivedArrowOver.act_act ψ₁ (lc (ClosedPair.univ X) (done Λ X)).ρ z (Category.comp_id g) (zero_add n) (zero_add n) (add_zero 0)
  have e4 := DerivedArrowOver.act_act (lc (ClosedPair.univ X) (done Λ X)).ρ (DerivedArrowOver.u g) z (Category.id_comp g) (zero_add n) (zero_add n)
    (add_zero 0)
  have e5 : (lc (ClosedPair.univ X) (done Λ X)).ι.act (localisedCohomologyPullback h n y) n = ψ₁.act ((lc (ClosedPair.univ X) (done Λ X)).ι.act y n) n :=
    e1.trans ((congrArg (fun φ => DerivedArrowOver.act φ y n) h2).trans e2.symm)
  refine e5.trans ?_
  rw [← hz', e3, h1, ← e4, H z, DerivedArrowOver.act_smul, hz']
  exact (DerivedArrowOver.act_smul _ _ _ _).symm
end PointRestrictionUniversal
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ProjectiveLineCohomology
structure ExtensionByZeroData (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] {κ : Type} [Field κ] (Q : P1 (Sp κ)) where
  ζ₀ : κ
  h₀ : Prim (l ^ k) ζ₀
  B : D Λ Q.P
  e : DerivedArrowOver Q.j 0 (done Λ Q.A) B
  he : e.IsExt0
  G : cpt_Gam (l ^ k) Q (h₀.map (Scheme.ΓSpecIso (.of κ)).inv.hom) (DerivedArrowOver.u (Q.j ≫ Q.p)) e
  ι : DerivedArrowOver (𝟙 Q.P) 0 (done Λ Q.P) B
  w : (DerivedArrowOver.u Q.j).comp ι Q.j 0 = e
  C : D Λ Q.P
  R : Tri B (done Λ Q.P) C
  hR : R.a = ι
namespace ExtensionByZeroData
variable {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {Q : P1 (Sp κ)}
theorem nonempty (hl : (l : κ) ≠ 0) (Q : P1 (Sp κ)) : Nonempty (ExtensionByZeroData Λ l k Q) := by
  obtain ⟨ζ₀, h₀⟩ := exists_prim_pow_of_isAlgClosed (k := k) hl
  obtain ⟨B, e, he, -, -⟩ := exists_isExt0 Q.j (done Λ Q.A)
  obtain ⟨G⟩ := cpt_gam_exists Q (h₀.map (Scheme.ΓSpecIso (.of κ)).inv.hom) (bounded_single₂ _) (Loc.isCart_unit (Q.j ≫ Q.p)) he
  obtain ⟨ι, w⟩ := (bijective_comp_of_isExt0 he (Loc.isCart_unit Q.j) 0).2 e
  obtain ⟨C, R, hR⟩ := Tri.exists_cone ι
  exact ⟨⟨ζ₀, h₀, B, e, he, G, ι, w, C, R, hR⟩⟩
variable (c : ExtensionByZeroData Λ l k Q)
theorem van {n : ℤ} (hn : n ≠ 2) (y : EtaleHypercohomology c.B n) : y = 0 := by
  obtain ⟨y₁, hy₁⟩ := (PushforwardActionBijective₂.act_bij c.G.hφ n).2 y
  obtain ⟨x, hx⟩ := (DerivedArrowOver.comp_bijective_of_cartesian_over_id c.G.hw (g := 𝟙 _) (n - 2) n (by omega) (done Λ (Sp κ))).2 y₁
  have hx' : c.G.w.comp x (𝟙 _) n = y₁ := hx
  rw [← hy₁, ← hx', PointCohomologyVanishing.pt_van (n - 2) (by omega) x, DerivedArrowOver.comp_zero]
  exact EtaleCohomologyTheory.act_zero _ _
omit [IsAlgClosed κ] in
theorem surj (y : EtaleHypercohomology c.B 2) : ∃ x : EtaleHypercohomology (done Λ (Sp κ)) 0, c.G.v.act (c.G.ψ.act x 0) 2 = y := by
  obtain ⟨y₁, hy₁⟩ := (PushforwardActionBijective₂.act_bij c.G.hφ 2).2 y
  obtain ⟨x, hx⟩ := (DerivedArrowOver.comp_bijective_of_cartesian_over_id c.G.hw (g := 𝟙 _) 0 2 (by omega) (done Λ (Sp κ))).2 y₁
  have hx' : c.G.w.comp x (𝟙 _) 2 = y₁ := hx
  refine ⟨x, ?_⟩
  rw [← hy₁, ← hx', DerivedArrowOver.act_act _ _ _ (Category.id_comp _) (add_zero 0) (add_zero 2) (add_zero 2), ← c.G.ww,
    ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (add_zero 2) (zero_add 2) (zero_add 2), DerivedArrowOver.act_id_map]
omit [IsAlgClosed κ] in
theorem inf_closed (Q : P1 (Sp κ)) : IsClosed (Set.range Q.j)ᶜ := (IsOpenImmersion.isOpen_range Q.j).isClosed_compl
omit [IsAlgClosed κ] in
theorem inf_fin (Q : P1 (Sp κ)) : (Set.range Q.j)ᶜ.Finite := by
  obtain ⟨i, -, -, hr⟩ := Q.exists_inf
  rw [← hr, Loc.range_pt]
  exact Set.finite_singleton _
omit [IsAlgClosed κ] in
theorem hr : IsRes (Set.range Q.j)ᶜ c.R.b :=
  c.R.isSub_iff_isRes.1 (by rw [c.hR]; exact gam_isSub c.he (Loc.isCart_unit Q.j) c.w)
theorem c_zero {n : ℤ} (hn : n ≠ 0) (y : EtaleHypercohomology c.C n) : y = 0 :=
  PointRestrictionUniversal.res_zero Q.p (inf_closed Q) (inf_fin Q) c.hr hn y
include c in
theorem h_van {n : ℤ} (h0 : n ≠ 0) (h2 : n ≠ 2) (x : EtaleHypercohomology (done Λ Q.P) n) : x = 0 := by
  obtain ⟨y, hy⟩ := (c.R.hypercohomology_exact_second n x).1 (c.c_zero h0 _)
  rw [← hy, c.van h2 y]
  exact EtaleCohomologyTheory.act_zero _ _
include c in
theorem deg0 {g : Q.P ⟶ Q.P} (hg : ∀ a : Sp κ ⟶ Q.P, a ≫ Q.p = 𝟙 _ → a (closedPoint κ) ∈ (Set.range Q.j)ᶜ → a ≫ g = a)
    (x : EtaleHypercohomology (done Λ Q.P) 0) : (DerivedArrowOver.u g).act x 0 = x := by
  have H : c.R.b.act ((DerivedArrowOver.u g).act x 0 - x) 0 = 0 := by
    refine Loc.eq_zero_supp Q.p (inf_closed Q) (inf_fin Q) c.hr.1 _ fun a ha haE => LinearMap.mem_ker.2 ?_
    show (DerivedArrowOver.cartesianArrow a c.C).act (c.R.b.act ((DerivedArrowOver.u g).act x 0 - x) 0) 0 = 0
    obtain ⟨γ, -, hγ⟩ := PointRestrictionUniversal.res_pt c.hr haE
    have h0 : (DerivedArrowOver.u a).act ((DerivedArrowOver.u g).act x 0 - x) 0 = 0 := by
      refine (((DerivedArrowOver.u a).actLinearMap 0 0 (add_zero 0)).map_sub _ _).trans (sub_eq_zero.2 ?_)
      show (DerivedArrowOver.u a).act ((DerivedArrowOver.u g).act x 0) 0 = (DerivedArrowOver.u a).act x 0
      rw [DerivedArrowOver.act_act _ _ _ (hg a ha haE) (zero_add 0) (zero_add 0) (add_zero 0), ProjectiveLineDegreeOneGluing.u_comp_u a g a (hg a ha haE)]
    rw [DerivedArrowOver.act_act _ _ _ (Category.comp_id a) (zero_add 0) (zero_add 0) (add_zero 0), ← hγ,
      ← DerivedArrowOver.act_act _ _ _ (Category.id_comp a) (zero_add 0) (zero_add 0) (add_zero 0), h0]
    exact EtaleCohomologyTheory.act_zero _ _
  obtain ⟨y, hy⟩ := (c.R.hypercohomology_exact_second 0 _).1 H
  rw [c.van (by norm_num) y, EtaleCohomologyTheory.act_zero] at hy
  exact sub_eq_zero.1 hy.symm
end ExtensionByZeroData
end ProjectiveLineCohomology
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace FrobeniusZeroInfinityFixed
variable {κ : Type} [Field κ] [IsAlgClosed κ] {Q : P1 (Sp κ)} {N : ℕ} {Fr : Q.P ⟶ Q.P}
theorem sectionZeroSet_pow {Y : SmallScheme₂} (t : Γ(Y, ⊤)) {N : ℕ} (hN : 0 < N) : SectionZeroSet (t ^ N) = SectionZeroSet t := by
  simp only [SectionZeroSet, Scheme.basicOpen_pow _ _ hN]
theorem inf_one {a b : Sp κ ⟶ Q.P} (ha : a ≫ Q.p = 𝟙 _) (hb : b ≫ Q.p = 𝟙 _) (ha' : a (closedPoint κ) ∉ Set.range Q.j)
    (hb' : b (closedPoint κ) ∉ Set.range Q.j) : a = b := by
  obtain ⟨i, -, -, hr⟩ := Q.exists_inf
  have h1 : a (closedPoint κ) ∈ Set.range i := hr ▸ ha'
  have h2 : b (closedPoint κ) ∈ Set.range i := hr ▸ hb'
  rw [Loc.range_pt] at h1 h2
  exact HeckeCorrespondence.RationalPointReducedLift.pt_ext ha hb (h1.trans h2.symm)
theorem fr_inf (hF : IsFrobeniusOnProjectiveLine Q N Fr) (hN : 0 < N) {a : Sp κ ⟶ Q.P} (ha : a ≫ Q.p = 𝟙 _)
    (hi : a (closedPoint κ) ∉ Set.range Q.j) : a ≫ Fr = a := by
  obtain ⟨hp, -, a', h1, h2⟩ := hF
  have hj' : a (closedPoint κ) ∈ Set.range Q.j' := (Q.cov _).resolve_left hi
  obtain ⟨b, hb⟩ : ∃ y : Sp κ ⟶ Q.A', y ≫ Q.j' = a := exists_geomPoint_factor_of_mem_range (z := ⟨κ, a⟩) hj'
  subst hb
  have hb0 : b (closedPoint κ) ∈ SectionZeroSet (Q.t' ^ N) := by
    rw [sectionZeroSet_pow _ hN]
    exact fun h => hi ((Q.ov' _).2 h)
  have hc : a' (b (closedPoint κ)) ∈ SectionZeroSet Q.t' := sectionZeroSet_subset_preimage h2.symm hb0
  refine inf_one (by rw [Category.assoc, hp, ha]) ha ?_ hi
  have e : (b ≫ Q.j') ≫ Fr = (b ≫ a') ≫ Q.j' := by rw [Category.assoc, Category.assoc, h1]
  rw [e]
  exact fun h => hc ((Q.ov' _).1 h)
theorem fr_range (hF : IsFrobeniusOnProjectiveLine Q N Fr) (hN : 0 < N) {a : Q.A ⟶ Q.A} (h1 : a ≫ Q.j = Q.j ≫ Fr) (x : Q.P) :
    Fr x ∈ Set.range Q.j ↔ x ∈ Set.range Q.j := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨i, hi, -, hr⟩ := Q.exists_inf
    have h2 : x ∈ Set.range i := hr ▸ hx
    obtain ⟨y, rfl⟩ := h2
    obtain rfl : y = closedPoint κ := Subsingleton.elim _ _
    have e := fr_inf hF hN hi hx
    have e2 : Fr (i (closedPoint κ)) = i (closedPoint κ) := by
      show (i ≫ Fr) (closedPoint κ) = _
      rw [e]
    rw [e2] at h
    exact hx h
  · rintro ⟨y, rfl⟩
    refine ⟨a y, ?_⟩
    show (a ≫ Q.j) y = (Q.j ≫ Fr) y
    rw [h1]
theorem sq_fr (hF : IsFrobeniusOnProjectiveLine Q N Fr) (hN : 0 < N) {a : Q.A ⟶ Q.A} (h1 : a ≫ Q.j = Q.j ≫ Fr) :
    IsPullback Q.j a Fr Q.j := by
  have hr : Set.range Q.j = Set.range (pullback.fst Fr Q.j) := by
    rw [Scheme.Pullback.range_fst]
    ext x
    exact (fr_range hF hN h1 x).symm
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac Q.j (pullback.fst Fr Q.j) hr
  have hs : (IsOpenImmersion.isoOfRangeEq Q.j (pullback.fst Fr Q.j) hr).hom ≫ pullback.snd Fr Q.j = a := by
    rw [← cancel_mono Q.j, Category.assoc, ← pullback.condition, ← Category.assoc, hfac, h1]
  exact IsPullback.of_iso_pullback ⟨h1.symm⟩ (IsOpenImmersion.isoOfRangeEq Q.j (pullback.fst Fr Q.j) hr) hfac hs
omit [IsAlgClosed κ] in
theorem sig_fix {a : Q.A ⟶ Q.A} (h1 : a ≫ Q.j = Q.j ≫ Fr) (h2 : fn a Q.t = Q.t ^ N) (hp : Fr ≫ Q.p = Q.p)
    (hN : 0 < N) {σ : Sp κ ⟶ Q.A} (hσ : σ ≫ Q.j ≫ Q.p = 𝟙 _) (ht : fn σ Q.t = 0) : σ ≫ a = σ := by
  refine (Q.a1 _ (𝟙 _) (fun _ => 0)).unique ⟨?_, fun _ => ?_⟩ ⟨hσ, fun _ => ht⟩
  · rw [Category.assoc, ← Category.assoc a, h1, Category.assoc, hp, hσ]
  · show fn (σ ≫ a) Q.t = 0
    rw [fn_comp_apply_kummer, h2, kap_fn_pow, ht, zero_pow hN.ne']
end FrobeniusZeroInfinityFixed
theorem projectiveLineH1Vanishing_holds {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : ProjectiveLineH1Vanishing Λ l k := by
  intro κ _ _ hl Q y
  obtain ⟨c⟩ := ProjectiveLineCohomology.ExtensionByZeroData.nonempty (Λ := Λ) (k := k) hl Q
  exact ProjectiveLineVanishing.univ_van 1 (fun x => c.h_van (by norm_num) (by norm_num) x) y
theorem p1Deg0 {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] : P1Deg0 Λ l k := by
  intro κ _ _ hl Q N Fr hF hN h y
  obtain ⟨c⟩ := ProjectiveLineCohomology.ExtensionByZeroData.nonempty (Λ := Λ) (k := k) hl Q
  have := PointRestrictionUniversal.localisedCohomologyPullback_univ_eq_smul h 0 1 (fun x => by
    rw [one_smul]
    exact c.deg0 (fun a ha hi => FrobeniusZeroInfinityFixed.fr_inf hF hN ha hi) x) y
  simpa using this
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ProjectiveLineDegreeTwo
open ProjectiveLineCohomology
variable {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] {κ : Type} [Field κ] [IsAlgClosed κ] {Q : P1 (Sp κ)}
  (c : ExtensionByZeroData Λ l k Q)
abbrev hA : Prim (l ^ k) (fn (Q.j ≫ Q.p) ((Scheme.ΓSpecIso (.of κ)).inv.hom c.ζ₀)) :=
  (c.h₀.map (Scheme.ΓSpecIso (.of κ)).inv.hom).fn (Q.j ≫ Q.p)
def bg : DerivedArrowOver (𝟙 Q.A) 2 (done Λ Q.A) c.G.P := kummerGysinArrow (l ^ k) (hA c) _ c.G.hρ
omit [IsAlgClosed κ] [Coef Λ l k] in
theorem u_eq (Q : P1 (Sp κ)) : Q.t - fn (Q.j ≫ Q.p) 0 = Q.t := by simp [fn]
variable {N : ℕ} {Fr : Q.P ⟶ Q.P} {a : Q.A ⟶ Q.A}
omit [IsAlgClosed κ] in
theorem exists_psi (h2 : fn a Q.t = Q.t ^ N) (hN : 0 < N) :
    ∃ ψa : DerivedArrowOver a 0 c.G.P c.G.P, ψa.comp c.G.ρ a 0 = c.G.ρ.comp (DerivedArrowOver.u a) a 0 := by
  have e : (Q.t - fn (Q.j ≫ Q.p) 0) ^ N = fn a (Q.t - fn (Q.j ≫ Q.p) 0) := by rw [u_eq, h2]
  have hs : SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0) ⊆ a ⁻¹' SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) 0) := fun x hx =>
    sectionZeroSet_subset_preimage e (by rw [FrobeniusZeroInfinityFixed.sectionZeroSet_pow _ hN]; exact hx)
  obtain ⟨ψ, h, -⟩ := IsRes.lift (m := 0) (DerivedArrowOver.u a) c.G.hρ c.G.hρ (isClosed_sectionZeroSet _) hs
  exact ⟨ψ, h⟩
omit [IsAlgClosed κ] in
theorem key (h1 : a ≫ Q.j = Q.j ≫ Fr) (h2 : fn a Q.t = Q.t ^ N) (hp : Fr ≫ Q.p = Q.p) (hN : 0 < N)
    {ψa : DerivedArrowOver a 0 c.G.P c.G.P} (hw : ψa.comp c.G.ρ a 0 = c.G.ρ.comp (DerivedArrowOver.u a) a 0) :
    (DerivedArrowOver.u a).comp (bg c) a 2 = (N : Λ) • (bg c).comp ψa a 2 := by
  have hρ' : IsRes (SectionZeroSet ((Q.t - fn (Q.j ≫ Q.p) 0) ^ N)) c.G.ρ := by
    rw [FrobeniusZeroInfinityFixed.sectionZeroSet_pow _ hN]
    exact c.G.hρ
  have e₁ : fn (Q.j ≫ Q.p) ((Scheme.ΓSpecIso (.of κ)).inv.hom c.ζ₀) =
      fn a (fn (Q.j ≫ Q.p) ((Scheme.ΓSpecIso (.of κ)).inv.hom c.ζ₀)) := by
    rw [← fn_comp_apply_kummer, ← Category.assoc, h1, Category.assoc, hp]
  have e₂ : (Q.t - fn (Q.j ≫ Q.p) 0) ^ N = fn a (Q.t - fn (Q.j ≫ Q.p) 0) := by rw [u_eq, h2]
  have nat := isKummerGysinMap.nat (g := a) (m := 0) (c := 2) (by norm_num) (DerivedArrowOver.u a) ψa hw e₁ e₂
    (isKummerGysinMap_bet (l ^ k) (hA c) _ hρ') (isKummerGysinMap_bet (l ^ k) (hA c) _ c.G.hρ)
  have H : ∀ {U : SmallScheme₂} (j : U ⟶ Q.A) (hu : IsUnit (fn j (Q.t - fn (Q.j ≫ Q.p) 0)))
      (huN : IsUnit (fn j ((Q.t - fn (Q.j ≫ Q.p) 0) ^ N))) (A : D Λ U),
      kap (l ^ k) ((hA c).fn j) huN A = (N : Λ) • kap (l ^ k) ((hA c).fn j) hu A := fun j hu huN A => by
    have huN' := hu.pow N
    rw [KummerClassPowers.kap_congr ((hA c).fn j) (kap_fn_pow j _ N) huN huN' A]
    refine KummerClassPowers.kap_field ((hA c).fn j) hu N (fun hd => ?_) huN' A
    rw [← kap_fn_pow, ← kap_fn_pow, ← map_pow]
    have hc : N.Coprime (l ^ k) :=
      Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd (Coef.pr (Λ := Λ) (k := k))).2 hd).symm
    exact ((KummerClassPowers.prim_pow (pow_pos (Coef.pr (Λ := Λ) (k := k)).pos k) c.h₀ hc).map _ |>.fn _).fn j
  have hb := KummerClassPowers.bet_pow_eq_smul (hA c) N hN c.G.hρ hρ' H
  rw [hb, DerivedArrowOver.smul_comp] at nat
  exact nat.symm
omit [IsAlgClosed κ] in
theorem alpha_eq : c.G.α = DerivedArrowOver.u c.G.σ := by
  apply ((Loc.isCart_unit (Λ := Λ) (Q.j ≫ Q.p)).bij c.G.σ (𝟙 _) c.G.hσ 0 0 (add_zero 0) _).1
  show c.G.α.comp (DerivedArrowOver.u (Q.j ≫ Q.p)) (𝟙 _) 0 c.G.hσ = (DerivedArrowOver.u c.G.σ).comp (DerivedArrowOver.u (Q.j ≫ Q.p)) (𝟙 _) 0 c.G.hσ
  rw [c.G.hα, ProjectiveLineDegreeOneGluing.u_comp_u _ _ _ c.G.hσ]
  exact (DerivedArrowOver.cst_id _).symm
omit [IsAlgClosed κ] in
theorem phi_fix (hσa : c.G.σ ≫ a = c.G.σ) {ψa : DerivedArrowOver a 0 c.G.P c.G.P}
    (hw : ψa.comp c.G.ρ a 0 = c.G.ρ.comp (DerivedArrowOver.u a) a 0) : c.G.φσ.comp ψa c.G.σ 0 = c.G.φσ := by
  obtain ⟨χ, -, hχ⟩ := IsRes.lift (m := 0) c.G.α (ind_isRes_id (T := Set.univ) (P := done Λ (Sp κ))
    (fun _ hx => (hx trivial).elim)) c.G.hρ' isClosed_univ (fun y _ => ⟨y, rfl⟩)
  refine (hχ _ ?_).trans (hχ _ ?_).symm
  · beta_reduce
    rw [DerivedArrowOver.comp_assoc _ _ _ hσa (Category.comp_id a) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hw,
      ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id _) (Category.id_comp a) hσa (add_zero 0) (add_zero 0) (add_zero 0),
      c.G.wσ, DerivedArrowOver.id_comp, alpha_eq, ProjectiveLineDegreeOneGluing.u_comp_u _ _ _ hσa]
  · beta_reduce
    rw [c.G.wσ, DerivedArrowOver.id_comp]
omit [IsAlgClosed κ] in
theorem comp_frobenius_eq_comp (h1 : a ≫ Q.j = Q.j ≫ Fr) {FB : DerivedArrowOver Fr 0 c.B c.B}
    (hFB : c.ι.comp FB Fr 0 = (DerivedArrowOver.u Fr).comp c.ι Fr 0) :
    c.e.comp FB (Q.j ≫ Fr) 0 = (DerivedArrowOver.u a).comp c.e (Q.j ≫ Fr) 0 h1 := by
  rw [← c.w, DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id Q.j) (Category.id_comp Fr) rfl (add_zero 0) (add_zero 0) (add_zero 0),
    hFB, ← DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id Fr) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    ProjectiveLineDegreeOneGluing.u_comp_u _ _ _ rfl,
    ← DerivedArrowOver.comp_assoc _ _ _ h1 (Category.comp_id Q.j) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    ProjectiveLineDegreeOneGluing.u_comp_u _ _ _ h1]
omit [IsAlgClosed κ] in
theorem g_eq (h1 : a ≫ Q.j = Q.j ≫ Fr) (h2 : fn a Q.t = Q.t ^ N) (hp : Fr ≫ Q.p = Q.p) (hN : 0 < N)
    (sq : IsPullback Q.j a Fr Q.j) {ψa : DerivedArrowOver a 0 c.G.P c.G.P} (hw : ψa.comp c.G.ρ a 0 = c.G.ρ.comp (DerivedArrowOver.u a) a 0)
    {FB : DerivedArrowOver Fr 0 c.B c.B} (hFB : c.ι.comp FB Fr 0 = (DerivedArrowOver.u Fr).comp c.ι Fr 0) {FP : DerivedArrowOver Fr 0 c.G.P' c.G.P'}
    (hFP : c.G.eP.comp FP (Q.j ≫ Fr) 0 = ψa.comp c.G.eP (Q.j ≫ Fr) 0 h1) :
    FB.comp c.G.v Fr 2 = (N : Λ) • c.G.v.comp FP Fr 2 := by
  have wv : c.e.comp c.G.v Q.j 2 = (bg c).comp c.G.eP Q.j 2 := c.G.wv
  obtain ⟨z, -, hz⟩ := c.G.heP.bij sq c.e c.he.1 2 ((N : Λ) • (bg c).comp ψa a 2)
  refine (hz _ ?_).trans (hz _ ?_).symm
  · beta_reduce
    rw [← DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id Fr) (Category.comp_id _) (add_zero 0) (zero_add 2) (zero_add 2),
      comp_frobenius_eq_comp c h1 hFB,
      DerivedArrowOver.comp_assoc _ _ _ h1 (Category.comp_id Q.j) (Category.comp_id _) (add_zero 0) (zero_add 2) (zero_add 2), wv,
      ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id a) (Category.id_comp Q.j) h1 (zero_add 2) (add_zero 2) (add_zero 2),
      key c h1 h2 hp hN hw]
  · beta_reduce
    rw [DerivedArrowOver.comp_smul, ← DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id Q.j) (Category.id_comp Fr) rfl (zero_add 2) (add_zero 2)
      (add_zero 2), wv,
      DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp Q.j) rfl rfl (add_zero 2) (add_zero 0) (add_zero 2), hFP,
      ← DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp a) h1 h1 (add_zero 2) (add_zero 0) (add_zero 2), DerivedArrowOver.smul_comp]
omit [IsAlgClosed κ] in
theorem fp_psi (h1 : a ≫ Q.j = Q.j ≫ Fr) (hp : Fr ≫ Q.p = Q.p) (hσa : c.G.σ ≫ a = c.G.σ)
    {ψa : DerivedArrowOver a 0 c.G.P c.G.P} (hw : ψa.comp c.G.ρ a 0 = c.G.ρ.comp (DerivedArrowOver.u a) a 0) {FP : DerivedArrowOver Fr 0 c.G.P' c.G.P'}
    (hFP : c.G.eP.comp FP (Q.j ≫ Fr) 0 = ψa.comp c.G.eP (Q.j ≫ Fr) 0 h1) : FP.comp c.G.ψ Q.p 0 hp = c.G.ψ := by
  have hs : (c.G.σ ≫ Q.j) ≫ Fr = c.G.σ ≫ Q.j := by
    rw [Category.assoc, ← h1, ← Category.assoc, hσa]
  have e1 : (c.G.φσ.comp c.G.eP (c.G.σ ≫ Q.j) 0).comp FP (c.G.σ ≫ Q.j) 0 hs = c.G.φσ.comp c.G.eP (c.G.σ ≫ Q.j) 0 := by
    rw [DerivedArrowOver.comp_assoc _ _ _ rfl rfl hs (add_zero 0) (add_zero 0) (add_zero 0), hFP,
      ← DerivedArrowOver.comp_assoc _ _ _ hσa h1 rfl (add_zero 0) (add_zero 0) (add_zero 0), phi_fix c hσa hw]
  have h3 : (c.G.σ ≫ Q.j) ≫ Q.p = 𝟙 _ := by rw [Category.assoc, c.G.hσ]
  apply (c.G.hθ.bij Q.p (𝟙 _) h3 0 0 (add_zero 0) _).1
  show (c.G.φσ.comp c.G.eP (c.G.σ ≫ Q.j) 0).comp (FP.comp c.G.ψ Q.p 0 hp) (𝟙 _) 0 h3 =
    (c.G.φσ.comp c.G.eP (c.G.σ ≫ Q.j) 0).comp c.G.ψ (𝟙 _) 0 h3
  rw [← DerivedArrowOver.comp_assoc _ _ _ hs hp h3 (add_zero 0) (add_zero 0) (add_zero 0), e1]
include c in
theorem deg2 (hF : IsFrobeniusOnProjectiveLine Q N Fr) (hN : 0 < N) (x : EtaleHypercohomology (done Λ Q.P) 2) : (DerivedArrowOver.u Fr).act x 2 = (N : Λ) • x := by
  obtain ⟨hp, ⟨a, h1, h2⟩, -⟩ := id hF
  obtain ⟨ψa, hw⟩ := exists_psi c h2 hN
  have sq := FrobeniusZeroInfinityFixed.sq_fr hF hN h1
  have hσa : c.G.σ ≫ a = c.G.σ := FrobeniusZeroInfinityFixed.sig_fix h1 h2 hp hN c.G.hσ c.G.ht
  have hsub : IsSub (Set.range Q.j)ᶜ c.ι := gam_isSub c.he (Loc.isCart_unit Q.j) c.w
  obtain ⟨FB, hFB, -⟩ := IsSub.lift (m := 0) (DerivedArrowOver.u Fr) hsub hsub (ExtensionByZeroData.inf_closed Q)
    (fun y hy => (FrobeniusZeroInfinityFixed.fr_range hF hN h1 y).not.2 hy)
  obtain ⟨FP, hFP, -⟩ := c.G.heP.bij sq c.G.eP c.G.heP.1 0 ψa
  have hg := g_eq c h1 h2 hp hN sq hw hFB hFP
  have hf := fp_psi c h1 hp hσa hw hFP
  obtain ⟨y, hy⟩ := (c.R.hypercohomology_exact_second 2 x).1 (c.c_zero (by norm_num) _)
  obtain ⟨m, hm⟩ := c.surj y
  have hFw : FP.act (c.G.ψ.act m 0) 0 = c.G.ψ.act m 0 := by
    rw [DerivedArrowOver.act_act _ _ _ hp (add_zero 0) (add_zero 0) (add_zero 0), hf]
  have hFy : FB.act y 2 = (N : Λ) • y := by
    rw [← hm, DerivedArrowOver.act_act _ _ _ (Category.comp_id Fr) (add_zero 2) (zero_add 2) (zero_add 2), hg, DerivedArrowOver.smul_act,
      ← DerivedArrowOver.act_act _ _ _ (Category.id_comp Fr) (add_zero 0) (add_zero 2) (add_zero 2), hFw]
  rw [← hy, c.hR, DerivedArrowOver.act_act _ _ _ (Category.comp_id Fr) (zero_add 2) (zero_add 2) (add_zero 0), ← hFB,
    ← DerivedArrowOver.act_act _ _ _ (Category.id_comp Fr) (zero_add 2) (zero_add 2) (add_zero 0), hFy, DerivedArrowOver.act_smul]
end ProjectiveLineDegreeTwo
theorem p1Deg2 {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] : P1Deg2 Λ l k := by
  intro κ _ _ hl Q N Fr hF hN h y
  obtain ⟨c⟩ := ProjectiveLineCohomology.ExtensionByZeroData.nonempty (Λ := Λ) (k := k) hl Q
  exact PointRestrictionUniversal.localisedCohomologyPullback_univ_eq_smul h 2 _ (fun x => ProjectiveLineDegreeTwo.deg2 c hF hN x) y
theorem projectiveLineFrobenius'_field {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] : ProjectiveLineFrobeniusCoef Λ l k :=
  projectiveLineFrobenius' projectiveLineH1Vanishing_holds p1Deg0 p1Deg2
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace ClosedVanishingInduction
open HeckeVariableTruncation InvariantStrata ClosedStrataExactness StratumVanishingInjective PlaceAnnihilationStep GenericHeckeElementAction
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {ι : Type} [Fintype ι] {w : ι → AutomorphyLiftingStatement.Pl E} {G : ∀ v, Geo A (w v)} {Λ : Type} [Field Λ]
theorem zero_of_empty {X : SmallScheme₂} {T : Set X} (h : IsClosed T) (e : T = ∅) (b : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.cl T h) b) : y = 0 := by
  subst e
  exact hl_empty h b y
theorem van_congr {X : SmallScheme₂} {T T' : Set X} (h : IsClosed T) (h' : IsClosed T') (e : T = T') {b : ℤ} {z : LocallyClosedCohomology Λ (ClosedPair.univ X) b}
    (hz : localisedCohomologyPullback (ru h) b z = 0) : localisedCohomologyPullback (ru h') b z = 0 := by
  subst e
  exact hz
omit [Fintype ι] in
theorem cl_I (I : Finset ι) : IsClosed (⋃ v ∈ I, (G v).Y) :=
  I.finite_toSet.isClosed_biUnion fun v _ => (G v).clY
variable [IsAlgClosed (ResidueField O)] [Good A.fs] [IsQuasiCompactSeparated A.Xs]
theorem van_I (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints) (hO : OpFun Λ) (hN : OpNat Λ) (hE : ResultantIdealMembership) (hS : Stab G) {cl : ι → ℕ → CorrespondenceWithTrace Λ A.fs}
    (hC : ∀ v, LettersAtPlace G v (cl v)) {b : ℤ} {M : Type*} [AddCommGroup M] [Module Λ M] {R : Type} [CommRing R]
    (Φ : R →+* Module.End Λ M) (U : M →ₗ[Λ] LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b) (g : ι → R)
    (θ : ι → MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b)) (hθ : ∀ v, IsTh (cl v) (ClosedPair.univ A.Xs) b (θ v))
    (hg : ∀ v x, U (Φ (g v) x) = θ v (pD (UnitarySimilitudeShimura.qw (w v)) * pE (UnitarySimilitudeShimura.qw (w v)) * pR (UnitarySimilitudeShimura.qw (w v))) (U x)) (I : Finset ι) :
    ∀ x, localisedCohomologyPullback (ru (cl_I (G := G) I)) b (U (Φ (∏ v ∈ I, g v) x)) = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact fun x => zero_of_empty _ (by simp) b _
  | insert v I hv ih =>
    intro x
    have iT : IsInv G (⋃ u ∈ I, (G u).Y) := isInvariant_biUnion I _ (inv_Y hS)
    have := place_step hA hJ hO hN hE hS (hC v) (cl_I (G := G) I) iT (hθ v) _ (ih x)
    rw [← hg] at this
    rw [Finset.prod_insert hv, map_mul, Module.End.mul_apply]
    refine van_congr _ _ ?_ this
    rw [Finset.set_biUnion_insert, Set.union_comm]
end ClosedVanishingInduction
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace FrobeniusPolynomialIdentityCore
open HeckeVariableTruncation InvariantStrata ClosedStrataExactness StratumVanishingInjective PlaceAnnihilationStep GenericHeckeElementAction ClosedVanishingInduction
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {ι : Type} [Fintype ι] {w : ι → AutomorphyLiftingStatement.Pl E} {G : ∀ v, Geo A (w v)} {Λ : Type} [Field Λ]
theorem core [IsAlgClosed (ResidueField O)] [Good A.fs] [IsQuasiCompactSeparated A.Xs] {l k : ℕ} [Coef Λ l k] (hA : LocalisedArrowFunctoriality Λ) (hJ : JacobsonStableOfStableOnPoints)
    (hO : OpFun Λ) (hN : OpNat Λ) (hE : ResultantIdealMembership) (hCl : LocalisedCohomologyClosedSubscheme Λ) (hl : IsUnit (l : O)) (hS : Stab G)
    (hi : ∀ b : ℤ, Function.Injective (puL Λ A.i b))
    (hV4 : ∀ ⦃Y₀ : SmallScheme₂⦄ (i : Y₀ ⟶ A.Xs) [IsClosedImmersion i], Set.range i = ⋃ v, (G v).Y →
      ∀ b : ℤ, b < n → Function.Injective (puL Λ i b))
    {cl : ι → ℕ → CorrespondenceWithTrace Λ A.fs} (hC : ∀ v, LettersAtPlace G v (cl v))
    (hop : ∀ v j, 1 ≤ j → j ≤ 4 → ∃ h : (cl v j).Adm (ClosedPair.univ _) (ClosedPair.univ _), ∀ (b : ℤ)
      (T : Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b)), IsHecke Λ ((G v).T j).d₁ ((G v).T j).d₂ b T →
      ∀ y : EtaleHypercohomology (done Λ A.X) b, ∃ y' : EtaleHypercohomology (done Λ A.X) b, puL Λ A.g b y' = T (puL Λ A.g b y) ∧
        ∀ z z', IsGlobalClass (puL Λ A.i b y) z → IsGlobalClass (puL Λ A.i b y') z' → (cl v j).IsCorrespondenceImage h b z z') :
    ∃ N : ℕ, ∀ b : ℤ, b < n → ∀ (R : Type) [CommRing R] (ρ : R →+* Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b)) (t : ι → ℕ → R),
      (∀ v, t v 0 = 1) → (∀ v j, 1 ≤ j → j ≤ 4 → IsHecke Λ ((G v).T j).d₁ ((G v).T j).d₂ b (ρ (t v j))) →
      ρ ((∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v)) ^ N) = 0 := by
  classical
  refine ⟨3, fun b hb R _ ρ t h0 hH => ?_⟩
  have : Smooth A.f := SmoothOfRelativeDimension.smooth n _
  let e : EtaleHypercohomology (done Λ A.X) b ≃ₗ[Λ] EtaleHypercohomology (done Λ A.Xe) b :=
    LinearEquiv.ofBijective (puL Λ A.g b) (DworkFamily.DworkPicardLefschetz.smoothTraitGenericRestriction_holds Λ l k O K hl A.X A.Xe A.f A.fe A.g A.sqe b)
  let Φ : R →+* Module.End Λ (EtaleHypercohomology (done Λ A.X) b) :=
    { toFun := fun r => e.symm.toLinearMap ∘ₗ ρ r ∘ₗ e.toLinearMap
      map_one' := by ext y; simp
      map_mul' := fun r s => by ext y; simp
      map_zero' := by ext y; simp
      map_add' := fun r s => by ext y; simp }
  let U : EtaleHypercohomology (done Λ A.X) b →ₗ[Λ] LocallyClosedCohomology Λ (ClosedPair.univ A.Xs) b := uL A.Xs b ∘ₗ puL Λ A.i b
  have su : ∀ v, ∀ j, 1 ≤ j → j ≤ 5 → IsStableStratum (cl v j) (ClosedPair.univ A.Xs) := fun v =>
    isStableStratum_closedPair hJ (hC v) isClosed_univ isClosed_empty (inv_univ (G := G)) (inv_empty (G := G))
  choose θ hθ using fun v => (hC v).real (ClosedPair.univ A.Xs) (su v) b
  have hlink : ∀ v j, 1 ≤ j → j ≤ 4 → ∀ x, U (Φ (t v j) x) = θ v (MvPolynomial.X j) (U x) := by
    intro v j h1 h4 x
    obtain ⟨h, hh⟩ := hop v j h1 h4
    obtain ⟨y', e1, e2⟩ := hh b _ (hH v j h1 h4) x
    have ey : Φ (t v j) x = y' := by
      show e.symm (ρ (t v j) (e x)) = y'
      rw [LinearEquiv.symm_apply_eq]
      exact e1.symm
    have hop2 := e2 _ _ (isU_uL _ _ _) (isU_uL _ _ _)
    rw [ey]
    exact (hO (cl v j) h b _).unique hop2 ((hθ v).1.2 j h1 (by omega) h _)
  have hg : ∀ v x, U (Φ (genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v) ^ 3) x) =
      θ v (pD (UnitarySimilitudeShimura.qw (w v)) * pE (UnitarySimilitudeShimura.qw (w v)) * pR (UnitarySimilitudeShimura.qw (w v))) (U x) := fun v x =>
    link_gen Φ (θ v) U (t v) _ (h0 v) (hθ v).1.1 (hlink v) x
  have key := van_I hA hJ hO hN hE hS hC Φ U _ θ (fun v => (hθ v).1) hg Finset.univ
  have hT : (⋃ v ∈ (Finset.univ : Finset ι), (G v).Y) = ⋃ v, (G v).Y := by simp
  obtain ⟨Y₀, i, hci, hr, he⟩ := hCl _ (cl_I (G := G) Finset.univ)
  obtain ⟨e', he'⟩ := he b
  have hz : ∀ x, Φ (∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v) ^ 3) x = 0 := by
    intro x
    apply hi b
    apply hV4 i (hr.trans hT) b hb
    have h3 := he' (ru (cl_I (G := G) Finset.univ)) _ _ (isU_uL A.Xs b (puL Λ A.i b (Φ (∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v) ^ 3) x)))
    have h4 : localisedCohomologyPullback (ru (cl_I (G := G) Finset.univ)) b
        (uL A.Xs b (puL Λ A.i b (Φ (∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v) ^ 3) x))) = 0 := key x
    rw [h4, map_zero] at h3
    rw [map_zero, map_zero]
    exact h3.symm
  refine LinearMap.ext fun y => ?_
  rw [← Finset.prod_pow]
  have h6 : e (Φ (∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v) ^ 3) (e.symm y)) = ρ (∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v) ^ 3) y := by
    show e (e.symm (ρ _ (e (e.symm y)))) = _
    simp
  rw [← h6, hz, map_zero]
  rfl
end FrobeniusPolynomialIdentityCore
open InvariantStrata StratumVanishingInjective FrobeniusPolynomialIdentityCore
theorem cohV_gen (Λ : Type) [Field Λ] {l k : ℕ} [Coef Λ l k] (hA : LocalisedArrowFunctoriality Λ) (hO : OpFun Λ) (hRe : RealiseS Λ l)
    (hGL : GenLink Λ l) (h5 : SuperspecialStepFiniteFibres Λ l) (hE : ResultantIdealMembership) : GenericFibreCohomologyKilled Λ l := by
  intro O K _ _ _ _ n A E _ _ ι _ w G hl hS hi hV4
  have hac : IsAlgClosed (ResidueField O) := @Trait.cl' O K _ _ _ _
  obtain ⟨Xsb, fsb, js, hjs, hproj, hcomp, -, hGood⟩ := specialFibreQuasiProjective_holds O K n A
  have := hjs
  have := hGood
  have : IsQuasiCompactSeparated A.Xs := hGood.qs
  have hlr : (l : ResidueField O) ≠ 0 := by
    have := (hl.map (residue O)).ne_zero
    simpa using this
  have hg := fun v j => hGL O K n A ((G v).T j) hl
  choose cs c1 c2 c3 c4 using hg
  have hgr := fun v => ccGraph hA A.fs (G v).F (G v).F_over
  choose gr g1 g2 g3 using hgr
  let cl : ι → ℕ → CorrespondenceWithTrace Λ A.fs := fun v j => if j = 5 then gr v else cs v j
  have e5 : ∀ v, cl v 5 = gr v := fun v => if_pos rfl
  have e4 : ∀ v j, j ≤ 4 → cl v j = cs v j := fun v j h => if_neg (by omega)
  have hC : ∀ v, LettersAtPlace G v (cl v) := by
    intro v
    obtain ⟨c, ci, cp, cr⟩ := imgOf_holds (Λ := Λ) (l := l) A.fs fsb js hproj hcomp hlr (cs v 1) (c2 v 1)
    refine ⟨fun j h1 h4 x' x => ?_, ?_, fun s hs b => ?_, fun hT iT h b y => ?_⟩
    · rw [e4 v j h4]; exact c1 v j x' x
    · rw [e5 v]; exact g2 v
    · obtain ⟨θ, t1, t2, t3, t4, t5⟩ := hRe O K n A E (w v) (G v) (fun _ _ j h1 h4 x' x r => hS v v j h1 h4 x' x r) (cl v) hl hlr
        (fun j h1 h4 => by
          rw [e4 v j h4]
          exact ⟨c1 v j, c2 v j, fun p μ hf hμ => c4 v j ((G v).pt p) μ hf hμ⟩)
        (by rw [e5 v]; exact g1 v) (by rw [e5 v]; exact g3 v) (by rw [e5 v]; exact g2 v) s hs b
      exact ⟨θ, ⟨t2, fun j h1 h5' h y => t1 j ⟨h1, h5'⟩ y⟩, t3, t4, t5⟩
    · exact StrataFrobeniusRingIdentity.l5_at h5 hlr hS v c ci cp (fun x' x => (cr x' x).trans (c1 v 1 x' x)) hT iT h b y
  refine core hA jacStb hO (opNat hA) hE localCohomologyOfClosedSubscheme_holds hl hS hi hV4 hC fun v j h1 h4 => ?_
  rw [e4 v j h4]
  exact c3 v j
theorem cohV_of (l : ℕ) [Fact l.Prime] (hA : LocalisedArrowFunctoriality (ZMod l)) (hO : OpFun (ZMod l)) (hRe : RealiseS (ZMod l) l)
    (hGL : GenLink (ZMod l) l) (h5 : SuperspecialStepFiniteFibres (ZMod l) l) (hE : ResultantIdealMembership) : GenericFibreCohomologyKilled (ZMod l) l :=
  haveI := coef_zmod l
  cohV_gen (ZMod l) hA hO hRe hGL h5 hE
theorem cohomVanishingAlgClosedBase_all (l : ℕ) [Fact l.Prime] (hA : LocalisedArrowFunctoriality (ZMod l)) (hO : OpFun (ZMod l)) (hRe : RealiseS (ZMod l) l)
    (hGL : GenLink (ZMod l) l) (h5 : SuperspecialStepFiniteFibres (ZMod l) l) (hE : ResultantIdealMembership) : CohomVanishingAlgClosedBase (ZMod l) l :=
  cohomVanishingAlgClosedBase_zmod l (cohV_of l hA hO hRe hGL h5 hE)
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem l5c'_zmod (l : ℕ) [Fact l.Prime] : SuperspecialStepFiniteFibres (ZMod l) l :=
  haveI := coef_zmod l
  superspecialStepFiniteFibres_of_projectiveLine (DerivedPatching.fibNilM (ZMod l)) projectiveLineFrobenius'_field
theorem cohomVanishingAlgClosedBase_main (l : ℕ) [Fact l.Prime] (hRe : RealiseS (ZMod l) l) (hC : CorrespondenceOperatorWeights (ZMod l)) : CohomVanishingAlgClosedBase (ZMod l) l :=
  haveI := coef_zmod l
  cohomVanishingAlgClosedBase_all l (localisedArrowFunctoriality_full _) (opFun _) hRe (genLink_holds finFib_holds hC) (l5c'_zmod l) eAlg
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace MiddleDegreeVanishing.FibreResidueFields
theorem tr_fields {K L E Ω : Type} [Field K] [Field L] [Field E] [Field Ω] [Algebra E Ω]
    [Algebra K L] (θ : K →+* E) (φ : L →+* Ω) (hc : φ.comp (algebraMap K L) = (algebraMap E Ω).comp θ)
    (hs : IntermediateField.adjoin E (Set.range φ) = ⊤) : Algebra.trdeg E Ω ≤ Algebra.trdeg K L := by
  obtain ⟨s, hsb⟩ := exists_isTranscendenceBasis K L
  let F := IntermediateField.adjoin E (φ '' s)
  have hmem : ∀ l ∈ Algebra.adjoin K s, φ l ∈ F := by
    intro l hl
    induction hl using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap r =>
      have := congrArg (fun g => g r) hc
      simp only [RingHom.comp_apply] at this
      rw [this]; exact F.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact F.mul_mem hx hy
  let f : Algebra.adjoin K s →+* F := (φ.comp (algebraMap (Algebra.adjoin K s) L)).codRestrict F.toSubring
    (fun l => hmem l.1 l.2)
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (φ.injective (congrArg Subtype.val h))
  have halg : ∀ l : L, IsAlgebraic F (φ l) := by
    intro l
    have : Algebra.IsAlgebraic (Algebra.adjoin K s) L := by
      have h := hsb.isAlgebraic
      rwa [Subtype.range_val] at h
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K s) l
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
    have := congrArg φ hp
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact this
  have htop : Algebra.IsAlgebraic F Ω := by
    have hle : IntermediateField.adjoin E (Set.range φ) ≤ (algebraicClosure F Ω).restrictScalars E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact mem_algebraicClosure_iff.2 (halg l)
    refine ⟨fun z => mem_algebraicClosure_iff.1 (hle (hs ▸ IntermediateField.mem_top (x := z)))⟩
  have htop' : Algebra.IsAlgebraic (Algebra.adjoin E (φ '' s)) Ω := by
    exact (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin E (φ '' s)) (K := F) (C := Ω)).2 htop
  obtain ⟨u, -, hu, hb⟩ := exists_isTranscendenceBasis_between (R := E) (A := Ω) ∅ (φ '' s) (Set.empty_subset _)
    ((algebraicIndependent_empty_iff ..).mpr (FaithfulSMul.algebraMap_injective E Ω))
  rw [← hb.cardinalMk_eq_trdeg, ← hsb.cardinalMk_eq_trdeg]
  exact (Cardinal.mk_le_mk_of_subset hu).trans Cardinal.mk_image_le
theorem fac_pt {X : SmallScheme₂} (p : X) {R : Type} [Field R] (t : Sp R ⟶ X) (h : t (closedPoint R) = p) :
    ∃ θ : X.residueField p ⟶ CommRingCat.of R, Spec.map θ ≫ X.fromSpecResidueField p = t := by
  subst h
  exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField R X t⟩
theorem fac_stalk {X : SmallScheme₂} (p : X) {R : Type} [Field R] (t : Sp R ⟶ X) (h : t (closedPoint R) = p) :
    ∃ π : X.presheaf.stalk p ⟶ CommRingCat.of R, Spec.map π ≫ X.fromSpecStalk p = t := by
  subst h
  exact ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk t⟩
theorem gen_top {X C : SmallScheme₂} (c₂ : C ⟶ X) {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (t : Sp E ⟶ X)
    (y : Sp Ω ⟶ pullback c₂ t) (hy : y ≫ pullback.snd c₂ t = specMapOfRingHom₂ (algebraMap E Ω)) (hp : IsPreimmersion y)
    (q : C) (φ : C.residueField q ⟶ CommRingCat.of Ω)
    (hφ : Spec.map φ ≫ C.fromSpecResidueField q = y ≫ pullback.fst c₂ t)
    (θ : X.residueField (c₂ q) ⟶ CommRingCat.of E)
    (hθ : Spec.map θ ≫ X.fromSpecResidueField (c₂ q) = t)
    (e : c₂.residueFieldMap q ≫ φ = θ ≫ CommRingCat.ofHom (algebraMap E Ω)) :
    IntermediateField.adjoin E (Set.range φ.hom) = ⊤ := by
  let Ω' := IntermediateField.adjoin E (Set.range φ.hom)
  let φ' : C.residueField q →+* Ω' := φ.hom.codRestrict Ω'.toSubring
    (fun l => IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  let ι : Ω' →+* Ω := algebraMap Ω' Ω
  have hι : CommRingCat.ofHom φ' ≫ CommRingCat.ofHom ι = φ := by ext z; rfl
  have hEι : CommRingCat.ofHom (algebraMap E Ω') ≫ CommRingCat.ofHom ι = CommRingCat.ofHom (algebraMap E Ω) := by
    ext z; rfl
  have e' : c₂.residueFieldMap q ≫ CommRingCat.ofHom φ' = θ ≫ CommRingCat.ofHom (algebraMap E Ω') := by
    ext z
    exact congrArg (fun g => g.hom z) e
  let w : Sp Ω' ⟶ C := Spec.map (CommRingCat.ofHom φ') ≫ C.fromSpecResidueField q
  let v : Sp Ω' ⟶ Sp E := specMapOfRingHom₂ (algebraMap E Ω')
  have hwv : w ≫ c₂ = v ≫ t := by
    simp only [w, v, Category.assoc]
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← hθ, ← Category.assoc, ← Spec.map_comp]
    refine (congrArg (· ≫ X.fromSpecResidueField (c₂ q)) (congrArg Spec.map e')).trans ?_
    rw [Spec.map_comp, Category.assoc]
  let y' := pullback.lift w v hwv
  have hy' : y = specMapOfRingHom₂ ι ≫ y' := by
    apply pullback.hom_ext
    · simp only [y', Category.assoc, pullback.lift_fst, w]
      rw [← hφ, ← Category.assoc, ← Spec.map_comp, hι]
    · simp only [y', Category.assoc, pullback.lift_snd, v]
      rw [hy, ← Spec.map_comp, hEι]
  have hpt : y' (closedPoint Ω') = y (closedPoint Ω) := by
    rw [hy', Scheme.Hom.comp_apply]
    exact congrArg y' (Subsingleton.elim _ _)
  obtain ⟨π', hπ'⟩ := fac_stalk _ y' hpt
  have hs : Function.Surjective (Scheme.stalkClosedPointTo y).hom := by
    have h1 := y.stalkMap_surjective (closedPoint Ω)
    have h2 := (stalkClosedPointIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.surjective
    exact h2.comp h1
  have hπ : Scheme.stalkClosedPointTo y = π' ≫ CommRingCat.ofHom ι := by
    apply Spec.map_injective
    rw [← cancel_mono (Scheme.fromSpecStalk _ _), Scheme.Spec_stalkClosedPointTo_fromSpecStalk, Spec.map_comp,
      Category.assoc, hπ']
    exact hy'
  rw [hπ] at hs
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨u, hu⟩ := hs z
  exact hu ▸ (π'.hom u).2
open MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim in
theorem algebraMap_ralg_comp_residueFieldMap {κ : Type} [Field κ] {X C : SmallScheme₂} (f : X ⟶ Sp κ) (c₂ : C ⟶ X) (q : C) :
    CommRingCat.ofHom (@algebraMap κ _ _ _ (residueFieldAlgebra₂ f (c₂ q))) ≫ c₂.residueFieldMap q =
      CommRingCat.ofHom (@algebraMap κ _ _ _ (residueFieldAlgebra₂ (c₂ ≫ f) q)) := by
  apply Spec.map_injective
  rw [Spec.map_comp]
  calc _ = Spec.map (c₂.residueFieldMap q) ≫ X.fromSpecResidueField (c₂ q) ≫ f := by rw [fromSpecResidueField_comp_eq_spm f (c₂ q)]
    _ = C.fromSpecResidueField q ≫ c₂ ≫ f := by
      rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc]
    _ = _ := fromSpecResidueField_comp_eq_spm (c₂ ≫ f) q
open MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim in
theorem fib_red {κ : Type} [Field κ] {X C : SmallScheme₂} (f : X ⟶ Sp κ) (c₂ : C ⟶ X) (x : GPt X) (r : ℕ)
    (h : ∀ q : C, c₂ q = x.pt → ∃ m : ℕ, @Algebra.trdeg κ (X.residueField (c₂ q)) _ _ (residueFieldAlgebra₂ f (c₂ q)) = m ∧
      @Algebra.trdeg κ (C.residueField q) _ _ (residueFieldAlgebra₂ (c₂ ≫ f) q) ≤ m + r) : FibLe c₂ x r := by
  intro Ω _ _ y hy hp
  let q : C := (y ≫ pullback.fst c₂ x.x) (closedPoint Ω)
  have hq : c₂ q = x.pt := by
    have e1 : c₂ q = (y ≫ pullback.snd c₂ x.x ≫ x.x) (closedPoint Ω) := by
      rw [← pullback.condition, ← Category.assoc, Scheme.Hom.comp_apply]
    rw [e1, ← Category.assoc, hy, Scheme.Hom.comp_apply]
    exact congrArg x.x (Subsingleton.elim _ _)
  obtain ⟨φ, hφ⟩ := fac_pt q (y ≫ pullback.fst c₂ x.x) rfl
  obtain ⟨θ, hθ⟩ := fac_pt (c₂ q) x.x hq.symm
  have e : c₂.residueFieldMap q ≫ φ = θ ≫ CommRingCat.ofHom (algebraMap x.Ω Ω) := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecResidueField (c₂ q)), Spec.map_comp, Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Spec.map_comp, Category.assoc, hθ,
      ← Category.assoc, hφ, Category.assoc, pullback.condition, ← Category.assoc, hy]
  have htop := gen_top c₂ x.x y hy hp q φ hφ θ hθ e
  obtain ⟨m, hm, hL⟩ := h q hq
  letI aK := residueFieldAlgebra₂ f (c₂ q)
  letI aL := residueFieldAlgebra₂ (c₂ ≫ f) q
  letI aKL : Algebra (X.residueField (c₂ q)) (C.residueField q) := (c₂.residueFieldMap q).hom.toAlgebra
  have : IsScalarTower κ (X.residueField (c₂ q)) (C.residueField q) :=
    .of_algebraMap_eq' (congrArg (·.hom) (algebraMap_ralg_comp_residueFieldMap f c₂ q)).symm
  have hle := tr_fields (K := X.residueField (c₂ q)) (L := C.residueField q) θ.hom φ.hom (congrArg (·.hom) e) htop
  have hadd := _root_.trdeg_add_eq (R := κ) (S := X.residueField (c₂ q)) (A := C.residueField q)
  rw [← hadd, hm] at hL
  refine hle.trans ?_
  have hlt : ((m : Cardinal) + Algebra.trdeg (X.residueField (c₂ q)) (C.residueField q)) < Cardinal.aleph0 :=
    hL.trans_lt (Cardinal.add_lt_aleph0 (Cardinal.natCast_lt_aleph0) (Cardinal.natCast_lt_aleph0))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (Cardinal.add_lt_aleph0_iff.1 hlt).2
  rw [hn] at hL ⊢
  norm_cast at hL ⊢
  omega
end MiddleDegreeVanishing.FibreResidueFields
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
open MiddleDegreeVanishing.HeckeCorrespondence MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim MiddleDegreeVanishing.FibreResidueFields
noncomputable section
namespace MiddleDegreeVanishing.TranscendenceFibreDimension
variable {κ : Type} [Field κ]
theorem trLe_mono {X : SmallScheme₂} (f : X ⟶ Sp κ) {T : Set X} {d e : ℕ} (h : TrLe f T d) (hde : d ≤ e) : TrLe f T e :=
  fun Ω _ _ x hx hp hr => (h Ω x hx hp hr).trans (by exact_mod_cast hde)
theorem dim_of_tr {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (p : X) (m : ℕ)
    (h : @Algebra.trdeg κ (X.residueField p) _ _ (residueFieldAlgebra₂ f p) ≤ m) : topologicalKrullDim (closure ({p} : Set X)) ≤ m :=
  (trLe_dim f {p} m).1 ((trLe_iff f {p} m).2 (by rintro _ rfl; exact h)) p rfl
theorem tr_of_dim {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (p : X) (m : ℕ)
    (h : topologicalKrullDim (closure ({p} : Set X)) ≤ m) : @Algebra.trdeg κ (X.residueField p) _ _ (residueFieldAlgebra₂ f p) ≤ m :=
  (trLe_iff f {p} m).1 ((trLe_dim f {p} m).2 (by rintro _ rfl; exact h)) p rfl
theorem trLe_closure_singleton_of_trdeg_le {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (p : X) (m : ℕ)
    (h : @Algebra.trdeg κ (X.residueField p) _ _ (residueFieldAlgebra₂ f p) ≤ m) : TrLe f (closure ({p} : Set X)) m := by
  refine (trLe_dim f _ m).2 fun z hz => ?_
  have hs : closure ({z} : Set X) ⊆ closure {p} := closure_minimal (Set.singleton_subset_iff.2 hz) isClosed_closure
  exact (Topology.IsEmbedding.inclusion hs).isInducing.topologicalKrullDim_le.trans (dim_of_tr f p m h)
theorem spec_bd {A : CommRingCat.{0}} (g : Spec A ⟶ Sp κ) [LocallyOfFiniteType g] : ∃ d : ℕ, TrLe g Set.univ d := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, Spec.map ρ = g := ⟨Spec.preimage g, Spec.map_preimage g⟩
  have hft : ρ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  letI := ρ.hom.toAlgebra
  have : Algebra.FiniteType κ A := hft
  obtain ⟨n, u, hu⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  have h1 : ringKrullDim A ≤ n := by
    refine (ringKrullDim_le_of_surjective u.toRingHom hu).trans ?_
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  refine ⟨n, (trLe_dim _ _ n).2 fun z _ => ?_⟩
  refine (Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le).trans ?_
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).le.trans h1
theorem dim_bd [IsAlgClosed κ] {Y : SmallScheme₂} (g : Y ⟶ Sp κ) [LocallyOfFiniteType g] [CompactSpace Y] :
    ∃ d : ℕ, TrLe g Set.univ d := by
  have hl : ∀ y : Y, ∃ (U : Set Y) (d : ℕ), U ∈ nhds y ∧ TrLe g U d := by
    intro y
    obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y) (U := ⊤) trivial
    obtain ⟨d, hd⟩ := spec_bd (hU.fromSpec ≫ g)
    refine ⟨U, d, U.isOpen.mem_nhds hy, ?_⟩
    have := (trCalc κ).1 _ _ g hU.fromSpec _ d hd
    rwa [Set.image_univ, hU.range_fromSpec] at this
  choose U d hU hd using hl
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine ⟨t.sup d, (trCalc κ).2.1 _ g _ _ fun y _ => ?_⟩
  have hy : y ∈ ⋃ z ∈ t, U z := ht ▸ Set.mem_univ y
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hy
  exact ⟨U z, hyz, trLe_mono g (hd z) (Finset.le_sup hz)⟩
theorem res_nat [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] [CompactSpace X] (p : X) :
    ∃ m : ℕ, @Algebra.trdeg κ (X.residueField p) _ _ (residueFieldAlgebra₂ f p) = m := by
  obtain ⟨d, hd⟩ := dim_bd f
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (((trLe_iff f _ d).1 hd p trivial).trans_lt (Cardinal.natCast_lt_aleph0))
  exact ⟨m, hm⟩
theorem inj_pts {X C S : SmallScheme₂} {f : X ⟶ Sp κ} {c₁ c₂ : C ⟶ X} {ov : c₁ ≫ f = c₂ ≫ f}
    (hm : Mono (pullback.lift c₁ c₂ ov)) {u v : S ⟶ C} (h₁ : u ≫ c₁ = v ≫ c₁) (h₂ : u ≫ c₂ = v ≫ c₂) : u = v := by
  rw [← cancel_mono (pullback.lift c₁ c₂ ov)]
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst]; exact h₁
  · rw [Category.assoc, Category.assoc, pullback.lift_snd]; exact h₂
theorem fib_one [IsAlgClosed κ] {X C G₀ : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (c₁ c₂ : C ⟶ X)
    (ov : c₁ ≫ f = c₂ ≫ f) [LocallyOfFiniteType c₂] (hm : Mono (pullback.lift c₁ c₂ ov)) (x : RationalPointOver f) (T : Set X)
    (hTc : IsClosed T) (hT : TrLe f T 1) (hz : ∀ z : Sp κ ⟶ C, z ≫ c₂ = x.1 → (z ≫ c₁) (closedPoint κ) ∈ T)
    (e : G₀ ⟶ C) (p₀ : G₀ ⟶ Sp κ) (sq : IsPullback e p₀ c₂ x.1) : TrLe p₀ Set.univ 1 := by
  have hl : LocallyOfFiniteType p₀ := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have hp : p₀ = (e ≫ c₁) ≫ f := by
    rw [Category.assoc, ov, ← Category.assoc, sq.w, Category.assoc, x.2, Category.comp_id]
  have ha : LocallyOfFiniteType (e ≫ c₁) := by
    rw [hp] at hl
    exact locallyOfFiniteType_of_comp _ f
  have hu : (e ≫ c₁) ⁻¹' T = Set.univ := by
    refine Set.eq_univ_of_univ_subset ((cloPts κ G₀ p₀).2.1 _ _ isClosed_univ (hTc.preimage (e ≫ c₁).continuous) ?_)
    intro y _
    have := hz (y.1 ≫ e) (by rw [Category.assoc, sq.w, ← Category.assoc, y.2, Category.id_comp])
    rw [Category.assoc, Scheme.Hom.comp_apply] at this
    exact this
  rw [hp]
  refine qFin κ G₀ X f (e ≫ c₁) T Set.univ 1 isClosed_univ hT (by rw [← hu]; exact Set.image_preimage_subset _ _) ?_
  intro y _
  refine Set.Subsingleton.finite ?_
  rintro ⟨a, ea⟩ ⟨-, ha'⟩ ⟨b, eb⟩ ⟨-, hb⟩
  have ha₂ : a ≫ e ≫ c₁ = b ≫ e ≫ c₁ := ha'.trans hb.symm
  rw [← hp] at ea eb
  have h₂ : (a ≫ e) ≫ c₂ = (b ≫ e) ≫ c₂ := by
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, ← Category.assoc b, ea, eb]
  have h₁ : (a ≫ e) ≫ c₁ = (b ≫ e) ≫ c₁ := by
    rw [Category.assoc, Category.assoc, ha₂]
  exact Subtype.ext (sq.hom_ext (inj_pts hm h₁ h₂) (ea.trans eb.symm))
end MiddleDegreeVanishing.TranscendenceFibreDimension
open MiddleDegreeVanishing.TranscendenceFibreDimension in
theorem MiddleDegreeVanishing.fibBd_holds : MiddleDegreeVanishing.FibBd := by
  intro κ _ _ X f hG C _ c₂ _
  have := hG.qs
  have := hG.lft
  obtain ⟨d, hd⟩ := dim_bd (c₂ ≫ f)
  refine ⟨d, fun x => fib_red f c₂ x d fun q _ => ?_⟩
  obtain ⟨m, hm⟩ := res_nat f (c₂ q)
  refine ⟨m, hm, ((trLe_iff _ _ _).1 hd q trivial).trans ?_⟩
  exact_mod_cast Nat.le_add_left d m
open MiddleDegreeVanishing.TranscendenceFibreDimension in
theorem MiddleDegreeVanishing.fibB_holds : MiddleDegreeVanishing.CorrespondenceFibreBoundOverClosed := by
  intro κ _ _ X f hG C _ c₁ c₂ ov _ hI B hB hT x hx
  have := hG.qs
  have := hG.lft
  have hm : Mono (pullback.lift c₁ c₂ ov) := inferInstance
  refine fib_red f c₂ x 1 fun q hq => ?_
  obtain ⟨m, hm'⟩ := res_nat f (c₂ q)
  refine ⟨m, hm', ?_⟩
  have hsub : c₂ '' closure {q} ⊆ closure {c₂ q} := by
    refine (image_closure_subset_closure_image c₂.continuous).trans ?_
    simp
  have hcl : closure {c₂ q} ⊆ B := closure_minimal (Set.singleton_subset_iff.2 (hq ▸ hx)) hB
  have hZ := fibDim κ C X f c₂ (closure {c₂ q}) (closure {q}) m 1 isClosed_closure (trLe_closure_singleton_of_trdeg_le f (c₂ q) m hm'.le) hsub
    fun y G₀ e p₀ hy sq => by
      obtain ⟨T, hT1, hT2, hT3⟩ := hT ⟨y.1, y.2⟩ (hcl (hsub hy))
      exact fib_one f c₁ c₂ ov hm y T hT1 hT2 hT3 e p₀ sq
  have := (trLe_iff _ _ _).1 hZ q (subset_closure rfl)
  exact_mod_cast this
open MiddleDegreeVanishing.TranscendenceFibreDimension in
theorem MiddleDegreeVanishing.fibQF_holds : MiddleDegreeVanishing.CorrespondenceFiniteFibresOffClosed := by
  intro κ _ _ X f hG C _ c₁ c₂ ov _ hI B hB hFin x hx
  have := hG.qs
  have := hG.lft
  have hm : Mono (pullback.lift c₁ c₂ ov) := inferInstance
  refine fib_red f c₂ x 0 fun q hq => ?_
  obtain ⟨m, hm'⟩ := res_nat f (c₂ q)
  refine ⟨m, hm', ?_⟩
  have hqB : c₂ q ∉ B := hq ▸ hx
  obtain ⟨z, hz⟩ := exists_rationalPointOver_mem_of_isLocallyClosed (c₂ ≫ f) (Z := closure {q} ∩ c₂ ⁻¹' Bᶜ) ⟨q, subset_closure rfl, hqB⟩
    (isClosed_closure.isLocallyClosed.inter (hB.isOpen_compl.preimage c₂.continuous).isLocallyClosed)
  let x₀ : RationalPointOver₂ f := ⟨z.1 ≫ c₂, by rw [Category.assoc]; exact z.2⟩
  have hx₀ : x₀.pt ∉ B := fun h => hz.2 (by
    have e : x₀.pt = c₂ z.pt := Scheme.Hom.comp_apply _ _ _
    exact e ▸ h)
  have hf : {y : RationalPointOver (c₂ ≫ f) | y.pt ∈ closure {q} ∧ c₂ y.pt = c₂ z.pt}.Finite := by
    let g : RationalPointOver (c₂ ≫ f) → RationalPointOver₂ f := fun y => ⟨y.1 ≫ c₁, by rw [Category.assoc, ov]; exact y.2⟩
    have h₂ : ∀ y : RationalPointOver (c₂ ≫ f), c₂ y.pt = c₂ z.pt → y.1 ≫ c₂ = x₀.1 := fun y hy =>
      congrArg Subtype.val (pt_inj f (a₁ := (⟨y.1 ≫ c₂, by rw [Category.assoc]; exact y.2⟩ : RationalPointOver f)) (a₂ := (⟨x₀.1, x₀.2⟩ : RationalPointOver f))
        ((Scheme.Hom.comp_apply _ _ _).trans (hy.trans (Scheme.Hom.comp_apply _ _ _).symm)))
    refine Set.Finite.of_injOn (f := g) ?_ ?_ (hFin x₀ hx₀)
    · exact fun y hy => ⟨y.1, rfl, h₂ y hy.2⟩
    · exact fun a ha b hb hab => Subtype.ext (inj_pts hm (congrArg Subtype.val hab) ((h₂ a ha.2).trans (h₂ b hb.2).symm))
  have h1 := fib_dim (c₂ ≫ f) f c₂ rfl isClosed_closure isIrreducible_singleton.closure z hz.1 hf
  have h2 : closure (c₂ '' closure {q}) = closure {c₂ q} := by
    refine (closure_minimal (image_closure_subset_closure_image c₂.continuous) isClosed_closure).trans_eq ?_ |>.antisymm ?_
    · simp
    · exact closure_mono (Set.singleton_subset_iff.2 ⟨q, subset_closure rfl, rfl⟩)
  rw [h2] at h1
  have := tr_of_dim (c₂ ≫ f) q m (h1.trans (dim_of_tr f (c₂ q) m hm'.le))
  simpa using this
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace VanishingOffBasicLocus
open LocalisedOperatorVanishing
theorem restrict_compl_comp_eq_zero {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] (hbd : VanBdP Λ l) (hst0 : StalkVanishingAboveZeroImage Λ l) (hoy : VanishingOffClosedInvertible Λ l)
    {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0) {X Xb : SmallScheme₂} (fb : Xb ⟶ Sp κ) (j : X ⟶ Xb)
    [IsOpenImmersion j] [Good (j ≫ fb)] (hproj : IsProj fb) (n : ℕ) [SmoothOfRelativeDimension n (j ≫ fb)]
    (c : CorrespondenceWithTrace Λ (j ≫ fb)) (Y B : Set X) (hImg : c.Img) (hY : IsClosed Y) (hB : IsClosed B) (hBY : B ⊆ Y) (mY : ℕ)
    (hmY : mY + 1 ≤ n) (hTY : TrLe (j ≫ fb) Y mY) (hWt : ∀ x : RationalPointOver₂ (j ≫ fb), x.pt ∉ Y → c.IsCorrespondenceWeight x 0)
    (hFin : ∀ x : RationalPointOver₂ (j ≫ fb), x.pt ∉ B → {x' | c.Rel x' x}.Finite) :
    (DerivedArrowOver.u (openComplement₂ B hB).ι).comp c.τ (openComplement₂ B hB).ι 0 = 0 := by
  obtain ⟨τ', hτ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (openComplement₂ B hB).ι c.P).bij (𝟙 _) (openComplement₂ B hB).ι (Category.id_comp _) 0 0
    (add_zero 0) (done Λ _)).2 ((DerivedArrowOver.u (openComplement₂ B hB).ι).comp c.τ (openComplement₂ B hB).ι 0)
  simp only at hτ'
  have hsm : SmoothOfRelativeDimension n (((openComplement₂ B hB).ι ≫ j) ≫ fb) := by
    have := smoothOfRelativeDimension_comp 0 n (openComplement₂ B hB).ι (j ≫ fb)
    rw [zero_add, ← Category.assoc] at this; exact this
  have hT : IsClosed ((openComplement₂ B hB).ι.base ⁻¹' Y) := hY.preimage (openComplement₂ B hB).ι.base.hom.continuous
  obtain ⟨a, b, ha, hb⟩ := hbd hl (j ≫ fb) c
  have h0 : τ' = 0 := by
    refine EtaleDuality.stU Λ κ hl fb hproj ((openComplement₂ B hB).ι ≫ j) n _ hT mY 0
      (trLe_pre _ _ _ (Category.assoc _ _ _).symm hTY) (by omega) _
      ⟨a, b, by have := ha; infer_instance, by have := hb; infer_instance⟩ ?_ τ' (openComplement₂ _ hT).ι (openComplement₂ _ hT).range_ι ?_
    · intro x hx
      have hxB : (⟨x.Ω, x.x ≫ (openComplement₂ B hB).ι⟩ : GPt X).pt ∉ B := by
        have hp : (openComplement₂ B hB).ι x.pt ∈ Set.range (openComplement₂ B hB).ι := ⟨_, rfl⟩
        rw [(openComplement₂ B hB).range_ι] at hp; exact hp
      have h1 := hst0 hl (j ≫ fb) c B hImg hB hFin _ hxB
      exact (DerivedCategory.TStructure.t).isLE_of_iso ((derivedPullbackCompIso Λ x.x (openComplement₂ B hB).ι _ rfl).app c.P).symm 0
    · apply ((DerivedArrowOver.cart_isCartesianOfDegree (openComplement₂ B hB).ι c.P).bij (openComplement₂ _ hT).ι ((openComplement₂ _ hT).ι ≫ (openComplement₂ B hB).ι) rfl 0 0
        (add_zero 0) (done Λ _)).1
      simp only [DerivedArrowOver.zero_comp]
      rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u (openComplement₂ _ hT).ι) τ' (DerivedArrowOver.cartesianArrow (openComplement₂ B hB).ι c.P) (Category.comp_id _) (Category.id_comp _)
        rfl (add_zero 0) (add_zero 0) (add_zero 0), hτ', ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u (openComplement₂ _ hT).ι) (DerivedArrowOver.u (openComplement₂ B hB).ι) c.τ
        rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), u_comp]
      refine hoy hl (j ≫ fb) c Y hY hImg (fun x hx => ⟨hFin x (fun h => hx (hBY h)), hWt x hx⟩) _ ?_
      rintro _ ⟨p, rfl⟩
      have hp : (openComplement₂ _ hT).ι p ∈ Set.range (openComplement₂ _ hT).ι := ⟨_, rfl⟩
      rw [(openComplement₂ _ hT).range_ι] at hp; exact hp
  rw [← hτ']; simp only [h0, DerivedArrowOver.zero_comp]
end VanishingOffBasicLocus
theorem ccVan2l {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] : CCVan2' Λ l := by
  have hA := localisedArrowFunctoriality_full Λ
  have hbd : VanBdP Λ l := vanBdP fibBd_holds
  have hst : StalkVanishingAboveTwo Λ l := vanStkB fibB_holds
  have hst0 : StalkVanishingAboveZeroImage Λ l := stalkVanishingAboveZero' fibQF_holds
  have hoy : VanishingOffClosedInvertible Λ l := vanishingOffClosedInvertible_of_stalkVanishing hA hst0
  intro κ _ _ hl X Xb f _ fb j _ hproj hjf n _ c Y B hImg hY hB hBY hmY hmB hWt hFin hFib s₂ s₁ h n' y z hz
  obtain ⟨mB, hmB2, hTB⟩ := hmB
  obtain ⟨mY, hmY1, hTY⟩ := hmY
  subst hjf
  have hoffc := VanishingOffBasicLocus.restrict_compl_comp_eq_zero hbd hst0 hoy hl fb j hproj n c Y B hImg hY hB hBY mY hmY1 hTY hWt hFin
  have hτ : c.τ = 0 := EtaleDuality.stU Λ κ hl fb hproj j n B hB mB 2 hTB (by omega) c.P (hbd hl _ c)
    (hst hl _ c B hImg hB hFib) c.τ (LocalisedOperatorVanishing.openComplement₂ B hB).ι (LocalisedOperatorVanishing.openComplement₂ B hB).range_ι hoffc
  exact LocalisedOperatorVanishing.op_zero c h (by rw [hτ]; exact LocalisedOperatorVanishing.lo_zero hA _) hz
def CCVan1l (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f), c.Img → ∀ (s₂ s₁ : ClosedPair X) (h : c.Adm s₂ s₁),
  (∀ x : RationalPointOver₂ f, x.pt ∈ s₂.T → x.pt ∉ s₂.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  ∀ n y z, c.IsCorrespondenceImage h n y z → z = 0
theorem ccVan1l {Λ : Type} [Field Λ] {l k : ℕ} [Coef Λ l k] : CCVan1l Λ l := by
  intro κ _ _ hl X f _ c hImg s₂ s₁ h hw n y z hz
  exact LocalisedOperatorVanishing.op_zero c h (vanLoc1l_of_stalkVanishing (localisedArrowFunctoriality_full Λ) (stalkVanishingAboveZero' fibQF_holds) hl f c hImg s₂ hw) hz
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
open scoped Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace LatticeClassFrobenius
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
theorem flat_congr {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {a a' b b' : LocalGL4 w} (ha : UnitarySimilitudeShimura.lat w 4 a = UnitarySimilitudeShimura.lat w 4 a')
    (hb : UnitarySimilitudeShimura.lat w 4 b = UnitarySimilitudeShimura.lat w 4 b') (h : IsFLat W a b) : IsFLat W a' b' := by
  unfold IsFLat at h ⊢
  rw [← ha, ← hb]; exact h
theorem lat_out (g : LocalGL4 w) : UnitarySimilitudeShimura.lat w 4 ((g : LocalGL4 w ⧸ KLf w).out) = UnitarySimilitudeShimura.lat w 4 g := by
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KLf w) g
  rw [e, UnitarySimilitudeShimura.CC.lat_mul_K _ hk]
theorem mem_inv (g b : LocalGL4 w) (y : VLf w) : y ∈ UnitarySimilitudeShimura.lat w 4 (g⁻¹ * b) ↔ g.val *ᵥ y ∈ UnitarySimilitudeShimura.lat w 4 b := by
  have hg : ∀ z : VLf w, g.val *ᵥ ((g⁻¹).val *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hg' : ∀ z : VLf w, (g⁻¹).val *ᵥ (g.val *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [UnitarySimilitudeShimura.CC.lat_mul]
  exact ⟨by rintro ⟨z, hz, rfl⟩; rwa [hg], fun h => ⟨_, h, hg' y⟩⟩
theorem flat_tr {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} {a b : LocalGL4 w} (g : LocalGL4 w) (h : IsFLat W a b) :
    IsFLat (W.comap g.val.mulVecLin) (g⁻¹ * a) (g⁻¹ * b) := by
  have hg : ∀ z : VLf w, g.val *ᵥ ((g⁻¹).val *ᵥ z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  intro y
  rw [mem_inv, h]
  constructor
  · rintro ⟨u, ⟨hu, huW⟩, v, hv, c, hc, e⟩
    refine ⟨(g⁻¹).val *ᵥ u, ⟨(mem_inv _ _ _).2 (by rwa [hg]), ?_⟩, (g⁻¹).val *ᵥ v, (mem_inv _ _ _).2 (by rwa [hg]), c, hc, ?_⟩
    · change _ ∈ W.comap _
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hg]; exact huW
    · have := congrArg ((g⁻¹).val *ᵥ ·) e
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul] at this
      rw [← this, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · rintro ⟨u, ⟨hu, huW⟩, v, hv, c, hc, rfl⟩
    exact ⟨_, ⟨(mem_inv _ _ _).1 hu, huW⟩, _, (mem_inv _ _ _).1 hv, c, hc, by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
theorem flat_one_ex (U : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) : ∃ δ : LocalGL4 w, IsFLat U 1 δ := by
  have hle : Module.finrank (UnitarySimilitudeShimura.CC.kw w) (ModularityOverCMFields.LatticeReductionBounds.ReducedSubspace₂ U) ≤ 4 := by
    simpa using Submodule.finrank_le (ModularityOverCMFields.LatticeReductionBounds.ReducedSubspace₂ U)
  obtain ⟨δ, -, hl⟩ := UnitarySimilitudeShimura.CC.exists_mem_Tset_lat_eq_Lam (j := 4 - Module.finrank (UnitarySimilitudeShimura.CC.kw w) (ModularityOverCMFields.LatticeReductionBounds.ReducedSubspace₂ U)) (n := 4) (by omega)
    (ModularityOverCMFields.LatticeReductionBounds.ReducedSubspace₂ U) (by omega)
  exact ⟨δ, ModularityOverCMFields.LatticeReductionBounds.flat_one.2 hl⟩
theorem flat_ex (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ : LocalGL4 w) : ∃ δ', IsFLat W δ δ' := by
  obtain ⟨d, hd⟩ := flat_one_ex (W.comap δ.val.mulVecLin)
  refine ⟨δ * d, ?_⟩
  have h := flat_tr δ⁻¹ hd
  rw [inv_inv, mul_one] at h
  have e : (W.comap δ.val.mulVecLin).comap (δ⁻¹).val.mulVecLin = W := by
    ext z
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rwa [e] at h
section geo
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n}
theorem lat_frob (G : Geo A w) (p : G.P) : ∃ φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w, (∀ δ : LocalGL4 w, IsFLat (G.W₁ p) δ (φ δ).out) ∧
    ∀ g, (rh G p g).pt ∉ G.Y → rh G p (φ g) = SmoothAmbientOverTrait.Pts.map (A := A) (rh G p g) G.F G.F_over := by
  choose d hd using fun g : LocalGL4 w ⧸ KLf w => flat_ex (G.W₁ p) g.out
  have hφ : ∀ g, IsFLat (G.W₁ p) g.out ((d g : LocalGL4 w) : LocalGL4 w ⧸ KLf w).out := fun g =>
    flat_congr rfl (lat_out _).symm (hd g)
  refine ⟨fun g => (d g : LocalGL4 w), fun δ => flat_congr (lat_out δ) rfl (hφ δ), fun g hg => ?_⟩
  have h1 := flat_tr g.out (hφ g)
  rw [inv_mul_cancel, ← G.W₁_act] at h1
  have h2 := G.F_ord (G.act p g.out) _ hg h1
  rw [← G.act_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h2
  exact h2
end geo
end LatticeClassFrobenius
theorem latAll_holds (Λ : Type) [CommRing Λ] : LatAll Λ := by
  intro O K _ _ _ _ n A E _ _ w G _
  exact ⟨HeckeLatticeSupport.lat_count Λ G, HeckeLatticeSupport.lat_four Λ G, HeckeLatticeSupport.lat_supp G, fun j _ _ => HeckeLatticeSupport.lat_equiv Λ G j,
    fun p _ => LatticeClassFrobenius.lat_frob G p⟩
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem realiseS_zmod (l : ℕ) [Fact l.Prime] (hVO : OrdinaryNonOrdinaryFamilies.OrdinaryHeckeProductVanishing) : RealiseS (ZMod l) l :=
  haveI := coef_zmod l
  StableRealisationTheorem.realiseS_main (opFun _) (ccComp (localisedArrowFunctoriality_full _) (opFun _)) (ccSum' (localisedArrowFunctoriality_full _) (opFun _)) properBaseChangeOfImage_holds
    (ccGraph (localisedArrowFunctoriality_full _)) ccVan1l ccVan2l specialFibreQuasiProjective_holds rCurve_holds wtUniq_holds (latAll_holds _)
    (HeckeFamilyCases.hkOrd HeckeLeftInvariance.facT HeckeLeftInvariance.flatInv HeckeLeftInvariance.heckeFamilies_commute_holds hVO) (HeckeFamilyCases.hkNon HeckeLeftInvariance.facT FlagExistence.nonOrdinaryVanishing_holds)
theorem cohomVanishingAlgClosedBase_main' (l : ℕ) [Fact l.Prime] (hVO : OrdinaryNonOrdinaryFamilies.OrdinaryHeckeProductVanishing) (hC : CorrespondenceOperatorWeights (ZMod l)) : CohomVanishingAlgClosedBase (ZMod l) l :=
  cohomVanishingAlgClosedBase_main l (realiseS_zmod l hVO) hC
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem wtCC_zmod (l : ℕ) [Fact l.Prime] : CorrespondenceOperatorWeights (ZMod l) := wtCC_holds (ZMod l)
theorem cohomVanishingAlgClosedBase_of_vanO (l : ℕ) [Fact l.Prime] (hVO : OrdinaryNonOrdinaryFamilies.OrdinaryHeckeProductVanishing) : CohomVanishingAlgClosedBase (ZMod l) l :=
  cohomVanishingAlgClosedBase_main' l hVO (wtCC_zmod l)
theorem cohV_final (l : ℕ) [Fact l.Prime] : GenericFibreCohomologyKilled (ZMod l) l :=
  cohV_of l (localisedArrowFunctoriality_full _) (opFun _) (realiseS_zmod l UniformisedCompactification.HeckeTensorDecomposition.ordinaryVanishing_holds)
    (haveI := coef_zmod l; genLink_holds finFib_holds (wtCC_holds (ZMod l))) (l5c'_zmod l) eAlg
theorem cohomVanishingAlgClosedBase_final (l : ℕ) [Fact l.Prime] : CohomVanishingAlgClosedBase (ZMod l) l := cohomVanishingAlgClosedBase_of_vanO l UniformisedCompactification.HeckeTensorDecomposition.ordinaryVanishing_holds
end MiddleDegreeVanishing
end
end
