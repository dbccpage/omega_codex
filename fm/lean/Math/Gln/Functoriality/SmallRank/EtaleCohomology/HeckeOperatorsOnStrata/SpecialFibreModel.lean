import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LocalHeckeStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FullLocalisation
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LatticeOperatorsResultant
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.ProperBaseChange
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.SkyscraperSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def SpecialFibreQuasiProjective : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ) (A : SmoothAmbientOverTrait O K n)
  [IsAlgClosed (ResidueField O)], ∃ (Xsb : SmallScheme₂) (fsb : Xsb ⟶ Sp (ResidueField O)) (js : A.Xs ⟶ Xsb),
    IsOpenImmersion js ∧ IsProj fsb ∧ js ≫ fsb = A.fs ∧ SmoothOfRelativeDimension n A.fs ∧ Good A.fs
def RealiseS (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (n : ℕ) (A : SmoothAmbientOverTrait O K n) (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (G : Geo A w), Stab (fun _ : Unit => G) →
  ∀ [IsAlgClosed (ResidueField O)] [Good A.fs]
  (cl : ℕ → CorrespondenceWithTrace Λ A.fs), IsUnit (l : O) → (l : ResidueField O) ≠ 0 →
  (∀ j, 1 ≤ j → j ≤ 4 → (∀ x' x, (cl j).Rel x' x ↔ (G.T j).Rel x' x) ∧ IsProper (cl j).c₁ ∧
    ∀ (p : G.P) (μ : A.Pts →₀ Λ), {x' | (G.T j).Rel x' (G.pt p).red}.Finite →
      (∀ x', μ x' = (Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
        ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} : Λ)) → (cl j).IsCorrespondenceWeight (G.pt p).red μ) →
  (∀ x' x : A.Pts, (cl 5).Rel x' x ↔ x'.1 = x.1 ≫ G.F) →
  (∀ x : A.Pts, (cl 5).IsCorrespondenceWeight x (Finsupp.single (x.map G.F G.F_over) 1)) →
  (∀ s₂ s₁ (h : s₂.ClosedPairMapsTo G.F s₁), ∃ h' : (cl 5).Adm s₂ s₁, ∀ n y, (cl 5).IsCorrespondenceImage h' n y (localisedCohomologyPullback h n y)) →
  ∀ (s : ClosedPair A.Xs) (hs : ∀ j, 1 ≤ j → j ≤ 5 → IsStableStratum (cl j) s) (b : ℤ),
    ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s b),
      (∀ j (h : 1 ≤ j ∧ j ≤ 5) y, (cl j).IsCorrespondenceImage (hs j h.1 h.2) b y (θ (MvPolynomial.X j) y)) ∧
      θ (MvPolynomial.X 0) = 1 ∧ θ (hlp (UnitarySimilitudeShimura.qw w)) = 0 ∧
      (∀ (hS : s.ClosedPairMapsTo G.S.hom s), θ (MvPolynomial.X 4) = localisedCohomologyPullback hS b) ∧
      (s.T \ s.T' ⊆ G.Y \ G.B → θ (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w)) = 0)
namespace SpecialFibreOperators
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ] {f : X ⟶ Sp κ}
theorem op_add (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) {y y' : LocallyClosedCohomology Λ s₁ n} {z z' : LocallyClosedCohomology Λ s₂ n}
    (hz : c.IsCorrespondenceImage h n y z) (hz' : c.IsCorrespondenceImage h n y' z') : c.IsCorrespondenceImage h n (y + y') (z + z') := by
  obtain ⟨u, hu, hu'⟩ := hz
  obtain ⟨v, hv, hv'⟩ := hz'
  exact ⟨u + v, by rw [DerivedArrowOver.act_add, hu, hv, map_add], by rw [DerivedArrowOver.act_add, hu', hv']⟩
theorem op_smul (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) (r : Λ) {y : LocallyClosedCohomology Λ s₁ n} {z : LocallyClosedCohomology Λ s₂ n}
    (hz : c.IsCorrespondenceImage h n y z) : c.IsCorrespondenceImage h n (r • y) (r • z) := by
  obtain ⟨u, hu, hu'⟩ := hz
  exact ⟨r • u, by rw [DerivedArrowOver.act_smul, hu, map_smul], by rw [DerivedArrowOver.act_smul, hu']⟩
def opL (hO : OpFun Λ) [IsQuasiCompactSeparated X] (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) : LocallyClosedCohomology Λ s₁ n →ₗ[Λ] LocallyClosedCohomology Λ s₂ n where
  toFun y := (hO c h n y).exists.choose
  map_add' y y' := ((hO c h n (y + y')).unique (hO c h n (y + y')).exists.choose_spec
    (op_add c h n (hO c h n y).exists.choose_spec (hO c h n y').exists.choose_spec))
  map_smul' r y := ((hO c h n (r • y)).unique (hO c h n (r • y)).exists.choose_spec
    (op_smul c h n r (hO c h n y).exists.choose_spec))
theorem correspondenceOperator_spec (hO : OpFun Λ) [IsQuasiCompactSeparated X] (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) (y : LocallyClosedCohomology Λ s₁ n) :
    c.IsCorrespondenceImage h n y (opL hO c h n y) := (hO c h n y).exists.choose_spec
theorem correspondenceOperator_eq_of_op (hO : OpFun Λ) [IsQuasiCompactSeparated X] (c : CorrespondenceWithTrace Λ f) {s₂ s₁ : ClosedPair X} (h : c.Adm s₂ s₁) (n : ℤ) (y : LocallyClosedCohomology Λ s₁ n)
    (z : LocallyClosedCohomology Λ s₂ n) (hz : c.IsCorrespondenceImage h n y z) : opL hO c h n y = z :=
  (hO c h n y).unique (correspondenceOperator_spec hO c h n y) hz
def frP : FreeAlgebra ℤ ℕ →ₐ[ℤ] MvPolynomial ℕ ℤ := FreeAlgebra.lift ℤ MvPolynomial.X
theorem freeAlgebraToMvPolynomial_surjective (P : MvPolynomial ℕ ℤ) : ∃ Q, frP Q = P := by
  have : (⊤ : Subalgebra ℤ (MvPolynomial ℕ ℤ)) ≤ frP.range := by
    rw [← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact ⟨FreeAlgebra.ι ℤ j, by simp [frP]⟩
  exact this trivial
theorem exists_fact {R : Type*} [Ring R] [Algebra ℤ R] (u : ℕ → R) (hu : ∀ i j, u i * u j = u j * u i) :
    ∃ θ : MvPolynomial ℕ ℤ →ₐ[ℤ] R, (∀ j, θ (MvPolynomial.X j) = u j) ∧
      ∀ Q, θ (frP Q) = FreeAlgebra.lift ℤ u Q := by
  let _ : CommRing (Algebra.adjoin ℤ (Set.range u)) := Algebra.adjoinCommRingOfComm ℤ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hu i j)
  let θ' : MvPolynomial ℕ ℤ →ₐ[ℤ] Algebra.adjoin ℤ (Set.range u) :=
    MvPolynomial.aeval fun j => ⟨u j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨(Algebra.adjoin ℤ (Set.range u)).val.comp θ', fun j => by simp [θ'], fun Q => ?_⟩
  have : ((Algebra.adjoin ℤ (Set.range u)).val.comp θ').comp frP = FreeAlgebra.lift ℤ u :=
    FreeAlgebra.hom_ext (funext fun j => by simp [θ', frP])
  exact congrArg (fun g : FreeAlgebra ℤ ℕ →ₐ[ℤ] R => g Q) this
end SpecialFibreOperators
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace SpecialFibreSmooth
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
theorem smooth_fs (A : SmoothAmbientOverTrait O K n) : SmoothOfRelativeDimension n A.fs :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback A.sqs A.sm
theorem qs_specialFibre₂ (A : SmoothAmbientOverTrait O K n) : IsQuasiCompactSeparated A.Xs := by
  have : IsAffineHom A.i := MorphismProperty.of_isPullback A.sqs.flip inferInstance
  exact isQuasiCompactSeparated_of_isAffineHom A.i
theorem locallyOfFiniteType_specialFibre (A : SmoothAmbientOverTrait O K n) : LocallyOfFiniteType A.fs := by
  have := A.proj.isProper
  have : LocallyOfFiniteType A.f := by
    rw [← A.jf]
    infer_instance
  exact MorphismProperty.of_isPullback A.sqs inferInstance
theorem sep_f (A : SmoothAmbientOverTrait O K n) : IsSeparated A.f := by
  have := A.proj.isProper
  rw [← A.jf]
  infer_instance
theorem sep_fs (A : SmoothAmbientOverTrait O K n) : IsSeparated A.fs := by
  have := sep_f A
  exact MorphismProperty.of_isPullback A.sqs inferInstance
theorem isOpenImmersion_specialFibre (A : SmoothAmbientOverTrait O K n) (js : A.Xs ⟶ pullback A.fb (specMapOfRingHom₂ (residue O)))
    (h₁ : js ≫ pullback.fst _ _ = A.i ≫ A.j) (h₂ : js ≫ pullback.snd _ _ = A.fs) : IsOpenImmersion js := by
  have big : IsPullback A.i (js ≫ pullback.snd A.fb (specMapOfRingHom₂ (residue O))) (A.j ≫ A.fb) (specMapOfRingHom₂ (residue O)) := by
    rw [h₂, A.jf]; exact A.sqs
  exact MorphismProperty.of_isPullback (IsPullback.of_bot big h₁.symm (IsPullback.of_hasPullback _ _)) A.op
end SpecialFibreSmooth
theorem specialFibreQuasiProjective_holds : SpecialFibreQuasiProjective := by
  intro O K _ _ _ _ n A _
  refine ⟨pullback A.fb (specMapOfRingHom₂ (residue O)), pullback.snd _ _,
    pullback.lift (A.i ≫ A.j) A.fs (by rw [Category.assoc, A.jf, A.sqs.w]),
    SpecialFibreSmooth.isOpenImmersion_specialFibre A _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    A.proj.bc _ (IsPullback.of_hasPullback _ _), pullback.lift_snd _ _ _, SpecialFibreSmooth.smooth_fs A,
    ⟨SpecialFibreSmooth.qs_specialFibre₂ A, SpecialFibreSmooth.locallyOfFiniteType_specialFibre A, SpecialFibreSmooth.sep_fs A⟩⟩
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace InvariantStrata
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {ι : Type} {w : ι → AutomorphyLiftingStatement.Pl E}
def IsInv (G : ∀ v, Geo A (w v)) (T : Set A.Xs) : Prop :=
  ∀ v j, 1 ≤ j → j ≤ 4 → ∀ x' x : A.Pts, ((G v).T j).Rel x' x → (x'.pt ∈ T ↔ x.pt ∈ T)
variable {G : ∀ v, Geo A (w v)}
theorem inv_Y (hS : Stab G) (u : ι) : IsInv G (G u).Y := fun v j h1 h4 x' x hr => (hS v u j h1 h4 x' x hr).1
theorem inv_B (hS : Stab G) (u : ι) : IsInv G (G u).B := fun v j h1 h4 x' x hr => (hS v u j h1 h4 x' x hr).2
theorem inv_union {T T' : Set A.Xs} (h : IsInv G T) (h' : IsInv G T') : IsInv G (T ∪ T') :=
  fun v j h1 h4 x' x hr => by simp only [Set.mem_union, h v j h1 h4 x' x hr, h' v j h1 h4 x' x hr]
theorem inv_inter {T T' : Set A.Xs} (h : IsInv G T) (h' : IsInv G T') : IsInv G (T ∩ T') :=
  fun v j h1 h4 x' x hr => by simp only [Set.mem_inter_iff, h v j h1 h4 x' x hr, h' v j h1 h4 x' x hr]
theorem isInvariant_biUnion (I : Finset ι) (Tf : ι → Set A.Xs) (h : ∀ u, IsInv G (Tf u)) : IsInv G (⋃ u ∈ I, Tf u) :=
  fun v j h1 h4 x' x hr => by
    simp only [Set.mem_iUnion]
    exact exists_congr fun u => exists_congr fun _ => h u v j h1 h4 x' x hr
theorem inv_F {T : Set A.Xs} (h : IsInv G T) (v : ι) (x : A.Pts) :
    (x.1 ≫ (G v).F) (closedPoint _) ∈ T ↔ x.pt ∈ T := h v 2 (by omega) (by omega) _ x ((G v).F_rel x)
theorem inv_Sh {T : Set A.Xs} (h : IsInv G T) (v : ι) (x : A.Pts) :
    (x.1 ≫ (G v).S.hom) (closedPoint _) ∈ T ↔ x.pt ∈ T := h v 4 (by omega) le_rfl _ x (((G v).S_rel _ x).2 rfl)
theorem specialFibreIso_inv_comp (v : ι) : (G v).S.inv ≫ A.fs = A.fs :=
  calc (G v).S.inv ≫ A.fs = (G v).S.inv ≫ (G v).S.hom ≫ A.fs := by rw [(G v).S_over₂]
    _ = A.fs := Iso.inv_hom_id_assoc _ _
theorem inv_apply_mem_iff_of_isInvariant {T : Set A.Xs} (h : IsInv G T) (v : ι) (x : A.Pts) :
    (x.1 ≫ (G v).S.inv) (closedPoint _) ∈ T ↔ x.pt ∈ T := by
  have e : x = (x.map (G v).S.inv (specialFibreIso_inv_comp v)).map (G v).S.hom (G v).S_over₂ := Subtype.ext (by simp [SmoothAmbientOverTrait.Pts.map])
  exact (h v 4 (by omega) le_rfl x _ (((G v).S_rel _ _).2 e)).symm
theorem le_of (hJ : JacobsonStableOfStableOnPoints) [IsAlgClosed (ResidueField O)] [hG : Good A.fs] (g : A.Xs ⟶ A.Xs) {T : Set A.Xs} (hT : IsClosed T)
    (h : ∀ x : A.Pts, x.pt ∈ T → (x.1 ≫ g) (closedPoint _) ∈ T) : T ⊆ g.base ⁻¹' T := by
  have := hG.lft
  have : LocallyOfFiniteType (𝟙 A.Xs ≫ A.fs) := by rw [Category.id_comp]; infer_instance
  have key := hJ A.fs g (𝟙 _) T hT fun z hz hzT => h ⟨z, by simpa using hz⟩ (by simpa [SmoothAmbientOverTrait.Pts.pt] using hzT)
  intro x hx
  exact key (by simpa using hx)
theorem preimage_subset_preimage_of_points_invariant {Λ : Type} [CommRing Λ] (hJ : JacobsonStableOfStableOnPoints) [IsAlgClosed (ResidueField O)] [hG : Good A.fs] (c : CorrespondenceWithTrace Λ A.fs) {T : Set A.Xs} (hT : IsClosed T)
    (hc : ∀ x' x : A.Pts, c.Rel x' x → (x'.pt ∈ T ↔ x.pt ∈ T)) : c.c₂.base ⁻¹' T ⊆ c.c₁.base ⁻¹' T := by
  have := hG.lft
  refine hJ A.fs c.c₁ c.c₂ T hT fun z hz hzT => ?_
  have h2 : (z ≫ c.c₂) ≫ A.fs = 𝟙 _ := by simpa using hz
  have h1 : (z ≫ c.c₁) ≫ A.fs = 𝟙 _ := by rw [Category.assoc, c.ov]; simpa using hz
  exact (hc ⟨z ≫ c.c₁, h1⟩ ⟨z ≫ c.c₂, h2⟩ ⟨z, rfl, rfl⟩).2 hzT
end InvariantStrata
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CorrespondenceSumConstruction
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ]
theorem localisedCohomologyPullback_id (s : ClosedPair X) (h : s.ClosedPairMapsTo (𝟙 X) s) (n : ℤ) (y : LocallyClosedCohomology Λ s n) : localisedCohomologyPullback h n y = y := by
  rw [LocalizationExactTriple.localisedCohomologyPullback_eq_comp, LocalizationCartesian.lo_id, DerivedArrowOver.id_comp]
def CCSumAt {κ : Type} [Field κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) : Prop := ∀ (c c' : CorrespondenceWithTrace Λ f) (a a' : Λ), ∃ c'' : CorrespondenceWithTrace Λ f,
  c''.Img ∧ (∀ x' x, c''.Rel x' x ↔ c.Rel x' x ∨ c'.Rel x' x) ∧
    (∀ s₂ s₁ (h : c.Adm s₂ s₁) (h' : c'.Adm s₂ s₁), ∃ h'' : c''.Adm s₂ s₁,
      ∀ n y z z', c.IsCorrespondenceImage h n y z → c'.IsCorrespondenceImage h' n y z' → c''.IsCorrespondenceImage h'' n y (a • z + a' • z')) ∧
    ∀ x μ μ', c.IsCorrespondenceWeight x μ → c'.IsCorrespondenceWeight x μ' → c''.IsCorrespondenceWeight x (a • μ + a' • μ')
theorem reach_trans {α : Type} (R : α → α → Prop) (r : ℕ) {a m : α} (h : Reach R r a m) :
    ∀ (r' : ℕ) (b : α), Reach R r' m b → Reach R (r + r') a b := by
  intro r'
  induction r' with
  | zero => intro b hb; cases hb; exact h
  | succ k ih => intro b ⟨z, hz, hzb⟩; exact ⟨z, ih z hz, hzb⟩
theorem reach_pad {α : Type} (R : α → α → Prop) {k : ℕ} {a b : α} (h : Reach R k a b) :
    ∀ m, Reach R (k + m) a b
  | 0 => h
  | m + 1 => ⟨b, reach_pad R h m, Or.inr (Or.inr rfl)⟩
theorem reach_le {α : Type} (R : α → α → Prop) {k r : ℕ} (hk : k ≤ r) {a b : α} (h : Reach R k a b) : Reach R r a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact reach_pad R h m
theorem exists_scal [IsAlgClosed κ] {f : X ⟶ Sp κ} [Good f] (hS : CCSumAt (Λ := Λ) f) (hG : CCGraph Λ) (a : Λ) :
    ∃ c : CorrespondenceWithTrace Λ f, c.Img ∧ (∀ x' x, c.Rel x' x ↔ x' = x) ∧ (∀ s : ClosedPair X, ∃ h : c.Adm s s, ∀ n y, c.IsCorrespondenceImage h n y (a • y)) ∧
      ∀ x, c.IsCorrespondenceWeight x (a • Finsupp.single x 1) := by
  obtain ⟨c, hR, hO, hW⟩ := hG f (𝟙 X) (Category.id_comp f)
  obtain ⟨d, hI, hR', hO', hW'⟩ := hS c c a 0
  have e : ∀ x' x : RationalPointOver₂ f, c.Rel x' x ↔ x' = x := fun x' x => by
    rw [hR]; exact ⟨fun h => Subtype.ext (by rw [h, Category.comp_id]), fun h => by rw [h, Category.comp_id]⟩
  refine ⟨d, hI, fun x' x => by rw [hR', e, or_self], fun s => ?_, fun x => ?_⟩
  · have hle : s.ClosedPairMapsTo (𝟙 X) s := ⟨fun _ h => h, fun _ h => h⟩
    obtain ⟨h, hh⟩ := hO s s hle
    obtain ⟨h'', hh''⟩ := hO' s s h h
    exact ⟨h'', fun n y => by
      have := hh'' n y _ _ (hh n y) (hh n y)
      rwa [localisedCohomologyPullback_id, zero_smul, add_zero] at this⟩
  · have := hW' x _ _ (hW x) (hW x)
    rwa [zero_smul, add_zero, show (⟨x.1 ≫ 𝟙 X, _⟩ : RationalPointOver₂ f) = x from Subtype.ext (Category.comp_id _)] at this
variable {f : X ⟶ Sp κ}
def wOp (ν : RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) : Module.End Λ (RationalPointOver₂ f →₀ Λ) := Finsupp.linearCombination Λ ν
def freeAlgebraWeightHom (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) : FreeAlgebra ℤ ℕ →ₐ[ℤ] (Module.End Λ (RationalPointOver₂ f →₀ Λ))ᵐᵒᵖ :=
  FreeAlgebra.lift ℤ fun j => MulOpposite.op (wOp (ν j))
def wt (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (Q : FreeAlgebra ℤ ℕ) (x : RationalPointOver₂ f) : RationalPointOver₂ f →₀ Λ :=
  (freeAlgebraWeightHom ν Q).unop (Finsupp.single x 1)
def Inv (L : ℕ → CorrespondenceWithTrace Λ f) (s : ClosedPair X) (b : ℤ) (u : ℕ → Module.End Λ (LocallyClosedCohomology Λ s b)) (Gd : Set (RationalPointOver₂ f))
    (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (Q : FreeAlgebra ℤ ℕ) (c : CorrespondenceWithTrace Λ f) : Prop :=
  c.Img ∧ (∃ h : c.Adm s s, ∀ y, c.IsCorrespondenceImage h b y (FreeAlgebra.lift ℤ u Q y)) ∧
  (∀ x ∈ Gd, {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x (wt ν Q x)) ∧
  ∃ r, ∀ x' x, c.Rel x' x → Reach (fun a b => ∃ j, (L j).Rel a b) r x' x
theorem lin_sum (φ : Module.End Λ (RationalPointOver₂ f →₀ Λ)) (μ : RationalPointOver₂ f →₀ Λ) :
    φ μ = μ.sum fun m a => a • φ (Finsupp.single m 1) := by
  conv_lhs => rw [← Finsupp.sum_single μ]
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun m _ => by rw [← map_smul, Finsupp.smul_single_one]
theorem mem_of_reach_of_rel_invariant (L : ℕ → CorrespondenceWithTrace Λ f) (Gd : Set (RationalPointOver₂ f)) (hGd : ∀ j x' x, (L j).Rel x' x → (x' ∈ Gd ↔ x ∈ Gd)) (r : ℕ) :
    ∀ x' x, Reach (fun a b => ∃ j, (L j).Rel a b) r x' x → x ∈ Gd → x' ∈ Gd := by
  induction r with
  | zero => intro x' x h hx; cases h; exact hx
  | succ k ih =>
    rintro x' x ⟨z, hz, hzx⟩ hx
    refine ih x' z hz ?_
    rcases hzx with ⟨j, hj⟩ | ⟨j, hj⟩ | rfl
    · exact (hGd j z x hj).2 hx
    · exact (hGd j x z hj).1 hx
    · exact hx
variable [IsAlgClosed κ] [Good f] {L : ℕ → CorrespondenceWithTrace Λ f} {s : ClosedPair X} {b : ℤ} {u : ℕ → Module.End Λ (LocallyClosedCohomology Λ s b)}
  {Gd : Set (RationalPointOver₂ f)} {ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ}
def OperatorWordRealised (L : ℕ → CorrespondenceWithTrace Λ f) (s : ClosedPair X) (b : ℤ) (u : ℕ → Module.End Λ (LocallyClosedCohomology Λ s b)) (Gd : Set (RationalPointOver₂ f))
    (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (Q : FreeAlgebra ℤ ℕ) (c : CorrespondenceWithTrace Λ f) : Prop :=
  (∃ h : c.Adm s s, ∀ y, c.IsCorrespondenceImage h b y (FreeAlgebra.lift ℤ u Q y)) ∧
  (∀ x ∈ Gd, {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x (wt ν Q x)) ∧
  ∃ r, ∀ x' x, c.Rel x' x → Reach (fun a b => ∃ j, (L j).Rel a b) r x' x
theorem inv_of0 (hS : CCSumAt (Λ := Λ) f) {Q : FreeAlgebra ℤ ℕ} {c : CorrespondenceWithTrace Λ f} (hc : OperatorWordRealised L s b u Gd ν Q c) :
    ∃ d, Inv L s b u Gd ν Q d := by
  obtain ⟨⟨h, o⟩, w, r⟩ := hc
  obtain ⟨d, hI, hR, hO, hW⟩ := hS c c 1 0
  obtain ⟨h'', hh⟩ := hO s s h h
  obtain ⟨k, r⟩ := r
  refine ⟨d, hI, ⟨h'', fun y => by simpa using hh b y _ _ (o y) (o y)⟩, fun x hx => ⟨?_, ?_⟩,
    ⟨k, fun x' x hr => r x' x (by simpa [hR] using hr)⟩⟩
  · simpa [hR] using (w x hx).1
  · simpa using hW x _ _ (w x hx).2 (w x hx).2
theorem inv_scal (hS : CCSumAt (Λ := Λ) f) (hG : CCGraph Λ) (r : ℤ) : ∃ c, Inv L s b u Gd ν (algebraMap ℤ _ r) c := by
  obtain ⟨c, hI, hR, hO, hW⟩ := exists_scal hS hG (f := f) (r : Λ)
  obtain ⟨h, hh⟩ := hO s
  refine ⟨c, hI, ⟨h, fun y => ?_⟩, fun x _ => ⟨?_, ?_⟩, ⟨0, fun x' x hr => (hR x' x).1 hr⟩⟩
  · convert hh b y using 1; simp [Int.cast_smul_eq_zsmul]
  · simp only [hR]; exact Set.finite_singleton x
  · convert hW x using 1; simp [wt, Int.cast_smul_eq_zsmul]
theorem inv_letter_of_ccSumAt (hS : CCSumAt (Λ := Λ) f) (hu : ∀ j, ∃ h : (L j).Adm s s, ∀ y, (L j).IsCorrespondenceImage h b y (u j y))
    (hν : ∀ j, ∀ x ∈ Gd, {x' | (L j).Rel x' x}.Finite ∧ (L j).IsCorrespondenceWeight x (ν j x)) (j : ℕ) :
    ∃ c, Inv L s b u Gd ν (FreeAlgebra.ι ℤ j) c := by
  obtain ⟨h, hh⟩ := hu j
  refine inv_of0 hS (c := L j) ⟨⟨h, fun y => by simpa using hh y⟩, fun x hx => ⟨(hν j x hx).1, ?_⟩,
    ⟨1, fun x' x hr => ⟨x', rfl, Or.inl ⟨j, hr⟩⟩⟩⟩
  simpa [wt, freeAlgebraWeightHom, wOp] using (hν j x hx).2
theorem inv_mul (hC : CCComp Λ) (hS : CCSumAt (Λ := Λ) f) (hGd : ∀ j x' x, (L j).Rel x' x → (x' ∈ Gd ↔ x ∈ Gd))
    {Q₁ Q₂ : FreeAlgebra ℤ ℕ} {c₁ c₂ : CorrespondenceWithTrace Λ f} (h₁ : Inv L s b u Gd ν Q₁ c₁) (h₂ : Inv L s b u Gd ν Q₂ c₂) :
    ∃ c, Inv L s b u Gd ν (Q₁ * Q₂) c := by
  obtain ⟨-, ⟨a₁, o₁⟩, w₁, k₁, r₁⟩ := h₁
  obtain ⟨-, ⟨a₂, o₂⟩, w₂, k₂, r₂⟩ := h₂
  obtain ⟨c, hR, hO, hW⟩ := hC f c₂ c₁
  obtain ⟨h, hh⟩ := hO s s s a₂ a₁
  have gd : ∀ x ∈ Gd, ∀ m, c₁.Rel m x → m ∈ Gd := fun x hx m hm => by
    exact mem_of_reach_of_rel_invariant L Gd hGd k₁ m x (r₁ m x hm) hx
  refine inv_of0 hS (c := c) ⟨⟨h, fun y => (hh b y _).2 ⟨_, o₂ y, by simpa using o₁ (FreeAlgebra.lift ℤ u Q₂ y)⟩⟩,
    fun x hx => ⟨?_, ?_⟩, ⟨k₂ + k₁, fun x' x hr => ?_⟩⟩
  · refine ((w₁ x hx).1.biUnion fun m hm => (w₂ m (gd x hx m hm)).1).subset fun x' hx' => ?_
    obtain ⟨m, hm₂, hm₁⟩ := (hR x' x).1 hx'
    exact Set.mem_biUnion hm₁ hm₂
  · have := hW x (wt ν Q₁ x) (fun m => wt ν Q₂ m) (w₁ x hx).2 (fun m hm => (w₂ m (gd x hx m hm)).2)
    convert this using 1
    simp only [wt, map_mul, MulOpposite.unop_mul, Module.End.mul_apply]
    exact lin_sum _ _
  · obtain ⟨m, hm₂, hm₁⟩ := (hR x' x).1 hr
    exact reach_trans _ k₂ (r₂ _ _ hm₂) k₁ x (r₁ _ _ hm₁)
theorem inv_add (hS : CCSumAt (Λ := Λ) f) {Q₁ Q₂ : FreeAlgebra ℤ ℕ} {c₁ c₂ : CorrespondenceWithTrace Λ f} (h₁ : Inv L s b u Gd ν Q₁ c₁)
    (h₂ : Inv L s b u Gd ν Q₂ c₂) : ∃ c, Inv L s b u Gd ν (Q₁ + Q₂) c := by
  obtain ⟨-, ⟨a₁, o₁⟩, w₁, k₁, r₁⟩ := h₁
  obtain ⟨-, ⟨a₂, o₂⟩, w₂, k₂, r₂⟩ := h₂
  obtain ⟨d, hI, hR, hO, hW⟩ := hS c₁ c₂ 1 1
  obtain ⟨h, hh⟩ := hO s s a₁ a₂
  refine ⟨d, hI, ⟨h, fun y => by simpa using hh b y _ _ (o₁ y) (o₂ y)⟩, fun x hx => ⟨?_, ?_⟩, ⟨max k₁ k₂, fun x' x hr => ?_⟩⟩
  · exact ((w₁ x hx).1.union (w₂ x hx).1).subset fun x' hx' => (hR x' x).1 hx'
  · simpa [wt] using hW x _ _ (w₁ x hx).2 (w₂ x hx).2
  · rcases (hR x' x).1 hr with h | h
    · exact reach_le _ (le_max_left _ _) (r₁ x' x h)
    · exact reach_le _ (le_max_right _ _) (r₂ x' x h)
theorem build (hC : CCComp Λ) (hS : CCSumAt (Λ := Λ) f) (hG : CCGraph Λ)
    (hu : ∀ j, ∃ h : (L j).Adm s s, ∀ y, (L j).IsCorrespondenceImage h b y (u j y))
    (hGd : ∀ j x' x, (L j).Rel x' x → (x' ∈ Gd ↔ x ∈ Gd))
    (hν : ∀ j, ∀ x ∈ Gd, {x' | (L j).Rel x' x}.Finite ∧ (L j).IsCorrespondenceWeight x (ν j x)) (Q : FreeAlgebra ℤ ℕ) :
    ∃ c, Inv L s b u Gd ν Q c := by
  induction Q using FreeAlgebra.induction with
  | grade0 r => exact inv_scal hS hG r
  | grade1 j => exact inv_letter_of_ccSumAt hS hu hν j
  | mul a b ha hb => obtain ⟨c₁, h₁⟩ := ha; obtain ⟨c₂, h₂⟩ := hb; exact inv_mul hC hS hGd h₁ h₂
  | add a b ha hb => obtain ⟨c₁, h₁⟩ := ha; obtain ⟨c₂, h₂⟩ := hb; exact inv_add hS h₁ h₂
end CorrespondenceSumConstruction
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing MvPolynomial
noncomputable section
namespace MiddleDegreeVanishing
namespace ClosedStrataExactness
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ] {f : X ⟶ Sp κ}
def IsTh (cl : ℕ → CorrespondenceWithTrace Λ f) (s : ClosedPair X) (b : ℤ) (θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s b)) : Prop :=
  θ (MvPolynomial.X 0) = 1 ∧ ∀ j, 1 ≤ j → j ≤ 5 → ∀ (h : (cl j).Adm s s) y, (cl j).IsCorrespondenceImage h b y (θ (MvPolynomial.X j) y)
theorem le_id {s' s : ClosedPair X} (h1 : s'.T ⊆ s.T) (h2 : s'.T' ⊆ s.T') : s'.ClosedPairMapsTo (𝟙 X) s :=
  ⟨fun x hx => by simpa using h1 hx, fun x hx => by simpa using h2 hx⟩
theorem gen_nat [IsQuasiCompactSeparated X] (hO : OpFun Λ) (hN : OpNat Λ) (cl : ℕ → CorrespondenceWithTrace Λ f) {s s' : ClosedPair X} (r : s'.ClosedPairMapsTo (𝟙 X) s) {b : ℤ}
    {θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s b)} {θ' : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s' b)}
    (hθ : IsTh cl s b θ) (hθ' : IsTh cl s' b θ') (hs : ∀ j, 1 ≤ j → j ≤ 5 → (cl j).Adm s s)
    (hs' : ∀ j, 1 ≤ j → j ≤ 5 → (cl j).Adm s' s') (j : ℕ) (y : LocallyClosedCohomology Λ s b) :
    θ' (HeckeVariableTruncation.tr 5 j) (localisedCohomologyPullback r b y) = localisedCohomologyPullback r b (θ (HeckeVariableTruncation.tr 5 j) y) := by
  by_cases h0 : j = 0
  · subst h0; simp [HeckeVariableTruncation.tr, hθ.1, hθ'.1]
  by_cases h5 : j ≤ 5
  · have e : HeckeVariableTruncation.tr 5 j = MvPolynomial.X j := by simp [HeckeVariableTruncation.tr, h5]
    rw [e]
    have h1 := hN (cl j) s s s' s' (hs j (by omega) h5) (hs' j (by omega) h5) r r b y _
      (hθ.2 j (by omega) h5 (hs j (by omega) h5) y)
    exact (hO (cl j) (hs' j (by omega) h5) b (localisedCohomologyPullback r b y)).unique (hθ'.2 j (by omega) h5 _ _) h1
  · have e : HeckeVariableTruncation.tr 5 j = 0 := by simp [HeckeVariableTruncation.tr, h5]
    simp [e]
theorem nat_th [IsQuasiCompactSeparated X] (hO : OpFun Λ) (hN : OpNat Λ) (cl : ℕ → CorrespondenceWithTrace Λ f) {s s' : ClosedPair X} (r : s'.ClosedPairMapsTo (𝟙 X) s) {b : ℤ}
    {θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s b)} {θ' : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End Λ (LocallyClosedCohomology Λ s' b)}
    (hθ : IsTh cl s b θ) (hθ' : IsTh cl s' b θ') (hs : ∀ j, 1 ≤ j → j ≤ 5 → (cl j).Adm s s)
    (hs' : ∀ j, 1 ≤ j → j ≤ 5 → (cl j).Adm s' s') (P : MvPolynomial ℕ ℤ) :
    ∀ y, θ' (aeval (HeckeVariableTruncation.tr 5) P) (localisedCohomologyPullback r b y) = localisedCohomologyPullback r b (θ (aeval (HeckeVariableTruncation.tr 5) P) y) := by
  induction P using MvPolynomial.induction_on
  next a => intro y; simp
  next p q hp hq => intro y; simp only [map_add, LinearMap.add_apply, hp, hq]
  next p j hp =>
    intro y
    simp only [map_mul, MvPolynomial.aeval_X, Module.End.mul_apply]
    rw [gen_nat hO hN cl r hθ hθ' hs hs' j y, hp]
theorem exact_cl {T T₁ : Set X} (hT : IsClosed T) (hT₁ : IsClosed T₁) (h : T₁ ⊆ T) (b : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.cl T hT) b)
    (hy : localisedCohomologyPullback (le_id (s' := ClosedPair.cl T₁ hT₁) (s := ClosedPair.cl T hT) h subset_rfl) b y = 0) :
    ∃ x : LocallyClosedCohomology Λ (ClosedPair.mk T T₁ hT hT₁) b, localisedCohomologyPullback (le_id (s' := ClosedPair.cl T hT) (s := ClosedPair.mk T T₁ hT hT₁) subset_rfl
      (Set.empty_subset _)) b x = y :=
  (LocalizationExactTriple.exact3 (ClosedPair.mk T T₁ hT hT₁) (ClosedPair.cl T hT) (ClosedPair.cl T₁ hT₁) _ _ b rfl rfl rfl y).1 hy
theorem hl_empty {T : Set X} (hT : IsClosed T) (b : ℤ) (y : LocallyClosedCohomology Λ (ClosedPair.mk T T hT hT) b) : y = 0 := by
  have r : (ClosedPair.mk T T hT hT).ClosedPairMapsTo (𝟙 X) (ClosedPair.mk T T hT hT) := le_id subset_rfl subset_rfl
  have := (LocalizationExactTriple.exact3 (ClosedPair.mk T T hT hT) (ClosedPair.mk T T hT hT) (ClosedPair.mk T T hT hT) r r b rfl rfl rfl y).2
    ⟨y, CorrespondenceSumConstruction.localisedCohomologyPullback_id _ r b y⟩
  rwa [CorrespondenceSumConstruction.localisedCohomologyPullback_id] at this
end ClosedStrataExactness
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def HeckeFrobeniusStep {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
    [NumberField E] {w : AutomorphyLiftingStatement.Pl E} (G : Geo A w) (a b : A.Pts) : Prop :=
  (∃ j, 1 ≤ j ∧ j ≤ 4 ∧ (G.T j).Rel a b) ∨ a.1 = b.1 ≫ G.F ∨ a = b
def RCurve : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ) (A : SmoothAmbientOverTrait O K n)
  (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (G : Geo A w), Stab (fun _ : Unit => G) →
  ∀ [IsAlgClosed (ResidueField O)] (r : ℕ) (x : A.Pts), x.pt ∈ G.B →
    ∃ T : Set A.Xs, IsClosed T ∧ TrLe A.fs T 1 ∧ ∀ x', Reach (HeckeFrobeniusStep G) r x' x → x'.pt ∈ T
def LetterWeightsExist (Λ : Type) [CommRing Λ] : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (n : ℕ) (A : SmoothAmbientOverTrait O K n) (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (G : Geo A w), Stab (fun _ : Unit => G) →
  ∀ [IsAlgClosed (ResidueField O)] [Good A.fs] (cl : ℕ → CorrespondenceWithTrace Λ A.fs),
  (∀ j, 1 ≤ j → j ≤ 4 → (∀ x' x, (cl j).Rel x' x ↔ (G.T j).Rel x' x) ∧ IsProper (cl j).c₁ ∧
    ∀ (p : G.P) (μ : A.Pts →₀ Λ), {x' | (G.T j).Rel x' (G.pt p).red}.Finite →
      (∀ x', μ x' = (Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
        ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} : Λ)) → (cl j).IsCorrespondenceWeight (G.pt p).red μ) →
  ∃ ν : ℕ → RationalPointOver₂ A.fs → RationalPointOver₂ A.fs →₀ Λ, (∀ j, 1 ≤ j → j ≤ 4 → ∀ x : RationalPointOver₂ A.fs, x.pt ∉ G.B → (cl j).IsCorrespondenceWeight x (ν j x)) ∧
    (∀ x : RationalPointOver₂ A.fs, ν 5 x = Finsupp.single (SmoothAmbientOverTrait.Pts.map (A := A) x G.F G.F_over) 1) ∧
    (∀ j x, (j = 0 ∨ 6 ≤ j) → ν j x = Finsupp.single x 1) ∧
    (∀ x : RationalPointOver₂ A.fs, (cl 4).IsCorrespondenceWeight x (Finsupp.single (SmoothAmbientOverTrait.Pts.map (A := A) x G.S.hom G.S_over₂) 1)) ∧
    (∀ i j, ∀ x : RationalPointOver₂ A.fs, x.pt ∉ G.Y → CorrespondenceSumConstruction.wt ν (FreeAlgebra.ι ℤ i * FreeAlgebra.ι ℤ j -
        FreeAlgebra.ι ℤ j * FreeAlgebra.ι ℤ i) x = 0) ∧
    (∃ Q, SpecialFibreOperators.frP Q = hlp (UnitarySimilitudeShimura.qw w) ∧ ∀ x : RationalPointOver₂ A.fs, x.pt ∉ G.Y → CorrespondenceSumConstruction.wt ν Q x = 0) ∧
    ∃ Q, SpecialFibreOperators.frP Q = UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w) ∧ ∀ x : RationalPointOver₂ A.fs, x.pt ∈ G.Y → x.pt ∉ G.B → CorrespondenceSumConstruction.wt ν Q x = 0
def VanLoc (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 →
  ∀ {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f] (c : CorrespondenceWithTrace Λ f), c.Img → ∀ (s₂ s₁ : ClosedPair X) (h : c.Adm s₂ s₁),
  (∀ x : RationalPointOver₂ f, x.pt ∈ s₂.T → x.pt ∉ s₂.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0) →
  ∀ n y z, c.IsCorrespondenceImage h n y z → z = 0
namespace ReachMonotone
variable {Λ : Type} [CommRing Λ]
theorem op_congr {X : SmallScheme₂} {κ : Type} [Field κ] {f : X ⟶ Sp κ} {c c' : CorrespondenceWithTrace Λ f} (e : c = c') {s₂ s₁ : ClosedPair X}
    (h : c.Adm s₂ s₁) (h' : c'.Adm s₂ s₁) (n : ℤ) (y : LocallyClosedCohomology Λ s₁ n) (z : LocallyClosedCohomology Λ s₂ n) : c.IsCorrespondenceImage h n y z ↔ c'.IsCorrespondenceImage h' n y z := by
  subst e; rfl
theorem reach_mono {α : Type} {R R' : α → α → Prop} (hR : ∀ a b, R a b → R' a b) (r : ℕ) :
    ∀ x' x, Reach R r x' x → Reach R' r x' x := by
  induction r with
  | zero => intro x' x h; exact h
  | succ k ih =>
    rintro x' x ⟨z, hz, hzx⟩
    exact ⟨z, ih x' z hz, hzx.imp (hR z x) (fun h => h.imp (hR x z) id)⟩
end ReachMonotone
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace StableStrataRealisation
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem realiseS (hO : OpFun Λ) (hC : CCComp Λ) (hS₀ : CorrespondenceSumOfBaseChange Λ) (hP : ProperBaseChangeOfImage Λ l) (hG : CCGraph Λ) (hV1 : VanLoc Λ l) (hV2 : CCVan2' Λ l)
    (hM : SpecialFibreQuasiProjective) (hW : LetterWeightsExist Λ) (hR : RCurve) : RealiseS Λ l := by
  intro O K _ _ _ _ n A E _ _ w G hSt _ _ cl _ hl hT h5r h5w h5o s hs b
  have : IsQuasiCompactSeparated A.Xs := (inferInstance : Good A.fs).qs
  obtain ⟨ν, hν14, hν5, hν0, hν4, hzC, ⟨QH, hQH, hzH⟩, ⟨QP, hQP, hzP⟩⟩ := hW O K n A E w G hSt cl hT
  obtain ⟨Xsb, fsb, js, hjs, hproj, hjf, hsm, -⟩ := hM O K n A
  have := hjs; have := hsm
  have hS : CorrespondenceSumConstruction.CCSumAt (Λ := Λ) A.fs := hS₀ A.fs fun Z i _ hpr => hP hl A.fs fsb js hproj hjf Z i hpr
  obtain ⟨idc, -, idR, idO, idW⟩ := CorrespondenceSumConstruction.exists_scal hS hG (f := A.fs) (1 : Λ)
  let L : ℕ → CorrespondenceWithTrace Λ A.fs := fun j => if 1 ≤ j ∧ j ≤ 5 then cl j else idc
  have eL : ∀ j, 1 ≤ j ∧ j ≤ 5 → L j = cl j := fun j h => if_pos h
  have eL' : ∀ j, ¬ (1 ≤ j ∧ j ≤ 5) → L j = idc := fun j h => if_neg h
  have hLa : ∀ j, (L j).Adm s s := fun j => by
    by_cases h : 1 ≤ j ∧ j ≤ 5
    · rw [eL j h]; exact hs j h.1 h.2
    · rw [eL' j h]; exact (idO s).fst
  let u : ℕ → Module.End Λ (LocallyClosedCohomology Λ s b) := fun j => SpecialFibreOperators.opL hO (L j) (hLa j) b
  have hu : ∀ j, ∃ h : (L j).Adm s s, ∀ y, (L j).IsCorrespondenceImage h b y (u j y) := fun j => ⟨hLa j, SpecialFibreOperators.correspondenceOperator_spec hO _ _ b⟩
  let Gd : Set (RationalPointOver₂ A.fs) := {x | x.pt ∉ G.B}
  have stB : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x' x : RationalPointOver₂ A.fs, (G.T j).Rel x' x → (x'.pt ∈ G.B ↔ x.pt ∈ G.B) :=
    fun j h1 h4 x' x h => (hSt () () j h1 h4 x' x h).2
  have hGd : ∀ j x' x, (L j).Rel x' x → (x' ∈ Gd ↔ x ∈ Gd) := by
    intro j x' x h
    by_cases hj : 1 ≤ j ∧ j ≤ 5
    · rw [eL j hj] at h
      rcases Nat.lt_or_ge j 5 with h5 | h5
      · exact not_congr (stB j hj.1 (by omega) x' x (((hT j hj.1 (by omega)).1 x' x).1 h))
      · obtain rfl : j = 5 := by omega
        have e : x' = SmoothAmbientOverTrait.Pts.map (A := A) x G.F G.F_over := Subtype.ext ((h5r x' x).1 h)
        subst e
        exact not_congr (stB 2 (by norm_num) (by norm_num) _ x (G.F_rel x))
    · rw [eL' j hj, idR] at h; subst h; rfl
  have hνG : ∀ j, ∀ x ∈ Gd, {x' | (L j).Rel x' x}.Finite ∧ (L j).IsCorrespondenceWeight x (ν j x) := by
    intro j x hx
    by_cases hj : 1 ≤ j ∧ j ≤ 5
    · rw [eL j hj]
      rcases Nat.lt_or_ge j 5 with h5 | h5
      · refine ⟨?_, hν14 j hj.1 (by omega) x hx⟩
        simp only [(hT j hj.1 (by omega)).1]
        exact G.fin j hj.1 (by omega) x hx
      · obtain rfl : j = 5 := by omega
        refine ⟨(Set.finite_singleton (SmoothAmbientOverTrait.Pts.map (A := A) x G.F G.F_over)).subset
          fun x' h => Subtype.ext ((h5r x' x).1 h), ?_⟩
        rw [hν5]; exact h5w x
    · rw [eL' j hj, hν0 j x (by omega)]
      refine ⟨?_, by simpa using idW x⟩
      simp only [idR]; exact Set.finite_singleton x
  have hb := fun Q => CorrespondenceSumConstruction.build (L := L) (u := u) (Gd := Gd) (ν := ν) hC hS hG hu hGd hνG Q
  have stepG : ∀ a b' : RationalPointOver₂ A.fs, (∃ j, (L j).Rel a b') → HeckeFrobeniusStep G a b' := by
    rintro a b' ⟨j, h⟩
    by_cases hj : 1 ≤ j ∧ j ≤ 5
    · rw [eL j hj] at h
      rcases Nat.lt_or_ge j 5 with h5 | h5
      · exact Or.inl ⟨j, hj.1, by omega, ((hT j hj.1 (by omega)).1 a b').1 h⟩
      · obtain rfl : j = 5 := by omega
        exact Or.inr (Or.inl ((h5r a b').1 h))
    · rw [eL' j hj, idR] at h; exact Or.inr (Or.inr h)
  have van : ∀ Q, (∀ x : RationalPointOver₂ A.fs, x.pt ∉ G.Y → CorrespondenceSumConstruction.wt ν Q x = 0) → FreeAlgebra.lift ℤ u Q = 0 := by
    intro Q hQ
    obtain ⟨c, hI, ⟨h, hop⟩, hw, k, hr⟩ := hb Q
    have hw0 : ∀ x : RationalPointOver₂ A.fs, x.pt ∉ G.Y → c.IsCorrespondenceWeight x 0 := fun x hx => by
      have := (hw x (fun hB => hx (G.BY hB))).2
      rwa [hQ x hx] at this
    have hcv : ∀ x : RationalPointOver₂ A.fs, x.pt ∈ G.B → ∃ T : Set A.Xs, IsClosed T ∧ TrLe A.fs T 1 ∧
        ∀ x', c.Rel x' x → x'.pt ∈ T := fun x hx => by
      obtain ⟨T, hTc, hTd, hTr⟩ := hR O K n A E w G hSt k x hx
      exact ⟨T, hTc, hTd, fun x' h' => hTr x' (ReachMonotone.reach_mono stepG k x' x (hr x' x h'))⟩
    refine LinearMap.ext fun y => (hV2 hl A.fs fsb js hproj hjf n c G.Y G.B hI G.clY G.clB G.BY G.dimY G.dimB
      hw0 (fun x hx => (hw x hx).1) hcv s s h b y _ (hop y)).trans (LinearMap.zero_apply y).symm
  have van1 : ∀ Q, (∀ x : RationalPointOver₂ A.fs, x.pt ∈ s.T → x.pt ∉ s.T' → x.pt ∉ G.B ∧ CorrespondenceSumConstruction.wt ν Q x = 0) →
      FreeAlgebra.lift ℤ u Q = 0 := by
    intro Q hQ
    obtain ⟨c, hI, ⟨h, hop⟩, hw, -⟩ := hb Q
    have hfw : ∀ x : RationalPointOver₂ A.fs, x.pt ∈ s.T → x.pt ∉ s.T' → {x' | c.Rel x' x}.Finite ∧ c.IsCorrespondenceWeight x 0 := fun x h1 h2 => by
      obtain ⟨hB, h0⟩ := hQ x h1 h2
      exact ⟨(hw x hB).1, h0 ▸ (hw x hB).2⟩
    exact LinearMap.ext fun y => (hV1 hl A.fs c hI s s h hfw b y _ (hop y)).trans (LinearMap.zero_apply y).symm
  have hcomm : ∀ i j, u i * u j = u j * u i := fun i j => by
    have := van _ (hzC i j)
    simpa [sub_eq_zero] using this
  obtain ⟨θ, hθX, hθQ⟩ := SpecialFibreOperators.exists_fact u hcomm
  refine ⟨θ, fun j hj y => ?_, ?_, ?_, fun hSS => ?_, fun hY => ?_⟩
  · rw [hθX]
    exact (ReachMonotone.op_congr (eL j hj) (hLa j) (hs j hj.1 hj.2) b y _).1 (SpecialFibreOperators.correspondenceOperator_spec hO _ _ b y)
  · rw [hθX]
    have e0 := eL' 0 (by omega)
    refine LinearMap.ext fun y => (SpecialFibreOperators.correspondenceOperator_eq_of_op hO _ _ b y y ?_).trans (Module.End.one_apply y).symm
    have := (ReachMonotone.op_congr e0.symm (idO s).fst (hLa 0) b y _).1 ((idO s).snd b y)
    rwa [one_smul] at this
  · rw [← hQH, hθQ]; exact van QH hzH
  · rw [hθX]
    obtain ⟨cS, cSR, cSO, cSW⟩ := hG A.fs G.S.hom G.S_over₂
    obtain ⟨hS', hSo⟩ := cSO s s hSS
    obtain ⟨d, dI, dR, dO, dW⟩ := hS (cl 4) cS 1 (-1)
    obtain ⟨h'', hh⟩ := dO s s (hs 4 (by norm_num) (by norm_num)) hS'
    have hfw : ∀ x : RationalPointOver₂ A.fs, x.pt ∈ s.T → x.pt ∉ s.T' → {x' | d.Rel x' x}.Finite ∧ d.IsCorrespondenceWeight x 0 := fun x _ _ => by
      refine ⟨(Set.finite_singleton (SmoothAmbientOverTrait.Pts.map (A := A) x G.S.hom G.S_over₂)).subset fun x' hx' => ?_, ?_⟩
      · rcases (dR x' x).1 hx' with h | h
        · exact (G.S_rel x' x).1 (((hT 4 (by norm_num) le_rfl).1 x' x).1 h)
        · exact Subtype.ext ((cSR x' x).1 h)
      · have := dW x _ _ (hν4 x) (cSW x)
        rw [one_smul, neg_smul, one_smul] at this
        convert this using 1
        exact (add_neg_cancel _).symm
    refine LinearMap.ext fun y => ?_
    have hz := hV1 hl A.fs d dI s s h'' hfw b y _ (hh b y _ _
      ((ReachMonotone.op_congr (eL 4 (by norm_num)) (hLa 4) _ b y _).1 (SpecialFibreOperators.correspondenceOperator_spec hO _ _ b y)) (hSo b y))
    rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at hz
    exact hz
  · rw [← hQP, hθQ]
    exact van1 QP fun x h1 h2 => ⟨(hY ⟨h1, h2⟩).2, hzP x (hY ⟨h1, h2⟩).1 (hY ⟨h1, h2⟩).2⟩
end StableStrataRealisation
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace LatticeEvalAgreement
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ] {f : X ⟶ Sp κ} {ι : Type}
def evE (e : ℕ → Module.End ℤ (ι →₀ ℤ)) : FreeAlgebra ℤ ℕ →ₐ[ℤ] (Module.End ℤ (ι →₀ ℤ))ᵐᵒᵖ :=
  FreeAlgebra.lift ℤ fun j => MulOpposite.op (e j)
def lat (ρ : ι → RationalPointOver₂ f) : (ι →₀ ℤ) →+ (RationalPointOver₂ f →₀ Λ) :=
  (Finsupp.mapRange.addMonoidHom (Int.castAddHom Λ)).comp (Finsupp.mapDomain.addMonoidHom ρ)
theorem lat_single (ρ : ι → RationalPointOver₂ f) (g : ι) (a : ℤ) : lat (Λ := Λ) ρ (Finsupp.single g a) = Finsupp.single (ρ g) (a : Λ) := by
  simp [lat]
theorem lat_sum (ρ : ι → RationalPointOver₂ f) (v : ι →₀ ℤ) :
    lat (Λ := Λ) ρ v = v.sum fun g a => (a : Λ) • Finsupp.single (ρ g) 1 := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun g _ => by rw [lat_single, Finsupp.smul_single_one]
def Agree (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (e : ℕ → Module.End ℤ (ι →₀ ℤ)) (ρ : ι → RationalPointOver₂ f) (Gd : Set (RationalPointOver₂ f))
    (Q : FreeAlgebra ℤ ℕ) : Prop :=
  ∀ g, ρ g ∈ Gd → CorrespondenceSumConstruction.wt ν Q (ρ g) = lat ρ ((evE e Q).unop (Finsupp.single g 1)) ∧
    ∀ g' ∈ ((evE e Q).unop (Finsupp.single g 1)).support, ρ g' ∈ Gd
theorem push (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (e : ℕ → Module.End ℤ (ι →₀ ℤ)) (ρ : ι → RationalPointOver₂ f) (Gd : Set (RationalPointOver₂ f))
    (Q : FreeAlgebra ℤ ℕ) (hQ : Agree ν e ρ Gd Q) (v : ι →₀ ℤ) (hv : ∀ g ∈ v.support, ρ g ∈ Gd) :
    (CorrespondenceSumConstruction.freeAlgebraWeightHom ν Q).unop (lat ρ v) = lat ρ ((evE e Q).unop v) := by
  rw [lat_sum, map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single v, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun g hg => ?_
  rw [map_smul, show Finsupp.single g (v g) = v g • Finsupp.single g 1 by rw [Finsupp.smul_single_one],
    map_zsmul, map_zsmul, ← (hQ g (hv g hg)).1, Int.cast_smul_eq_zsmul]
  rfl
variable {ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ} {e : ℕ → Module.End ℤ (ι →₀ ℤ)} {ρ : ι → RationalPointOver₂ f} {Gd : Set (RationalPointOver₂ f)}
theorem agree_scal (r : ℤ) : Agree ν e ρ Gd (algebraMap ℤ _ r) := by
  intro g hg
  have e0 : (evE e (algebraMap ℤ _ r)).unop (Finsupp.single g 1) = Finsupp.single g r := by simp [evE]
  rw [e0, lat_single]
  refine ⟨?_, fun g' hg' => ?_⟩
  · simp [CorrespondenceSumConstruction.wt, Finsupp.smul_single]
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]; exact hg
theorem agree_freeAlgebra_generator (j : ℕ) (h1 : ∀ g, ρ g ∈ Gd → ν j (ρ g) = lat ρ (e j (Finsupp.single g 1)))
    (h2 : ∀ g, ρ g ∈ Gd → ∀ g' ∈ (e j (Finsupp.single g 1)).support, ρ g' ∈ Gd) :
    Agree ν e ρ Gd (FreeAlgebra.ι ℤ j) := by
  intro g hg
  have ee : (evE e (FreeAlgebra.ι ℤ j)).unop = e j := by simp [evE]
  have ew : CorrespondenceSumConstruction.wt ν (FreeAlgebra.ι ℤ j) (ρ g) = ν j (ρ g) := by simp [CorrespondenceSumConstruction.wt, CorrespondenceSumConstruction.freeAlgebraWeightHom, CorrespondenceSumConstruction.wOp]
  rw [ee, ew]
  exact ⟨h1 g hg, h2 g hg⟩
theorem agree_mul {a b : FreeAlgebra ℤ ℕ} (ha : Agree ν e ρ Gd a) (hb : Agree ν e ρ Gd b) :
    Agree ν e ρ Gd (a * b) := by
  intro g hg
  obtain ⟨wa, sa⟩ := ha g hg
  have ee : (evE e (a * b)).unop (Finsupp.single g 1) =
      (evE e b).unop ((evE e a).unop (Finsupp.single g 1)) := by simp [map_mul]
  have ew : CorrespondenceSumConstruction.wt ν (a * b) (ρ g) = (CorrespondenceSumConstruction.freeAlgebraWeightHom ν b).unop (CorrespondenceSumConstruction.wt ν a (ρ g)) := by
    simp [CorrespondenceSumConstruction.wt, map_mul]
  rw [ee, ew, wa]
  refine ⟨push ν e ρ Gd b hb _ sa, fun g'' hg'' => ?_⟩
  rw [← Finsupp.sum_single ((evE e a).unop (Finsupp.single g 1)), map_finsuppSum] at hg''
  obtain ⟨g', hg', hmem⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hg'')
  rw [← Finsupp.smul_single_one, map_zsmul] at hmem
  exact (hb g' (sa g' hg')).2 g'' (Finsupp.support_smul hmem)
theorem agree_add {a b : FreeAlgebra ℤ ℕ} (ha : Agree ν e ρ Gd a) (hb : Agree ν e ρ Gd b) :
    Agree ν e ρ Gd (a + b) := by
  intro g hg
  obtain ⟨wa, sa⟩ := ha g hg
  obtain ⟨wb, sb⟩ := hb g hg
  have ee : (evE e (a + b)).unop (Finsupp.single g 1) =
      (evE e a).unop (Finsupp.single g 1) + (evE e b).unop (Finsupp.single g 1) := by simp
  have ew : CorrespondenceSumConstruction.wt ν (a + b) (ρ g) = CorrespondenceSumConstruction.wt ν a (ρ g) + CorrespondenceSumConstruction.wt ν b (ρ g) := by simp [CorrespondenceSumConstruction.wt]
  rw [ee, ew, wa, wb, map_add]
  refine ⟨rfl, fun g' hg' => ?_⟩
  rcases Finset.mem_union.1 (Finsupp.support_add hg') with h | h
  exacts [sa g' h, sb g' h]
theorem agree (J : Set ℕ) (h1 : ∀ j ∈ J, ∀ g, ρ g ∈ Gd → ν j (ρ g) = lat ρ (e j (Finsupp.single g 1)))
    (h2 : ∀ j ∈ J, ∀ g, ρ g ∈ Gd → ∀ g' ∈ (e j (Finsupp.single g 1)).support, ρ g' ∈ Gd) {Q : FreeAlgebra ℤ ℕ}
    (hQ : Q ∈ Algebra.adjoin ℤ (FreeAlgebra.ι ℤ '' J)) : Agree ν e ρ Gd Q := by
  induction hQ using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact agree_freeAlgebra_generator j (h1 j hj) (h2 j hj)
  | algebraMap r => exact agree_scal r
  | add a b _ _ ha hb => exact agree_add ha hb
  | mul a b _ _ ha hb => exact agree_mul ha hb
end LatticeEvalAgreement
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace KernelWeightVanishing
open LatticeEvalAgreement
variable {ι α : Type} (π : ι → α) (θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (α →₀ ℤ))
  (e : ℕ → Module.End ℤ (ι →₀ ℤ))
theorem descend (J : Set ℕ)
    (he : ∀ j ∈ J, Finsupp.lmapDomain ℤ ℤ π ∘ₗ e j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π)
    {Q : FreeAlgebra ℤ ℕ} (hQ : Q ∈ Algebra.adjoin ℤ (FreeAlgebra.ι ℤ '' J)) :
    Finsupp.lmapDomain ℤ ℤ π ∘ₗ (evE e Q).unop = θ (SpecialFibreOperators.frP Q) ∘ₗ Finsupp.lmapDomain ℤ ℤ π := by
  induction hQ using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; simpa [evE, SpecialFibreOperators.frP] using he j hj
  | algebraMap r =>
    have h1 : (evE e (algebraMap ℤ _ r)).unop = algebraMap ℤ _ r := by rw [AlgHom.commutes]; rfl
    have h2 : θ (SpecialFibreOperators.frP (algebraMap ℤ _ r)) = algebraMap ℤ _ r := by rw [AlgHom.commutes, AlgHom.commutes]
    rw [h1, h2]
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, LinearMap.smul_comp, Module.End.one_eq_id,
      LinearMap.comp_id, LinearMap.id_comp]
  | add a b _ _ ha hb =>
    rw [map_add, MulOpposite.unop_add, LinearMap.comp_add, ha, hb, map_add, map_add, LinearMap.add_comp]
  | mul a b _ _ ha hb =>
    rw [map_mul, MulOpposite.unop_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hb,
      LinearMap.comp_assoc, ha, ← LinearMap.comp_assoc, map_mul, map_mul, ← Module.End.mul_eq_comp,
      ← map_mul, mul_comm, map_mul]
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {κ : Type} [Field κ] {f : X ⟶ Sp κ}
theorem lat_zero (ρb : α → RationalPointOver₂ f) (v : ι →₀ ℤ) (hv : Finsupp.lmapDomain ℤ ℤ π v = 0) :
    lat (Λ := Λ) (ρb ∘ π) v = 0 := by
  have : Finsupp.mapDomain (ρb ∘ π) v = 0 := by
    rw [Finsupp.mapDomain_comp]; exact (congrArg (Finsupp.mapDomain ρb) hv).trans Finsupp.mapDomain_zero
  exact (congrArg (Finsupp.mapRange.addMonoidHom (Int.castAddHom Λ)) this).trans (map_zero _)
theorem wt_zero (J : Set ℕ) (ν : ℕ → RationalPointOver₂ f → RationalPointOver₂ f →₀ Λ) (ρb : α → RationalPointOver₂ f) (Gd : Set (RationalPointOver₂ f))
    (h1 : ∀ j ∈ J, ∀ g, ρb (π g) ∈ Gd → ν j (ρb (π g)) = lat (ρb ∘ π) (e j (Finsupp.single g 1)))
    (h2 : ∀ j ∈ J, ∀ g, ρb (π g) ∈ Gd → ∀ g' ∈ (e j (Finsupp.single g 1)).support, ρb (π g') ∈ Gd)
    (he : ∀ j ∈ J, Finsupp.lmapDomain ℤ ℤ π ∘ₗ e j = θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ π)
    {Q : FreeAlgebra ℤ ℕ} (hQ : Q ∈ Algebra.adjoin ℤ (FreeAlgebra.ι ℤ '' J)) (h0 : θ (SpecialFibreOperators.frP Q) = 0)
    (g : ι) (hg : ρb (π g) ∈ Gd) : CorrespondenceSumConstruction.wt ν Q (ρb (π g)) = 0 := by
  rw [show ρb (π g) = (ρb ∘ π) g from rfl, (agree (ρ := ρb ∘ π) J h1 h2 hQ g hg).1]
  refine lat_zero π ρb _ ?_
  have := congrArg (fun φ => φ (Finsupp.single g 1)) (descend π θ e J he hQ)
  simpa [h0] using this
end KernelWeightVanishing
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
def WtUniq (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} (f : X ⟶ Sp κ) [Good f]
  (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (μ μ' : RationalPointOver₂ f →₀ Λ), {x' | c.Rel x' x}.Finite → c.IsCorrespondenceWeight x μ → c.IsCorrespondenceWeight x μ' → μ = μ'
def LatticeInvariantsRightInvariant : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (δ : LocalGL4 w) (k : LocalGL4 w), k ∈ KLf w → SameInv W₁ W₂ δ (δ * k)
def PresVars : Prop := ∀ q : ℕ, MvPolynomial.aeval (R := ℤ) (fun j : ℕ => if j ≤ 4 then MvPolynomial.X j else
  (1 : MvPolynomial ℕ ℤ)) (UnitarySimilitudeShimura.CC.Pres 4 q) = UnitarySimilitudeShimura.CC.Pres 4 q
section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} {E : Type} [Field E]
  [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
def rh (G : Geo A w) (p : G.P) (g : LocalGL4 w ⧸ KLf w) : RationalPointOver₂ A.fs := (G.pt (G.act p g.out)).red
def LocalLatticeLiftCount (Λ : Type) [CommRing Λ] (G : Geo A w) : Prop :=
  (∀ j, 1 ≤ j → j ≤ 4 → ∀ (p : G.P) (x' : A.Pts), latWt G Λ (hkT w j) p 1 x' =
    (Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
      ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} : Λ)) ∧
  (∀ (p : G.P) (x' : A.Pts), (Nat.card {y : Sp O ⟶ (G.T 4).C // y ≫ (G.T 4).c₂ = (G.pt p).1 ∧
      ∃ r : A.Lifts, r.1 = y ≫ (G.T 4).c₁ ∧ r.red = x'} : Λ) =
    Finsupp.single ((G.pt p).red.map G.S.hom G.S_over₂) (1 : Λ) x') ∧
  (∀ j, 1 ≤ j → j ≤ 4 → ∀ (p : G.P) (g g' : LocalGL4 w ⧸ KLf w), g' ∈ (hkT w j (Finsupp.single g 1)).support →
    (G.T j).Rel (rh G p g') (rh G p g)) ∧
  (∀ j, 1 ≤ j → j ≤ 4 → ∀ (p : G.P) (δ : LocalGL4 w), latWt G Λ (hkT w j) (G.act p δ) 1 = latWt G Λ (hkT w j) p δ) ∧
  ∀ p : G.P, (G.pt p).red.pt ∉ G.Y → ∃ φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w, (∀ δ : LocalGL4 w, IsFLat (G.W₁ p) δ (φ δ).out) ∧
    ∀ g, (rh G p g).pt ∉ G.Y → rh G p (φ g) = SmoothAmbientOverTrait.Pts.map (A := A) (rh G p g) G.F G.F_over
end
def LatAll (Λ : Type) [CommRing Λ] : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (n : ℕ) (A : SmoothAmbientOverTrait O K n) (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (G : Geo A w), Stab (fun _ : Unit => G) →
  LocalLatticeLiftCount Λ G
namespace LatticeInvariantRepresentative
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n}
  {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
def nuG (Λ : Type) [CommRing Λ] (G : Geo A w) (pb : RationalPointOver₂ A.fs → G.P) (j : ℕ) (x : RationalPointOver₂ A.fs) : RationalPointOver₂ A.fs →₀ Λ :=
  if 1 ≤ j ∧ j ≤ 4 then latWt G Λ (hkT w j) (pb x) 1
  else if j = 5 then Finsupp.single (SmoothAmbientOverTrait.Pts.map (A := A) x G.F G.F_over) 1 else Finsupp.single x 1
theorem nuG_eq_latWt (G : Geo A w) (pb : RationalPointOver₂ A.fs → G.P) {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) (x : RationalPointOver₂ A.fs) :
    nuG Λ G pb j x = latWt G Λ (hkT w j) (pb x) 1 := if_pos ⟨h1, h4⟩
theorem nu_five (G : Geo A w) (pb : RationalPointOver₂ A.fs → G.P) (x : RationalPointOver₂ A.fs) :
    nuG Λ G pb 5 x = Finsupp.single (SmoothAmbientOverTrait.Pts.map (A := A) x G.F G.F_over) 1 :=
  (if_neg (by norm_num)).trans (if_pos rfl)
theorem nu_id (G : Geo A w) (pb : RationalPointOver₂ A.fs → G.P) {j : ℕ} (h : j = 0 ∨ 6 ≤ j) (x : RationalPointOver₂ A.fs) :
    nuG Λ G pb j x = Finsupp.single x 1 :=
  (if_neg (by omega)).trans (if_neg (by omega))
theorem lat_eq (G : Geo A w) (p : G.P) (ev : Module.End ℤ (CosetFreeModule w)) (g : LocalGL4 w ⧸ KLf w) :
    latWt G Λ ev p g.out = LatticeEvalAgreement.lat (rh G p) (ev (Finsupp.single g 1)) := by
  simp only [latWt, LatticeEvalAgreement.lat, QuotientGroup.out_eq']
  rfl
theorem sameInv_out (hK : LatticeInvariantsRightInvariant) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ : LocalGL4 w) :
    SameInv W₁ W₂ δ ((δ : LocalGL4 w ⧸ KLf w).out) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf w) δ
  rw [hk]; exact hK E w W₁ W₂ δ k k.2
end LatticeInvariantRepresentative
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace ClassWeightVanishing
open LatticeInvariantRepresentative
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n}
  {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
def ClH (G : Geo A w) (cl : ℕ → CorrespondenceWithTrace Λ A.fs) : Prop :=
  ∀ j, 1 ≤ j → j ≤ 4 → (∀ x' x, (cl j).Rel x' x ↔ (G.T j).Rel x' x) ∧ IsProper (cl j).c₁ ∧
    ∀ (p : G.P) (μ : A.Pts →₀ Λ), {x' | (G.T j).Rel x' (G.pt p).red}.Finite →
      (∀ x', μ x' = (Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
        ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} : Λ)) → (cl j).IsCorrespondenceWeight (G.pt p).red μ
theorem wt_at [IsAlgClosed (ResidueField O)] [Good A.fs] (G : Geo A w) (hL : LocalLatticeLiftCount Λ G) (cl : ℕ → CorrespondenceWithTrace Λ A.fs)
    (hT : ClH G cl) {j : ℕ} (h1 : 1 ≤ j) (h4 : j ≤ 4) (p : G.P) (x : RationalPointOver₂ A.fs) (hxp : (G.pt p).red = x)
    (hfin : {x' | (G.T j).Rel x' x}.Finite) : (cl j).IsCorrespondenceWeight x (latWt G Λ (hkT w j) p 1) := by
  subst hxp
  exact (hT j h1 h4).2.2 p _ hfin (hL.1 j h1 h4 p)
theorem nu_eq [IsAlgClosed (ResidueField O)] [Good A.fs] (hU : WtUniq Λ) (G : Geo A w) (hL : LocalLatticeLiftCount Λ G)
    (cl : ℕ → CorrespondenceWithTrace Λ A.fs) (hT : ClH G cl) (pb : RationalPointOver₂ A.fs → G.P) (hpb : ∀ x : RationalPointOver₂ A.fs, (G.pt (pb x)).red = x) {j : ℕ}
    (h1 : 1 ≤ j) (h4 : j ≤ 4) (p' : G.P) (x : RationalPointOver₂ A.fs) (hxp : (G.pt p').red = x) (hx : x.pt ∉ G.B) :
    nuG Λ G pb j x = latWt G Λ (hkT w j) p' 1 := by
  refine (nuG_eq_latWt G pb h1 h4 x).trans ?_
  have hfin : {x' | (G.T j).Rel x' x}.Finite := G.fin j h1 h4 x hx
  refine hU A.fs (cl j) x _ _ ?_ (wt_at G hL cl hT h1 h4 (pb x) x (hpb x) hfin) (wt_at G hL cl hT h1 h4 p' x hxp hfin)
  simp only [(hT j h1 h4).1]; exact hfin
theorem nuG_rh_eq_lat [IsAlgClosed (ResidueField O)] [Good A.fs] (hU : WtUniq Λ) (G : Geo A w) (hL : LocalLatticeLiftCount Λ G)
    (cl : ℕ → CorrespondenceWithTrace Λ A.fs) (hT : ClH G cl) (pb : RationalPointOver₂ A.fs → G.P) (hpb : ∀ x : RationalPointOver₂ A.fs, (G.pt (pb x)).red = x) {j : ℕ}
    (h1 : 1 ≤ j) (h4 : j ≤ 4) (p : G.P) (g : LocalGL4 w ⧸ KLf w) (hx : (rh G p g).pt ∉ G.B) :
    nuG Λ G pb j (rh G p g) = LatticeEvalAgreement.lat (rh G p) (hkT w j (Finsupp.single g 1)) :=
  (nu_eq hU G hL cl hT pb hpb h1 h4 (G.act p g.out) (rh G p g) rfl hx).trans
    ((hL.2.2.2.1 j h1 h4 p g.out).trans (lat_eq G p _ g))
theorem latticeReduction_one (G : Geo A w) (p : G.P) : rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = (G.pt p).red := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KLf w) (1 : LocalGL4 w)
  have : G.pt (G.act p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w).out) = G.pt p := by
    rw [hk, one_mul]; exact G.pt_K p k k.2
  exact congrArg SmoothAmbientOverTrait.Lifts.red this
def cls (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) : Setoid (LocalGL4 w ⧸ KLf w) where
  r g g' := SameInv W₁ W₂ g.out g'.out
  iseqv := ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun h h' => ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩⟩
theorem cls_iff (hK : LatticeInvariantsRightInvariant) (W₁ W₂ : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (δ δ' : LocalGL4 w) :
    SameInv W₁ W₂ δ δ' ↔ (Quotient.mk (cls W₁ W₂) (δ : LocalGL4 w ⧸ KLf w) = Quotient.mk _ (δ' : LocalGL4 w ⧸ KLf w)) := by
  have a := sameInv_out hK W₁ W₂ δ
  have b := sameInv_out hK W₁ W₂ δ'
  constructor
  · intro h
    exact Quotient.sound (s := cls W₁ W₂) ⟨(a.1.symm.trans h.1).trans b.1, (a.2.1.symm.trans h.2.1).trans b.2.1,
      (a.2.2.symm.trans h.2.2).trans b.2.2⟩
  · intro h
    have c : SameInv W₁ W₂ _ _ := Quotient.exact (s := cls W₁ W₂) h
    exact ⟨(a.1.trans c.1).trans b.1.symm, (a.2.1.trans c.2.1).trans b.2.1.symm, (a.2.2.trans c.2.2).trans b.2.2.symm⟩
theorem zero_at (G : Geo A w) (p : G.P) (hp : (G.pt p).red.pt ∉ G.B) (ν : ℕ → RationalPointOver₂ A.fs → RationalPointOver₂ A.fs →₀ Λ)
    (θ : MvPolynomial ℕ ℤ →ₐ[ℤ] Module.End ℤ (Quotient (cls (G.W₁ p) (G.W₂ p)) →₀ ℤ))
    (e : ℕ → Module.End ℤ (CosetFreeModule w)) (J : Set ℕ) (Gd : Set (RationalPointOver₂ A.fs))
    (h1 : ∀ j ∈ J, ∀ g, rh G p g ∈ Gd → ν j (rh G p g) = LatticeEvalAgreement.lat (rh G p) (e j (Finsupp.single g 1)))
    (h2 : ∀ j ∈ J, ∀ g, rh G p g ∈ Gd → ∀ g' ∈ (e j (Finsupp.single g 1)).support, rh G p g' ∈ Gd)
    (he : ∀ j ∈ J, Finsupp.lmapDomain ℤ ℤ (Quotient.mk (cls (G.W₁ p) (G.W₂ p))) ∘ₗ e j =
      θ (MvPolynomial.X j) ∘ₗ Finsupp.lmapDomain ℤ ℤ (Quotient.mk (cls (G.W₁ p) (G.W₂ p))))
    {Q : FreeAlgebra ℤ ℕ} (hQ : Q ∈ Algebra.adjoin ℤ (FreeAlgebra.ι ℤ '' J)) (h0 : θ (SpecialFibreOperators.frP Q) = 0)
    (hG : rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) ∈ Gd) : CorrespondenceSumConstruction.wt ν Q (rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w)) = 0 := by
  let ρb : Quotient (cls (G.W₁ p) (G.W₂ p)) → RationalPointOver₂ A.fs := Quotient.lift (rh G p) fun g g' h => G.red_eq p _ _ hp h
  exact KernelWeightVanishing.wt_zero (Quotient.mk (cls (G.W₁ p) (G.W₂ p))) θ e J ν ρb Gd h1 h2 he hQ h0
    ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) hG
end ClassWeightVanishing
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace OrdinaryWeightVanishing
open LatticeInvariantRepresentative ClassWeightVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n}
  {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
def evalOneAboveFive : MvPolynomial ℕ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ := MvPolynomial.aeval fun j => if j ≤ 5 then MvPolynomial.X j else 1
theorem evalOneAboveFive_hlp (q : ℕ) : evalOneAboveFive (hlp q) = hlp q := by simp [evalOneAboveFive, hlp, hev, hod, satakeElementarySymmetric, map_ofNat]
def eO (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w) (j : ℕ) : Module.End ℤ (CosetFreeModule w) :=
  if j ≤ 4 then hkT w j else if j = 5 then Finsupp.lmapDomain ℤ ℤ φ else 1
theorem h1_id (G : Geo A w) (pb : RationalPointOver₂ A.fs → G.P) {j : ℕ} (h : j = 0 ∨ 6 ≤ j) (p : G.P) (g : LocalGL4 w ⧸ KLf w) :
    nuG Λ G pb j (rh G p g) = LatticeEvalAgreement.lat (rh G p) (Finsupp.single g 1) := by
  rw [nu_id G pb h, LatticeEvalAgreement.lat_single, Int.cast_one]
theorem ord_zero [IsAlgClosed (ResidueField O)] [Good A.fs] (hU : WtUniq Λ) (hK : LatticeInvariantsRightInvariant) (hO : HeckeOrdinaryExactFibres) (G : Geo A w)
    (hSt : Stab (fun _ : Unit => G)) (hL : LocalLatticeLiftCount Λ G) (cl : ℕ → CorrespondenceWithTrace Λ A.fs) (hT : ClH G cl) (pb : RationalPointOver₂ A.fs → G.P)
    (hpb : ∀ x : RationalPointOver₂ A.fs, (G.pt (pb x)).red = x) {Q : FreeAlgebra ℤ ℕ}
    (hq : SpecialFibreOperators.frP Q = 0 ∨ SpecialFibreOperators.frP Q = hlp (UnitarySimilitudeShimura.qw w)) (x : RationalPointOver₂ A.fs) (hx : x.pt ∉ G.Y) :
    CorrespondenceSumConstruction.wt (nuG Λ G pb) Q x = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = x := ⟨pb x, (latticeReduction_one G _).trans (hpb x)⟩
  have e1 : (rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w)).pt = (G.pt p).red.pt :=
    congrArg (fun y : A.Pts => y.pt) (latticeReduction_one G p)
  have hx' : (G.pt p).red.pt ∉ G.Y := fun h => hx ((congrArg (fun t => t ∈ G.Y) e1).mpr h)
  have hB : (G.pt p).red.pt ∉ G.B := fun h => hx' (G.BY h)
  obtain ⟨hW, hfr⟩ := G.W_ord p hx'
  obtain ⟨φ, hφ, hFφ⟩ := hL.2.2.2.2 p hx'
  obtain ⟨θ, hj, h5, h0, hh⟩ := hO E w (G.W₁ p) (Quotient (cls (G.W₁ p) (G.W₂ p))) (Quotient.mk _) φ hfr
    (fun δ δ' h => (cls_iff hK _ _ δ δ').1 (by rw [← hW]; exact h))
    (fun δ δ' h => by have := (cls_iff hK _ _ δ δ').2 h; rwa [← hW] at this) hφ
  have hzero : hkT w 0 = 1 := HeckeEvalZeroVanishing.heckeOperator_zero_eq_one w
  have stY : ∀ j, 1 ≤ j → j ≤ 4 → ∀ a b : RationalPointOver₂ A.fs, (G.T j).Rel a b → (a.pt ∉ G.Y ↔ b.pt ∉ G.Y) :=
    fun j h1 h4 a b h => not_congr (hSt () () j h1 h4 a b h).1
  refine zero_at G p hB _ (θ.comp evalOneAboveFive) (eO φ) Set.univ {x | x.pt ∉ G.Y} ?_ ?_ ?_ ?_ ?_ hx
  · intro j _ g hg
    have hgB : (rh G p g).pt ∉ G.B := fun h => hg (G.BY h)
    rcases Nat.lt_or_ge 4 j with h4 | h4
    · rcases Nat.lt_or_ge 5 j with h5' | h5'
      · rw [eO, if_neg (by omega), if_neg (by omega)]
        exact h1_id G pb (by omega) p g
      · obtain rfl : j = 5 := by omega
        rw [eO, if_neg (by omega), if_pos rfl, nu_five, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          LatticeEvalAgreement.lat_single, hFφ g hg, Int.cast_one]
        rfl
    · rw [eO, if_pos h4]
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · rw [hzero]; exact h1_id G pb (Or.inl rfl) p g
      · exact nuG_rh_eq_lat hU G hL cl hT pb hpb h1 h4 p g hgB
  · intro j _ g hg g' hg'
    rcases Nat.lt_or_ge 4 j with h4 | h4
    · rcases Nat.lt_or_ge 5 j with h5' | h5'
      · rw [eO, if_neg (by omega), if_neg (by omega)] at hg'
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]; exact hg
      · obtain rfl : j = 5 := by omega
        rw [eO, if_neg (by omega), if_pos rfl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hg'
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]
        have e := hFφ g hg
        exact (stY 2 (by norm_num) (by norm_num) _ _ (e ▸ G.F_rel (rh G p g))).2 hg
    · rw [eO, if_pos h4] at hg'
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · rw [hzero] at hg'
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]; exact hg
      · exact (stY j h1 h4 _ _ (hL.2.2.1 j h1 h4 p g g' hg')).2 hg
  · intro j _
    rw [AlgHom.comp_apply, evalOneAboveFive, MvPolynomial.aeval_X]
    rcases Nat.lt_or_ge 4 j with h4 | h4
    · rcases Nat.lt_or_ge 5 j with h5' | h5'
      · rw [eO, if_neg (by omega), if_neg (by omega), if_neg (by omega), map_one]; rfl
      · obtain rfl : j = 5 := by omega
        rw [eO, if_neg (by omega), if_pos rfl, if_pos le_rfl]; exact h5
    · rw [eO, if_pos h4, if_pos (by omega)]; exact hj j h4
  · rw [Set.image_univ, FreeAlgebra.adjoin_range_ι]; trivial
  · rw [AlgHom.comp_apply]
    rcases hq with h | h
    · rw [h, map_zero, map_zero]
    · rw [h, evalOneAboveFive_hlp]; exact hh
end OrdinaryWeightVanishing
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace LetterWeightRealisation
open LatticeInvariantRepresentative ClassWeightVanishing OrdinaryWeightVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n}
  {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
def truncateLettersAboveFour : FreeAlgebra ℤ ℕ →ₐ[ℤ] FreeAlgebra ℤ ℕ := FreeAlgebra.lift ℤ fun j => if j ≤ 4 then FreeAlgebra.ι ℤ j else 1
theorem truncateLettersAboveFour_mem_adjoin (Q : FreeAlgebra ℤ ℕ) : truncateLettersAboveFour Q ∈ Algebra.adjoin ℤ (FreeAlgebra.ι ℤ '' {j | j ≤ 4}) := by
  induction Q using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 j =>
    rw [truncateLettersAboveFour, FreeAlgebra.lift_ι_apply]
    split_ifs with h
    · exact Algebra.subset_adjoin ⟨j, h, rfl⟩
    · exact Subalgebra.one_mem _
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
theorem toMvPolynomial_truncateLettersAboveFour (Q : FreeAlgebra ℤ ℕ) : SpecialFibreOperators.frP (truncateLettersAboveFour Q) = MvPolynomial.aeval (R := ℤ)
    (fun j : ℕ => if j ≤ 4 then MvPolynomial.X j else (1 : MvPolynomial ℕ ℤ)) (SpecialFibreOperators.frP Q) := by
  have : SpecialFibreOperators.frP.comp truncateLettersAboveFour = (MvPolynomial.aeval (R := ℤ)
      (fun j : ℕ => if j ≤ 4 then MvPolynomial.X j else (1 : MvPolynomial ℕ ℤ))).comp SpecialFibreOperators.frP :=
    FreeAlgebra.hom_ext (funext fun j => by
      simp only [Function.comp, AlgHom.comp_apply, truncateLettersAboveFour, SpecialFibreOperators.frP, FreeAlgebra.lift_ι_apply, MvPolynomial.aeval_X]
      split_ifs <;> simp)
  exact congrArg (fun g : FreeAlgebra ℤ ℕ →ₐ[ℤ] MvPolynomial ℕ ℤ => g Q) this
theorem non_zero [IsAlgClosed (ResidueField O)] [Good A.fs] (hU : WtUniq Λ) (hK : LatticeInvariantsRightInvariant) (hN : HeckeNonOrdinaryExactFibres) (G : Geo A w)
    (hSt : Stab (fun _ : Unit => G)) (hL : LocalLatticeLiftCount Λ G) (cl : ℕ → CorrespondenceWithTrace Λ A.fs) (hT : ClH G cl) (pb : RationalPointOver₂ A.fs → G.P)
    (hpb : ∀ x : RationalPointOver₂ A.fs, (G.pt (pb x)).red = x) {Q : FreeAlgebra ℤ ℕ}
    (hQ : Q ∈ Algebra.adjoin ℤ (FreeAlgebra.ι ℤ '' {j | j ≤ 4})) (hq : SpecialFibreOperators.frP Q = UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w))
    (x : RationalPointOver₂ A.fs) (hY : x.pt ∈ G.Y) (hB : x.pt ∉ G.B) : CorrespondenceSumConstruction.wt (nuG Λ G pb) Q x = 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = x := ⟨pb x, (latticeReduction_one G _).trans (hpb x)⟩
  have e1 : (rh G p ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w)).pt = (G.pt p).red.pt :=
    congrArg (fun y : A.Pts => y.pt) (latticeReduction_one G p)
  have hY' : (G.pt p).red.pt ∈ G.Y := (congrArg (fun t => t ∈ G.Y) e1).mp hY
  have hB' : (G.pt p).red.pt ∉ G.B := fun h => hB ((congrArg (fun t => t ∈ G.B) e1).mpr h)
  obtain ⟨hle, h1r, h3r⟩ := G.W_non p hY'
  obtain ⟨θ, hj, h0, hh⟩ := hN E w (G.W₁ p) (G.W₂ p) (Quotient (cls (G.W₁ p) (G.W₂ p))) (Quotient.mk _) hle h1r h3r
    (fun δ δ' h => (cls_iff hK _ _ δ δ').1 h) (fun δ δ' h => (cls_iff hK _ _ δ δ').2 h)
  have hzero : hkT w 0 = 1 := HeckeEvalZeroVanishing.heckeOperator_zero_eq_one w
  refine zero_at G p hB' _ θ (fun j => hkT w j) {j | j ≤ 4} {x | x.pt ∈ G.Y ∧ x.pt ∉ G.B} ?_ ?_ ?_ hQ ?_ ⟨hY, hB⟩
  · rintro j (h4 : j ≤ 4) g hg
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · show _ = LatticeEvalAgreement.lat _ (hkT w 0 _)
      rw [hzero]; exact h1_id G pb (Or.inl rfl) p g
    · exact nuG_rh_eq_lat hU G hL cl hT pb hpb h1 h4 p g hg.2
  · rintro j (h4 : j ≤ 4) g hg g' hg'
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · change g' ∈ (hkT w 0 _).support at hg'
      rw [hzero] at hg'
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hg')]; exact hg
    · have s := hSt () () j h1 h4 _ _ (hL.2.2.1 j h1 h4 p g g' hg')
      exact ⟨s.1.2 hg.1, fun h => hg.2 (s.2.1 h)⟩
  · rintro j (h4 : j ≤ 4); exact hj j h4
  · rw [hq]; exact hh
theorem letterWeightsExist_of_exactFibres (hU : WtUniq Λ) (hK : LatticeInvariantsRightInvariant) (hLA : LatAll Λ) (hO : HeckeOrdinaryExactFibres) (hN : HeckeNonOrdinaryExactFibres) (hPV : PresVars) : LetterWeightsExist Λ := by
  intro O K _ _ _ _ n A E _ _ w G hSt _ _ cl hT
  have hL := hLA O K n A E w G hSt
  choose pb hpb using G.red_surj
  obtain ⟨Q₀, hQ₀⟩ := SpecialFibreOperators.freeAlgebraToMvPolynomial_surjective (hlp (UnitarySimilitudeShimura.qw w))
  obtain ⟨Q₁, hQ₁⟩ := SpecialFibreOperators.freeAlgebraToMvPolynomial_surjective (UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w))
  have hc : SpecialFibreOperators.frP (truncateLettersAboveFour Q₁) = UnitarySimilitudeShimura.CC.Pres 4 (UnitarySimilitudeShimura.qw w) := by rw [toMvPolynomial_truncateLettersAboveFour, hQ₁]; exact hPV _
  refine ⟨nuG Λ G pb, fun j h1 h4 x hx => ?_, nu_five G pb, fun j x h => nu_id G pb h x, fun x => ?_,
    fun i j x hx => ord_zero hU hK hO G hSt hL cl hT pb hpb (Or.inl (by simp [SpecialFibreOperators.frP, mul_comm])) x hx,
    ⟨Q₀, hQ₀, fun x hx => ord_zero hU hK hO G hSt hL cl hT pb hpb (Or.inr hQ₀) x hx⟩,
    ⟨truncateLettersAboveFour Q₁, hc, fun x hY hB => non_zero hU hK hN G hSt hL cl hT pb hpb (truncateLettersAboveFour_mem_adjoin Q₁) hc x hY hB⟩⟩
  · have a := wt_at (Λ := Λ) G hL cl hT h1 h4 (pb x) x (hpb x) (G.fin j h1 h4 x hx)
    rwa [← nuG_eq_latWt (Λ := Λ) G pb h1 h4 x] at a
  · have key : ∀ (p : G.P) (x : RationalPointOver₂ A.fs), (G.pt p).red = x →
        (cl 4).IsCorrespondenceWeight x (Finsupp.single (SmoothAmbientOverTrait.Pts.map (A := A) x G.S.hom G.S_over₂) 1) := by
      intro p x h
      subst h
      exact (hT 4 (by norm_num) le_rfl).2.2 p _
        ((Set.finite_singleton ((G.pt p).red.map G.S.hom G.S_over₂)).subset fun x' h => (G.S_rel _ _).1 h)
        (fun x' => (hL.2.1 p x').symm)
    exact key (pb x) x (hpb x)
theorem realiseS' {l : ℕ} (hO : OpFun Λ) (hC : CCComp Λ) (hS : CorrespondenceSumOfBaseChange Λ) (hP : ProperBaseChangeOfImage Λ l) (hG : CCGraph Λ)
    (hV1 : VanLoc Λ l) (hV2 : CCVan2' Λ l) (hM : SpecialFibreQuasiProjective) (hR : RCurve) (hU : WtUniq Λ) (hK : LatticeInvariantsRightInvariant) (hLA : LatAll Λ)
    (hOr : HeckeOrdinaryExactFibres) (hN : HeckeNonOrdinaryExactFibres) (hPV : PresVars) : RealiseS Λ l :=
  StableStrataRealisation.realiseS hO hC hS hP hG hV1 hV2 hM (letterWeightsExist_of_exactFibres hU hK hLA hOr hN hPV) hR
end LetterWeightRealisation
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace MiddleDegreeVanishing
namespace StableRealisationTheorem
theorem kInv : LatticeInvariantsRightInvariant := by
  intro E _ _ w W₁ W₂ δ k hk
  refine ⟨by rw [UnitarySimilitudeShimura.CC.lat_mul_K δ hk], by rw [UnitarySimilitudeShimura.CC.lat_mul_K δ hk], ?_⟩
  rw [Units.val_mul, Matrix.det_mul, map_mul, UnitarySimilitudeShimura.CC.v_det_K hk, mul_one]
def evalOneAboveFour : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ := (MvPolynomial.aeval (R := ℤ) (fun j : ℕ => if j ≤ 4 then
  MvPolynomial.X j else (1 : MvPolynomial ℕ ℤ))).toRingHom
theorem evalOneAboveFour_X {j : ℕ} (h : j ≤ 4) : evalOneAboveFour (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [evalOneAboveFour, h]
theorem map_evalOneAboveFour_heckePolynomial (q : ℕ) : (UnitarySimilitudeShimura.CC.UniversalHeckePolynomial₂ 4 q).map evalOneAboveFour = UnitarySimilitudeShimura.CC.UniversalHeckePolynomial₂ 4 q := by
  simp [UnitarySimilitudeShimura.CC.UniversalHeckePolynomial₂, UnitarySimilitudeShimura.hpoly, Finset.sum_range_succ, Polynomial.map_add, Polynomial.map_monomial, evalOneAboveFour_X]
theorem presVars : PresVars := by
  intro q
  have hc : (C (q : MvPolynomial ℕ ℤ) * X : (MvPolynomial ℕ ℤ)[X]).map evalOneAboveFour = C (q : MvPolynomial ℕ ℤ) * X := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_natCast]
  have h : evalOneAboveFour (UnitarySimilitudeShimura.CC.Pres 4 q) = UnitarySimilitudeShimura.CC.Pres 4 q := by
    rw [UnitarySimilitudeShimura.CC.Pres, ← Polynomial.resultant_map_map, Polynomial.map_comp, map_evalOneAboveFour_heckePolynomial, hc]
  exact h
theorem realiseS_main {Λ : Type} [CommRing Λ] {l : ℕ} (hO : OpFun Λ) (hC : CCComp Λ) (hS : CorrespondenceSumOfBaseChange Λ) (hP : ProperBaseChangeOfImage Λ l)
    (hG : CCGraph Λ) (hV1 : VanLoc Λ l) (hV2 : CCVan2' Λ l) (hM : SpecialFibreQuasiProjective) (hR : RCurve) (hU : WtUniq Λ)
    (hLA : LatAll Λ) (hOr : HeckeOrdinaryExactFibres) (hN : HeckeNonOrdinaryExactFibres) : RealiseS Λ l :=
  LetterWeightRealisation.realiseS' hO hC hS hP hG hV1 hV2 hM hR hU kInv hLA hOr hN presVars
end StableRealisationTheorem
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace AdmissibleRelationValues
variable {Λ : Type} [CommRing Λ] {X Z W : SmallScheme₂}
theorem exists_sub {κ : Type} [Field κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (S : Set X) (hS : S.Finite)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ (Z : SmallScheme₂) (i : Z ⟶ X), IsClosedImmersion i ∧ IsFinite (i ≫ f) ∧ Set.range i = S := by
  have hcl : IsClosed S := by
    have := hS.isClosed_biUnion hc
    rwa [Set.biUnion_of_singleton] at this
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨S, hcl⟩
  have hr : Set.range I.subschemeι = S := by
    simp [I]
  have hfin : Finite I.subscheme := by
    have hinj : Function.Injective I.subschemeι := I.subschemeι.isEmbedding.injective
    have h2 : (Set.range I.subschemeι).Finite := hr ▸ hS
    have h3 : Finite (Set.range I.subschemeι) := h2
    exact Finite.of_injective (Set.rangeFactorization I.subschemeι) fun a b h => hinj
      (show I.subschemeι a = I.subschemeι b from congrArg (fun t : Set.range I.subschemeι => t.1) h)
  have : QuasiCompact (I.subschemeι ≫ f) := quasiCompact_of_compactSpace _
  have : LocallyQuasiFinite (I.subschemeι ≫ f) := .of_finite_preimage_singleton _ fun x => Set.toFinite _
  exact ⟨I.subscheme, I.subschemeι, inferInstance, IsFinite.of_locallyQuasiFinite _, hr⟩
theorem exists_val (i : Z ⟶ X) [IsClosedImmersion i] (hc : IsClosed (Set.range i)) :
    ∃ e : LocallyClosedCohomology Λ (ClosedPair.cl (Set.range i) hc) 0 ≃ₗ[Λ] EtaleHypercohomology (done Λ Z) 0, ∀ (a : W ⟶ Z)
      (h : (ClosedPair.univ W).ClosedPairMapsTo (a ≫ i) (ClosedPair.cl (Set.range i) hc)) (y : LocallyClosedCohomology Λ (ClosedPair.cl (Set.range i) hc) 0),
      IsGlobalClass ((DerivedArrowOver.u a).act (e y) 0) (localisedCohomologyPullback h 0 y) := by
  have hρ : IsRes (Set.range i) (lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).ρ :=
    (lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).hρ
  obtain ⟨φ, hp, -, hw⟩ := hρ.exists_push i (χ := DerivedArrowOver.u i) (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hc' := CartesianClosedSubset.isCartesianOfDegree_sub (lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).hι
  have b1 := PushforwardActionBijective₂.act_bij hc'.isPush 0
  have b2 := PushforwardActionBijective₂.act_bij hp 0
  refine ⟨LinearEquiv.ofBijective (φ.actLinearMap 0 0 ∘ₗ (lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).ι.actLinearMap 0 0)
    (b2.comp b1), fun a h y => ?_⟩
  obtain ⟨ψ₁, h₁, h₂⟩ := lo_spec h (DerivedArrowOver.u (Λ := Λ) (a ≫ i))
  have hu := (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).hρ
  have hb : ψ₁ = (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).ρ.comp ((DerivedArrowOver.u a).comp φ (a ≫ i) 0) (a ≫ i) 0 := by
    refine (IsRes.lift (DerivedArrowOver.u (Λ := Λ) (a ≫ i)) hu hρ (ClosedPair.univ W).cT h.1).unique h₁ ?_
    rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), DerivedArrowOver.comp_assoc _ _ _ rfl (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0)
      (add_zero 0), hw, LocalizedActionUnit.u_comp']
  show (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).ι.act ((lo h (DerivedArrowOver.u (a ≫ i))).act y 0) 0 =
    (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).ρ.act ((DerivedArrowOver.u a).act
      (φ.act ((lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).ι.act y 0) 0) 0) 0
  have l1 := DerivedArrowOver.act_act (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).ι (lo h (DerivedArrowOver.u (Λ := Λ) (a ≫ i))) y
    (Category.id_comp _) (zero_add 0) (zero_add 0) (add_zero 0)
  have l2 := DerivedArrowOver.act_act ψ₁ (lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).ι y
    (Category.comp_id _) (zero_add 0) (zero_add 0) (add_zero 0)
  have r1 := DerivedArrowOver.act_act (DerivedArrowOver.u (Λ := Λ) a) φ ((lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).ι.act y 0)
    (ef := a ≫ i) rfl (zero_add 0) (zero_add 0) (add_zero 0)
  have r2 := DerivedArrowOver.act_act (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).ρ ((DerivedArrowOver.u (Λ := Λ) a).comp φ (a ≫ i) 0)
    ((lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).ι.act y 0)
    (Category.id_comp _) (zero_add 0) (zero_add 0) (add_zero 0)
  refine l1.trans ((congrArg (fun b : DerivedArrowOver (a ≫ i) 0 (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).P
    (lc (Λ := Λ) (ClosedPair.cl (Set.range i) hc) (done Λ X)).J => b.act y 0) h₂).trans (l2.symm.trans ?_))
  rw [hb]
  exact r2.symm.trans (congrArg (fun c => (lc (Λ := Λ) (ClosedPair.univ W) (done Λ W)).ρ.act c 0) r1.symm)
variable {κ : Type} [Field κ] [IsAlgClosed κ] {f : X ⟶ Sp κ}
theorem section_eq_of_closedPoint_eq (f : X ⟶ Sp κ) {a b : Sp κ ⟶ X} (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _)
    (h : a (closedPoint κ) = b (closedPoint κ)) : a = b :=
  congrArg Subtype.val (HeckeCorrespondence.GroundPointFibreDim.pt_inj f (show HeckeCorrespondence.RationalPointOver.pt (⟨a, ha⟩ : HeckeCorrespondence.RationalPointOver f) = HeckeCorrespondence.RationalPointOver.pt (⟨b, hb⟩ : HeckeCorrespondence.RationalPointOver f) from h))
theorem adm_of_rel [LocallyOfFiniteType f] (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) (S : Set X) (hS : IsClosed S)
    (h : ∀ x', c.Rel x' x → x'.pt ∈ S) : c.Adm (ClosedPair.pt x hx) (ClosedPair.cl S hS) := by
  refine ⟨fun v hv => ?_, fun v hv => hv⟩
  by_contra hn
  have hl : IsLocallyClosed (c.c₂.base ⁻¹' {x.pt} ∩ (c.c₁.base ⁻¹' S)ᶜ) :=
    (hx.preimage c.c₂.base.hom.continuous).isLocallyClosed.inter
      (hS.preimage c.c₁.base.hom.continuous).isOpen_compl.isLocallyClosed
  obtain ⟨z, hz2, hz1⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_mem_of_isLocallyClosed (c.c₂ ≫ f)
    (show Set.Nonempty (c.c₂.base ⁻¹' {x.pt} ∩ (c.c₁.base ⁻¹' S)ᶜ) from ⟨v, hv, hn⟩) hl
  have e2 : z.1 ≫ c.c₂ = x.1 := section_eq_of_closedPoint_eq f (by rw [Category.assoc]; exact z.2) x.2 hz2
  exact hz1 (h ⟨z.1 ≫ c.c₁, by rw [Category.assoc, c.ov]; exact z.2⟩ ⟨z.1, rfl, e2⟩)
theorem sum_val {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [Module Λ M] [Module Λ N] [DecidableEq P]
    (L : M →ₗ[Λ] N) (E : P → M) (R : N) (x₀ : P) (ν : P →₀ Λ)
    (h : ∀ x', ν x' ≠ 0 → L (E x') = (if x' = x₀ then (1 : Λ) else 0) • R) :
    L (ν.sum fun x' m => m • E x') = ν x₀ • R := by
  rw [Finsupp.sum, map_sum, Finset.sum_congr rfl fun x' hx' => by
    rw [map_smul, h x' (Finsupp.mem_support_iff.1 hx'), smul_smul]]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]
end AdmissibleRelationValues
open AdmissibleRelationValues in
theorem wtUniq_holds {Λ : Type} [CommRing Λ] : WtUniq Λ := by
  intro κ _ _ X f _ c x μ μ' hfin hμ hμ'
  have : IsQuasiCompactSeparated X := Good.qs (f := f)
  have : LocallyOfFiniteType f := Good.lft (f := f)
  obtain ⟨Z, i, hi, hg, hr⟩ := exists_sub f (RationalPointOver₂.pt '' {x' | c.Rel x' x}) (hfin.image _) (by
    rintro _ ⟨y, -, rfl⟩; exact HeckeCorrespondence.GroundPointFibreDim.pt_closed f y)
  have hc : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have hrel : ∀ x', c.Rel x' x → x'.pt ∈ Set.range i := fun x' h => hr ▸ ⟨x', h, rfl⟩
  have hx : IsClosed {x.pt} := HeckeCorrespondence.GroundPointFibreDim.pt_closed f x
  have hadm := adm_of_rel c x hx _ hc hrel
  obtain ⟨e, he⟩ := exists_val (Λ := Λ) (W := Sp κ) i hc
  have hlift : ∀ x', c.Rel x' x → ∃ a : Sp κ ⟶ Z, a ≫ i = x'.1 ∧ a ≫ i ≫ f = 𝟙 _ := fun x' h => by
    obtain ⟨p, hp⟩ := hrel x' h
    have hcp : IsClosed ({p} : Set Z) := by
      have h1 := (HeckeCorrespondence.GroundPointFibreDim.pt_closed f x').preimage i.continuous
      rwa [show i ⁻¹' {HeckeCorrespondence.RationalPointOver.pt x'} = {p} from Set.eq_singleton_iff_unique_mem.2 ⟨hp,
        fun q hq => i.isClosedEmbedding.injective (hq.trans hp.symm)⟩] at h1
    obtain ⟨a, ha⟩ := HeckeCorrespondence.GroundPointFibreDim.exists_rationalPointOver_of_isClosed (i ≫ f) hcp
    exact ⟨a.1, section_eq_of_closedPoint_eq f (by rw [Category.assoc]; exact a.2) x'.2 ((congrArg i ha).trans hp), a.2⟩
  ext x₀
  by_cases h0 : c.Rel x₀ x
  swap
  · rw [by_contra fun n => h0 (hμ.1 _ n), by_contra fun n => h0 (hμ'.1 _ n)]
  obtain ⟨y₀, hy₀⟩ := Loc.exists_fn (Λ := Λ) (i ≫ f) (fun a => open Classical in if a ≫ i = x₀.1 then 1 else 0)
  obtain ⟨z, hz, -⟩ := opFun Λ c hadm 0 (e.symm y₀)
  have e1 := hμ.2 hx _ hc hadm _ z hz
  have e2 := hμ'.2 hx _ hc hadm _ z hz
  classical
  obtain ⟨L, hL⟩ : ∃ L : LocallyClosedCohomology Λ (ClosedPair.univ (Sp κ)) 0 →ₗ[Λ] EtaleHypercohomology (lc (Λ := Λ) (ClosedPair.univ (Sp κ)) (done Λ (Sp κ))).P 0,
      ∀ w, L w = (lc (Λ := Λ) (ClosedPair.univ (Sp κ)) (done Λ (Sp κ))).ι.act w 0 := ⟨(lc (Λ := Λ) (ClosedPair.univ (Sp κ)) (done Λ (Sp κ))).ι.actLinearMap 0 0, fun _ => rfl⟩
  have hval : ∀ x', c.Rel x' x → L (evL (ClosedPair.cl _ hc) x' (e.symm y₀)) = (if x' = x₀ then (1 : Λ) else 0) •
      (lc (Λ := Λ) (ClosedPair.univ (Sp κ)) (done Λ (Sp κ))).ρ.act (DerivedArrowOver.id (done Λ (Sp κ))) 0 := by
    rintro ⟨x₁, hx₁⟩ h
    obtain ⟨a, ha, ha'⟩ := hlift _ h
    dsimp only at ha
    subst ha
    have hle : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo (a ≫ i) (ClosedPair.cl _ hc) := ⟨fun v _ => by
      rw [Subsingleton.elim v (closedPoint κ)]; exact hrel _ h, fun v hv => hv.elim⟩
    have h1 := he a hle (e.symm y₀)
    rw [LinearEquiv.apply_symm_apply, hy₀ a ha'] at h1
    unfold IsGlobalClass at h1
    rw [DerivedArrowOver.act_smul _ _ _ (zero_add 0)] at h1
    have hev : evL (ClosedPair.cl _ hc) (⟨a ≫ i, hx₁⟩ : RationalPointOver₂ f) (e.symm y₀) = localisedCohomologyPullback hle 0 (e.symm y₀) := dif_pos hle
    refine (congrArg L hev).trans ((hL _).trans (h1.trans ?_))
    rw [if_congr (show a ≫ i = x₀.1 ↔ (⟨a ≫ i, hx₁⟩ : RationalPointOver₂ f) = x₀ from ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩) rfl rfl]
    congr!
  have key := fun (ν : RationalPointOver₂ f →₀ Λ) (hν : ∀ x', ν x' ≠ 0 → c.Rel x' x) => sum_val L _ _ x₀ ν fun x' hx' => hval x' (hν x' hx')
  have e3 := (key μ hμ.1).symm.trans ((congrArg L (e1.symm.trans e2)).trans (key μ' hμ'.1))
  have hρ := (lc (Λ := Λ) (ClosedPair.univ (Sp κ)) (done Λ (Sp κ))).hρ
  have hρc : (lc (Λ := Λ) (ClosedPair.univ (Sp κ)) (done Λ (Sp κ))).ρ.IsCartesianOfDegree := DerivedArrowOver.isCartesianOfDegree_of_small _ fun p _ => hρ.2 p trivial
  refine smul_id_inj (Ω := κ) ((PushforwardActionBijective₂.act_bij hρc.isPush 0).1 ?_)
  show DerivedArrowOver.act _ _ 0 _ = DerivedArrowOver.act _ _ 0 _
  rw [DerivedArrowOver.act_smul _ _ _ (zero_add 0), DerivedArrowOver.act_smul _ _ _ (zero_add 0)]
  exact e3
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
open scoped Classical
noncomputable section
namespace MiddleDegreeVanishing
namespace HeckeLatticeSupport
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}
theorem heckeOperator_single_apply (j : ℕ) (x z : LocalGL4 w ⧸ KLf w) :
    hkT w j (Finsupp.single x 1) z = UnitarySimilitudeShimura.HeckeIndicator₂ w 4 j (x.out⁻¹ * z.out) :=
  UnitarySimilitudeShimura.CC.Hk_single_one_apply (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator j) x z
theorem heckeFunction_eq_indicator (j : ℕ) (g : LocalGL4 w) : UnitarySimilitudeShimura.HeckeIndicator₂ w 4 j g = if g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j then 1 else 0 := by
  simp [UnitarySimilitudeShimura.HeckeIndicator₂, Set.indicator_apply]
theorem out_one_mem : ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w).out ∈ KLf w := by
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KLf w) (1 : LocalGL4 w)
  rw [e, one_mul]; exact hk
theorem one_T (j : ℕ) (z : LocalGL4 w ⧸ KLf w) :
    hkT w j (Finsupp.single ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) 1) z = if z.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j then 1 else 0 := by
  have h := (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 4) j).1 _ (inv_mem (out_one_mem (w := w))) z.out
  rw [heckeOperator_single_apply, h.1, heckeFunction_eq_indicator]
theorem wt_card {α : Type} (j : ℕ) (f : LocalGL4 w ⧸ KLf w → α) (x' : α) :
    Finsupp.mapDomain f (hkT w j (Finsupp.single ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) 1)) x' =
      (Nat.card {a : LocalGL4 w ⧸ KLf w // a.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j ∧ f a = x'} : ℤ) := by
  set D := hkT w j (Finsupp.single ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) 1) with hD
  have hs : ∀ a, a ∈ D.support ↔ a.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j := fun a => by
    rw [Finsupp.mem_support_iff, hD, one_T]; simp
  have hc : Nat.card {a : LocalGL4 w ⧸ KLf w // a.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j ∧ f a = x'} =
      (D.support.filter fun a => f a = x').card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp [hs])
  rw [hc, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have : D a = 1 := by rw [hD, one_T, if_pos ((hs a).1 ha)]
  rw [Finsupp.single_apply, this]
theorem t4_unique (a b : LocalGL4 w ⧸ KLf w) (ha : a.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 4) (hb : b.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 4) : a = b := by
  obtain ⟨S, hS, hl⟩ := UnitarySimilitudeShimura.CC.exists_subspace_lat_eq_of_mem_Tset (j := 4) le_rfl ha
  obtain ⟨S', hS', hl'⟩ := UnitarySimilitudeShimura.CC.exists_subspace_lat_eq_of_mem_Tset (j := 4) le_rfl hb
  have e0 : S = ⊥ := Submodule.finrank_eq_zero.1 hS
  have e1 : S' = ⊥ := Submodule.finrank_eq_zero.1 hS'
  rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b]
  refine QuotientGroup.eq.2 (UnitarySimilitudeShimura.CC.lat_inj (g := b.out) (h := a.out) ?_)
  rw [hl, hl', e0, e1]
theorem t4_exists : ∃ a : LocalGL4 w ⧸ KLf w, a.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 4 := by
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KLf w) (UnitarySimilitudeShimura.CC.dj w 4 4)
  exact ⟨_, e ▸ UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hk (UnitarySimilitudeShimura.CC.diagUniformizer_mem_heckeDoubleCoset 4)⟩
theorem heckeOperator_single_translate (j : ℕ) (δ : LocalGL4 w) :
    hkT w j (Finsupp.single (δ : LocalGL4 w ⧸ KLf w) 1) =
      Finsupp.mapDomain (fun x : LocalGL4 w ⧸ KLf w => δ • x) (hkT w j (Finsupp.single ((1 : LocalGL4 w) : LocalGL4 w ⧸ KLf w) 1)) := by
  have inj : Function.Injective (fun x : LocalGL4 w ⧸ KLf w => δ • x) := MulAction.injective δ
  ext z
  obtain ⟨z', rfl⟩ : ∃ z', δ • z' = z := ⟨δ⁻¹ • z, smul_inv_smul δ z⟩
  rw [Finsupp.mapDomain_apply_of_injective inj, heckeOperator_single_apply, heckeOperator_single_apply]
  obtain ⟨k₁, h₁, e₁⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KLf w) δ
  obtain ⟨k₂, h₂, e₂⟩ := UnitarySimilitudeShimura.CC.out_smul (K := KLf w) δ z'
  have hf := (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 4) j).1
  rw [e₁, e₂, (hf _ (inv_mem (out_one_mem (w := w))) _).1]
  have : (δ * k₁)⁻¹ * (δ * z'.out * k₂) = k₁⁻¹ * (z'.out * k₂) := by group
  rw [this, (hf _ (inv_mem h₁) _).1, (hf _ h₂ _).2]
section geo
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n}
theorem rel_of (c : GenericallyEtaleCorrespondence A) {r₁ r₂ : A.Lifts} (y : Sp O ⟶ c.C) (h₁ : y ≫ c.c₁ = r₁.1) (h₂ : y ≫ c.c₂ = r₂.1) :
    c.Rel r₁.red r₂.red :=
  ⟨specMapOfRingHom₂ (residue O) ≫ y, by rw [Category.assoc, h₁]; exact (A.sqs.lift_fst _ _ _).symm,
    by rw [Category.assoc, h₂]; exact (A.sqs.lift_fst _ _ _).symm⟩
variable (Λ : Type) [CommRing Λ] (G : Geo A w)
theorem lat_count (j : ℕ) (h1 : 1 ≤ j) (h4 : j ≤ 4) (p : G.P) (x' : A.Pts) :
    latWt G Λ (hkT w j) p 1 x' = (Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
      ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} : Λ) := by
  obtain ⟨e, he⟩ := G.cnt j h1 h4 p
  have hk : Nat.card {y : Sp O ⟶ (G.T j).C // y ≫ (G.T j).c₂ = (G.pt p).1 ∧
      ∃ r : A.Lifts, r.1 = y ≫ (G.T j).c₁ ∧ r.red = x'} =
      Nat.card {a : LocalGL4 w ⧸ KLf w // a.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j ∧ (G.pt (G.act p a.out)).red = x'} := by
    refine Nat.card_congr (Equiv.ofBijective (fun y => ⟨(e ⟨y.1, y.2.1⟩).1, (e ⟨y.1, y.2.1⟩).2, ?_⟩) ⟨?_, ?_⟩)
    · obtain ⟨r, hr, hx⟩ := y.2.2
      have : r = G.pt (G.act p (e ⟨y.1, y.2.1⟩).1.out) := Subtype.ext (hr.trans (he ⟨y.1, y.2.1⟩))
      rw [← this]; exact hx
    · intro y y' h
      have h0 := Subtype.mk.inj h
      have h' := e.injective (Subtype.ext h0)
      have h2 := Subtype.mk.inj h'
      exact Subtype.ext h2
    · rintro ⟨a, ha, hx⟩
      have hy := he (e.symm ⟨a, ha⟩)
      rw [e.apply_symm_apply] at hy
      refine ⟨⟨(e.symm ⟨a, ha⟩).1, (e.symm ⟨a, ha⟩).2, G.pt (G.act p a.out), hy.symm, hx⟩, Subtype.ext ?_⟩
      simp
  simp only [latWt, Finsupp.mapRange_apply, wt_card]
  rw [← hk]; simp
theorem lat_four (p : G.P) (x' : A.Pts) :
    (Nat.card {y : Sp O ⟶ (G.T 4).C // y ≫ (G.T 4).c₂ = (G.pt p).1 ∧
      ∃ r : A.Lifts, r.1 = y ≫ (G.T 4).c₁ ∧ r.red = x'} : Λ) =
    Finsupp.single ((G.pt p).red.map G.S.hom G.S_over₂) (1 : Λ) x' := by
  obtain ⟨e, he⟩ := G.cnt 4 (by norm_num) le_rfl p
  obtain ⟨a, ha⟩ := t4_exists (w := w)
  set y₀ := e.symm ⟨a, ha⟩ with hy₀
  have hy := he y₀
  rw [hy₀, e.apply_symm_apply, ← hy₀] at hy
  have hall : ∀ y : {y : Sp O ⟶ (G.T 4).C // y ≫ (G.T 4).c₂ = (G.pt p).1}, y = y₀ := fun y =>
    e.injective (Subtype.ext (t4_unique _ _ (e y).2 (e y₀).2))
  have hred : (G.pt (G.act p a.out)).red = (G.pt p).red.map G.S.hom G.S_over₂ :=
    (G.S_rel _ _).1 (rel_of _ y₀.1 hy y₀.2)
  by_cases hx : (G.pt p).red.map G.S.hom G.S_over₂ = x'
  · rw [hx, Finsupp.single_eq_same]
    have : Nat.card {y : Sp O ⟶ (G.T 4).C // y ≫ (G.T 4).c₂ = (G.pt p).1 ∧
        ∃ r : A.Lifts, r.1 = y ≫ (G.T 4).c₁ ∧ r.red = x'} = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩, ⟨⟨y₀.1, y₀.2, _, hy.symm, hred.trans hx⟩⟩⟩
      have h := (hall ⟨u.1, u.2.1⟩).trans (hall ⟨v.1, v.2.1⟩).symm
      have h2 := Subtype.mk.inj h
      exact Subtype.ext h2
    rw [this, Nat.cast_one]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hx)]
    have : IsEmpty {y : Sp O ⟶ (G.T 4).C // y ≫ (G.T 4).c₂ = (G.pt p).1 ∧
        ∃ r : A.Lifts, r.1 = y ≫ (G.T 4).c₁ ∧ r.red = x'} := ⟨fun y => by
      obtain ⟨r, hr, hrx⟩ := y.2.2
      have h0 := congrArg Subtype.val (hall ⟨y.1, y.2.1⟩)
      have h1 : r = G.pt (G.act p a.out) := Subtype.ext (by rw [hr, ← hy, ← h0])
      exact hx (by rw [← hred, ← h1, hrx])⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
theorem lat_supp (j : ℕ) (h1 : 1 ≤ j) (h4 : j ≤ 4) (p : G.P) (g g' : LocalGL4 w ⧸ KLf w)
    (h : g' ∈ (hkT w j (Finsupp.single g 1)).support) : (G.T j).Rel (rh G p g') (rh G p g) := by
  have hm : g.out⁻¹ * g'.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j := by
    have h2 := Finsupp.mem_support_iff.1 h
    rw [heckeOperator_single_apply, heckeFunction_eq_indicator] at h2
    by_contra h3
    exact h2 (if_neg h3)
  obtain ⟨k, hk, ek⟩ := UnitarySimilitudeShimura.CC.out_mk (K := KLf w) (g.out⁻¹ * g'.out)
  have hc : ((g.out⁻¹ * g'.out : LocalGL4 w) : LocalGL4 w ⧸ KLf w).out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w 4 j := ek ▸ UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right hk hm
  obtain ⟨e, he⟩ := G.cnt j h1 h4 (G.act p g.out)
  have hy := he (e.symm ⟨_, hc⟩)
  rw [e.apply_symm_apply] at hy
  have h5 : G.pt (G.act (G.act p g.out) ((g.out⁻¹ * g'.out : LocalGL4 w) : LocalGL4 w ⧸ KLf w).out) = G.pt (G.act p g'.out) := by
    rw [ek, ← G.act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, G.act_mul, G.pt_K _ _ hk]
  rw [h5] at hy
  exact rel_of _ _ hy (e.symm ⟨_, hc⟩).2
theorem lat_equiv (j : ℕ) (p : G.P) (δ : LocalGL4 w) :
    latWt G Λ (hkT w j) (G.act p δ) 1 = latWt G Λ (hkT w j) p δ := by
  simp only [latWt]
  rw [heckeOperator_single_translate j δ, ← Finsupp.mapDomain_comp]
  congr 2
  funext x
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_smul (K := KLf w) δ x
  simp only [Function.comp, e, G.act_mul, G.pt_K _ _ hk]
end geo
end HeckeLatticeSupport
end MiddleDegreeVanishing
end
end
