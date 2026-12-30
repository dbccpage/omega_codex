import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.EtaleSectionsNaturality
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.ExtraDegeneracy
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.RestrictionOfClasses
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (Λ : Type) [CommRing Λ]
def P (q : LocalHomeoOver T) : Sh Λ (SpecContinuousFunctions T) := ⟨Pre Λ q, isSheaf_pre Λ q⟩
abbrev LocalHomeoSheafComplex (q : LocalHomeoOver T) : EtaleCohomologyTheory.D Λ (SpecContinuousFunctions T) := (singleTerm₂ Λ _).obj (P Λ q)
variable {Λ}
def pHom {q q' : LocalHomeoOver T} (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
    (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f)) : P Λ q ⟶ P Λ q' :=
  ⟨{ app := fun V => ModuleCat.ofHom
        { toFun := fun f => ⟨F ∘ f.1, hF _ _ f.2⟩
          map_add' := fun f g => Subtype.ext (funext fun v => F.map_add _ _)
          map_smul' := fun r f => Subtype.ext (funext fun v => F.map_smul _ _) }
     naturality := fun _ _ _ => rfl }⟩
theorem good_mapDomain {q q' : LocalHomeoOver T} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x)
    (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q'.E →₀ Λ)) (hf : Good Λ q' f) : Good Λ q (Finsupp.lmapDomain Λ Λ c ∘ f) := by
  intro v₀
  obtain ⟨O, U, n, σ, a, hO, hv, hU, hOU, hσ, he⟩ := hf v₀
  refine ⟨O, U, n, fun i => c ∘ σ i, a, hO, hv, hU, hOU, fun i => ⟨hc.comp_continuousOn (hσ i).1,
    fun t ht => by simp [hq, (hσ i).2 t ht]⟩, fun v hv' => ?_⟩
  simp [he v hv', Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single]
def freeSheafPushforward {q q' : LocalHomeoOver T} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x) : P Λ q' ⟶ P Λ q :=
  pHom (Finsupp.lmapDomain Λ Λ c) (good_mapDomain c hc hq)
def Fib (q : LocalHomeoOver T) (t : T) : Submodule Λ (q.E →₀ Λ) := Finsupp.supported Λ Λ (q.q ⁻¹' {t})
open scoped Classical in
def iota (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) :
    P Λ (q.push φ h) ⟶ (push Λ (spc φ)).obj (P Λ q) :=
  ⟨{ app := fun V => ModuleCat.ofHom
        { toFun := fun f => ⟨fun w => (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w w)).filter
              fun e => q.q e = w.tp, good_iota Λ φ q h f.1 f.2⟩
          map_add' := fun f g => Subtype.ext (funext fun w => Finsupp.filter_add)
          map_smul' := fun r f => Subtype.ext (funext fun w => Finsupp.filter_smul) }
     naturality := fun V V' a => by
        ext f
        apply Subtype.ext
        funext w
        show Finsupp.filter _ (f.1 (CPt.map a.unop (CPt.over φ _ _ w))) =
          Finsupp.filter _ (f.1 (CPt.over φ _ _ (CPt.map ((bcE (spc φ)).map a.unop) w)))
        rw [CPt.basePoint_map]
        congr 2
        refine congrArg _ ?_
        apply Subtype.ext
        show (w.1 ≫ etaleBaseChangeFst _ _) ≫ a.unop.left = (w.1 ≫ ((bcE (spc φ)).map a.unop).left) ≫ etaleBaseChangeFst _ _
        rw [Category.assoc, Category.assoc, etaleBaseChange_map_fst] }⟩
def iotaArrow (φ : C(T', T)) (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)) :
    DerivedArrowOver (spc φ) 0 (LocalHomeoSheafComplex Λ q) (LocalHomeoSheafComplex Λ (q.push φ h)) :=
  DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota φ q h))
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
abbrev LocalHomeoOver.sigma {T : Type} [TopologicalSpace T] {ι : Type} (q : ι → LocalHomeoOver T) : LocalHomeoOver T :=
  ⟨Σ i, (q i).E, fun x => (q x.1).q x.2, isLocalHomeomorph_sigma (fun i => (q i).q) fun i => (q i).loc⟩
variable (Λ : Type) [CommRing Λ]
def StGerm : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (q q' : LocalHomeoOver T) (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
  (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f)),
  (∀ t, Set.BijOn F ((Fib q t : Submodule Λ _) : Set (q.E →₀ Λ)) ((Fib q' t : Submodule Λ _) : Set (q'.E →₀ Λ))) →
  CartesianAtClosedPoints (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (pHom F hF)))
def StGermEx : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (q₁ q₂ q₃ : LocalHomeoOver T)
  (F : (q₁.E →₀ Λ) →ₗ[Λ] (q₂.E →₀ Λ)) (G : (q₂.E →₀ Λ) →ₗ[Λ] (q₃.E →₀ Λ)) (hF hG)
  (w : pHom F hF ≫ pHom G hG = 0), (∀ t, ∀ y ∈ ((Fib q₂ t : Submodule Λ _) : Set (q₂.E →₀ Λ)), G y = 0 → ∃ x ∈ ((Fib q₁ t : Submodule Λ _) : Set (q₁.E →₀ Λ)), F x = y) →
  ∀ t : T, ((ShortComplex.mk _ _ w).map (pb Λ (evalPoint t))).Exact
def StIota : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T))
  (q : LocalHomeoOver T') (h : IsLocalHomeomorph (φ ∘ q.q)), (iotaArrow (Λ := Λ) φ q h).Acyc
def StSum : Prop := ∀ (T : Type) [TopologicalSpace T] [CHaus T] (ι : Type) [DecidableEq ι] (q : ι → LocalHomeoOver T) (m : ℤ),
  Function.Bijective (DirectSum.toModule Λ ι (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m) fun i =>
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (fun x : (q i).E => (⟨i, x⟩ : Σ i, (q i).E))
      (continuous_sigmaMk (σ := fun i => (q i).E)) fun _ => rfl))).actLinearMap m m)
structure AcyclicResolutionData (T : Type) [TopologicalSpace T] (n : ℕ) where
  P : ℕ → Sh Λ (SpecContinuousFunctions T)
  d : ∀ k, P (k + 1) ⟶ P k
  A : Sh Λ (SpecContinuousFunctions T)
  ε : P 0 ⟶ A
  dd : ∀ k, d (k + 1) ≫ d k = 0
  dε : d 0 ≫ ε = 0
  ex0 : ∀ t : T, ((ShortComplex.mk _ _ dε).map (pb Λ (evalPoint t))).Exact ∧ Epi ((pb Λ (evalPoint t)).map ε)
  ex : ∀ (t : T) (k : ℕ), ((ShortComplex.mk _ _ (dd k)).map (pb Λ (evalPoint t))).Exact
  van : ∀ k (m : ℤ), m ≠ n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj (P k)) m)
variable {Λ} in
def AcyclicResolutionData.δ {T : Type} [TopologicalSpace T] {n : ℕ} (X : AcyclicResolutionData Λ T n) (k : ℕ) :
    EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P (k + 1))) n →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P k)) n :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (X.d k))).actLinearMap n n
variable {Λ} in
structure AcyclicResolutionData.Map {T : Type} [TopologicalSpace T] {n : ℕ} (X Y : AcyclicResolutionData Λ T n) where
  f : ∀ k, X.P k ⟶ Y.P k
  a : X.A ⟶ Y.A
  wd : ∀ k, X.d k ≫ f k = f (k + 1) ≫ Y.d k
  wε : X.ε ≫ a = f 0 ≫ Y.ε
structure AcyclicResolutionData.MapOver {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] {n : ℕ} (φ : C(T', T))
    (X : AcyclicResolutionData Λ T n) (Y : AcyclicResolutionData Λ T' n) where
  f : ∀ k, DerivedArrowOver (spc φ) 0 ((singleTerm₂ Λ _).obj (Y.P k)) ((singleTerm₂ Λ _).obj (X.P k))
  a : DerivedArrowOver (spc φ) 0 ((singleTerm₂ Λ _).obj Y.A) ((singleTerm₂ Λ _).obj X.A)
  wd : ∀ k, (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (Y.d k))).comp (f (k + 1)) (spc φ) 0 =
    (f k).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (X.d k))) (spc φ) 0
  wε : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map Y.ε)).comp (f 0) (spc φ) 0 = a.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map X.ε)) (spc φ) 0
def ResolutionComputesCohomology : Prop := ∀ n : ℕ,
  (∀ (T : Type) [TopologicalSpace T] [CHaus T] (B : ℕ), CohomologicalDimLE T Λ B → ∀ (X : AcyclicResolutionData Λ T n) (m : ℤ), n < m →
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) m)) ∧
  (∀ (T : Type) [TopologicalSpace T] [CHaus T] (B : ℕ), CohomologicalDimLE T Λ B → ∀ X : AcyclicResolutionData Λ T n,
    Function.Surjective ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map X.ε)).actLinearMap n n) ∧
    LinearMap.ker ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map X.ε)).actLinearMap n n) = LinearMap.range (X.δ 0)) ∧
  ∃ θ : ∀ (T : Type) [TopologicalSpace T] [CHaus T], (∃ B, CohomologicalDimLE T Λ B) → ∀ (X : AcyclicResolutionData Λ T n) (k : ℕ),
      EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1)) ≃ₗ[Λ]
        (LinearMap.ker (X.δ k) ⧸ (LinearMap.range (X.δ (k + 1))).comap (LinearMap.ker (X.δ k)).subtype),
    (∀ (T : Type) [TopologicalSpace T] [CHaus T] (hB : ∃ B, CohomologicalDimLE T Λ B) (X Y : AcyclicResolutionData Λ T n) (g : X.Map Y) (k : ℕ)
      (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1))) (x : LinearMap.ker (X.δ k)), θ T hB X k c = Submodule.Quotient.mk x →
        ∃ hx : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (g.f (k + 1)))).act x.1 n ∈ LinearMap.ker (Y.δ k),
          θ T hB Y k ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map g.a)).act c (n - (k + 1))) = Submodule.Quotient.mk ⟨_, hx⟩) ∧
    ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (hB : ∃ B, CohomologicalDimLE T Λ B)
      (hB' : ∃ B, CohomologicalDimLE T' Λ B) (φ : C(T', T)) (X : AcyclicResolutionData Λ T n) (Y : AcyclicResolutionData Λ T' n) (g : AcyclicResolutionData.MapOver Λ φ X Y)
      (k : ℕ) (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj X.A) (n - (k + 1))) (x : LinearMap.ker (X.δ k)),
      θ T hB X k c = Submodule.Quotient.mk x →
        ∃ hx : (g.f (k + 1)).act x.1 n ∈ LinearMap.ker (Y.δ k),
          θ T' hB' Y k (g.a.act c (n - (k + 1))) = Submodule.Quotient.mk ⟨_, hx⟩
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
structure BarDat (T G D S : Type) [TopologicalSpace T] [Group G] [TopologicalSpace D] [MulAction G D]
    [MulAction G S] where
  u : D → S → T
  loc : ∀ s, IsLocalHomeomorph fun x => u x s
  inv : ∀ (g : G) x s, u (g • x) (g • s) = u x s
  cont : ∀ g : G, Continuous fun x : D => g • x
variable {T G D S : Type} [TopologicalSpace T] [Group G] [TopologicalSpace D] [MulAction G D] [MulAction G S]
def BarDat.sheet (B : BarDat T G D S) (s : S) : LocalHomeoOver T := ⟨D, fun x => B.u x s, B.loc s⟩
abbrev BarDat.bar (B : BarDat T G D S) (k : ℕ) : LocalHomeoOver T := LocalHomeoOver.sigma fun i : (Fin k → G) × S => B.sheet i.2
def BarDat.im (B : BarDat T G D S) : LocalHomeoOver T :=
  ⟨{t | ∃ x s, B.u x s = t}, Subtype.val, (IsOpen.isOpenEmbedding_subtypeVal (by
    have : {t | ∃ x s, B.u x s = t} = ⋃ s, Set.range fun x => B.u x s := by ext; simp [eq_comm]; tauto
    rw [this]; exact isOpen_iUnion fun s => (B.loc s).isOpenMap.isOpen_range)).isLocalHomeomorph⟩
def BarDat.face (_B : BarDat T G D S) (k : ℕ) (j : Fin (k + 2)) :
    (Σ i : (Fin (k + 1) → G) × S, D) → Σ i : (Fin k → G) × S, D := fun x =>
  if h : j = 0 then ⟨((fun l => x.1.1 l.succ), (x.1.1 0)⁻¹ • x.1.2), (x.1.1 0)⁻¹ • x.2⟩
  else ⟨(Fin.contractNth (j.pred h) (· * ·) x.1.1, x.1.2), x.2⟩
variable (Λ : Type) [CommRing Λ]
theorem BarDat.face_cont (B : BarDat T G D S) (k : ℕ) (j : Fin (k + 2)) : Continuous (B.face k j) := by
  refine continuous_sigma fun i => ?_
  by_cases h : j = 0
  · simp only [BarDat.face, h, dite_true]
    exact continuous_sigmaMk.comp (B.cont _)
  · simp only [BarDat.face, h, dite_false]
    exact continuous_sigmaMk.comp continuous_id
theorem BarDat.face_q (B : BarDat T G D S) (k : ℕ) (j : Fin (k + 2)) (x) :
    (B.bar k).q (B.face k j x) = (B.bar (k + 1)).q x := by
  by_cases h : j = 0
  · simp only [BarDat.face, h, dite_true, LocalHomeoOver.sigma, BarDat.sheet]
    have := B.inv (x.1.1 0)⁻¹ x.2 x.1.2
    exact this
  · simp only [BarDat.face, h, dite_false, LocalHomeoOver.sigma, BarDat.sheet]
variable [CHaus T]
def BarDat.d (B : BarDat T G D S) (k : ℕ) : P Λ (B.bar (k + 1)) ⟶ P Λ (B.bar k) :=
  ∑ j : Fin (k + 2), ((-1 : ℤ) ^ (j : ℕ)) • freeSheafPushforward (B.face k j) (B.face_cont k j) (B.face_q k j)
def BarDat.ε (B : BarDat T G D S) : P Λ (B.bar 0) ⟶ P Λ B.im :=
  freeSheafPushforward (fun x => ⟨B.u x.2 x.1.2, x.2, x.1.2, rfl⟩) (by
    refine continuous_sigma fun i => Continuous.subtype_mk (B.loc i.2).continuous _) fun _ => rfl
omit [CHaus T] in
theorem BarDat.sheet_q (B : BarDat T G D S) (s : S) (x : D) : (B.sheet s).q x = B.u x s := rfl
def SheetOrientationCohomology : Prop := ∀ (n : ℕ) (D : Type) [TopologicalSpace D] (_ : D ≃ₜ (Fin n → ℝ)) (H : Type) [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H D] [ContinuousSMul H D],
  ∃ o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n,
    (∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s) (m : ℤ), m ≠ n →
      Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) m)) ∧
    (∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s)
      (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n), ∃! r : Λ, c = r • o T s hs) ∧
    (∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s) (g : H), Joined 1 g →
      ∀ hs' : IsLocalHomeomorph fun x => s (g⁻¹ • x),
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := (⟨D, s, hs⟩ : LocalHomeoOver T)) (q' := (⟨D, fun x => s (g⁻¹ • x), hs'⟩ : LocalHomeoOver T))
        (fun x => g⁻¹ • x) (continuous_const_smul _) fun _ => rfl))).act (o T _ hs') n = o T s hs) ∧
    (∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T)) (s : D → T')
      (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n = o T' s hs)
def StBar : Prop := ∀ (T G D S : Type) [TopologicalSpace T] [CHaus T] [Group G] [TopologicalSpace D]
  [MulAction G D] [MulAction G S] (n : ℕ) (_ : D ≃ₜ (Fin n → ℝ)) (B : BarDat T G D S),
  (∀ (g : G) (x : D) (s : S), g • x = x → g • s = s → g = 1) → (∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s') →
  (∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : MulAction H D)
    (_ : ContinuousSMul H D) (ρ : G →* H), ∀ g, (∀ x : D, ρ g • x = g • x) ∧ Joined 1 (ρ g)) →
  ∃ X : AcyclicResolutionData Λ T n, (∀ k, X.P k = P Λ (B.bar k)) ∧ X.A = P Λ B.im ∧
    (∀ k, HEq (X.d k) (B.d Λ k)) ∧ HEq X.ε (B.ε Λ) ∧
    ∃ ψ : ∀ k, EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P k)) n ≃ₗ[Λ]
        ((groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).X k),
      ∀ k c, ψ k (X.δ k c) = (groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).d (k + 1) k (ψ (k + 1) c)
end UniformisedCohomology
end
end
section
open Filter Topology
noncomputable section
namespace UniformisedCohomology
namespace LocalSectionBumps
variable {T E : Type} [TopologicalSpace T] [TopologicalSpace E]

theorem sec_eventually_eq {q : E → T} (hq : IsLocalHomeomorph q) {σ σ' : T → E} {t : T}
    (hσ : ContinuousAt σ t) (hσ' : ContinuousAt σ' t)
    (h1 : ∀ᶠ s in 𝓝 t, q (σ s) = s) (h2 : ∀ᶠ s in 𝓝 t, q (σ' s) = s) (h : σ t = σ' t) :
    ∀ᶠ s in 𝓝 t, σ s = σ' s := by
  obtain ⟨e, he, rfl⟩ := hq (σ t)
  have hs : e.source ∈ 𝓝 (σ t) := e.open_source.mem_nhds he
  have a1 := hσ.preimage_mem_nhds hs
  have a2 := hσ'.preimage_mem_nhds (h ▸ hs)
  filter_upwards [a1, a2, h1, h2] with s s1 s2 s3 s4
  exact e.injOn s1 s2 (s3.trans s4.symm)

theorem sum_eventually_zero {Λ : Type} [CommRing Λ] {q : E → T} (hq : IsLocalHomeomorph q) {n : ℕ}
    (σ : Fin n → T → E) (c : Fin n → Λ) {t : T} (hσ : ∀ i, ContinuousAt (σ i) t)
    (hs : ∀ i, ∀ᶠ s in 𝓝 t, q (σ i s) = s)
    (h0 : ∑ i, Finsupp.single (σ i t) (c i) = 0) :
    ∀ᶠ s in 𝓝 t, ∑ i, Finsupp.single (σ i s) (c i) = 0 := by
  classical
  have hall : ∀ᶠ s in 𝓝 t, ∀ i j, σ i t = σ j t → σ i s = σ j s := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    by_cases hij : σ i t = σ j t
    · filter_upwards [sec_eventually_eq hq (hσ i) (hσ j) (hs i) (hs j) hij] with s hs using fun _ => hs
    · exact Eventually.of_forall fun _ h => absurd h hij
  filter_upwards [hall] with s hsa
  let φ : E → E := fun e => if h : ∃ j, σ j t = e then σ (Classical.choose h) s else e
  have key : ∀ i, φ (σ i t) = σ i s := by
    intro i
    have h : ∃ j, σ j t = σ i t := ⟨i, rfl⟩
    simp only [φ, dif_pos h]
    exact (hsa i _ (Classical.choose_spec h).symm).symm
  have := congrArg (Finsupp.mapDomain φ) h0
  simpa [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, key] using this

variable {Λ : Type} [CommRing Λ]

theorem good_val_mem [CHaus T] (q : LocalHomeoOver T) {V : (SpecContinuousFunctions T).Etale} {f : CPt V → (q.E →₀ Λ)} (hf : Good Λ q f)
    (v : CPt V) : f v ∈ Fib q v.tp := by
  obtain ⟨O, U, n, σ, c, -, hv, -, hOU, hσ, he⟩ := hf v
  rw [he v hv]
  exact Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported Λ _ ((hσ i).2 _ (hOU v hv))

theorem exists_local_sections_sum (q : LocalHomeoOver T) {t : T} {y : q.E →₀ Λ} (hy : y ∈ Fib q t) :
    ∃ (U : Set T) (n : ℕ) (σ : Fin n → T → q.E) (c : Fin n → Λ), IsOpen U ∧ t ∈ U ∧
      (∀ i, ContinuousOn (σ i) U ∧ ∀ s ∈ U, q.q (σ i s) = s) ∧ y = ∑ i, Finsupp.single (σ i t) (c i) := by
  choose h hm hh using q.loc
  let ι := y.support.equivFin.symm
  have hq : ∀ e ∈ y.support, q.q e = t := fun e he => hy (Finset.mem_coe.2 he)
  have hU : ∀ e ∈ y.support, t ∈ (h e).target := fun e he => by
    rw [← hq e he, hh e]; exact (h e).map_source (hm e)
  refine ⟨⋂ e ∈ y.support, (h e).target, y.support.card, fun i => (h (ι i)).symm, fun i => y (ι i),
    isOpen_biInter_finset fun e _ => (h e).open_target, Set.mem_iInter₂.2 hU, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (h (ι i)).continuousOn_symm.mono (Set.biInter_subset_of_mem (ι i).2)
  · intro s hs
    rw [hh (ι i)]
    exact (h _).right_inv (Set.biInter_subset_of_mem (ι i).2 hs)
  · have e1 : ∀ i, (h (ι i)).symm t = ι i := fun i => by
      have := (h _).left_inv (hm (ι i).1); rwa [← hh (ι i).1, hq _ (ι i).2] at this
    simp only [e1]
    conv_lhs => rw [← Finsupp.sum_single y]
    rw [Finsupp.sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp ι (fun e => Finsupp.single e.1 (y e.1))).symm

theorem exists_bump [CHaus T] {U : Set T} (hU : IsOpen U) {t : T} (ht : t ∈ U) :
    ∃ r : C(T, ℂ), r t ≠ 0 ∧ ∀ s, r s ≠ 0 → s ∈ U := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    (isClosed_singleton (x := t)) (Set.disjoint_singleton_right.2 fun h => h ht)
  refine ⟨(ContinuousMap.mk Complex.ofReal Complex.continuous_ofReal).comp f, ?_, fun s hs => ?_⟩
  · simp [hf1 rfl]
  · by_contra h
    exact hs (by simp [hf0 h])

end LocalSectionBumps
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace BasicOpenRestriction

section gen
variable {X : SmallScheme₂}
def resE (V : X.Etale) (U : V.left.Opens) : X.Etale := Scheme.Etale.mk (U.ι ≫ eh V)
def resι (V : X.Etale) (U : V.left.Opens) : resE V U ⟶ V := etaleHomMk U.ι rfl

theorem fiber_lift {Ω : Type} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ X} {V : X.Etale}
    (U : V.left.Opens) (e : (Scheme.pointSmallEtale x).fiber.obj V) (he : ∀ a, e.left a ∈ U) :
    ∃ e' : (Scheme.pointSmallEtale x).fiber.obj (resE V U),
      (Scheme.pointSmallEtale x).fiber.map (resι V U) e' = e := by
  let g : Spec (.of Ω) ⟶ V.left := e.left
  have H : Set.range g ⊆ Set.range (Scheme.Opens.ι U) := by
    rw [Scheme.Opens.range_ι U]; rintro _ ⟨a, rfl⟩; exact he a
  let l : Spec (.of Ω) ⟶ (U : Scheme) := IsOpenImmersion.lift (Scheme.Opens.ι U) g H
  have hl : l ≫ Scheme.Opens.ι U = g := IsOpenImmersion.lift_fac _ _ _
  have hx : g ≫ eh V = x := Over.w e
  refine ⟨Over.homMk l ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eh V) hl).trans hx)
  · exact Over.OverMorphism.ext hl
end gen

variable {T : Type} [TopologicalSpace T] [CHaus T]

abbrev smallEtaleEvalPoint (t : T) := Scheme.pointSmallEtale (evalPoint t)

def ptOf {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V) : CPt V := ⟨e.left, ⟨t, Over.w e⟩⟩

theorem ptOf_tp_eq {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V) : (ptOf e).tp = t :=
  evalPoint_inj ((ptOf e).complexPoint_comp_eq_evalPoint.symm.trans (Over.w e))

omit [CHaus T] in
theorem ptOf_map {t : T} {V W : (SpecContinuousFunctions T).Etale} (a : W ⟶ V) (e : (smallEtaleEvalPoint t).fiber.obj W) :
    CPt.map a (ptOf e) = ptOf ((smallEtaleEvalPoint t).fiber.map a e) := rfl

omit [CHaus T] in
theorem ne_of_mem_basicOpen (s : T) (r : Γ(SpecContinuousFunctions T, ⊤)) (hB : ⊤ ≤ evalPoint s ⁻¹ᵁ (SpecContinuousFunctions T).basicOpen r) :
    ((Scheme.ΓSpecIso (.of C(T, ℂ))).hom r) s ≠ 0 := by
  have h1 : IsUnit (algebraMap _ Γ(SpecContinuousFunctions T, (SpecContinuousFunctions T).basicOpen r) r) := IsLocalization.Away.algebraMap_isUnit r
  have h2 := h1.map (EvaluationPointContinuity.evalAt (evalPoint s) _ hB)
  have e1 : EvaluationPointContinuity.evalAt (evalPoint s) _ hB (algebraMap _ _ r) = ((Scheme.ΓSpecIso (.of C(T, ℂ))).hom r) s :=
    (EvaluationPointContinuity.evalAt_res (evalPoint s) le_top hB (fun _ _ => trivial) r).trans (EvaluationPointContinuity.evalAt_top s r _)
  rw [e1] at h2
  exact h2.ne_zero

theorem exists_nbhd {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V) (O₀ : V.left.Opens)
    (hO : e.left (IsLocalRing.closedPoint ℂ) ∈ O₀) {U : Set T} (hU : IsOpen U) (ht : t ∈ U) :
    ∃ (W : (SpecContinuousFunctions T).Etale) (a : W ⟶ V) (e' : (smallEtaleEvalPoint t).fiber.obj W), (smallEtaleEvalPoint t).fiber.map a e' = e ∧
      ∀ w : CPt W, (CPt.map a w).1 (IsLocalRing.closedPoint ℂ) ∈ O₀ ∧ w.tp ∈ U := by
  obtain ⟨r, hrt, hrU⟩ := LocalSectionBumps.exists_bump hU ht
  let r' : Γ(SpecContinuousFunctions T, ⊤) := (Scheme.ΓSpecIso (.of C(T, ℂ))).inv r
  have hr' : ∀ s, ((Scheme.ΓSpecIso (.of C(T, ℂ))).hom r') s = r s := fun s => by simp [r']
  let U₀ : V.left.Opens := O₀ ⊓ (eh V) ⁻¹ᵁ (SpecContinuousFunctions T).basicOpen r'
  obtain ⟨e', he'⟩ := fiber_lift U₀ e (fun a => by
    obtain rfl : a = IsLocalRing.closedPoint ℂ :=
      (show ∀ b c : Sp ℂ, b = c from fun b c => Subsingleton.elim b c) a _
    refine ⟨hO, ?_⟩
    have hB := EvaluationPointContinuity.top_le_basicOpen t r' (by rw [hr']; exact hrt)
    have : (e.left ≫ eh V) (IsLocalRing.closedPoint ℂ) ∈ (SpecContinuousFunctions T).basicOpen r' := by
      rw [show e.left ≫ eh V = evalPoint t from Over.w e]; exact hB trivial
    exact this)
  refine ⟨resE V U₀, resι V U₀, e', he', fun w => ?_⟩
  have hw : (w.1 ≫ U₀.ι) (IsLocalRing.closedPoint ℂ) ∈ U₀ := by
    exact (w.1 (IsLocalRing.closedPoint ℂ)).2
  refine ⟨hw.1, hrU _ ?_⟩
  rw [← hr']
  apply ne_of_mem_basicOpen
  apply EvaluationPointContinuity.top_le_of_mem
  rw [← w.complexPoint_comp_eq_evalPoint]
  exact hw.2

end BasicOpenRestriction
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Filter Topology
noncomputable section
namespace UniformisedCohomology
namespace FreeSheafStalks
open BasicOpenRestriction
variable {T : Type} [TopologicalSpace T] [CHaus T] {Λ : Type} [CommRing Λ]

theorem germ_zero (q : LocalHomeoOver T) {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V)
    (f : (Pre Λ q).obj (op V)) (h : f.1 (ptOf e) = 0) : (smallEtaleEvalPoint t).toPresheafFiber V e (Pre Λ q) f = 0 := by
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := f.2 (ptOf e)
  have htU : t ∈ U := ptOf_tp_eq e ▸ hOU _ hv
  rw [he _ hv, ptOf_tp_eq] at h
  have hev := LocalSectionBumps.sum_eventually_zero q.loc σ c (fun i => (hσ i).1.continuousAt (hU.mem_nhds htU))
    (fun i => Filter.mem_of_superset (hU.mem_nhds htU) fun s hs => (hσ i).2 s hs) h
  obtain ⟨U', hU'0, hU'o, htU'⟩ := eventually_nhds_iff.1 hev
  obtain ⟨O₀, hO₀, rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨W, a, e', rfl, hW⟩ := exists_nbhd e ⟨O₀, hO₀⟩ hv (hU.inter hU'o) ⟨htU, htU'⟩
  have hz : (Pre Λ q).map a.op f = 0 := by
    apply Subtype.ext; funext w
    show f.1 (CPt.map a w) = 0
    rw [he _ (hW w).1, CPt.basePoint_map]
    exact hU'0 _ (hW w).2.2
  rw [← GrothendieckTopology.Point.toPresheafFiber_w_apply, hz, map_zero]

theorem exists_germ (q : LocalHomeoOver T) {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V) {y : q.E →₀ Λ}
    (hy : y ∈ Fib q t) : ∃ (W : (SpecContinuousFunctions T).Etale) (a : W ⟶ V) (e' : (smallEtaleEvalPoint t).fiber.obj W)
      (f : (Pre Λ q).obj (op W)), (smallEtaleEvalPoint t).fiber.map a e' = e ∧ f.1 (ptOf e') = y := by
  obtain ⟨U, n, σ, c, hU, htU, hσ, rfl⟩ := LocalSectionBumps.exists_local_sections_sum q hy
  obtain ⟨W, a, e', rfl, hW⟩ := exists_nbhd e ⊤ trivial hU htU
  refine ⟨W, a, e', ⟨fun w => ∑ i, Finsupp.single (σ i w.tp) (c i), fun _ => ⟨Set.univ, U, n, σ, c,
    isOpen_univ, trivial, hU, fun v _ => (hW v).2, hσ, fun _ _ => rfl⟩⟩, rfl, ?_⟩
  show ∑ i, Finsupp.single (σ i (ptOf e').tp) (c i) = _
  rw [ptOf_tp_eq]

theorem val_mem (q : LocalHomeoOver T) {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V)
    (f : (Pre Λ q).obj (op V)) : f.1 (ptOf e) ∈ Fib q t := by
  have := LocalSectionBumps.good_val_mem q f.2 (ptOf e); rwa [ptOf_tp_eq] at this

variable (Λ) in
def evAt (q : LocalHomeoOver T) (t : T) (V : (SpecContinuousFunctions T).Etale) (e : (smallEtaleEvalPoint t).fiber.obj V) :
    (Pre Λ q).obj (op V) ⟶ ModuleCat.of Λ (Fib (Λ := Λ) q t) := ModuleCat.ofHom
  { toFun := fun f => ⟨f.1 (ptOf e), val_mem q e f⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem evAt_w (q : LocalHomeoOver T) (t : T) ⦃V W : (SpecContinuousFunctions T).Etale⦄ (a : V ⟶ W) (e : (smallEtaleEvalPoint t).fiber.obj V) :
    (Pre Λ q).map a.op ≫ evAt Λ q t V e = evAt Λ q t W ((smallEtaleEvalPoint t).fiber.map a e) := by
  ext; rfl

variable (Λ) in
def germEv (q : LocalHomeoOver T) (t : T) : (smallEtaleEvalPoint t).presheafFiber.obj (Pre Λ q) ⟶ ModuleCat.of Λ (Fib (Λ := Λ) q t) :=
  (smallEtaleEvalPoint t).presheafFiberDesc (evAt Λ q t) (evAt_w q t)

theorem germEv_germ (q : LocalHomeoOver T) {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V)
    (f : (Pre Λ q).obj (op V)) :
    ((germEv Λ q t) ((smallEtaleEvalPoint t).toPresheafFiber V e (Pre Λ q) f) : q.E →₀ Λ) = f.1 (ptOf e) := by
  have := congrArg (fun g => (ModuleCat.Hom.hom g) f)
    ((smallEtaleEvalPoint t).toPresheafFiber_presheafFiberDesc (evAt Λ q t) (evAt_w q t) V e)
  exact congrArg Subtype.val this

theorem germEv_inj (q : LocalHomeoOver T) (t : T) : Function.Injective (germEv Λ q t) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨V, e, f, rfl⟩ := (smallEtaleEvalPoint t).toPresheafFiber_jointly_surjective z
  apply germ_zero
  rw [← germEv_germ, hz]; rfl

theorem germEv_surj (q : LocalHomeoOver T) (t : T) : Function.Surjective (germEv Λ q t) := by
  rintro ⟨y, hy⟩
  let e₀ : (smallEtaleEvalPoint t).fiber.obj (top (SpecContinuousFunctions T)) := Over.homMk (evalPoint t) (Category.comp_id _)
  obtain ⟨W, -, e', f, -, hf⟩ := exists_germ (Λ := Λ) q e₀ hy
  exact ⟨_, Subtype.ext ((germEv_germ q e' f).trans hf)⟩

variable (Λ) in
def stalkEquiv (q : LocalHomeoOver T) (t : T) : (stalk Λ (evalPoint t)).obj (P Λ q) ≃ₗ[Λ] Fib (Λ := Λ) q t :=
  LinearEquiv.ofBijective (germEv Λ q t).hom ⟨germEv_inj q t, germEv_surj q t⟩

theorem stalkEquiv_germ (q : LocalHomeoOver T) {t : T} {V : (SpecContinuousFunctions T).Etale} (e : (smallEtaleEvalPoint t).fiber.obj V)
    (f : (Pre Λ q).obj (op V)) :
    (stalkEquiv Λ q t ((smallEtaleEvalPoint t).toPresheafFiber V e (Pre Λ q) f) : q.E →₀ Λ) = f.1 (ptOf e) :=
  germEv_germ q e f

theorem stalkEquiv_pHom {q q' : LocalHomeoOver T} (F : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ))
    (hF : ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f)) (t : T)
    (z : (stalk Λ (evalPoint t)).obj (P Λ q)) :
    (stalkEquiv Λ q' t ((stalk Λ (evalPoint t)).map (pHom F hF) z) : q'.E →₀ Λ) = F (stalkEquiv Λ q t z) := by
  obtain ⟨V, e, f, rfl⟩ := (smallEtaleEvalPoint t).toPresheafFiber_jointly_surjective (P := Pre Λ q) z
  have h1 := GrothendieckTopology.Point.toPresheafFiber_naturality_apply (smallEtaleEvalPoint t) (pHom F hF).hom V e f
  have h2 := stalkEquiv_germ (Λ := Λ) q' e ((pHom F hF).hom.app (op V) f)
  have h3 := stalkEquiv_germ (Λ := Λ) q e f
  refine ((congrArg (fun z => (stalkEquiv Λ q' t z : q'.E →₀ Λ)) h1).trans h2).trans ?_
  rw [h3]; rfl

theorem stalk_isZero (q : LocalHomeoOver T) {t : T} (h : q.q ⁻¹' {t} = ∅) : IsZero ((stalk Λ (evalPoint t)).obj (P Λ q)) := by
  have hz : ∀ a : Fib (Λ := Λ) q t, (a : q.E →₀ Λ) = 0 := fun a =>
    Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun e he => by
      have := a.2 (Finset.mem_coe.2 he); rw [h] at this; exact this)
  have : Subsingleton (Fib (Λ := Λ) q t) := ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩
  have := (stalkEquiv Λ q t).toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end FreeSheafStalks
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable (Λ : Type) [CommRing Λ]
def IsOrientationClass (n : ℕ) (D : Type) [TopologicalSpace D] (H : Type) [Group H] [TopologicalSpace H] [MulAction H D]
    (o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n) : Prop :=
  (∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s) (m : ℤ), m ≠ n →
      Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) m)) ∧
  (∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s)
      (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n), ∃! r : Λ, c = r • o T s hs) ∧
  (∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s) (g : H), Joined 1 g →
      ∀ (hc : Continuous fun x : D => g⁻¹ • x) (hs' : IsLocalHomeomorph fun x => s (g⁻¹ • x)),
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := (⟨D, s, hs⟩ : LocalHomeoOver T)) (q' := (⟨D, fun x => s (g⁻¹ • x), hs'⟩ : LocalHomeoOver T))
        (fun x => g⁻¹ • x) hc fun _ => rfl))).act (o T _ hs') n = o T s hs) ∧
  (∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T)) (s : D → T')
      (hs : IsLocalHomeomorph s) (h : IsLocalHomeomorph (φ ∘ s)),
      (iotaArrow φ (⟨D, s, hs⟩ : LocalHomeoOver T') h).act (o T (φ ∘ s) h) n = o T' s hs)
def StBar2 : Prop := ∀ (T G D S : Type) [TopologicalSpace T] [CHaus T] [Group G] [TopologicalSpace D]
  [MulAction G D] [MulAction G S] (n : ℕ) (_ : D ≃ₜ (Fin n → ℝ)) (B : BarDat T G D S),
  (∀ (g : G) (x : D) (s : S), g • x = x → g • s = s → g = 1) →
  (∀ x s x' s', B.u x s = B.u x' s' → ∃ g : G, g • x = x' ∧ g • s = s') →
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H D] [ContinuousSMul H D]
    (ρ : G →* H), (∀ g, (∀ x : D, ρ g • x = g • x) ∧ Joined 1 (ρ g)) →
  ∀ (o : ∀ (T : Type) [TopologicalSpace T] [CHaus T] (s : D → T) (hs : IsLocalHomeomorph s),
      EtaleHypercohomology (LocalHomeoSheafComplex Λ (⟨D, s, hs⟩ : LocalHomeoOver T)) n), IsOrientationClass Λ n D H o →
  ∃ X : AcyclicResolutionData Λ T n, (∀ k, X.P k = P Λ (B.bar k)) ∧ X.A = P Λ B.im ∧
    (∀ k, HEq (X.d k) (B.d Λ k)) ∧ HEq X.ε (B.ε Λ) ∧
    ∃ ψ : ∀ k, EtaleHypercohomology ((singleTerm₂ Λ _).obj (X.P k)) n ≃ₗ[Λ]
        ((groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).X k),
      (∀ k c, ψ k (X.δ k c) = (groupHomology.inhomogeneousChains (Rep.ofMulAction Λ G S)).d (k + 1) k (ψ (k + 1) c)) ∧
      ∀ (k : ℕ) (i : (Fin k → G) × S) (e : (singleTerm₂ Λ _).obj (P Λ (B.bar k)) = (singleTerm₂ Λ _).obj (X.P k)),
        ψ k (cast (congrArg (fun K => EtaleHypercohomology K n) e)
          ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := B.bar k) (q' := B.sheet i.2)
            (fun x : D => (⟨i, x⟩ : Σ i : (Fin k → G) × S, D)) (continuous_sigmaMk (σ := fun _ : (Fin k → G) × S => D))
              fun _ => rfl))).act
              (o T (fun x => B.u x i.2) (B.loc i.2)) n)) =
          Finsupp.single i.1 (MonoidAlgebra.single i.2 1)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
namespace LocalHomeoPullback
theorem pull_loc (φ : C(T', T)) (q : LocalHomeoOver T) :
    IsLocalHomeomorph fun p : {p : T' × q.E // φ p.1 = q.q p.2} => p.1.1 := by
  classical
  refine IsLocalHomeomorph.mk _ fun x => ?_
  obtain ⟨ch, hx, hq⟩ := q.loc x.1.2
  have key : ∀ t, φ t ∈ ch.target → φ t = q.q (ch.symm (φ t)) := fun t ht => by
    rw [hq, ch.right_inv ht]
  let inv : T' → {p : T' × q.E // φ p.1 = q.q p.2} := fun t =>
    if h : φ t = q.q (ch.symm (φ t)) then ⟨(t, ch.symm (φ t)), h⟩ else x
  have hinv : ∀ t (ht : φ t ∈ ch.target), inv t = ⟨(t, ch.symm (φ t)), key t ht⟩ := fun t ht => by
    simp only [inv, dif_pos (key t ht)]
  let S : Set {p : T' × q.E // φ p.1 = q.q p.2} := {p | p.1.2 ∈ ch.source}
  refine ⟨{ toFun := fun p => p.1.1
            invFun := inv
            source := S
            target := φ ⁻¹' ch.target
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := ch.open_source.preimage (continuous_snd.comp continuous_subtype_val)
            open_target := ch.open_target.preimage φ.continuous
            continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
            continuousOn_invFun := ?_ }, hx, fun _ _ => rfl⟩
  · rintro ⟨⟨t, e⟩, h⟩ hp
    show φ t ∈ ch.target
    rw [h, hq]; exact ch.map_source hp
  · intro t ht
    show (inv t).1.2 ∈ ch.source
    rw [hinv t ht]; exact ch.map_target ht
  · rintro ⟨⟨t, e⟩, h⟩ hp
    have e1 : ch.symm (φ t) = e := by rw [h, hq]; exact ch.left_inv hp
    have hp' : φ t ∈ ch.target := by rw [h, hq]; exact ch.map_source hp
    show inv t = ⟨(t, e), h⟩
    rw [hinv _ hp']
    exact Subtype.ext (Prod.ext rfl e1)
  · intro t ht
    show (inv t).1.1 = t
    rw [hinv t ht]
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (φ ⁻¹' ch.target).domRestrict inv = fun t : (φ ⁻¹' ch.target : Set T') =>
        (⟨(t.1, ch.symm (φ t.1)), key t.1 t.2⟩ : {p : T' × q.E // φ p.1 = q.q p.2}) := by
      funext t; exact hinv t.1 t.2
    rw [this]
    exact Continuous.subtype_mk (continuous_subtype_val.prodMk (ch.continuousOn_symm.comp_continuous
      (φ.continuous.comp continuous_subtype_val) fun t => t.2)) _
end LocalHomeoPullback
def LocalHomeoOver.pull (φ : C(T', T)) (q : LocalHomeoOver T) : LocalHomeoOver T' :=
  ⟨{p : T' × q.E // φ p.1 = q.q p.2}, fun p => p.1.1, LocalHomeoPullback.pull_loc φ q⟩
variable (Λ : Type) [CommRing Λ]
open scoped Classical in
def fibreRestrict (φ : C(T', T)) (q : LocalHomeoOver T) (t' : T') : (q.E →₀ Λ) →ₗ[Λ] ((q.pull φ).E →₀ Λ) :=
  Finsupp.lsum Λ fun e => if h : φ t' = q.q e then Finsupp.lsingle (⟨(t', e), h⟩ : (q.pull φ).E) else 0
namespace LocalHomeoPullback
open scoped Classical in
theorem fibreRestrict_single (φ : C(T', T)) (q : LocalHomeoOver T) (t' : T') (e : q.E) (c : Λ) :
    fibreRestrict Λ φ q t' (Finsupp.single e c) =
      if h : φ t' = q.q e then Finsupp.single (⟨(t', e), h⟩ : (q.pull φ).E) c else 0 := by
  by_cases h : φ t' = q.q e
  · rw [dif_pos h]; simp only [fibreRestrict, Finsupp.lsum_single, dif_pos h]; rfl
  · rw [dif_neg h]; simp only [fibreRestrict, Finsupp.lsum_single, dif_neg h]; rfl
theorem basePoint_over_eq [CHaus T] [CHaus T'] (φ : C(T', T)) {W : (SpecContinuousFunctions T').Etale} {V : (SpecContinuousFunctions T).Etale} (b : W.left ⟶ V.left)
    (hb : b ≫ eh V = eh W ≫ spc φ) (w : CPt W) : (CPt.over φ b hb w).tp = φ w.tp := by
  apply evalPoint_inj
  rw [← CPt.complexPoint_comp_eq_evalPoint]
  show (w.1 ≫ b) ≫ eh V = _
  rw [Category.assoc, hb, ← Category.assoc, w.complexPoint_comp_eq_evalPoint, evc_comp_spc]
theorem over_cont (φ : C(T', T)) {W : (SpecContinuousFunctions T').Etale} {V : (SpecContinuousFunctions T).Etale} (b : W.left ⟶ V.left)
    (hb : b ≫ eh V = eh W ≫ spc φ) : Continuous (CPt.over φ b hb) :=
  continuous_induced_rng.2 (b.continuous.comp continuous_induced_dom)
theorem good_rho [CHaus T] [CHaus T'] (φ : C(T', T)) (q : LocalHomeoOver T) {V : (SpecContinuousFunctions T).Etale}
    (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ q f) :
    Good Λ (q.pull φ) (fun w : CPt ((bcE (spc φ)).obj V) =>
      fibreRestrict Λ φ q w.tp (f (CPt.over φ (etaleBaseChangeFst (spc φ) V) (etaleBaseChange_isPullback (spc φ) V).w w))) := by
  intro w₀
  have hb := (etaleBaseChange_isPullback (spc φ) V).w
  obtain ⟨O, U, n, σ, c, hO, hv, hU, hOU, hσ, he⟩ := hf (CPt.over φ _ hb w₀)
  have ht0 : φ w₀.tp ∈ U := by rw [← basePoint_over_eq φ _ hb]; exact hOU _ hv
  have key : ∀ i, ∀ t ∈ φ ⁻¹' U, φ t = q.q (σ i (φ t)) := fun i t ht => ((hσ i).2 _ ht).symm
  classical
  let σ' : Fin n → T' → (q.pull φ).E := fun i t =>
    if h : φ t = q.q (σ i (φ t)) then ⟨(t, σ i (φ t)), h⟩ else ⟨(w₀.tp, σ i (φ w₀.tp)), key i _ ht0⟩
  have hσ' : ∀ i, ∀ t (ht : t ∈ φ ⁻¹' U), σ' i t = ⟨(t, σ i (φ t)), key i t ht⟩ := fun i t ht =>
    dif_pos (key i t ht)
  refine ⟨CPt.over φ _ hb ⁻¹' O, φ ⁻¹' U, n, σ', c, hO.preimage (over_cont φ _ hb), hv,
    hU.preimage φ.continuous, fun w hw => ?_, fun i => ⟨?_, fun t ht => ?_⟩, fun w hw => ?_⟩
  · show φ w.tp ∈ U
    rw [← basePoint_over_eq φ _ hb]; exact hOU _ hw
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (φ ⁻¹' U).domRestrict (σ' i) = fun t : (φ ⁻¹' U : Set T') =>
        (⟨(t.1, σ i (φ t.1)), key i t.1 t.2⟩ : (q.pull φ).E) := by
      funext t; exact hσ' i t.1 t.2
    rw [this]
    exact Continuous.subtype_mk (continuous_subtype_val.prodMk ((hσ i).1.comp_continuous
      (φ.continuous.comp continuous_subtype_val) fun t => t.2)) _
  · show (σ' i t).1.1 = t
    rw [hσ' i t ht]
  · have hw' : w.tp ∈ φ ⁻¹' U := by show φ w.tp ∈ U; rw [← basePoint_over_eq φ _ hb]; exact hOU _ hw
    simp only [he _ hw, map_sum, fibreRestrict_single, basePoint_over_eq φ _ hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ' i _ hw', dif_pos (key i _ hw')]
    exact congrArg (fun x => Finsupp.single x (c i)) (Subtype.ext rfl)
end LocalHomeoPullback
variable {Λ}
def rho [CHaus T] [CHaus T'] (φ : C(T', T)) (q : LocalHomeoOver T) : P Λ q ⟶ (push Λ (spc φ)).obj (P Λ (q.pull φ)) :=
  ⟨{ app := fun V => ModuleCat.ofHom
        { toFun := fun f => ⟨fun w => fibreRestrict Λ φ q w.tp
              (f.1 (CPt.over φ (etaleBaseChangeFst (spc φ) V.unop) (etaleBaseChange_isPullback (spc φ) V.unop).w w)),
              LocalHomeoPullback.good_rho Λ φ q f.1 f.2⟩
          map_add' := fun f g => Subtype.ext (funext fun w => (fibreRestrict Λ φ q w.tp).map_add _ _)
          map_smul' := fun r f => Subtype.ext (funext fun w => (fibreRestrict Λ φ q w.tp).map_smul r _) }
     naturality := fun V V' a => by
        ext f
        apply Subtype.ext
        funext w
        show fibreRestrict Λ φ q w.tp (f.1 (CPt.map a.unop (CPt.over φ _ _ w))) =
          fibreRestrict Λ φ q (CPt.map ((bcE (spc φ)).map a.unop) w).tp (f.1 (CPt.over φ _ _ (CPt.map ((bcE (spc φ)).map a.unop) w)))
        rw [CPt.basePoint_map]
        refine congrArg (fun v => fibreRestrict Λ φ q w.tp (f.1 v)) ?_
        apply Subtype.ext
        show (w.1 ≫ etaleBaseChangeFst _ _) ≫ a.unop.left = (w.1 ≫ ((bcE (spc φ)).map a.unop).left) ≫ etaleBaseChangeFst _ _
        rw [Category.assoc, Category.assoc, etaleBaseChange_map_fst] }⟩
def rhoArrow [CHaus T] [CHaus T'] (φ : C(T', T)) (q : LocalHomeoOver T) : DerivedArrowOver (spc φ) 0 (LocalHomeoSheafComplex Λ (q.pull φ)) (LocalHomeoSheafComplex Λ q) :=
  DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (rho φ q))
variable (Λ) in
def StRes : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (φ : C(T', T))
  (q : LocalHomeoOver T), CartesianAtClosedPoints (rhoArrow (Λ := Λ) φ q)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClosedPointProjection
variable {T : Type} [TopologicalSpace T] [CHaus T]

theorem notMem_evalPoint_closedPoint_iff (t : T) (r : C(T, ℂ)) :
    r ∉ ((evalPoint t).base (IsLocalRing.closedPoint ℂ) : PrimeSpectrum C(T, ℂ)).asIdeal ↔ r t ≠ 0 := by
  show r ∉ (PrimeSpectrum.comap _ (IsLocalRing.closedPoint ℂ)).asIdeal ↔ _
  simp [IsLocalRing.closedPoint, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem continuous_basePoint (V : (SpecContinuousFunctions T).Etale) : Continuous fun v : CPt V => v.tp := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro v₀ hv₀
  obtain ⟨r, hr0, hrU⟩ := LocalSectionBumps.exists_bump hU hv₀
  have key : ∀ v : CPt V, ((eh V).base (v.1.base (IsLocalRing.closedPoint ℂ)) : PrimeSpectrum C(T, ℂ)) =
      (evalPoint v.tp).base (IsLocalRing.closedPoint ℂ) := fun v => by
    rw [← v.complexPoint_comp_eq_evalPoint]; rfl
  refine ⟨(fun v : CPt V => v.1.base (IsLocalRing.closedPoint ℂ)) ⁻¹' ((eh V).base ⁻¹'
    {x : PrimeSpectrum C(T, ℂ) | r ∉ x.asIdeal}), fun v hv => hrU _ ?_, ?_, ?_⟩
  · have : r ∉ ((eh V).base (v.1.base (IsLocalRing.closedPoint ℂ)) : PrimeSpectrum C(T, ℂ)).asIdeal := hv
    rwa [key, notMem_evalPoint_closedPoint_iff] at this
  · exact continuous_induced_dom.isOpen_preimage _ (((eh V).base.hom.continuous).isOpen_preimage _
      (PrimeSpectrum.isOpen_basicOpen (a := r)))
  · show r ∉ ((eh V).base (v₀.1.base (IsLocalRing.closedPoint ℂ)) : PrimeSpectrum C(T, ℂ)).asIdeal
    rw [key, notMem_evalPoint_closedPoint_iff]; exact hr0

end ClosedPointProjection
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace SheafMapAdditivity
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem ofD₀_comp {K L M : D Λ X} (a : K ⟶ L) (b : L ⟶ M) :
    (DerivedArrowOver.ofD₀ b).comp (DerivedArrowOver.ofD₀ a) (𝟙 X) 0 (by simp) = DerivedArrowOver.ofD₀ (a ≫ b) := by
  unfold DerivedArrowOver.ofD₀
  rw [DerivedArrowOver.ofD_comp]
  congr 1
  simp [ShiftedHom.mk₀_comp_mk₀]

theorem ofD₀_add {K L : D Λ X} (a b : K ⟶ L) : DerivedArrowOver.ofD₀ (a + b) = DerivedArrowOver.ofD₀ a + DerivedArrowOver.ofD₀ b := by
  unfold DerivedArrowOver.ofD₀
  rw [← DerivedArrowOver.ofD_add']
  congr 1
  simp [ShiftedHom.mk₀_add]

theorem id_act {K : D Λ X} (c : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act c n = c := by
  apply DerivedArrowOver.act_inj (𝟙 X)
  rw [DerivedArrowOver.act_comp_u, DerivedArrowOver.id_comp, DerivedArrowOver.u, DerivedArrowOver.cst_id, DerivedArrowOver.comp_id]

abbrev shA {F G : Sh Λ X} (a : F ⟶ G) (m : ℤ) : EtaleHypercohomology ((singleTerm₂ Λ X).obj F) m →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ X).obj G) m :=
  (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).actLinearMap m m

theorem sheafCohomologyMap_apply {F G : Sh Λ X} (a : F ⟶ G) (m : ℤ) (c) : shA a m c = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).act c m := rfl

theorem sheafCohomologyMap_comp {F G H : Sh Λ X} (a : F ⟶ G) (b : G ⟶ H) (m : ℤ) (c) :
    shA (a ≫ b) m c = shA b m (shA a m c) := by
  rw [sheafCohomologyMap_apply, sheafCohomologyMap_apply, sheafCohomologyMap_apply, DerivedArrowOver.act_act (a := m) (b := m) (d := 0) _ _ _ (Category.comp_id _) (by omega) (by omega) (by omega), ofD₀_comp,
    CategoryTheory.Functor.map_comp]

theorem sheafCohomologyMap_id (F : Sh Λ X) (m : ℤ) (c) : shA (𝟙 F) m c = c := by
  rw [sheafCohomologyMap_apply, CategoryTheory.Functor.map_id]
  exact id_act c

theorem sheafCohomologyMap_add {F G : Sh Λ X} (a b : F ⟶ G) (m : ℤ) : shA (a + b) m = shA a m + shA b m := by
  ext c
  rw [LinearMap.add_apply, sheafCohomologyMap_apply, sheafCohomologyMap_apply, sheafCohomologyMap_apply, Functor.map_add, ofD₀_add, DerivedArrowOver.add_act]

theorem sheafCohomologyMap_zero (F G : Sh Λ X) (m : ℤ) : shA (0 : F ⟶ G) m = 0 := by
  have h := sheafCohomologyMap_add (0 : F ⟶ G) 0 m
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

def cohomologyActionAddHom (F G : Sh Λ X) (m : ℤ) : (F ⟶ G) →+ (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) m →ₗ[Λ] EtaleHypercohomology ((singleTerm₂ Λ X).obj G) m) :=
  AddMonoidHom.mk' (fun a => shA a m) fun a b => sheafCohomologyMap_add a b m

theorem sheafCohomologyMap_sum {F G : Sh Λ X} {ι : Type} (s : Finset ι) (a : ι → (F ⟶ G)) (m : ℤ) :
    shA (∑ i ∈ s, a i) m = ∑ i ∈ s, shA (a i) m :=
  map_sum (cohomologyActionAddHom F G m) a s

end SheafMapAdditivity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace FinsuppComapSingle
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

theorem comap_single_of_not_mem {α β : Type} (c : α → β) (hc : Function.Injective c) {e : β}
    (he : e ∉ Set.range c) (a : Λ) : Finsupp.comapDomain c (Finsupp.single e a) hc.injOn = 0 := by
  ext y
  simp only [Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply]
  exact Finsupp.single_eq_of_ne (fun h => he ⟨y, h⟩)

theorem comap_single_of_mem {α β : Type} [Nonempty α] (c : α → β) (hc : Function.Injective c) {e : β}
    (he : e ∈ Set.range c) (a : Λ) :
    Finsupp.comapDomain c (Finsupp.single e a) hc.injOn = Finsupp.single (Function.invFun c e) a := by
  have h := Function.invFun_eq he
  conv_lhs => rw [← h]
  exact Finsupp.comapDomain_single c (Function.invFun c e) a hc.injOn

open scoped Classical in
theorem good_comap {q q' : LocalHomeoOver T} (c : q'.E → q.E) (hc : IsOpenEmbedding c) (hcl : IsClosed (Set.range c))
    (hq : ∀ x, q.q (c x) = q'.q x) (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)) (hf : Good Λ q f) :
    Good Λ q' (Finsupp.lcomapDomain (M := Λ) (R := Λ) c hc.injective ∘ f) := by
  intro v₀
  obtain ⟨O, U, n, σ, a, hO, hv, hU, hOU, hσ, he⟩ := hf v₀
  by_cases hne : Nonempty q'.E
  swap
  · refine ⟨O, U, 0, Fin.elim0, Fin.elim0, hO, hv, hU, hOU, fun i => i.elim0, fun v _ => ?_⟩
    ext y
    exact (hne ⟨y⟩).elim
  let K : Finset (Fin n) := Finset.univ.filter fun k => σ k v₀.tp ∈ Set.range c
  let S : Fin n → Set q.E := fun k => if k ∈ K then Set.range c else (Set.range c)ᶜ
  have hS : ∀ k, IsOpen (S k) := fun k => by
    by_cases h : k ∈ K
    · simp only [S, if_pos h]; exact hc.isOpen_range
    · simp only [S, if_neg h]; exact hcl.isOpen_compl
  let U' : Set T := U ∩ ⋂ k, U ∩ σ k ⁻¹' S k
  have hU' : IsOpen U' :=
    hU.inter (isOpen_iInter_of_finite fun k => (hσ k).1.isOpen_inter_preimage hU (hS k))
  have hmem : ∀ s ∈ U', ∀ k, (σ k s ∈ Set.range c ↔ k ∈ K) := fun s hs k => by
    have h := (Set.mem_iInter.1 hs.2 k).2
    by_cases hk : k ∈ K
    · simp only [S, if_pos hk] at h; exact ⟨fun _ => hk, fun _ => h⟩
    · simp only [S, if_neg hk] at h; exact ⟨fun h' => absurd h' h, fun h' => absurd h' hk⟩
  have ht₀ : v₀.tp ∈ U' := ⟨hOU v₀ hv, Set.mem_iInter.2 fun k => ⟨hOU v₀ hv, by
    by_cases hk : k ∈ K
    · simp only [S, if_pos hk]; exact (Finset.mem_filter.1 hk).2
    · simp only [S, if_neg hk]; exact fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩⟩
  let e : Fin K.card ≃ K := K.equivFin.symm
  let σ' : Fin K.card → T → q'.E := fun j => Function.invFun c ∘ σ (e j)
  have hcσ : ∀ j, ∀ s ∈ U', c (σ' j s) = σ (e j) s := fun j s hs =>
    Function.invFun_eq ((hmem s hs _).2 (e j).2)
  refine ⟨O ∩ (fun v : CPt V => v.tp) ⁻¹' U', U', K.card, σ', fun j => a (e j),
    hO.inter (hU'.preimage (ClosedPointProjection.continuous_basePoint V)), ⟨hv, ht₀⟩, hU', fun v h => h.2, fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [hc.isInducing.continuousOn_iff]
    exact ((hσ (e j)).1.mono fun s hs => hs.1).congr fun s hs => hcσ j s hs
  · intro s hs
    rw [← hq, hcσ j s hs, (hσ _).2 s hs.1]
  · intro v hv'
    have hs : v.tp ∈ U' := hv'.2
    simp only [Function.comp_apply, he v hv'.1, map_sum]
    rw [show (∑ k, (Finsupp.lcomapDomain (M := Λ) (R := Λ) c hc.injective) (Finsupp.single (σ k v.tp) (a k))) =
        ∑ k, if k ∈ K then Finsupp.single (Function.invFun c (σ k v.tp)) (a k) else 0 from
      Finset.sum_congr rfl fun k _ => by
        by_cases hk : k ∈ K
        · rw [if_pos hk]; exact comap_single_of_mem c hc.injective ((hmem _ hs k).2 hk) _
        · rw [if_neg hk]; exact comap_single_of_not_mem c hc.injective (fun h => hk ((hmem _ hs k).1 h)) _]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp e fun k : K => Finsupp.single (Function.invFun c (σ k v.tp)) (a k)).symm

end FinsuppComapSingle
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace PointwiseMapSums
open SheafMapAdditivity FinsuppComapSingle
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

variable (Λ) in
def GMs (q q' : LocalHomeoOver T) : Submodule Λ ((q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)) where
  carrier := {F | ∀ (V : (SpecContinuousFunctions T).Etale) (f : CPt V → (q.E →₀ Λ)), Good Λ q f → Good Λ q' (F ∘ f)}
  zero_mem' V f _ := (goodSub Λ q' V).zero_mem
  add_mem' {F F'} h h' V f hf := (goodSub Λ q' V).add_mem (h V f hf) (h' V f hf)
  smul_mem' r F h V f hf := (goodSub Λ q' V).smul_mem r (h V f hf)

def pointwiseHomAddMonoidHom (q q' : LocalHomeoOver T) : GMs Λ q q' →+ (P Λ q ⟶ P Λ q') :=
  AddMonoidHom.mk' (fun F => pHom F.1 F.2) fun _ _ => rfl

theorem pHom_sum {q q' : LocalHomeoOver T} {κ : Type} (s : Finset κ) (F : κ → GMs Λ q q') :
    ∑ k ∈ s, pHom (F k).1 (F k).2 = pHom (∑ k ∈ s, F k).1 (∑ k ∈ s, F k).2 :=
  (map_sum (pointwiseHomAddMonoidHom q q') F s).symm

theorem pHom_id (q : LocalHomeoOver T) (h) : pHom (LinearMap.id : (q.E →₀ Λ) →ₗ[Λ] _) h = 𝟙 (P Λ q) := rfl

theorem pHom_congr {q q' : LocalHomeoOver T} {F F' : (q.E →₀ Λ) →ₗ[Λ] (q'.E →₀ Λ)} (e : F = F') (hF hF') :
    pHom F hF = pHom F' hF' := by subst e; rfl

theorem freeSheafPushforward_comp {q q' q'' : LocalHomeoOver T} (c : q'.E → q.E) (hc : Continuous c) (hq : ∀ x, q.q (c x) = q'.q x)
    (c' : q''.E → q'.E) (hc' : Continuous c') (hq' : ∀ x, q'.q (c' x) = q''.q x) :
    freeSheafPushforward (Λ := Λ) c' hc' hq' ≫ freeSheafPushforward c hc hq = freeSheafPushforward (c ∘ c') (hc.comp hc') (fun x => (hq _).trans (hq' x)) := by
  have e : freeSheafPushforward (Λ := Λ) c' hc' hq' ≫ freeSheafPushforward c hc hq = pHom (Finsupp.lmapDomain Λ Λ c ∘ₗ Finsupp.lmapDomain Λ Λ c')
      (fun V f hf => good_mapDomain c hc hq V _ (good_mapDomain c' hc' hq' V f hf)) := rfl
  rw [e]
  exact pHom_congr (Finsupp.lmapDomain_comp _ _ _ _).symm _ _

theorem freeSheafPushforward_id (q : LocalHomeoOver T) : freeSheafPushforward (Λ := Λ) (q := q) (q' := q) id continuous_id (fun _ => rfl) = 𝟙 _ := by
  refine (pHom_congr ?_ _ (fun V f hf => hf)).trans (pHom_id q _)
  exact Finsupp.lmapDomain_id _ _

variable {ι : Type} (q : ι → LocalHomeoOver T)

variable (Λ) in
def inc (i : ι) : P Λ (q i) ⟶ P Λ (LocalHomeoOver.sigma q) :=
  freeSheafPushforward (fun x : (q i).E => (⟨i, x⟩ : Σ i, (q i).E)) (continuous_sigmaMk (σ := fun i => (q i).E)) fun _ => rfl

abbrev sk (i : ι) : (q i).E → (LocalHomeoOver.sigma q).E := @Sigma.mk ι (fun i => (q i).E) i

theorem sk_inj (i : ι) : Function.Injective (sk q i) := sigma_mk_injective

def rs (i : ι) : ((LocalHomeoOver.sigma q).E →₀ Λ) →ₗ[Λ] ((q i).E →₀ Λ) :=
  Finsupp.lcomapDomain (M := Λ) (R := Λ) (sk q i) (sk_inj q i)

theorem restriction_good (i : ι) : rs (Λ := Λ) q i ∈ GMs Λ (LocalHomeoOver.sigma q) (q i) := fun V f hf =>
  good_comap (q := LocalHomeoOver.sigma q) (q' := q i) (sk q i)
    (IsOpenEmbedding.sigmaMk (σ := fun i => (q i).E))
    (isClopen_range_sigmaMk (X := fun i => (q i).E)).isClosed (fun _ => rfl) V f hf

variable (Λ) in
def prj (i : ι) : P Λ (LocalHomeoOver.sigma q) ⟶ P Λ (q i) := pHom (rs q i) (restriction_good q i)

theorem inc_prj_self (i : ι) : inc Λ q i ≫ prj Λ q i = 𝟙 _ := by
  show pHom (rs q i ∘ₗ Finsupp.lmapDomain Λ Λ (sk q i))
    (fun V f hf => restriction_good q i V _ (good_mapDomain (sk q i) continuous_sigmaMk (fun _ => rfl) V f hf)) = _
  refine (pHom_congr (F' := (LinearMap.id : ((q i).E →₀ Λ) →ₗ[Λ] _)) ?_ _ (fun V f hf => hf)).trans (pHom_id (q i) _)
  ext x y
  simp [rs, Finsupp.lcomapDomain, Finsupp.mapDomain_apply_of_injective (sk_inj q i)]

theorem inc_prj_ne {i j : ι} (h : i ≠ j) : inc Λ q j ≫ prj Λ q i = 0 := by
  show pHom (rs q i ∘ₗ Finsupp.lmapDomain Λ Λ (sk q j))
    (fun V f hf => restriction_good q i V _ (good_mapDomain (sk q j) continuous_sigmaMk (fun _ => rfl) V f hf)) = _
  refine (pHom_congr (F' := (0 : ((q j).E →₀ Λ) →ₗ[Λ] ((q i).E →₀ Λ))) ?_ _
    (fun V f hf => (GMs Λ (q j) (q i)).zero_mem V f hf)).trans (pointwiseHomAddMonoidHom (q j) (q i)).map_zero
  ext x y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply, rs,
    Finsupp.lcomapDomain, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.comapDomain_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨z, hz⟩; exact h (congrArg Sigma.fst hz).symm)

theorem sum_prj_inc [Fintype ι] : ∑ i, prj Λ q i ≫ inc Λ q i = 𝟙 _ := by
  let G : ι → GMs Λ (LocalHomeoOver.sigma q) (LocalHomeoOver.sigma q) := fun i =>
    ⟨Finsupp.lmapDomain Λ Λ (sk q i) ∘ₗ rs q i, fun V f hf =>
      good_mapDomain (sk q i) continuous_sigmaMk (fun _ => rfl) V _ (restriction_good q i V f hf)⟩
  refine (pHom_sum Finset.univ G).trans ((pHom_congr (F' := (LinearMap.id : ((LocalHomeoOver.sigma q).E →₀ Λ) →ₗ[Λ] _)) ?_ _
    (fun V f hf => hf)).trans (pHom_id _ _))
  refine LinearMap.ext fun x => Finsupp.ext fun ⟨j, y⟩ => ?_
  rw [Submodule.coe_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp [G, rs, Finsupp.lcomapDomain, Finsupp.mapDomain_apply_of_injective (sk_inj q j)]
  · intro i _ hij
    simp only [G, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨z, hz⟩; exact hij (congrArg Sigma.fst hz))
  · simp

variable (Λ) in
def psi [Fintype ι] [DecidableEq ι] (m : ℤ) :
    EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m →ₗ[Λ] DirectSum ι fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m :=
  ∑ i, DirectSum.lof Λ ι (fun i => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q i)) m) i ∘ₗ shA (prj Λ q i) m

theorem sum_fin [Fintype ι] [DecidableEq ι] (m : ℤ) :
    Function.Bijective (DirectSum.toModule Λ ι (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m) fun i => shA (inc Λ q i) m) := by
  refine Function.bijective_iff_has_inverse.2 ⟨psi Λ q m, fun x => ?_, fun c => ?_⟩
  · suffices h : psi Λ q m ∘ₗ DirectSum.toModule Λ ι (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) m) (fun i => shA (inc Λ q i) m) =
        LinearMap.id from LinearMap.congr_fun h x
    refine DirectSum.linearMap_ext Λ fun j => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_comp, psi, LinearMap.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [← sheafCohomologyMap_comp, inc_prj_self, sheafCohomologyMap_id]
    · intro i _ hij
      rw [← sheafCohomologyMap_comp, inc_prj_ne q hij, sheafCohomologyMap_zero, LinearMap.zero_apply, map_zero]
    · simp
  · simp only [psi, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, DirectSum.toModule_lof]
    simp_rw [← sheafCohomologyMap_comp]
    rw [← LinearMap.sum_apply, ← sheafCohomologyMap_sum, sum_prj_inc, sheafCohomologyMap_id]

end PointwiseMapSums
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
abbrev Cube (n : ℕ) : Type := Fin n → Set.Icc (-1 : ℝ) 1
instance (n : ℕ) : CHaus (Cube n) := {}
abbrev openCubeLocalHomeo (n : ℕ) : LocalHomeoOver (Cube n) :=
  ⟨Fin n → Set.Ioo (-1 : ℝ) 1, fun x i => ⟨x i, Set.Ioo_subset_Icc_self (x i).2⟩,
    (Topology.IsOpenEmbedding.piMap fun _ => Topology.IsOpenEmbedding.inclusion Set.Ioo_subset_Icc_self
      (isOpen_Ioo.preimage continuous_subtype_val)).isLocalHomeomorph⟩
abbrev onePointLocalHomeo (D : Type) [TopologicalSpace D] : LocalHomeoOver (OnePoint D) :=
  ⟨D, (↑), OnePoint.isOpenEmbedding_coe.isLocalHomeomorph⟩
namespace OnePointTwistAction
theorem compactHausdorff_onePoint {n : ℕ} {D : Type} [TopologicalSpace D] (e : D ≃ₜ (Fin n → ℝ)) : CHaus (OnePoint D) := by
  have : T2Space D := e.isEmbedding.t2Space
  have : LocallyCompactSpace D := e.isOpenEmbedding.locallyCompactSpace
  exact {}
end OnePointTwistAction
section act
variable {D H : Type} [TopologicalSpace D] [Group H] [MulAction H D] [ContinuousConstSMul H D]
abbrev twistLocalHomeo (g : H) : LocalHomeoOver (OnePoint D) :=
  ⟨D, fun x => ((g⁻¹ • x : D) : OnePoint D),
    OnePoint.isOpenEmbedding_coe.isLocalHomeomorph.comp (Homeomorph.smul g⁻¹).isLocalHomeomorph⟩
def plusAct (g : H) : C(OnePoint D, OnePoint D) :=
  ⟨OnePoint.map fun x : D => g • x, (Homeomorph.smul g).onePointCongr.continuous⟩
namespace OnePointTwistAction
theorem plusAct_coe (g : H) (x : D) : plusAct g (x : OnePoint D) = ((g • x : D) : OnePoint D) := rfl
theorem twist_q (g : H) (x : D) : plusAct g ((twistLocalHomeo g).q x) = (x : OnePoint D) := by
  show plusAct g ((g⁻¹ • x : D) : OnePoint D) = _
  rw [plusAct_coe, smul_inv_smul]
theorem twist_loc (g : H) : IsLocalHomeomorph (plusAct g ∘ (twistLocalHomeo (D := D) g).q) := by
  have : plusAct g ∘ (twistLocalHomeo (D := D) g).q = fun x : D => (x : OnePoint D) := funext (twist_q g)
  rw [this]; exact OnePoint.isOpenEmbedding_coe.isLocalHomeomorph
end OnePointTwistAction
end act
variable (Λ : Type) [CommRing Λ]
def StProj : Prop := ∀ (T T' : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T'] (p : C(T', T)),
  (∀ t, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CHaus Y) (_ : ConnectedSpace Y) (ι : C(Y, T')) (φ : C(Y, ℝ)),
    Function.Injective ι ∧ Set.range ι = p ⁻¹' {t} ∧ Function.Injective φ) → AcycMap Λ (spc p)
def StCube : Prop := ∀ n : ℕ, (∀ m : ℤ, m ≠ n → Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (openCubeLocalHomeo n)) m)) ∧
  ∃ ω : EtaleHypercohomology (LocalHomeoSheafComplex Λ (openCubeLocalHomeo n)) n, ∀ c, ∃! r : Λ, c = r • ω
def HomotopyInvariance : Prop := ∀ (n : ℕ) (D : Type) [TopologicalSpace D] [CHaus (OnePoint D)] (_ : D ≃ₜ (Fin n → ℝ)) (H : Type)
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H D] [ContinuousSMul H D] (g : H), Joined 1 g →
  ∀ (m : ℤ) (c : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) m),
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := onePointLocalHomeo D) (q' := twistLocalHomeo g) (fun x : D => (g⁻¹ • x : D)) (continuous_const_smul _)
      fun _ => rfl))).act
    ((iotaArrow (plusAct g) (twistLocalHomeo g) (OnePointTwistAction.twist_loc g)).act
      ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map (freeSheafPushforward (q := (twistLocalHomeo g).push (plusAct g) (OnePointTwistAction.twist_loc g)) (q' := onePointLocalHomeo D) (id : D → D)
        continuous_id fun x => OnePointTwistAction.twist_q g x))).act c m) m) m = c
def StModel : Prop := ∀ (n : ℕ) (D : Type) [TopologicalSpace D] [CHaus (OnePoint D)] (_ : D ≃ₜ (Fin n → ℝ)),
  (∀ m : ℤ, m ≠ n → Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) m)) ∧
  ∃ o₀ : EtaleHypercohomology (LocalHomeoSheafComplex Λ (onePointLocalHomeo D)) n, ∀ c, ∃! r : Λ, c = r • o₀
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology Filter
open scoped unitInterval OnePoint
noncomputable section
namespace UniformisedCohomology
set_option linter.unusedSectionVars false
variable {D H : Type} [TopologicalSpace D] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H D]
  [ContinuousSMul H D]
namespace OnePointHomotopy
theorem plusAct_infty (h : H) : plusAct h (∞ : OnePoint D) = ∞ := rfl
theorem plusAct_eq (h : H) (y : OnePoint D) (x : D) (e : plusAct h y = (x : OnePoint D)) :
    y = ((h⁻¹ • x : D) : OnePoint D) := by
  induction y using OnePoint.rec with
  | infty => exact absurd e (OnePoint.infty_ne_coe x)
  | coe z =>
    have e' : h • z = x := OnePoint.coe_injective e
    rw [← e', inv_smul_smul]
theorem plusAct_inj (h : H) : Function.Injective (plusAct h : C(OnePoint D, OnePoint D)) := by
  intro a b e
  induction b using OnePoint.rec with
  | infty =>
    induction a using OnePoint.rec with
    | infty => rfl
    | coe z => exact absurd e (OnePoint.coe_ne_infty _)
  | coe z =>
    have := plusAct_eq h a (h • z) e
    rw [this, inv_smul_smul]
theorem plusAct_one : plusAct (1 : H) = ContinuousMap.id (OnePoint D) := by
  ext y
  induction y using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg _ (one_smul H z)
def onePointHomotopyFun (f : C(I, H)) (p : I × OnePoint D) : OnePoint D := plusAct (f p.1) p.2
theorem onePointHomotopyFun_cont [T2Space D] (f : C(I, H)) : Continuous (onePointHomotopyFun (D := D) f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  induction y using OnePoint.rec with
  | infty =>
    show Tendsto (onePointHomotopyFun f) (𝓝 (t, ∞)) (𝓝 ∞)
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
    let K' : Set D := (fun p : H × D => p.1⁻¹ • p.2) '' (Set.range f ×ˢ s)
    have hK : IsCompact K' := ((isCompact_range f.continuous).prod hs.2).image
      ((continuous_inv.comp continuous_fst).smul continuous_snd)
    have hU : IsOpen ((↑) '' K' : Set (OnePoint D))ᶜ := OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩
    have hmem : ((↑) '' K' : Set (OnePoint D))ᶜ ∈ 𝓝 (∞ : OnePoint D) :=
      hU.mem_nhds (by simp)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (x := ((t, ∞) : I × OnePoint D)) hmem]
    rintro ⟨t', y⟩ hy
    induction y using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      refine Or.inl ⟨f t' • x, fun hs' => hy ⟨x, ⟨(f t', f t' • x), ⟨⟨t', rfl⟩, hs'⟩, ?_⟩, rfl⟩, rfl⟩
      exact inv_smul_smul _ _
  | coe x =>
    have e : IsOpenEmbedding (Prod.map id (↑) : I × D → I × OnePoint D) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have h : Continuous (onePointHomotopyFun f ∘ Prod.map id (↑) : I × D → OnePoint D) :=
      OnePoint.continuous_coe.comp ((f.continuous.comp continuous_fst).smul continuous_snd)
    exact (e.continuousAt_iff (x := (t, x))).1 h.continuousAt
end OnePointHomotopy
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace SectionGraphClosure
instance compactHausdorff_prod {A B : Type} [TopologicalSpace A] [CHaus A] [TopologicalSpace B] [CHaus B] : CHaus (A × B) := {}
variable {D T : Type} [TopologicalSpace D] [TopologicalSpace T]
def sectionGraph (s : D → T) : Set (T × OnePoint D) := Set.range fun x => (s x, (x : OnePoint D))
theorem mem_closure_gr [T2Space T] {s : D → T} (hs : Continuous s) {t : T} {x : D}
    (h : (t, (x : OnePoint D)) ∈ closure (sectionGraph s)) : t = s x := by
  by_contra hne
  obtain ⟨U, V, hU, hV, htU, hxV, hUV⟩ := t2_separation hne
  have hW : IsOpen (((↑) : D → OnePoint D) '' (s ⁻¹' V)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hV.preimage hs)
  obtain ⟨p, ⟨hpU, hpW⟩, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.1 h _
    ((hU.prod hW).mem_nhds ⟨htU, ⟨x, hxV, rfl⟩⟩)
  obtain ⟨z, hz, hzy⟩ := hpW
  have : z = y := OnePoint.coe_injective hzy
  subst this
  exact Set.disjoint_left.1 hUV hpU hz
end SectionGraphClosure
variable {D T : Type} [TopologicalSpace D] [TopologicalSpace T]
abbrev GraphClosureSpace (s : D → T) : Type := closure (SectionGraphClosure.sectionGraph s)
instance [CHaus T] [CHaus (OnePoint D)] (s : D → T) : CHaus (GraphClosureSpace s) := CHaus.closed isClosed_closure
def gamMap (s : D → T) (x : D) : GraphClosureSpace s := ⟨(s x, (x : OnePoint D)), subset_closure ⟨x, rfl⟩⟩
def gamFst (s : D → T) : C(GraphClosureSpace s, T) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
def gamSnd (s : D → T) : C(GraphClosureSpace s, OnePoint D) := ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩
namespace SectionGraphClosure
theorem gamMap_emb [T2Space T] {s : D → T} (hs : Continuous s) : IsOpenEmbedding (gamMap s) := by
  have hc : Continuous (gamMap s) :=
    Continuous.subtype_mk ((hs.prodMk OnePoint.isOpenEmbedding_coe.continuous)) _
  have hind : IsInducing (gamMap s) :=
    IsInducing.of_comp hc (gamSnd s).continuous OnePoint.isOpenEmbedding_coe.isInducing
  refine ⟨⟨hind, fun x y h => OnePoint.coe_injective (congrArg (fun p : GraphClosureSpace s => p.1.2) h)⟩, ?_⟩
  have : Set.range (gamMap s) = gamSnd s ⁻¹' Set.range ((↑) : D → OnePoint D) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      refine ⟨x, Subtype.ext (Prod.ext ?_ hx)⟩
      have h2 : (p.1.1, (x : OnePoint D)) ∈ closure (sectionGraph s) := by
        have := p.2; rwa [show p.1 = (p.1.1, (x : OnePoint D)) from Prod.ext rfl hx.symm] at this
      exact (mem_closure_gr hs h2).symm
  rw [this]
  exact OnePoint.isOpenEmbedding_coe.isOpen_range.preimage (gamSnd s).continuous
end SectionGraphClosure
def graphClosureLocalHomeo [T2Space T] (s : D → T) (hs : Continuous s) : LocalHomeoOver (GraphClosureSpace s) :=
  ⟨D, gamMap s, (SectionGraphClosure.gamMap_emb hs).isLocalHomeomorph⟩
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
def ResolutionMapFromSheafMaps (Λ : Type) [CommRing Λ] : Prop := ∀ (T T' : Type) [TopologicalSpace T] [TopologicalSpace T'] (n : ℕ)
  (φ : C(T', T)) (X : AcyclicResolutionData Λ T n) (Y : AcyclicResolutionData Λ T' n) (g : AcyclicResolutionData.MapOver Λ φ X Y),
  ∃ (u : ∀ k, (pb Λ (spc φ)).obj (X.P k) ⟶ Y.P k) (α : (pb Λ (spc φ)).obj X.A ⟶ Y.A),
    (∀ k, g.f k = DerivedArrowOver.ofSh (u k)) ∧ g.a = DerivedArrowOver.ofSh α ∧
    (∀ k, (pb Λ (spc φ)).map (X.d k) ≫ u k = u (k + 1) ≫ Y.d k) ∧ (pb Λ (spc φ)).map X.ε ≫ α = u 0 ≫ Y.ε
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
variable (Λ : Type) [CommRing Λ]
def StIsoPt : Prop := ∀ (Y : Type) [TopologicalSpace Y] [CHaus Y] (y : Y), IsOpen ({y} : Set Y) →
  ∀ K : EtaleCohomologyTheory.D Λ (SpecContinuousFunctions Y), Bdd K → (∀ s, s ≠ y → IsZero ((derivedEtalePullback Λ (evalPoint s)).obj K)) → (DerivedArrowOver.cartesianArrow (evalPoint y) K).Acyc
def StVanIso : Prop := ∀ (Y : Type) [TopologicalSpace Y] [CHaus Y] (p : LocalHomeoOver Y), DiscreteTopology p.E →
  (∀ e : p.E, IsOpen ({p.q e} : Set Y)) → ∀ n : ℤ, n ≠ 0 → Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ p) n)
variable {Λ}
def cl {X W : SmallScheme₂} (F : Sh Λ X) (x : W ⟶ X) (V : X.Etale) (e : W ⟶ V.left) (he : e ≫ eh V = x)
    (s : F.obj.obj (op V)) : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) x 0 :=
  PullbackHypercohomologyAlong.res ((etSec F V).symm s) e x he
variable (Λ)
def StH0fib : Prop := ∀ (T Y : Type) [TopologicalSpace T] [CHaus T] [TopologicalSpace Y] [CHaus Y] (t : T) (ψ : C(Y, T))
  (hψ : specStructureMap Y ≫ evalPoint t = spc ψ) (F : Sh Λ (SpecContinuousFunctions T)) (G : Sh Λ (SpecContinuousFunctions Y)) (a : F ⟶ (push Λ (spc ψ)).obj G)
  (c : DerivedArrowOver (specStructureMap Y) 0 ((singleTerm₂ Λ _).obj G) ((derivedEtalePullback Λ (evalPoint t)).obj ((singleTerm₂ Λ _).obj F)))
  (_ : c.comp (DerivedArrowOver.cartesianArrow (evalPoint t) _) (spc ψ) 0 hψ = DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc ψ)).homEquiv _ _).symm a))
  (V : (SpecContinuousFunctions T).Etale) (e : Sp ℂ ⟶ V.left) (he : e ≫ eh V = evalPoint t)
  (hb : (specStructureMap Y ≫ e) ≫ eh V = eh (top (SpecContinuousFunctions Y)) ≫ spc ψ) (s : F.obj.obj (op V)),
  h0Equiv G (c.act (cl F (evalPoint t) V e he s) 0) =
    G.obj.map (etaleBaseChangeLift (spc ψ) (W := top (SpecContinuousFunctions Y)) (specStructureMap Y ≫ e) hb).op (a.hom.app (op V) s)
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace EtaleGlobalSections
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
set_option backward.isDefEq.respectTransparency false in
theorem etSec_top (G : Sh Λ X) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj G) 0) :
    etSec G (top X) ((DerivedArrowOver.cartesianArrow (eh (top X)) ((singleTerm₂ Λ X).obj G)).act y 0) = h0Equiv G y := by
  have h1 : (DerivedArrowOver.cartesianArrow (eh (top X)) ((singleTerm₂ Λ X).obj G)).act y 0 =
      (alpha3b Λ (eh (top X)) G).act ((DerivedArrowOver.ofSh (𝟙 ((pb Λ (eh (top X))).obj G))).act y 0) 0 := by
    rw [DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) (alpha3b Λ (eh (top X)) G) (DerivedArrowOver.ofSh _) y (Category.id_comp _)
      (by omega) (by omega) (by omega), alpha3b_spec]
  rw [h1, etSec_act, h0Equiv_act, LinearEquiv.symm_apply_eq, sigEquiv3b_apply]
  generalize h0Equiv G y = g
  have hu : (etalePullbackPushAdj Λ (eh (top X))).homEquiv _ _ (𝟙 ((pb Λ (eh (top X))).obj G)) = (etalePullbackPushAdj Λ (eh (top X))).unit.app G := by
    simp [Adjunction.homEquiv_unit]
  have hd : (etaleBaseChangeTopIso (eh (top X))).inv = δ3b (top X) :=
    (IsTerminal.isTerminalObj (bcE (eh (top X))) _ (topTerm X)).hom_ext _ _
  rw [hu, pushGlobalSections_hom_app, hd]
  rfl
end EtaleGlobalSections
variable (Λ : Type) [CommRing Λ]
set_option backward.isDefEq.respectTransparency false in
theorem stH0fib : StH0fib Λ := by
  intro T Y _ _ _ _ t ψ hψ F G a c hc V e he hb s
  have hb' : (specStructureMap Y ≫ e) ≫ eh V = spc ψ := by rw [Category.assoc, he, hψ]
  have h2 : (c.comp (DerivedArrowOver.tr ((singleTerm₂ Λ _).obj F) e (eh V) (evalPoint t) he) (specStructureMap Y ≫ e) 0 rfl).comp
      (DerivedArrowOver.cartesianArrow (eh V) ((singleTerm₂ Λ _).obj F)) (spc ψ) 0 hb' =
      DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc ψ)).homEquiv _ _).symm a) := by
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) c _ _ rfl he hb' (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart]
    exact hc
  have h3 : ((DerivedArrowOver.cartesianArrow (eh (top (SpecContinuousFunctions Y))) ((singleTerm₂ Λ _).obj G)).comp
      (c.comp (DerivedArrowOver.tr ((singleTerm₂ Λ _).obj F) e (eh V) (evalPoint t) he) (specStructureMap Y ≫ e) 0 rfl) (specStructureMap Y ≫ e) 0
        (Category.id_comp (specStructureMap Y ≫ e))).comp (DerivedArrowOver.cartesianArrow (eh V) ((singleTerm₂ Λ _).obj F)) (eh (top (SpecContinuousFunctions Y)) ≫ spc ψ) 0 hb =
      (DerivedArrowOver.cartesianArrow (eh (top (SpecContinuousFunctions Y))) ((singleTerm₂ Λ _).obj G)).comp
        (DerivedArrowOver.ofSh (((etalePullbackPushAdj Λ (spc ψ)).homEquiv _ _).symm a)) (eh (top (SpecContinuousFunctions Y)) ≫ spc ψ) 0 := by
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (Category.id_comp (specStructureMap Y ≫ e)) hb' hb
      (by omega) (by omega) (by omega), h2]
  have key := etSec_arrow (((etalePullbackPushAdj Λ (spc ψ)).homEquiv _ _).symm a) (top (SpecContinuousFunctions Y)) V (specStructureMap Y ≫ e) hb _ h3
    ((etSec F V).symm s)
  rw [Equiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    ← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) _ _ _ (Category.id_comp (specStructureMap Y ≫ e)) (by omega) (by omega) (by omega),
    ← DerivedArrowOver.act_act (a := 0) (b := 0) (d := 0) _ _ _ rfl (by omega) (by omega) (by omega),
    EtaleGlobalSections.etSec_top] at key
  exact key
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Topology
noncomputable section
namespace UniformisedCohomology
namespace IsolatedPointVanishing
open SheafMapAdditivity PointwiseMapSums
variable {Λ : Type} [CommRing Λ] {Y : Type} [TopologicalSpace Y]

def isolatedPointLocalHomeo (y : Y) (h : IsOpen ({y} : Set Y)) : LocalHomeoOver Y :=
  ⟨Unit, fun _ => y, by
    refine IsOpenEmbedding.isLocalHomeomorph ?_
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_const
      (fun a b _ => rfl) fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have : (fun _ : Unit => y) '' s = {y} := by
        ext z
        simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, e⟩ => e.symm, fun e => ⟨a, ha, e.symm⟩⟩
      rw [this]; exact h⟩

variable [CHaus Y]

omit [CHaus Y] in
theorem isZero_derivedEtalePullback_of_stalk {s : Sp ℂ ⟶ SpecContinuousFunctions Y} (F : Sh Λ (SpecContinuousFunctions Y)) (h : IsZero ((stalk Λ s).obj F)) :
    IsZero ((derivedEtalePullback Λ s).obj ((singleTerm₂ Λ _).obj F)) :=
  (((singleTerm₂ Λ _).map_isZero ((isZero_pb_iff_isZero_stalk s F).2 h)).of_iso
    (((pb Λ s).mapDerivedCategorySingleFunctor 0).app F))

theorem van_pt (hI : StIsoPt Λ) (y : Y) (h : IsOpen ({y} : Set Y)) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (isolatedPointLocalHomeo y h)) n) := by
  have hA := hI Y y h (LocalHomeoSheafComplex Λ (isolatedPointLocalHomeo y h)) (bounded_single₂ _) fun s hs => isZero_derivedEtalePullback_of_stalk _
    (FreeSheafStalks.stalk_isZero _ (Set.eq_empty_of_forall_notMem fun _ e => hs e.symm))
  have hle := (isLE_iff_subsingleton_HH ((derivedEtalePullback Λ (evalPoint y)).obj (LocalHomeoSheafComplex Λ (isolatedPointLocalHomeo y h))) 0).1 inferInstance
  have hge := (isGE_iff_subsingleton_HH ((derivedEtalePullback Λ (evalPoint y)).obj (LocalHomeoSheafComplex Λ (isolatedPointLocalHomeo y h))) 0).1 inferInstance
  have hs : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint y)).obj (LocalHomeoSheafComplex Λ (isolatedPointLocalHomeo y h))) n) := by
    rcases lt_or_gt_of_ne hn with h' | h'
    · exact hge n h'
    · exact hle n h'
  exact (hA n n (zero_add n)).1.subsingleton

end IsolatedPointVanishing
open IsolatedPointVanishing SheafMapAdditivity PointwiseMapSums in
theorem stVanIso {Λ : Type} [CommRing Λ] (hI : StIsoPt Λ) (hS : StSum Λ) : StVanIso Λ := by
  classical
  intro Y _ _ p hd hp n hn
  let q : p.E → LocalHomeoOver Y := fun e => isolatedPointLocalHomeo (p.q e) (hp e)
  have hs : Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (LocalHomeoOver.sigma q)) n) := by
    have : ∀ e, Subsingleton (EtaleHypercohomology (LocalHomeoSheafComplex Λ (q e)) n) := fun e => van_pt hI _ _ n hn
    have h0 : Subsingleton (DirectSum p.E fun e => EtaleHypercohomology (LocalHomeoSheafComplex Λ (q e)) n) :=
      ⟨fun a b => DFinsupp.ext fun i => Subsingleton.elim _ _⟩
    exact (hS Y p.E q n).2.subsingleton
  have hc : Continuous (Sigma.fst : (LocalHomeoOver.sigma q).E → p.E) := continuous_sigma fun _ => continuous_const
  have hc' : Continuous (fun e : p.E => ((⟨e, ()⟩ : Σ e, (q e).E) : (LocalHomeoOver.sigma q).E)) := continuous_of_discreteTopology
  have e := freeSheafPushforward_comp (Λ := Λ) (q := p) (q' := LocalHomeoOver.sigma q) (q'' := p) Sigma.fst hc (fun _ => rfl)
    (fun e : p.E => ((⟨e, ()⟩ : Σ e, (q e).E) : (LocalHomeoOver.sigma q).E)) hc' (fun _ => rfl)
  refine ⟨fun a b => ?_⟩
  have key : ∀ c : EtaleHypercohomology (LocalHomeoSheafComplex Λ p) n, c = shA (freeSheafPushforward (Λ := Λ) (q := p) (q' := LocalHomeoOver.sigma q) Sigma.fst hc (fun _ => rfl)) n
      (shA (freeSheafPushforward (Λ := Λ) (q := LocalHomeoOver.sigma q) (q' := p) (fun e : p.E => ((⟨e, ()⟩ : Σ e, (q e).E) : (LocalHomeoOver.sigma q).E)) hc'
        (fun _ => rfl)) n c) := fun c => by
    rw [← sheafCohomologyMap_comp, e]
    exact (sheafCohomologyMap_id _ n c).symm.trans (by rw [← freeSheafPushforward_id]; rfl)
  rw [key a, key b, Subsingleton.elim (shA _ n a) (shA _ n b)]
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PointInclusionAcyclicity
variable {Λ : Type} [CommRing Λ]

instance compHaus_unit_type : CHaus Unit := {}
instance compHaus_empty_type : CHaus Empty := {}

theorem isIso_stc_unit : IsIso (specStructureMap Unit) := by
  have := ClassRestrictionGluing.isIso_evalPoint (W := Unit) ()
  have h : evalPoint (T := Unit) () ≫ specStructureMap Unit = 𝟙 _ := evalPoint_comp_structMap ()
  have : IsIso (evalPoint (T := Unit) () ≫ specStructureMap Unit) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left (evalPoint (T := Unit) ()) (specStructureMap Unit)

theorem acyc_of_sub {X Y : SmallScheme₂} {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L)
    (hK : ∀ n, Subsingleton (EtaleHypercohomology K n)) (hL : ∀ n, Subsingleton (EtaleHypercohomology L n)) : φ.Acyc := by
  intro n k _
  have := hK k
  have := hL n
  exact ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, Subsingleton.elim _ _⟩⟩

variable {Y : Type} [TopologicalSpace Y] [CHaus Y]

theorem acyc_const (hAC : TopologicalProperBaseChange Λ) (y : Y) (K : D Λ (SpecContinuousFunctions Y)) (hK : Bdd K)
    (hz : ∀ s, s ≠ y → IsZero ((derivedEtalePullback Λ (evalPoint s)).obj K)) :
    (DerivedArrowOver.cartesianArrow (spc (ContinuousMap.const Unit y)) K).Acyc := by
  refine hAC Y Unit (ContinuousMap.const Unit y) 0 _ K _ (ClassRestrictionGluing.bounded_derivedPullback _ K hK) hK fun t => ?_
  by_cases ht : t = y
  · subst ht
    refine ⟨Unit, inferInstance, inferInstance, ContinuousMap.id Unit, fun _ _ _ => rfl, ?_,
      fun h b hb => ?_⟩
    · ext; simp
    have := isIso_stc_unit
    refine ((DerivedArrowOver.isPush_iff_isCartesianOfDegree b).2 ?_).acyc
    have hc := (DerivedArrowOver.cart_isCartesianOfDegree (spc (ContinuousMap.id Unit)) _).comp
      (DerivedArrowOver.cart_isCartesianOfDegree (spc (ContinuousMap.const Unit t)) K) (fg := specStructureMap Unit ≫ evalPoint t) (k := 0) h (add_zero 0)
    rw [← hb] at hc
    exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ hc (DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) K)
  · refine ⟨Empty, inferInstance, inferInstance, ⟨Empty.elim, continuous_of_const fun e => e.elim⟩,
      fun e => e.elim, ?_, fun h b _ => ?_⟩
    · ext u
      simp only [Set.mem_range, Set.mem_preimage, ContinuousMap.const_apply, Set.mem_singleton_iff]
      exact ⟨fun ⟨e, _⟩ => e.elim, fun hy => (ht hy.symm).elim⟩
    refine acyc_of_sub b (fun n => ClassRestrictionGluing.hypercohomology_empty _ n) fun n => ?_
    have h2 := (shiftFunctor (D Λ (Sp ℂ)) n).map_isZero (hz t ht)
    exact ⟨fun a b => h2.eq_of_tgt a b⟩

end PointInclusionAcyclicity

theorem stIsoPt (Λ : Type) [CommRing Λ] (hAC : TopologicalProperBaseChange Λ) : StIsoPt Λ := by
  intro Y _ _ y _ K hK hz
  have h1 := PointInclusionAcyclicity.acyc_const hAC y K hK hz
  have hw : evalPoint (T := Unit) () ≫ spc (ContinuousMap.const Unit y) = evalPoint y := evc_comp_spc _ ()
  have := ClassRestrictionGluing.isIso_evalPoint (W := Unit) ()
  have h2 : (DerivedArrowOver.tr K (evalPoint (T := Unit) ()) (spc (ContinuousMap.const Unit y)) (evalPoint y) hw).Acyc :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _)).acyc
  rw [← DerivedArrowOver.tr_comp_cart_eq_cart K (evalPoint (T := Unit) ()) (spc (ContinuousMap.const Unit y)) (evalPoint y) hw]
  exact h2.comp h1 _ _

end UniformisedCohomology
end
end
