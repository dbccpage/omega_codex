import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses

noncomputable section
open Classical

namespace PadicSections.GrothendieckTeichmullerTheory.R
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem um (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

private theorem pathClass_refl (x : X) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

private theorem pathClass_symm {x y : X} (p : Path x y) : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), pathClass_refl]

private theorem discretePathMap_map_of_comp_eq (f : C(X, Y)) (h : C(X, X)) (e : f.comp h = f) {x y : X} (p : Path x y) :
    umap f (discretePathClass (p.map h.continuous)) = umap f (discretePathClass p) := by
  conv_rhs => rw [← e]
  rw [um, um]; rfl

private theorem hmo {A B : Type} [Group A] [Group B] (f : A →* B) (a : A) :
    Hat.map f (Hat.of a) = Hat.of (f a) := Hat.lift_of _ _

theorem closure_functional_of_finite_covering (hy : Hy) (W : C(X, Y)) (F : C(X, Z)) (hW : IsCoveringMap W) (x : X)
    (hh : ∀ y z, F y = F z → ∃ h : C(X, X), W.comp h = W ∧ F.comp h = F ∧ h y = z)
    (hf : (F '' {y | W y = W x}).Finite) (C : Set (G Y × G Z))
    (hC : ∀ q ∈ C, ∃ (y : X) (p : Path x y), F y = F x ∧ q = (profinitePathMap W (cls p), profinitePathMap F (cls p))) :
    ∀ a b b', (a, b) ∈ closure C → (a, b') ∈ closure C → b = b' := by
  let φ : PathGroupoidUniversalGroup X →* PathGroupoidUniversalGroup Y × PathGroupoidUniversalGroup Z := (umap W).prod (umap F)
  have key : ∀ y z (p : Path x y) (q : Path x z), F y = F z →
      ∃ (w : X) (r : Path x w), F w = F x ∧ (φ (discretePathClass p))⁻¹ * φ (discretePathClass q) = φ (discretePathClass r) := by
    intro y z p q e
    obtain ⟨h, h1, h2, rfl⟩ := hh y z e
    refine ⟨h x, q.trans (p.map h.continuous).symm, DFunLike.congr_fun h2 x, ?_⟩
    rw [ucls_path_trans, pathClass_symm, map_mul, map_inv]
    congr 2
    exact Prod.ext (discretePathMap_map_of_comp_eq W h h1 p).symm (discretePathMap_map_of_comp_eq F h h2 p).symm
  let S0 : Set (PathGroupoidUniversalGroup Y × PathGroupoidUniversalGroup Z) := {q | ∃ (y : X) (p : Path x y), F y = F x ∧ q = φ (discretePathClass p)}
  have k1 : (1 : PathGroupoidUniversalGroup Y × PathGroupoidUniversalGroup Z) ∈ S0 := ⟨x, Path.refl x, rfl, by rw [pathClass_refl, map_one]⟩
  have k2 : ∀ a ∈ S0, ∀ b ∈ S0, a⁻¹ * b ∈ S0 := by
    rintro _ ⟨y, p, e, rfl⟩ _ ⟨z, q, e', rfl⟩
    exact key y z p q (e.trans e'.symm)
  have k3 : ∀ a ∈ S0, a⁻¹ ∈ S0 := fun a ha => by simpa using k2 a ha 1 k1
  let S : Subgroup (PathGroupoidUniversalGroup Y × PathGroupoidUniversalGroup Z) :=
    { carrier := S0, one_mem' := k1, inv_mem' := fun {a} => k3 a
      mul_mem' := fun {a b} ha hb => by simpa using k2 _ (k3 a ha) b hb }
  have hU : ∀ u, u ∈ T.DiscreteFundamentalGroup (W x) ↔ u ∈ T.DiscretePathClasses (W x) (W x) := fun u => by
    rw [← (hy.ta.hUBas Y).1]; rfl
  have hWF : ∀ y, F y = F x → W y = W x := fun y e => by
    obtain ⟨h, h1, -, h3⟩ := hh y x e
    rw [← h3]; exact (DFunLike.congr_fun h1 y).symm
  let f1 : S →* PathGroupoidUniversalGroup Y := (MonoidHom.fst _ _).comp S.subtype
  let f2 : S →* PathGroupoidUniversalGroup Z := (MonoidHom.snd _ _).comp S.subtype
  have m1 : ∀ s, f1 s ∈ T.DiscreteFundamentalGroup (W x) := by
    rintro ⟨_, y, p, e, rfl⟩
    rw [hU]
    have : umap W (discretePathClass p) ∈ T.DiscretePathClasses (W x) (W y) := ⟨_, (um W p).symm⟩
    rwa [hWF y e] at this
  let f := f1.codRestrict _ m1
  have lift := fun u : T.DiscreteFundamentalGroup (W x) => hy.ta.hCovD Y X W hW x (W x) u.1 ((hU _).1 u.2)
  have fi : Function.Injective f := by
    rintro ⟨_, y, p, e, rfl⟩ ⟨_, z, q, e', rfl⟩ h
    have h' : umap W (discretePathClass p) = umap W (discretePathClass q) := congrArg Subtype.val h
    have := (lift (f ⟨_, y, p, e, rfl⟩)).unique (y₁ := (y, discretePathClass p)) (y₂ := (z, discretePathClass q))
      ⟨hWF y e, ⟨p, rfl⟩, rfl⟩ ⟨hWF z e', ⟨q, rfl⟩, h'.symm⟩
    exact Subtype.ext (congrArg φ (congrArg Prod.snd this))
  have fin : f.range.FiniteIndex := by
    choose c hc using fun u => (lift u).exists
    have := hf.to_subtype
    have : Finite (T.DiscreteFundamentalGroup (W x) ⧸ f.range) := by
      refine Finite.of_injective (β := F '' {y | W y = W x})
        (fun q => ⟨F (c q.out).1, _, (hc _).1, rfl⟩) fun u v e => ?_
      obtain ⟨-, ⟨p, hp⟩, h1⟩ := hc u.out
      obtain ⟨-, ⟨q, hq⟩, h2⟩ := hc v.out
      rw [← u.out_eq, ← v.out_eq]
      refine QuotientGroup.eq.2 ⟨⟨_, key _ _ p q (congrArg Subtype.val e)⟩, Subtype.ext ?_⟩
      change (umap W (discretePathClass p))⁻¹ * umap W (discretePathClass q) = (u.out.1)⁻¹ * v.out.1
      rw [hp, hq, h1, h2]
    exact Subgroup.finiteIndex_of_finite_quotient
  have inj := (hy.ta.hPiHat Y (W x)).1.comp (hy.p1.lex _ _ f fi (Or.inl fin))
  let ψ : Hat S → G Y × G Z := fun s =>
    (Hat.map (T.DiscreteFundamentalGroup (W x)).subtype (Hat.map f s), Hat.map f2 s)
  have cψ : Continuous ψ :=
    ((Hat.map _).continuous.comp (Hat.map f).continuous).prodMk (Hat.map f2).continuous
  have sub : closure C ⊆ Set.range ψ := by
    refine closure_minimal (fun q hq => ?_) (isCompact_range cψ).isClosed
    obtain ⟨y, p, e, rfl⟩ := hC q hq
    refine ⟨Hat.of ⟨_, y, p, e, rfl⟩, ?_⟩
    simp only [ψ, hmo, profinitePathMap, cls, Hat.lift_of]
    rfl
  intro a b b' h h'
  obtain ⟨s, hs⟩ := sub h
  obtain ⟨s', hs'⟩ := sub h'
  have : s = s' := inj ((congrArg Prod.fst hs).trans (congrArg Prod.fst hs').symm)
  subst this
  exact congrArg Prod.snd (hs.symm.trans hs')

end PadicSections.GrothendieckTeichmullerTheory.R
