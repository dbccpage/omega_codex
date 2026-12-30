import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Open

namespace PadicSections.GrothendieckTeichmullerTheory.T

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem umap_mem_Ud (f : C(Y, X)) {a b : Y} {u : PathGroupoidUniversalGroup Y} (h : u ∈ DiscretePathClasses a b) :
    umap f u ∈ DiscretePathClasses (f a) (f b) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p.map f.continuous, by rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]⟩

private theorem inv_mul_mem_discretePathClasses {a b : Y} {u v : PathGroupoidUniversalGroup Y} (hu : u ∈ DiscretePathClasses a b) (hv : v ∈ DiscretePathClasses a b) :
    u⁻¹ * v ∈ DiscretePathClasses a a := by
  obtain ⟨p, rfl⟩ := hu
  obtain ⟨q, rfl⟩ := hv
  refine ⟨q.trans p.symm, ?_⟩
  have h1 : discretePathClass (Path.refl a) = 1 := by
    have h := ucls_path_trans (Path.refl a) (Path.refl a)
    rw [Path.refl_trans_refl] at h
    exact (mul_eq_left.1 h.symm)
  have h2 : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), h1]
  rw [ucls_path_trans, h2]

private theorem completion_map_of {G H : Type} [Group G] [Group H] (φ : G →* H) (g : G) :
    Hat.map φ (Hat.of g) = Hat.of (φ g) := Hat.lift_of _ g

private theorem profinitePathMap_of (f : C(Y, X)) (g : PathGroupoidUniversalGroup Y) :
    profinitePathMap f (Hat.of g) = Hat.of (umap f g) := Hat.lift_of _ g

private theorem LCov_key (hCovD : UniquePathLifting) (hPiHat : PiHat) (hUBas : UBas) (hLEX : P1.CompletionLeftExact)
    (f : C(Y, X)) (hf : IsCoveringMap f) (hfin : ∀ x, (f ⁻¹' {x}).Finite) (a b : Y)
    (hab : f b = f a) (k : G Y) (hk : k ∈ P a b) (h1 : profinitePathMap f k = 1) : a = b ∧ k = 1 := by
  have mY : ∀ u, u ∈ DiscreteFundamentalGroup a ↔ u ∈ DiscretePathClasses a a := fun u => by
    rw [← (hUBas Y).1 a]; rfl
  have mX : ∀ u, u ∈ DiscreteFundamentalGroup (f a) ↔ u ∈ DiscretePathClasses (f a) (f a) := fun u => by
    rw [← (hUBas X).1 (f a)]; rfl
  let φ : DiscreteFundamentalGroup a →* DiscreteFundamentalGroup (f a) := ((umap f).comp (DiscreteFundamentalGroup a).subtype).codRestrict _
    fun u => (mX _).2 (umap_mem_Ud f ((mY _).1 u.2))
  have hφ : ∀ u, (φ u).1 = umap f u.1 := fun _ => rfl
  have D := fun g : DiscreteFundamentalGroup (f a) => hCovD X Y f hf a (f a) g.1 ((mX _).1 g.2)
  have inj : Function.Injective φ := fun u v h => by
    have := (D (φ u)).unique (y₁ := (a, u.1)) (y₂ := (a, v.1)) ⟨rfl, (mY _).1 u.2, rfl⟩
      ⟨rfl, (mY _).1 v.2, by rw [h]; rfl⟩
    exact Subtype.ext (congrArg Prod.snd this)
  have fi : φ.range.FiniteIndex := by
    choose w hw _ using D
    haveI : Finite (f ⁻¹' {f a}) := hfin _
    haveI : Finite (DiscreteFundamentalGroup (f a) ⧸ φ.range) := by
      refine Finite.of_injective
        (fun q : DiscreteFundamentalGroup (f a) ⧸ φ.range => (⟨(w q.out).1, (hw q.out).1⟩ : f ⁻¹' {f a})) ?_
      intro q r h
      have e : (w q.out).1 = (w r.out).1 := congrArg Subtype.val h
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r, QuotientGroup.eq]
      refine ⟨⟨_, (mY _).2 (inv_mul_mem_discretePathClasses (hw q.out).2.1 (e ▸ (hw r.out).2.1))⟩, Subtype.ext ?_⟩
      rw [hφ, map_mul, map_inv, (hw _).2.2, (hw _).2.2]; rfl
    exact Subgroup.finiteIndex_of_finite_quotient
  have Inj := hLEX _ _ φ inj (Or.inl fi)
  have sq : ∀ m, Hat.map (DiscreteFundamentalGroup (f a)).subtype (Hat.map φ m) = profinitePathMap f (Hat.map (DiscreteFundamentalGroup a).subtype m) := by
    refine congrFun (Hat.ext ((Hat.map _).continuous.comp (Hat.map φ).continuous)
      ((profinitePathMap f).continuous.comp (Hat.map _).continuous) fun u => ?_)
    simp only [Function.comp, completion_map_of, profinitePathMap_of]
    rfl
  have e : a = b := by
    obtain ⟨_, γ, -⟩ : (PathClassesBetween a b).Nonempty := closure_nonempty_iff.1 ⟨k, hk⟩
    have hc : umap f (discretePathClass γ) ∈ DiscreteFundamentalGroup (f a) := (mX _).2 (by
      have := umap_mem_Ud f (⟨γ, rfl⟩ : discretePathClass γ ∈ DiscretePathClasses a b)
      rwa [hab] at this)
    have hl : k⁻¹ * cls γ ∈ P a a := P.mul (P.inv hk) (cls_mem γ)
    rw [← (hPiHat Y a).2] at hl
    obtain ⟨m, hm⟩ := hl
    have h2 : Hat.map φ m = Hat.of ⟨_, hc⟩ := (hPiHat X (f a)).1 (by
      rw [sq, hm, map_mul, map_inv, h1, inv_one, one_mul, completion_map_of, cls, profinitePathMap_of]; rfl)
    have h3 : Hat.map φ m ∈ cl (Hat.of '' (φ.range : Set (DiscreteFundamentalGroup (f a)))) := by
      refine Hat.dense.induction_on m ?_ fun u => ?_
      · exact (Subgroup.isClosed_topologicalClosure _).preimage (Hat.map φ).continuous
      · rw [completion_map_of]
        exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨_, ⟨u, rfl⟩, rfl⟩)
    rw [h2, ← Subgroup.mem_comap, ((P1.OPN_holds _).1 _ fi).2.1] at h3
    obtain ⟨u, hu⟩ := h3
    have := (D (φ u)).unique (y₁ := (a, u.1)) (y₂ := (b, discretePathClass γ)) ⟨rfl, (mY _).1 u.2, rfl⟩
      ⟨hab, ⟨γ, rfl⟩, by rw [hu]⟩
    exact congrArg Prod.fst this
  subst e
  refine ⟨rfl, ?_⟩
  rw [← (hPiHat Y a).2] at hk
  obtain ⟨m, rfl⟩ := hk
  rw [← sq] at h1
  have : m = 1 := Inj ((hPiHat X (f a)).1 (by rw [h1, map_one, map_one]))
  rw [this, map_one]
end

theorem covering_profinite_of (hCovD : UniquePathLifting) (hPiHat : PiHat) (hUBas : UBas) (hINJ : P1.CompletionInjectivityTest) (hLEX : P1.CompletionLeftExact) :
    Cov := by
  intro Y X _ _ f hf hfin y x' p hp
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have : P (f y) x' ⊆ ⋃ z ∈ f ⁻¹' {x'}, profinitePathMap f '' P y z := by
      refine P.ind ((hfin x').isClosed_biUnion fun z _ =>
        ((P.compact y z).image (profinitePathMap f).continuous).isClosed) fun γ => ?_
      obtain ⟨⟨z, u⟩, ⟨h1, ⟨δ, h2⟩, h3⟩, -⟩ := hCovD X Y f hf y x' _ ⟨γ, rfl⟩
      refine Set.mem_biUnion (x := z) h1 ⟨cls δ, cls_mem δ, ?_⟩
      rw [cls, profinitePathMap_of, h2, h3, cls]
    obtain ⟨z, hz, g, hg, e⟩ := Set.mem_iUnion₂.1 (this hp)
    exact ⟨(z, g), hz, hg, e⟩
  · rintro ⟨a, g⟩ ⟨b, h⟩ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    obtain ⟨e1, e2⟩ := LCov_key hCovD hPiHat hUBas hLEX f hf hfin a b (k1.trans h1.symm) _
      (P.mul k2 (P.inv h2)) (by rw [map_mul, map_inv, h3, k3, mul_inv_cancel])
    exact Prod.ext e1 (mul_inv_eq_one.1 e2).symm

end PadicSections.GrothendieckTeichmullerTheory.T
