import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClassRestrictionGluing
variable {Λ : Type} [CommRing Λ]

theorem act_zero {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L)
    (h : m + n = k) : φ.act (0 : EtaleHypercohomology L n) k = 0 := (φ.actLinearMap n k h).map_zero

theorem act_eq_zero {X Y : SmallScheme₂} {g : X ⟶ Y} {K₁ K₂ : D Λ X} {L : D Λ Y} (χ : DerivedArrowOver g 0 K₁ L)
    (χ' : DerivedArrowOver g 0 K₂ L) (h' : χ'.IsCartesianOfDegree) {n : ℤ} (c : EtaleHypercohomology L n) (hc : χ'.act c n = 0) : χ.act c n = 0 := by
  obtain ⟨α, hα⟩ := (h'.bij (𝟙 X) g (Category.id_comp g) 0 0 (add_zero 0) K₁).2 χ
  have e := DerivedArrowOver.act_act α χ' c (ef := g) (a := n) (b := n) (d := 0) (Category.id_comp g) (zero_add n)
    (zero_add n) (add_zero 0)
  rw [← hα, ← e, hc, act_zero]

variable {T W V : Type} [TopologicalSpace T] [TopologicalSpace W] [TopologicalSpace V]

abbrev restrictClass (K : D Λ (SpecContinuousFunctions T)) (ψ : C(W, T)) {n : ℤ} (c : EtaleHypercohomology K n) : EtaleHypercohomology ((derivedEtalePullback Λ (spc ψ)).obj K) n :=
  (DerivedArrowOver.cartesianArrow (spc ψ) K).act c n

theorem restrictClass_restrictClass_eq_zero_iff (K : D Λ (SpecContinuousFunctions T)) (ψ : C(W, T)) (α : C(V, W)) {n : ℤ} (c : EtaleHypercohomology K n) :
    restrictClass ((derivedEtalePullback Λ (spc ψ)).obj K) α (restrictClass K ψ c) = 0 ↔ restrictClass K (ψ.comp α) c = 0 := by
  unfold restrictClass
  rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (spc α) _) (DerivedArrowOver.cartesianArrow (spc ψ) K) c (ef := spc (ψ.comp α)) (a := n) (b := n) (d := 0)
    (spc_comp_spc α ψ) (zero_add n) (zero_add n) (add_zero 0)]
  constructor
  · exact act_eq_zero _ _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) c
  · exact act_eq_zero _ _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) c

theorem restrictClass_zero (K : D Λ (SpecContinuousFunctions T)) (ψ : C(W, T)) {n : ℤ} : restrictClass K ψ (0 : EtaleHypercohomology K n) = 0 := act_zero _ _

theorem restrictClass_comp_eq_zero (K : D Λ (SpecContinuousFunctions T)) (ψ : C(W, T)) (g : C(V, W)) (χ : C(V, T)) (hχ : ψ.comp g = χ) {n : ℤ}
    (c : EtaleHypercohomology K n) (h : restrictClass K ψ c = 0) : restrictClass K χ c = 0 := by
  subst hχ; rw [← restrictClass_restrictClass_eq_zero_iff, h]; exact restrictClass_zero _ _

theorem eq_zero_of_restrictClass_id (K : D Λ (SpecContinuousFunctions T)) {n : ℤ} (c : EtaleHypercohomology K n) (h : restrictClass K (ContinuousMap.id T) c = 0) :
    c = 0 := by
  have : IsIso (spc (ContinuousMap.id T)) := by rw [spc_id_eq_id]; infer_instance
  have ha : (DerivedArrowOver.cartesianArrow (spc (ContinuousMap.id T)) K).Acyc :=
    ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)).acyc
  refine (ha n n (zero_add n)).1 ?_
  dsimp only
  rw [act_zero]; exact h

theorem hypercohomology_empty [IsEmpty W] (K : D Λ (SpecContinuousFunctions W)) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  have hs : Subsingleton C(W, ℂ) := ⟨fun f g => ContinuousMap.ext fun w => isEmptyElim w⟩
  have hz : IsZero K := isZero_of_small K fun x _ => by
    exfalso
    exact (show PrimeSpectrum C(W, ℂ) from x.pt).isPrime.ne_top (Subsingleton.elim _ _)
  have h2 : IsZero ((shiftFunctor (D Λ (SpecContinuousFunctions W)) n).obj K) := (shiftFunctor _ n).map_isZero hz
  exact ⟨fun a b => h2.eq_of_tgt a b⟩

theorem isIso_evalPoint [Subsingleton W] (w : W) : IsIso (evalPoint w) := by
  have hb : Function.Bijective (ContinuousMap.evalAlgHom ℂ ℂ w).toRingHom := by
    refine ⟨fun f g h => ContinuousMap.ext fun x => ?_, fun z => ⟨ContinuousMap.const W z, rfl⟩⟩
    rw [Subsingleton.elim x w]; exact h
  have : IsIso (CommRingCat.ofHom (ContinuousMap.evalAlgHom ℂ ℂ w).toRingHom) :=
    (RingEquiv.ofBijective _ hb).toCommRingCatIso.isIso_hom
  unfold evalPoint specMapOfRingHom₂; infer_instance

theorem cohomologicalDimLE_zero_of_subsingleton [Subsingleton W] : CohomologicalDimLE W Λ 0 := by
  intro F n hn
  rcases isEmpty_or_nonempty W with hW | hW
  · exact hypercohomology_empty _ n
  obtain ⟨w⟩ := hW
  have := isIso_evalPoint w
  have ha : (DerivedArrowOver.cartesianArrow (evalPoint w) ((singleTerm₂ Λ _).obj F)).Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)).acyc
  have hs := (isLE_iff_hypercohomology ((derivedEtalePullback Λ (evalPoint w)).obj ((singleTerm₂ Λ _).obj F)) 0).1 inferInstance n (by exact_mod_cast hn)
  exact ⟨fun a b => (ha n n (zero_add n)).1 (Subsingleton.elim _ _)⟩

theorem bounded_derivedPullback {X Y : SmallScheme₂} (f : X ⟶ Y) (K : D Λ Y) (hK : Bdd K) : Bdd ((derivedEtalePullback Λ f).obj K) :=
  (DerivedArrowOver.cart_isCartesianOfDegree f K).bdd hK

theorem restrictClass_eq_zero_of_cohDim_lt (K : D Λ (SpecContinuousFunctions T)) [K.IsLE 0] (hK : Bdd K) (ψ : C(W, T)) {k : ℕ} (hW : CohomologicalDimLE W Λ k) {n : ℤ}
    (hn : (k : ℤ) < n) (c : EtaleHypercohomology K n) : restrictClass K ψ c = 0 :=
  (subsingleton_HH_of_sheaf_vanishing (k : ℤ) (fun F m hm => hW F m hm) _ (bounded_derivedPullback _ K hK) 0 n (by omega)).elim _ _

variable [CHaus T]

theorem glue (hMV : ClosedMayerVietoris Λ) (A B : Set T) (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = Set.univ)
    (K : D Λ (SpecContinuousFunctions T)) (hK : Bdd K) {m : ℤ} (c : EtaleHypercohomology K (m + 1)) (ha : restrictClass K (incl A) c = 0)
    (hb : restrictClass K (incl B) c = 0) (hW : Subsingleton (PullbackHypercohomologyAlong K (spc (incl (A ∩ B))) m)) : c = 0 := by
  have := CHaus.closed hA; have := CHaus.closed hB; have := CHaus.closed (hA.inter hB)
  obtain ⟨η, hη⟩ := hMV T A B K m c hA hB hAB hK ha hb
  have : Subsingleton (PullbackHypercohomologyAlong K (spc ((ContinuousMap.id T).comp (incl (A ∩ B)))) m) := hW
  apply eq_zero_of_restrictClass_id K c
  exact hη T (A ∩ B : Set T) A B (ContinuousMap.id T) (incl (A ∩ B)) (ContinuousMap.id _) (incl A) (incl B)
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩
    ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩
    Subtype.val_injective (by simp [incl]) Subtype.val_injective (by simp [incl]) Subtype.val_injective
    (by simp [incl]) (by ext; rfl) (by ext; rfl) (by rw [spc_comp_spc]; rfl) 0 0 (Subsingleton.elim _ _)

end ClassRestrictionGluing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace StalkDegreeBound
variable {Λ : Type} [CommRing Λ]

theorem stalk_le (hPB : PushforwardStalkAcyclic Λ) {T T' : Type} [TopologicalSpace T] [CHaus T] [TopologicalSpace T'] [CHaus T']
    (φ : C(T', T)) (b : ℕ) (hb : ∀ t, CohomologicalDimLE (φ ⁻¹' {t} : Set T') Λ b) (F : Sh Λ (SpecContinuousFunctions T')) (L : D Λ (SpecContinuousFunctions T))
    (ψ : DerivedArrowOver (spc φ) 0 ((singleTerm₂ Λ _).obj F) L) (hψ : ψ.IsPush) (t : T) : ((derivedEtalePullback Λ (evalPoint t)).obj L).IsLE b := by
  have hc : IsClosed (φ ⁻¹' {t}) := isClosed_singleton.preimage φ.continuous
  have := CHaus.closed hc
  have h : spc (incl (φ ⁻¹' {t})) ≫ spc φ = specStructureMap _ ≫ evalPoint t := AnalytificationFibre.spc_comp_spc_of_const φ t _ (fun w => w.2)
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (evalPoint t) L).bij (specStructureMap _) (specStructureMap _ ≫ evalPoint t) rfl 0 0 (add_zero 0)
    ((derivedEtalePullback Λ (spc (incl (φ ⁻¹' {t})))).obj ((singleTerm₂ Λ _).obj F))).2
    ((DerivedArrowOver.cartesianArrow (spc (incl (φ ⁻¹' {t}))) _).comp ψ (specStructureMap _ ≫ evalPoint t) 0 h)
  have hβa := hPB T T' φ 0 _ L ψ (bounded_single₂ F) hψ t (φ ⁻¹' {t}) (incl _) Subtype.val_injective
    (by ext x; simp [incl]) h β hβ
  rw [isLE_iff_hypercohomology]
  intro n hn
  have hs : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (spc (incl (φ ⁻¹' {t})))).obj ((singleTerm₂ Λ _).obj F)) n) :=
    subsingleton_HH_of_sheaf_vanishing b (fun G m hm => hb t G m hm) _ (ClassRestrictionGluing.bounded_derivedPullback _ _ (bounded_single₂ F)) 0 n (by omega)
  exact ⟨fun x y => (hβa n n (zero_add n)).1 (Subsingleton.elim _ _)⟩

end StalkDegreeBound

theorem cohDimFibration_of_stalkAcyclic (Λ : Type) [CommRing Λ] (hPB : PushforwardStalkAcyclic Λ) (closedPointIsoCriterion₂ : ClosedPointIsoCriterion Λ) : CohDimFibreBound Λ := by
  intro T T' _ _ _ _ φ a b ha hb F n hn
  obtain ⟨L, ψ, hL0, hψ⟩ := DerivedArrowOver.exists_push (spc φ) ((singleTerm₂ Λ _).obj F) 0
  have hLb : Bdd L := hψ.bdd (bounded_single₂ F)
  obtain ⟨L₁, L₃, Tr, h1, h3, h1ge, -⟩ := exists_trunc L b
  have hL₁ : Bdd L₁ := ⟨0, h1ge 0 hL0⟩
  have hci : CartesianAtClosedPoints Tr.a := by
    intro t
    obtain ⟨T'', hA⟩ := Tri.exists_pull Tr (evalPoint t) (DerivedArrowOver.cartesianArrow (evalPoint t) L₁) (DerivedArrowOver.cartesianArrow (evalPoint t) L)
      (DerivedArrowOver.cartesianArrow (evalPoint t) L₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hz : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj L₃) := by
      rw [isZero_iff_hypercohomology]
      intro m
      by_cases hm : m < b + 1
      · exact (isGE_iff_hypercohomology _ (b + 1)).1 inferInstance m hm
      · have hLt := StalkDegreeBound.stalk_le hPB φ b hb F L ψ hψ t
        have s2 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj L) m) := (isLE_iff_hypercohomology _ b).1 hLt m (by omega)
        have s1 : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj L₁) (m + 1)) :=
          (isLE_iff_hypercohomology _ b).1 inferInstance (m + 1) (by omega)
        have hx : ∀ x : EtaleHypercohomology ((derivedEtalePullback Λ (evalPoint t)).obj L₃) m, x = 0 := fun x => by
          obtain ⟨y, hy⟩ := T''.ex₃ m (m + 1) (by omega) (done Λ _) x (Subsingleton.elim _ _)
          rw [← hy, Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
        exact ⟨fun x x' => by rw [hx x, hx x']⟩
    have hca : T''.a.IsCartesianOfDegree := (Tri.isCartesianOfDegree_a_iff T'').2 hz
    have key : ∀ (fg) (h1 : evalPoint t ≫ 𝟙 _ = fg) (h2 : 𝟙 _ ≫ evalPoint t = fg),
        (DerivedArrowOver.cartesianArrow (evalPoint t) L).comp Tr.a fg 0 h1 = T''.a.comp (DerivedArrowOver.cartesianArrow (evalPoint t) L₁) fg 0 h2 := by
      intro fg h1 h2
      obtain rfl : fg = evalPoint t := h1.symm.trans (Category.comp_id _)
      exact hA.a.symm
    rw [key _ rfl (by simp)]
    exact hca.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have hac := closedPointIsoCriterion₂ T 0 L L₁ Tr.a hLb hL₁ hci
  have : Subsingleton (EtaleHypercohomology L₁ n) := subsingleton_HH_of_sheaf_vanishing a (fun G m hm => ha G m hm) L₁ hL₁ b n (by push_cast at hn; omega)
  have sL : Subsingleton (EtaleHypercohomology L n) := ⟨fun x y => by
    obtain ⟨x', rfl⟩ := (hac n n (zero_add n)).2 x
    obtain ⟨y', rfl⟩ := (hac n n (zero_add n)).2 y
    rw [Subsingleton.elim x' y']⟩
  exact ⟨fun x y => by
    obtain ⟨x', rfl⟩ := (hψ.acyc n n (zero_add n)).2 x
    obtain ⟨y', rfl⟩ := (hψ.acyc n n (zero_add n)).2 y
    rw [Subsingleton.elim x' y']⟩

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClassVanishingOnSet
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T]

def VanishesOn₂ (K : D Λ (SpecContinuousFunctions T)) {n : ℤ} (c : EtaleHypercohomology K n) (S : Set T) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [CHaus W] (ψ : C(W, T)), Set.range ψ ⊆ S → ClassRestrictionGluing.restrictClass K ψ c = 0

theorem VanishesOn₂.mono {K : D Λ (SpecContinuousFunctions T)} {n : ℤ} {c : EtaleHypercohomology K n} {S S' : Set T} (h : VanishesOn₂ K c S') (hS : S ⊆ S') :
    VanishesOn₂ K c S := fun W _ _ ψ hψ => h W ψ (hψ.trans hS)

theorem vanishesOn₂_empty (K : D Λ (SpecContinuousFunctions T)) {n : ℤ} (c : EtaleHypercohomology K n) : VanishesOn₂ K c ∅ := fun W _ _ ψ hψ => by
  have : IsEmpty W := ⟨fun w => hψ ⟨w, rfl⟩⟩
  exact (ClassRestrictionGluing.hypercohomology_empty _ _).elim _ _

theorem vanishesOn₂_union (hMV : ClosedMayerVietoris Λ) (K : D Λ (SpecContinuousFunctions T)) (hK : Bdd K) {m : ℤ} (c : EtaleHypercohomology K (m + 1)) (A B : Set T)
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (ha : VanishesOn₂ K c A) (hb : VanishesOn₂ K c B) :
    VanishesOn₂ K c (A ∪ B) := by
  intro W _ _ ψ hψ
  have hA' : IsClosed (ψ ⁻¹' A) := hA.preimage ψ.continuous
  have hB' : IsClosed (ψ ⁻¹' B) := hB.preimage ψ.continuous
  have := CHaus.closed hA'; have := CHaus.closed hB'
  refine ClassRestrictionGluing.glue hMV (ψ ⁻¹' A) (ψ ⁻¹' B) hA' hB' ?_ _ (ClassRestrictionGluing.bounded_derivedPullback _ K hK) _ ?_ ?_ ?_
  · ext w; simpa using hψ ⟨w, rfl⟩
  · rw [ClassRestrictionGluing.restrictClass_restrictClass_eq_zero_iff]; exact ha _ _ (by rintro _ ⟨w, rfl⟩; exact w.2)
  · rw [ClassRestrictionGluing.restrictClass_restrictClass_eq_zero_iff]; exact hb _ _ (by rintro _ ⟨w, rfl⟩; exact w.2)
  · have : IsEmpty (ψ ⁻¹' A ∩ ψ ⁻¹' B : Set W) := ⟨fun w => hd.ne_of_mem w.2.1 w.2.2 rfl⟩
    exact ClassRestrictionGluing.hypercohomology_empty _ _

theorem vanishesOn₂_biUnion (hMV : ClosedMayerVietoris Λ) (K : D Λ (SpecContinuousFunctions T)) (hK : Bdd K) {m : ℤ} (c : EtaleHypercohomology K (m + 1)) (V : T → Set T)
    (hV : ∀ t, IsClopen (V t)) (hd : ∀ t, VanishesOn₂ K c (V t)) (s : Finset T) :
    IsClosed (⋃ t ∈ s, V t) ∧ VanishesOn₂ K c (⋃ t ∈ s, V t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using vanishesOn₂_empty K c
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine ⟨(hV a).isClosed.union ih.1, ?_⟩
    rw [← Set.union_sdiff_self]
    exact vanishesOn₂_union hMV K hK c _ _ (hV a).isClosed (ih.1.sdiff (hV a).isOpen) Set.disjoint_sdiff_right
      (hd a) (ih.2.mono Set.sdiff_subset)

theorem compactHausdorff_unit : CHaus Unit := { toCompactSpace := inferInstance, toT2Space := inferInstance }

end ClassVanishingOnSet

open ClassVanishingOnSet in
theorem cohDimTotallyDisconnected_of_tautness (Λ : Type) [CommRing Λ] (hTA : CohomologyTautness Λ) (hMV : ClosedMayerVietoris Λ) : CohDimTotallyDisconnected Λ := by
  intro T _ _ _ F n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by ring⟩
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ c : EtaleHypercohomology ((singleTerm₂ Λ _).obj F) (m + 1), c = 0 by rw [h x, h y]
  intro c
  have := compactHausdorff_unit
  have hloc : ∀ t : T, ∃ V : Set T, IsClopen V ∧ t ∈ V ∧ VanishesOn₂ ((singleTerm₂ Λ _).obj F) c V := by
    intro t
    obtain ⟨U, hU, hsub, hd⟩ := hTA T Unit (ContinuousMap.const Unit t) _ (m + 1) c
      (fun a b _ => Subsingleton.elim a b) (bounded_single₂ F)
      (ClassRestrictionGluing.restrictClass_eq_zero_of_cohDim_lt _ (bounded_single₂ F) _ ClassRestrictionGluing.cohomologicalDimLE_zero_of_subsingleton hn c)
    obtain ⟨V, hV, htV, hVU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1 (hU.mem_nhds (hsub ⟨(), rfl⟩))
    exact ⟨V, hV, htV, fun W _ _ ψ hψ => hd W ψ (hψ.trans hVU)⟩
  choose V hV htV hdV using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun t => (hV t).isOpen)
    (fun t _ => Set.mem_iUnion.2 ⟨t, htV t⟩)
  have hu := ((vanishesOn₂_biUnion hMV _ (bounded_single₂ F) c V hV hdV s).2.mono hs) T (ContinuousMap.id T)
    (Set.subset_univ _)
  exact ClassRestrictionGluing.eq_zero_of_restrictClass_id _ c hu

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClassVanishingInjective
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T]

def VanishesAlongInjective (K : D Λ (SpecContinuousFunctions T)) {n : ℤ} (c : EtaleHypercohomology K n) (S : Set T) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [CHaus W] (ψ : C(W, T)), Function.Injective ψ → Set.range ψ ⊆ S →
    ClassRestrictionGluing.restrictClass K ψ c = 0

theorem embed_slice {k : ℕ} (φ : C(T, Fin (k + 1) → ℝ)) (hφ : Function.Injective φ) (a : ℝ) {W : Type}
    [TopologicalSpace W] (ψ : C(W, T)) (hψ : Function.Injective ψ) (hr : ∀ w, φ (ψ w) (Fin.last k) = a) :
    ∃ χ : C(W, Fin k → ℝ), Function.Injective χ := by
  refine ⟨⟨fun w i => φ (ψ w) i.castSucc,
    continuous_pi fun i => (continuous_apply _).comp (φ.continuous.comp ψ.continuous)⟩,
    fun w w' h => hψ (hφ ?_)⟩
  funext i
  induction i using Fin.lastCases with
  | last => rw [hr, hr]
  | cast i => simpa using congrFun h i

variable [CHaus T]

omit [CHaus T] in
theorem vanishesAlongInjective_union (hMV : ClosedMayerVietoris Λ) {k : ℕ}
    (hcd : ∀ (W : Type) [TopologicalSpace W] [CHaus W] (χ : C(W, Fin k → ℝ)), Function.Injective χ → CohomologicalDimLE W Λ k)
    (φ : C(T, Fin (k + 1) → ℝ)) (hφ : Function.Injective φ) (K : D Λ (SpecContinuousFunctions T)) [K.IsLE 0] (hK : Bdd K) {m : ℤ}
    (hm : (k : ℤ) < m) (c : EtaleHypercohomology K (m + 1)) (A B : Set T) (hA : IsClosed A) (hB : IsClosed B) (a : ℝ)
    (hAB : ∀ t ∈ A ∩ B, φ t (Fin.last k) = a) (ha : VanishesAlongInjective K c A) (hb : VanishesAlongInjective K c B) :
    VanishesAlongInjective K c (A ∪ B) := by
  intro W _ _ ψ hψi hψ
  have hA' : IsClosed (ψ ⁻¹' A) := hA.preimage ψ.continuous
  have hB' : IsClosed (ψ ⁻¹' B) := hB.preimage ψ.continuous
  have := CHaus.closed hA'; have := CHaus.closed hB'; have := CHaus.closed (hA'.inter hB')
  refine ClassRestrictionGluing.glue hMV (ψ ⁻¹' A) (ψ ⁻¹' B) hA' hB' ?_ _ (ClassRestrictionGluing.bounded_derivedPullback _ K hK) _ ?_ ?_ ?_
  · ext w; simpa using hψ ⟨w, rfl⟩
  · rw [ClassRestrictionGluing.restrictClass_restrictClass_eq_zero_iff]
    exact ha _ _ (hψi.comp Subtype.val_injective) (by rintro _ ⟨w, rfl⟩; exact w.2)
  · rw [ClassRestrictionGluing.restrictClass_restrictClass_eq_zero_iff]
    exact hb _ _ (hψi.comp Subtype.val_injective) (by rintro _ ⟨w, rfl⟩; exact w.2)
  · obtain ⟨χ, hχ⟩ := embed_slice φ hφ a (ψ.comp (incl (ψ ⁻¹' A ∩ ψ ⁻¹' B)))
      (hψi.comp Subtype.val_injective) (fun w => hAB _ w.2)
    exact subsingleton_HH_of_sheaf_vanishing k (fun G n hn => hcd _ χ hχ G n hn) _
      (ClassRestrictionGluing.bounded_derivedPullback _ _ (ClassRestrictionGluing.bounded_derivedPullback _ K hK)) 0 m (by omega)

theorem near_slice (hTA : CohomologyTautness Λ) {k : ℕ}
    (hcd : ∀ (W : Type) [TopologicalSpace W] [CHaus W] (χ : C(W, Fin k → ℝ)), Function.Injective χ → CohomologicalDimLE W Λ k)
    (φ : C(T, Fin (k + 1) → ℝ)) (hφ : Function.Injective φ) (K : D Λ (SpecContinuousFunctions T)) [K.IsLE 0] (hK : Bdd K) {n : ℤ}
    (hn : (k : ℤ) < n) (c : EtaleHypercohomology K n) (a : ℝ) :
    ∃ δ > 0, ClassVanishingOnSet.VanishesOn₂ K c ((fun t => φ t (Fin.last k)) ⁻¹' Set.Icc (a - δ) (a + δ)) := by
  set p : T → ℝ := fun t => φ t (Fin.last k) with hp
  have pc : Continuous p := (continuous_apply _).comp φ.continuous
  have hS : IsClosed (p ⁻¹' {a}) := isClosed_singleton.preimage pc
  have := CHaus.closed hS
  obtain ⟨χ, hχ⟩ := embed_slice φ hφ a (incl (p ⁻¹' {a})) Subtype.val_injective (fun w => w.2)
  obtain ⟨U, hU, hsub, hd⟩ := hTA T _ (incl (p ⁻¹' {a})) K n c Subtype.val_injective hK
    (ClassRestrictionGluing.restrictClass_eq_zero_of_cohDim_lt K hK _ (hcd _ χ hχ) hn c)
  have hC : IsCompact (p '' Uᶜ) := (hU.isClosed_compl.isCompact).image pc
  have ha : a ∈ (p '' Uᶜ)ᶜ := by
    rintro ⟨t, ht, rfl⟩; exact ht (hsub ⟨⟨t, rfl⟩, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl a ha
  refine ⟨ε / 2, by positivity, fun W _ _ ψ hψ => hd W ψ (hψ.trans ?_)⟩
  intro t ht
  by_contra htU
  simp only [Set.mem_preimage, Set.mem_Icc] at ht
  have : p t ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  exact hball this ⟨t, htU, rfl⟩

end ClassVanishingInjective
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace DimensionInductionStep
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

theorem step (hTA : CohomologyTautness Λ) (hMV : ClosedMayerVietoris Λ) {k : ℕ}
    (hcd : ∀ (W : Type) [TopologicalSpace W] [CHaus W] (χ : C(W, Fin k → ℝ)), Function.Injective χ → CohomologicalDimLE W Λ k)
    (φ : C(T, Fin (k + 1) → ℝ)) (hφ : Function.Injective φ) : CohomologicalDimLE T Λ (k + 1) := by
  intro F n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by ring⟩
  have hm : (k : ℤ) < m := by push_cast at hn; omega
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ c : EtaleHypercohomology ((singleTerm₂ Λ _).obj F) (m + 1), c = 0 by rw [h x, h y]
  intro c
  set p : T → ℝ := fun t => φ t (Fin.last k) with hp
  have pc : Continuous p := (continuous_apply _).comp φ.continuous
  choose δ hδ hdδ using ClassVanishingInjective.near_slice hTA hcd φ hφ _ (bounded_single₂ F) (n := m + 1) (by omega) c
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn pc.continuousOn
  have hCt : ∀ t, -C ≤ p t ∧ p t ≤ C := fun t => abs_le.1 (by simpa using hC t (Set.mem_univ _))
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -C) (b := C))
    (c := fun a => Metric.ball a (δ a)) (fun a => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ x)⟩)
  have hslab : ∀ x : ℝ, -C ≤ x → ClassVanishingOnSet.VanishesOn₂ ((singleTerm₂ Λ _).obj F) c (p ⁻¹' Set.Icc x (x + ε / 2)) := by
    intro x hx
    by_cases hxC : x ≤ C
    · obtain ⟨a, ha⟩ := hleb x ⟨hx, hxC⟩
      refine (hdδ a).mono (Set.preimage_mono ?_)
      intro y hy
      have hb := ha (show y ∈ Metric.ball x ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      constructor <;> linarith [hb.1, hb.2]
    · refine (ClassVanishingOnSet.vanishesOn₂_empty _ c).mono ?_
      intro t ht
      simp only [Set.mem_preimage, Set.mem_Icc] at ht
      linarith [ht.1, (hCt t).2]
  have hstep : ∀ j : ℕ, ClassVanishingInjective.VanishesAlongInjective ((singleTerm₂ Λ _).obj F) c (p ⁻¹' Set.Iic (-C + j * (ε / 2))) := by
    intro j
    induction j with
    | zero =>
      intro W _ _ ψ _ hψ
      refine hslab (-C) le_rfl W ψ (hψ.trans ?_)
      intro t ht
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Nat.cast_zero, zero_mul, add_zero] at ht ⊢
      exact ⟨(hCt t).1, by linarith⟩
    | succ j ihj =>
      have e : p ⁻¹' Set.Iic (-C + ((j + 1 : ℕ) : ℝ) * (ε / 2)) = p ⁻¹' Set.Iic (-C + j * (ε / 2)) ∪
          p ⁻¹' Set.Icc (-C + j * (ε / 2)) (-C + j * (ε / 2) + ε / 2) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc, Set.mem_union]
        push_cast
        constructor
        · intro h
          by_cases h' : p t ≤ -C + j * (ε / 2)
          · exact Or.inl h'
          · exact Or.inr ⟨by linarith, by linarith⟩
        · rintro (h | h)
          · linarith
          · linarith [h.2]
      rw [e]
      refine ClassVanishingInjective.vanishesAlongInjective_union hMV hcd φ hφ _ (bounded_single₂ F) hm c _ _ (isClosed_Iic.preimage pc)
        (isClosed_Icc.preimage pc) (-C + j * (ε / 2)) ?_ ihj ?_
      · rintro t ⟨h1, h2⟩; exact le_antisymm h1 h2.1
      · intro W _ _ ψ _ hψ
        have : (0 : ℝ) ≤ j * (ε / 2) := by positivity
        exact hslab _ (by linarith) W ψ hψ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / (ε / 2))
  have hN' : 2 * C < N * (ε / 2) := by rwa [div_lt_iff₀ (by positivity)] at hN
  have hu := hstep N T (ContinuousMap.id T) Function.injective_id (by
    rintro _ ⟨t, rfl⟩
    show p t ≤ -C + N * (ε / 2)
    linarith [(hCt t).2])
  exact ClassRestrictionGluing.eq_zero_of_restrictClass_id _ c hu

end DimensionInductionStep

theorem cohDimEuclideanSubspace_of_tautness (Λ : Type) [CommRing Λ] (hTA : CohomologyTautness Λ) (hMV : ClosedMayerVietoris Λ) : CohDimEuclideanSubspace Λ := by
  intro T _ _ k
  induction k generalizing T with
  | zero =>
    intro φ hφ
    have : Subsingleton T := ⟨fun a b => hφ (Subsingleton.elim _ _)⟩
    exact ClassRestrictionGluing.cohomologicalDimLE_zero_of_subsingleton
  | succ k ih =>
    intro φ hφ
    exact DimensionInductionStep.step hTA hMV (fun W _ _ χ hχ => ih W χ hχ) φ hφ

end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ConstantCartesianAcyclic
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
theorem act_zero {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k = 0 := by
  have := φ.act_add (0 : EtaleHypercohomology L n) 0 h
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem act_eq_zero_of_cartesian_act_eq_zero {f : X ⟶ Y} {K₁ K₂ : D Λ X} {K : D Λ Y} (φ₁ : DerivedArrowOver f 0 K₁ K) {φ₂ : DerivedArrowOver f 0 K₂ K}
    (h₂ : φ₂.IsCartesianOfDegree) {n : ℤ} (c : EtaleHypercohomology K n) (hc : φ₂.act c n = 0) : φ₁.act c n = 0 := by
  obtain ⟨e, he⟩ := (h₂.bij (𝟙 X) f (Category.id_comp f) 0 0 (add_zero 0) K₁).2 φ₁
  rw [← he, ← DerivedArrowOver.act_act e φ₂ c (Category.id_comp f) (zero_add n) (zero_add n) (add_zero 0), hc, act_zero]
theorem acyc_iso {f : X ⟶ Y} [IsIso f] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f 0 K L} (hφ : φ.IsCartesianOfDegree) :
    φ.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 hφ).acyc
theorem acyc_id {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) 0 K L} (hφ : φ.IsCartesianOfDegree) : φ.Acyc := hφ.isPush.acyc
theorem isIso_spc_id (T : Type) [TopologicalSpace T] : IsIso (spc (ContinuousMap.id T)) := by
  rw [spc_id_eq_id]; infer_instance
theorem h0_surj (hH0 : ConstantCoeffHZero Λ) (W : Type) [TopologicalSpace W] [CHaus W] [ConnectedSpace W]
    (M : ModuleCat.{0} Λ) {K' : D Λ (SpecContinuousFunctions W)}
    {χ : DerivedArrowOver (specStructureMap W) 0 K' ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M))} (hχ : χ.IsCartesianOfDegree) :
    Function.Surjective fun m : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M)) 0 => χ.act m 0 := by
  obtain ⟨e, he⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := specStructureMap W) M).bij (𝟙 _) (specStructureMap W) (Category.id_comp _) 0 0
    (add_zero 0) K').2 χ
  beta_reduce at he
  have hec : e.IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp _) (add_zero 0) (by rw [he]; exact hχ) (DerivedArrowOver.cst_isCartesianOfDegree M)
  intro z
  obtain ⟨w, hw⟩ := ((acyc_id hec) 0 0 (add_zero 0)).2 z
  obtain ⟨m, hm⟩ := (hH0 W M).2 w
  refine ⟨m, ?_⟩
  simp only at hw hm ⊢
  rw [← he, ← DerivedArrowOver.act_act e _ m (Category.id_comp _) (zero_add 0) (zero_add 0) (add_zero 0), hm, hw]
theorem pt_zero (hCD0 : CohDimTotallyDisconnected Λ) {T : Type} [TopologicalSpace T] (M : ModuleCat.{0} Λ) (ψ : C(Unit, T))
    (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (SpecContinuousFunctions T)).obj M)) 1) : (DerivedArrowOver.cartesianArrow (spc ψ) _).act c 1 = 0 := by
  have : CHaus Unit := {}
  refine act_eq_zero_of_cartesian_act_eq_zero _ (DerivedArrowOver.cst_isCartesianOfDegree M) c ?_
  have := hCD0 Unit ((cst Λ (SpecContinuousFunctions Unit)).obj M) 1 (by norm_num)
  exact Subsingleton.elim _ _
theorem cart_acyclic_of_constant_acyclic {Z : SmallScheme₂} (g : Z ⟶ Sp ℂ) (H : ∀ M : ModuleCat.{0} Λ, (DerivedArrowOver.cst g M).Acyc)
    (F : Sh Λ (Sp ℂ)) : (DerivedArrowOver.cartesianArrow g ((singleTerm₂ Λ _).obj F)).Acyc := by
  have := cst_isEquivalence (Λ := Λ) (Ω := ℂ)
  set M := (cst Λ (Sp ℂ)).objPreimage F
  let a := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((cst Λ (Sp ℂ)).objObjPreimageIso F).inv)
  have hi : a.IsCartesianOfDegree := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance
  let ψ := (DerivedArrowOver.cst g M).comp a g 0 (Category.comp_id g) (add_zero 0)
  have hψ : ψ.IsCartesianOfDegree := (DerivedArrowOver.cst_isCartesianOfDegree M).comp hi _ _
  obtain ⟨e, he⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g ((singleTerm₂ Λ _).obj F)).bij (𝟙 _) g (Category.id_comp _) 0 0
    (add_zero 0) _).2 ψ
  beta_reduce at he
  have hec : e.IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp g) (add_zero 0) (by rw [he]; exact hψ) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hA : ψ.Acyc := (H M).comp (acyc_id hi) _ _
  rw [← he] at hA
  exact DerivedArrowOver.Acyc.of_comp_left _ _ hA (acyc_id hec)
end ConstantCartesianAcyclic
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClassVanishingGluing
open ConstantCartesianAcyclic
variable {Λ : Type} [CommRing Λ] {Y V W : Type} [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace W]
def VanishesAlong₂ (K : D Λ (SpecContinuousFunctions Y)) (c : EtaleHypercohomology K 1) (ψ : C(W, Y)) : Prop := (DerivedArrowOver.cartesianArrow (spc ψ) K).act c 1 = 0
theorem restr_zero {K : D Λ (SpecContinuousFunctions Y)} {c : EtaleHypercohomology K 1} (χ : C(V, Y)) (g : C(W, V)) (h : VanishesAlong₂ K c (χ.comp g)) :
    (DerivedArrowOver.cartesianArrow (spc g) _).act ((DerivedArrowOver.cartesianArrow (spc χ) K).act c 1) 1 = 0 := by
  rw [DerivedArrowOver.act_act _ _ c (spc_comp_spc g χ) (zero_add 1) (zero_add 1) (add_zero 0)]
  exact act_eq_zero_of_cartesian_act_eq_zero _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) c h
theorem VanishesAlong₂.comp {K : D Λ (SpecContinuousFunctions Y)} {c : EtaleHypercohomology K 1} {χ : C(V, Y)} (h : VanishesAlong₂ K c χ) (g : C(W, V)) :
    VanishesAlong₂ K c (χ.comp g) := by
  refine act_eq_zero_of_cartesian_act_eq_zero _ ((DerivedArrowOver.cart_isCartesianOfDegree (spc g) _).comp (DerivedArrowOver.cart_isCartesianOfDegree (spc χ) K) (spc_comp_spc g χ) (add_zero 0)) c ?_
  rw [← DerivedArrowOver.act_act _ _ c (spc_comp_spc g χ) (zero_add 1) (zero_add 1) (add_zero 0)]
  unfold VanishesAlong₂ at h
  rw [h, act_zero]
theorem eq_zero_of_vanishesAlong_closed_cover [CHaus Y] (hMV : ClosedMayerVietoris Λ) (hH0 : ConstantCoeffHZero Λ) (M : ModuleCat.{0} Λ) {K : D Λ (SpecContinuousFunctions Y)} (hbd : Bdd K)
    {ρ : DerivedArrowOver (specStructureMap Y) 0 K ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M))} (hρ : ρ.IsCartesianOfDegree) (c : EtaleHypercohomology K 1) (A B : Set Y)
    (hAc : IsClosed A) (hBc : IsClosed B) (hcov : A ∪ B = Set.univ) (hs : Subsingleton (A ∩ B : Set Y))
    (w₀ : (A ∩ B : Set Y)) (hzA : VanishesAlong₂ K c (incl A)) (hzB : VanishesAlong₂ K c (incl B)) : c = 0 := by
  obtain ⟨η, hη⟩ := hMV Y A B K 0 c hAc hBc hcov hbd hzA hzB
  have : CHaus A := CHaus.closed hAc
  have : CHaus B := CHaus.closed hBc
  have : CHaus (A ∩ B : Set Y) := CHaus.closed (hAc.inter hBc)
  have : ConnectedSpace (A ∩ B : Set Y) :=
    @ConnectedSpace.mk _ _ ⟨Set.subsingleton_of_subsingleton.isPreconnected⟩ ⟨w₀⟩
  let κα : C((A ∩ B : Set Y), A) := ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion _⟩
  let κβ : C((A ∩ B : Set Y), B) := ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion _⟩
  let idT := ContinuousMap.id Y
  let κ := incl (A ∩ B)
  have hres : spc κα ≫ spc (idT.comp (incl A)) = spc (idT.comp κ) := by rw [spc_comp_spc]; rfl
  have hη₀ : spc (ContinuousMap.id (A ∩ B : Set Y)) ≫ spc (incl (A ∩ B)) = spc (idT.comp κ) := by
    rw [spc_comp_spc]; rfl
  let cA := DerivedArrowOver.cartesianArrow (spc (idT.comp (incl A))) K
  let tr := DerivedArrowOver.tr K (spc κα) (spc (idT.comp (incl A))) (spc (idT.comp κ)) hres
  let Θ₂ := cA.comp ρ (specStructureMap A) 0 (spc_comp_stc _) (add_zero 0)
  let Θ := tr.comp Θ₂ (specStructureMap (A ∩ B : Set Y)) 0 (spc_comp_stc _) (add_zero 0)
  have hΘ : Θ.IsCartesianOfDegree := (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _).comp ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hρ _ _) _ _
  obtain ⟨m, hm⟩ := h0_surj hH0 _ M hΘ (η.res (spc (ContinuousMap.id _)) (spc (idT.comp κ)) hη₀)
  beta_reduce at hm
  have hx : PullbackHypercohomologyAlong.res (cA.act (ρ.act m 0) 0) (spc κα) (spc (idT.comp κ)) hres = Θ.act m 0 := by
    unfold PullbackHypercohomologyAlong.res
    rw [DerivedArrowOver.act_act cA ρ m (spc_comp_stc _) (zero_add 0) (zero_add 0) (add_zero 0),
      DerivedArrowOver.act_act _ Θ₂ m (spc_comp_stc _) (zero_add 0) (zero_add 0) (add_zero 0)]
  have hfin := hη Y (A ∩ B : Set Y) A B idT κ (ContinuousMap.id _) (incl A) (incl B) κα κβ
    Subtype.val_injective (by ext x; simp [κ, incl, idT]) Subtype.val_injective (by ext x; simp [incl, idT])
    Subtype.val_injective (by ext x; simp [incl, idT]) rfl rfl hη₀ (cA.act (ρ.act m 0) 0) 0
    (by rw [hx, hm]; unfold PullbackHypercohomologyAlong.res; rw [act_zero, sub_zero])
  have := isIso_spc_id Y
  exact (acyc_iso (DerivedArrowOver.cart_isCartesianOfDegree _ K) 1 1 (zero_add 1)).1 (hfin.trans (act_zero _ _).symm)
theorem vanishesAlong_of_vanishesAlong_closed_cover [CHaus Y] (hMV : ClosedMayerVietoris Λ) (hH0 : ConstantCoeffHZero Λ) (M : ModuleCat.{0} Λ) {K : D Λ (SpecContinuousFunctions Y)} (hbd : Bdd K)
    {ρ : DerivedArrowOver (specStructureMap Y) 0 K ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M))} (hρ : ρ.IsCartesianOfDegree) (c : EtaleHypercohomology K 1) (T : Set Y)
    (hT : IsClosed T) (A B : Set T) (hAc : IsClosed A) (hBc : IsClosed B) (hcov : A ∪ B = Set.univ)
    (hs : Subsingleton (A ∩ B : Set T)) (w₀ : (A ∩ B : Set T)) (hzA : VanishesAlong₂ K c ((incl T).comp (incl A)))
    (hzB : VanishesAlong₂ K c ((incl T).comp (incl B))) : VanishesAlong₂ K c (incl T) := by
  have : CHaus T := CHaus.closed hT
  exact eq_zero_of_vanishesAlong_closed_cover hMV hH0 M ((DerivedArrowOver.cart_isCartesianOfDegree (spc (incl T)) K).bdd hbd)
    ((DerivedArrowOver.cart_isCartesianOfDegree (spc (incl T)) K).comp hρ (spc_comp_stc _) (add_zero 0)) _ A B hAc hBc hcov hs w₀
    (restr_zero _ _ hzA) (restr_zero _ _ hzB)
theorem glue [CHaus Y] (hMV : ClosedMayerVietoris Λ) (hH0 : ConstantCoeffHZero Λ) (M : ModuleCat.{0} Λ) {K : D Λ (SpecContinuousFunctions Y)} (hbd : Bdd K)
    {ρ : DerivedArrowOver (specStructureMap Y) 0 K ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M))} (hρ : ρ.IsCartesianOfDegree) (c : EtaleHypercohomology K 1)
    (φ : C(Y, ℝ)) (hφ : Function.Injective φ) {s t : ℝ} (hst : s ≤ t) (y₀ : Y) (hy₀ : φ y₀ = s)
    (hA : VanishesAlong₂ K c (incl {y | φ y ≤ s}))
    (hB : ∀ (W : Type) [TopologicalSpace W] [CHaus W] (ψ : C(W, Y)), Set.range ψ ⊆ {y | s ≤ φ y ∧ φ y ≤ t} →
      VanishesAlong₂ K c ψ) : VanishesAlong₂ K c (incl {y | φ y ≤ t}) := by
  have hTc : IsClosed {y | φ y ≤ t} := isClosed_le φ.continuous continuous_const
  have : CHaus {y | φ y ≤ t} := CHaus.closed hTc
  have hf : Continuous fun x : {y | φ y ≤ t} => φ x.1 := φ.continuous.comp continuous_subtype_val
  have hBc : IsClosed {x : {y | φ y ≤ t} | s ≤ φ x.1} := isClosed_le continuous_const hf
  have : CHaus {x : {y | φ y ≤ t} | s ≤ φ x.1} := CHaus.closed hBc
  refine vanishesAlong_of_vanishesAlong_closed_cover hMV hH0 M hbd hρ c _ hTc {x | φ x.1 ≤ s} {x | s ≤ φ x.1}
    (isClosed_le hf continuous_const) hBc ?_ ⟨fun a b => ?_⟩ ⟨⟨y₀, hy₀.le.trans hst⟩, hy₀.le, hy₀.ge⟩ ?_ ?_
  · ext x; simpa using le_total (φ x.1) s
  · apply Subtype.ext; apply Subtype.ext; apply hφ
    exact (le_antisymm a.2.1 a.2.2).trans (le_antisymm b.2.1 b.2.2).symm
  · have e : (incl {y | φ y ≤ t}).comp (incl {x : {y | φ y ≤ t} | φ x.1 ≤ s}) =
        (incl {y | φ y ≤ s}).comp ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩ := ContinuousMap.ext fun _ => rfl
    rw [e]
    exact VanishesAlong₂.comp hA _
  · refine hB _ _ ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x.2, x.1.2⟩
end ClassVanishingGluing
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace FirstCohomologySweep
open ConstantCartesianAcyclic ClassVanishingGluing
variable {Λ : Type} [CommRing Λ] {Y : Type} [TopologicalSpace Y] [CHaus Y]
theorem exists_nhd [Nonempty Y] (φ : C(Y, ℝ)) (hφ : Function.Injective φ) (U : Y → Set Y)
    (hUo : ∀ y, IsOpen (U y)) (hyU : ∀ y, y ∈ U y) (r : ℝ) :
    ∃ ε > 0, ∃ y, ∀ z, |φ z - r| ≤ ε → z ∈ U y := by
  obtain ⟨y, hy⟩ : ∃ y, r ∉ φ '' (U y)ᶜ := by
    by_cases hr : r ∈ Set.range φ
    · obtain ⟨y, rfl⟩ := hr
      refine ⟨y, ?_⟩
      rintro ⟨z, hz, e⟩
      exact hz (hφ e ▸ hyU y)
    · exact ⟨Classical.arbitrary Y, fun ⟨z, _, e⟩ => hr ⟨z, e⟩⟩
  have hcl : IsClosed (φ '' (U y)ᶜ) := ((hUo y).isClosed_compl.isCompact.image φ.continuous).isClosed
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl r hy
  refine ⟨ε / 2, half_pos hε, y, fun z hz => ?_⟩
  by_contra hzU
  refine hb (show φ z ∈ Metric.ball r ε from ?_) ⟨z, hzU, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq]
  linarith
theorem sweep [ConnectedSpace Y] (hMV : ClosedMayerVietoris Λ) (hH0 : ConstantCoeffHZero Λ) (M : ModuleCat.{0} Λ) {K : D Λ (SpecContinuousFunctions Y)}
    (hbd : Bdd K) {ρ : DerivedArrowOver (specStructureMap Y) 0 K ((singleTerm₂ Λ _).obj ((cst Λ (Sp ℂ)).obj M))} (hρ : ρ.IsCartesianOfDegree) (c : EtaleHypercohomology K 1)
    (φ : C(Y, ℝ)) (hφ : Function.Injective φ) (U : Y → Set Y) (hUo : ∀ y, IsOpen (U y)) (hyU : ∀ y, y ∈ U y)
    (hU : ∀ y (W : Type) [TopologicalSpace W] [CHaus W] (ψ : C(W, Y)), Set.range ψ ⊆ U y → VanishesAlong₂ K c ψ) :
    c = 0 := by
  have hloc := exists_nhd φ hφ U hUo hyU
  have hc : IsCompact (Set.range φ) := isCompact_range φ.continuous
  have hne : (Set.range φ).Nonempty := Set.range_nonempty φ
  obtain ⟨a, ha⟩ : ∃ a, a = sInf (Set.range φ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sSup (Set.range φ) := ⟨_, rfl⟩
  have har : a ∈ Set.range φ := ha ▸ hc.sInf_mem hne
  have hbr : b ∈ Set.range φ := hb ▸ hc.sSup_mem hne
  have hIcc : Set.Icc a b ⊆ Set.range φ := (isPreconnected_range φ.continuous).Icc_subset har hbr
  have hle : ∀ y, φ y ≤ b := fun y => hb ▸ le_csSup hc.bddAbove ⟨y, rfl⟩
  have hge : ∀ y, a ≤ φ y := fun y => ha ▸ csInf_le hc.bddBelow ⟨y, rfl⟩
  have hab : a ≤ b := by obtain ⟨y, rfl⟩ := har; exact hle y
  let S : Set ℝ := {s | s ∈ Set.Icc a b ∧ VanishesAlong₂ K c (incl {y | φ y ≤ s})}
  have haS : a ∈ S := by
    refine ⟨⟨le_rfl, hab⟩, ?_⟩
    obtain ⟨ε, hε, y, hy⟩ := hloc a
    have := CHaus.closed (isClosed_le φ.continuous (continuous_const (y := a)))
    refine hU y _ _ ?_
    rintro _ ⟨x, rfl⟩
    refine hy _ ?_
    have h1 : φ x.1 ≤ a := x.2
    have h2 : φ ((incl {y | φ y ≤ a}) x) = a := le_antisymm h1 (hge _)
    rw [h2, sub_self, abs_zero]
    exact hε.le
  have hSb : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  obtain ⟨r, hr⟩ : ∃ r, r = sSup S := ⟨_, rfl⟩
  have hr' : ∀ s ∈ S, s ≤ r := fun s hs => hr ▸ le_csSup hSb hs
  have har' : a ≤ r := hr' a haS
  have hrb : r ≤ b := hr ▸ csSup_le ⟨a, haS⟩ fun s hs => hs.1.2
  obtain ⟨ε, hε, y, hy⟩ := hloc r
  obtain ⟨s, hsS, hs⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (hr ▸ sub_lt_self r hε)
  have hsr : s ≤ r := hr' s hsS
  have htS : min (r + ε) b ∈ S := by
    refine ⟨⟨har'.trans (le_min (by linarith) hrb), min_le_right _ _⟩, ?_⟩
    obtain ⟨y₀, hy₀⟩ := hIcc hsS.1
    refine glue hMV hH0 M hbd hρ c φ hφ (hsr.trans (le_min (by linarith) hrb)) y₀ hy₀ hsS.2 ?_
    intro W _ _ ψ hψ
    refine hU y W ψ fun x hx => hy x (abs_le.2 ⟨?_, ?_⟩)
    · have := (hψ hx).1; linarith
    · have := (hψ hx).2.trans (min_le_left _ _); linarith
  have hbS : b ∈ S := by
    have h1 : min (r + ε) b ≤ r := hr' _ htS
    have h2 : b ≤ r := by
      rcases min_le_iff.1 h1 with h | h
      · linarith
      · exact h
    rwa [min_eq_right (by linarith)] at htS
  have hD : VanishesAlong₂ K c (ContinuousMap.id Y) := by
    have e : ContinuousMap.id Y = (incl {y | φ y ≤ b}).comp ⟨fun y => ⟨y, hle y⟩, by fun_prop⟩ :=
      ContinuousMap.ext fun _ => rfl
    rw [e]
    exact VanishesAlong₂.comp hbS.2 _
  have := isIso_spc_id Y
  exact (acyc_iso (DerivedArrowOver.cart_isCartesianOfDegree _ K) 1 1 (zero_add 1)).1 (hD.trans (act_zero _ _).symm)
theorem h1_zero [ConnectedSpace Y] (hTA : CohomologyTautness Λ) (hMV : ClosedMayerVietoris Λ) (hH0 : ConstantCoeffHZero Λ) (hCD0 : CohDimTotallyDisconnected Λ)
    (M : ModuleCat.{0} Λ) (φ : C(Y, ℝ)) (hφ : Function.Injective φ)
    (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((cst Λ (SpecContinuousFunctions Y)).obj M)) 1) : c = 0 := by
  have : CHaus Unit := {}
  have hpt : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ (W : Type) [TopologicalSpace W] [CHaus W] (ψ : C(W, Y)),
      Set.range ψ ⊆ U → VanishesAlong₂ _ c ψ := fun y => by
    obtain ⟨U, hUo, hs, hU⟩ := hTA Y Unit (ContinuousMap.const _ y) _ 1 c
      (Function.injective_of_subsingleton _) (bounded_single₂ _) (pt_zero hCD0 M _ c)
    exact ⟨U, hUo, hs ⟨(), rfl⟩, fun W _ _ ψ => hU W ψ⟩
  choose U hUo hyU hU using hpt
  exact sweep hMV hH0 M (bounded_single₂ _) (DerivedArrowOver.cst_isCartesianOfDegree M) c φ hφ U hUo hyU hU
end FirstCohomologySweep
end UniformisedCohomology
end
end
